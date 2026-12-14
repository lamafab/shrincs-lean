import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Shrincs.Types

/-!
# WOTS+C: Constant-Sum Grinding Winternitz One-Time Signatures (Stateful Path)

Stateful Winternitz OTS (`w = 16`, `32` chains, no checksum) used inside FXMSS.
Grinds a 16-bit counter `c` until `toNibbles (H_grind pkSeed adrs digest c)` sums
to `240` (`wotsCSum`). Reuses `chainIter` from `Shrincs.Types` with `WotsCHashAdrs` tweaks.
-/

namespace Shrincs

open scoped BigOperators

section WotsC

variable {α δ : Type}

/-- Domain-separated `FAdrs` tweak for one WOTS+C hash-chain step. -/
abbrev wotsCHashAdrs (nodeHeight nodeIndex chainIndex step : Nat) : FAdrs :=
  .wotsCHash ⟨nodeHeight, nodeIndex, chainIndex, step⟩

/-- Iterate a WOTS+C hash chain from `start` to `stop` (`start ≤ stop`). -/
abbrev wotsCChainIter (hs : CoreHashSystem α δ) (pkSeed : PkSeed α)
    (nodeHeight nodeIndex chainIndex : Nat)
    (node : Hash α) (start stop : Nat) : Hash α :=
  chainIter hs pkSeed (wotsCHashAdrs nodeHeight nodeIndex chainIndex) node start stop

/-! ### Bounded Counter Search & Constant-Sum Digest Mapping -/

/-- Generic bounded search over 16-bit counters `start, ..., start + remaining - 1`
    for the smallest counter `c` where `check c = some v`. -/
def findCounterAux {β : Type} (check : GrindCounter → Option β) :
    (start remaining : Nat) → start + remaining ≤ 2 ^ 16 →
    Except WotsCGrindExhausted (GrindCounter × β)
  | _, 0, _ => .error ⟨⟩
  | start, remaining + 1, hbound =>
      let c : GrindCounter := ⟨start, by omega⟩
      match check c with
      | some v => .ok (c, v)
      | none   => findCounterAux check (start + 1) remaining (by omega)

theorem findCounterAux_sound {β : Type} (check : GrindCounter → Option β) :
    ∀ (start remaining : Nat) (hbound : start + remaining ≤ 2 ^ 16)
      (c : GrindCounter) (v : β),
      findCounterAux check start remaining hbound = .ok (c, v) →
      check c = some v ∧
      start ≤ c.val ∧
      ∀ (c' : GrindCounter), start ≤ c'.val → c'.val < c.val → check c' = none
  | _, 0, _, _, _, h => by unfold findCounterAux at h; cases h
  | start, remaining + 1, hbound, c, v, h => by
      unfold findCounterAux at h
      dsimp only at h
      cases hchk : check ⟨start, by omega⟩ with
      | some v₀ =>
          rw [hchk] at h; dsimp only at h
          injection h with hpair
          have hc : (⟨start, by omega⟩ : GrindCounter) = c := congrArg Prod.fst hpair
          have hv : v₀ = v := congrArg Prod.snd hpair
          subst hc; subst hv
          exact ⟨hchk, Nat.le_refl _, fun c' hge hlt => by dsimp only at hlt; omega⟩
      | none =>
          rw [hchk] at h; dsimp only at h
          obtain ⟨hchk', hge, hmin⟩ :=
            findCounterAux_sound check (start + 1) remaining (by omega) c v h
          refine ⟨hchk', by omega, fun c' hge' hlt' => ?_⟩
          by_cases heq : c'.val = start
          · have : c' = ⟨start, by omega⟩ := Fin.ext heq
            rwa [this]
          · exact hmin c' (by omega) hlt'

/-- Sum of the 32 WOTS+C nibbles. -/
def wotsCSumOf (idx : Fin 32 → Fin 16) : Nat :=
  ∑ i : Fin 32, (idx i).val

/-- `wots_c_map_digest`: evaluate `H_grind` at `counter` and accept iff the 32 nibbles sum to `240`. -/
def wotsCMapDigest (hs : CoreHashSystem α δ) (pkSeed : PkSeed α)
    (digest : MsgDigest δ) (nodeHeight nodeIndex : Nat) (counter : GrindCounter) :
    Option (Fin 32 → Fin 16) :=
  let idx := hs.toNibbles (hs.H_grind pkSeed ⟨nodeHeight, nodeIndex⟩ digest counter)
  if wotsCSumOf idx = wotsCSum then some idx else none

/-- `wots_c_grind_to_constant_sum`: find the smallest 16-bit counter mapping `digest`
    to 32 nibbles summing to `240`. -/
def wotsCGrind (hs : CoreHashSystem α δ) (pkSeed : PkSeed α)
    (digest : MsgDigest δ) (nodeHeight nodeIndex : Nat) :
    Except WotsCGrindExhausted (GrindCounter × (Fin 32 → Fin 16)) :=
  findCounterAux (wotsCMapDigest hs pkSeed digest nodeHeight nodeIndex) 0 (2 ^ 16) (Nat.le_refl _)

theorem wotsCMapDigest_eq_some {hs : CoreHashSystem α δ} {pkSeed : PkSeed α}
    {digest : MsgDigest δ} {nodeHeight nodeIndex : Nat} {c : GrindCounter}
    {idx : Fin 32 → Fin 16}
    (h : wotsCMapDigest hs pkSeed digest nodeHeight nodeIndex c = some idx) :
    hs.toNibbles (hs.H_grind pkSeed ⟨nodeHeight, nodeIndex⟩ digest c) = idx ∧
    wotsCSumOf idx = wotsCSum := by
  unfold wotsCMapDigest at h; dsimp only at h
  split_ifs at h with hsum
  injection h with hidx
  exact ⟨hidx, hidx ▸ hsum⟩

/-- Soundness and minimality of `wotsCGrind`: any returned `(c, idx)` is accepted by
    `wotsCMapDigest` and no smaller counter is valid. -/
theorem wotsCGrind_sound (hs : CoreHashSystem α δ) (pkSeed : PkSeed α)
    (digest : MsgDigest δ) (nodeHeight nodeIndex : Nat)
    {c : GrindCounter} {idx : Fin 32 → Fin 16}
    (h : wotsCGrind hs pkSeed digest nodeHeight nodeIndex = .ok (c, idx)) :
    wotsCMapDigest hs pkSeed digest nodeHeight nodeIndex c = some idx ∧
    wotsCSumOf idx = wotsCSum ∧
    ∀ c' : GrindCounter, c'.val < c.val →
      wotsCMapDigest hs pkSeed digest nodeHeight nodeIndex c' = none := by
  obtain ⟨hmap, _, hmin⟩ :=
    findCounterAux_sound (wotsCMapDigest hs pkSeed digest nodeHeight nodeIndex)
      0 (2 ^ 16) (Nat.le_refl _) c idx h
  exact ⟨hmap, (wotsCMapDigest_eq_some hmap).2, fun c' hlt => hmin c' (Nat.zero_le _) hlt⟩

/-- Constant-sum incomparability: two distinct vectors with the same sum must have
    some coordinate where `b i < a i`. -/
theorem constant_sum_incomparable {n : Nat} {a b : Fin n → Nat}
    (hsum : (∑ i : Fin n, a i) = (∑ i : Fin n, b i)) (hne : a ≠ b) :
    ∃ i : Fin n, b i < a i := by
  by_contra h
  push Not at h
  have hex : ∃ i : Fin n, a i < b i := by
    by_contra hnone
    push Not at hnone
    exact hne (funext fun i => Nat.le_antisymm (h i) (hnone i))
  obtain ⟨i₀, hi₀⟩ := hex
  have hlt : (∑ i : Fin n, a i) < (∑ i : Fin n, b i) :=
    Finset.sum_lt_sum (fun i _ => h i) ⟨i₀, Finset.mem_univ _, hi₀⟩
  omega

/-- Constant-work verification: every accepted WOTS+C signature executes exactly `240`
    chain-iteration calls to `F` (`32 * 15 - 240 = 240`). -/
theorem wotsC_verify_constant_work {idx : Fin 32 → Fin 16} (hsum : wotsCSumOf idx = wotsCSum) :
    (∑ i : Fin 32, (wotsMaxIdx - (idx i).val)) = 240 := by
  have hadd :
      (∑ i : Fin 32, (wotsMaxIdx - (idx i).val)) + wotsCSumOf idx = 480 := by
    unfold wotsCSumOf wotsMaxIdx
    rw [← Finset.sum_add_distrib]
    calc (∑ i : Fin 32, (15 - (idx i).val + (idx i).val))
        = ∑ _i : Fin 32, 15 :=
          Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (Nat.le_of_lt_succ (idx i).isLt)
      _ = 480 := by decide
  unfold wotsCSum at hsum
  omega

/-! ### Keygen, Sign, and Verify -/

/-- Structured WOTS+C signature: 16-bit grinding counter plus 32 chain hashes. -/
structure WotsCSig (α : Type) where
  counter : GrindCounter
  chains  : Fin 32 → Hash α

/-- `wots_c_pubkey_gen`: hash all 32 secret chains `0 → 15` and compress with `T_sf`. -/
def wotsCPubkeyGen (hs : CoreHashSystem α δ) (skSeed : SkSeed α) (pkSeed : PkSeed α)
    (nodeHeight nodeIndex : Nat) (treeStructure : FxmssStructure) : Hash α :=
  hs.T_sf pkSeed ⟨nodeHeight, nodeIndex⟩ fun i =>
    let sk := hs.PRF pkSeed skSeed (.wotsCPrf ⟨nodeHeight, nodeIndex, treeStructure, i.val⟩)
    wotsCChainIter hs pkSeed nodeHeight nodeIndex i.val sk 0 wotsMaxIdx

/-- `wots_c_sign`: grind a counter hitting sum `240` and advance each secret chain `0 → idx[i]`. -/
def wotsCSign (hs : CoreHashSystem α δ) (digest : MsgDigest δ)
    (skSeed : SkSeed α) (pkSeed : PkSeed α)
    (nodeHeight nodeIndex : Nat) (treeStructure : FxmssStructure) :
    Except WotsCGrindExhausted (WotsCSig α) :=
  match wotsCGrind hs pkSeed digest nodeHeight nodeIndex with
  | .error e => .error e
  | .ok (counter, idx) =>
      .ok ⟨counter, fun i =>
        let sk := hs.PRF pkSeed skSeed (.wotsCPrf ⟨nodeHeight, nodeIndex, treeStructure, i.val⟩)
        wotsCChainIter hs pkSeed nodeHeight nodeIndex i.val sk 0 (idx i).val⟩

/-- `wots_c_pubkey_from_sig`: validate the grinding counter (`sum = 240`), finish all 32
    chains `idx[i] → 15`, and compress with `T_sf`. -/
def wotsCPubkeyFromSig (hs : CoreHashSystem α δ) (sig : WotsCSig α)
    (digest : MsgDigest δ) (pkSeed : PkSeed α) (nodeHeight nodeIndex : Nat) :
    Option (Hash α) :=
  match wotsCMapDigest hs pkSeed digest nodeHeight nodeIndex sig.counter with
  | none => none
  | some idx =>
      some (hs.T_sf pkSeed ⟨nodeHeight, nodeIndex⟩ fun i =>
        wotsCChainIter hs pkSeed nodeHeight nodeIndex i.val
          (sig.chains i) (idx i).val wotsMaxIdx)

/-! ### Completeness and Forgery Extraction -/

/-- WOTS+C completeness: whenever `wotsCSign` succeeds, `wotsCPubkeyFromSig` returns
    `some (wotsCPubkeyGen ...)`. -/
theorem wotsC_complete (hs : CoreHashSystem α δ) (digest : MsgDigest δ)
    (skSeed : SkSeed α) (pkSeed : PkSeed α)
    (nodeHeight nodeIndex : Nat) (treeStructure : FxmssStructure)
    {sig : WotsCSig α}
    (hsign : wotsCSign hs digest skSeed pkSeed nodeHeight nodeIndex treeStructure = .ok sig) :
    wotsCPubkeyFromSig hs sig digest pkSeed nodeHeight nodeIndex =
      some (wotsCPubkeyGen hs skSeed pkSeed nodeHeight nodeIndex treeStructure) := by
  unfold wotsCSign at hsign
  cases hgrind : wotsCGrind hs pkSeed digest nodeHeight nodeIndex with
  | error e => rw [hgrind] at hsign; cases hsign
  | ok res =>
    rcases res with ⟨counter, idx⟩
    rw [hgrind] at hsign
    have hsig : ⟨counter, fun i =>
        let sk := hs.PRF pkSeed skSeed (.wotsCPrf ⟨nodeHeight, nodeIndex, treeStructure, i.val⟩)
        wotsCChainIter hs pkSeed nodeHeight nodeIndex i.val sk 0 (idx i).val⟩ = sig :=
      Except.ok.inj hsign
    subst hsig
    obtain ⟨hmap, _, _⟩ := wotsCGrind_sound hs pkSeed digest nodeHeight nodeIndex hgrind
    unfold wotsCPubkeyFromSig wotsCPubkeyGen
    rw [hmap]
    dsimp only
    apply congrArg some
    apply congrArg (hs.T_sf pkSeed ⟨nodeHeight, nodeIndex⟩)
    funext i
    exact chainIter_split hs pkSeed _ _ (Nat.zero_le _) (Nat.le_of_lt_succ (idx i).isLt)

/-- Axiom-free WOTS+C forgery extraction: two signatures on distinct `(digest, counter)`
    pairs recovering the same public key yield an `H_grind`, `T_sf`, or `F` collision,
    or a strict earlier-chain preimage. -/
theorem wotsC_forgery_extraction (hs : CoreHashSystem α δ)
    (pkSeed : PkSeed α) (nodeHeight nodeIndex : Nat)
    (d₁ d₂ : MsgDigest δ) (sig₁ sig₂ : WotsCSig α) (pk : Hash α)
    (hne : (d₁, sig₁.counter) ≠ (d₂, sig₂.counter))
    (hpk₁ : wotsCPubkeyFromSig hs sig₁ d₁ pkSeed nodeHeight nodeIndex = some pk)
    (hpk₂ : wotsCPubkeyFromSig hs sig₂ d₂ pkSeed nodeHeight nodeIndex = some pk) :
    hs.HGrindIndexCollision pkSeed ∨
    hs.TsfCollision pkSeed ∨
    hs.FCollision pkSeed ∨
    ∃ (idx₁ idx₂ : Fin 32 → Fin 16) (i : Fin 32),
      wotsCMapDigest hs pkSeed d₁ nodeHeight nodeIndex sig₁.counter = some idx₁ ∧
      wotsCMapDigest hs pkSeed d₂ nodeHeight nodeIndex sig₂.counter = some idx₂ ∧
      (idx₂ i).val < (idx₁ i).val ∧
      wotsCChainIter hs pkSeed nodeHeight nodeIndex i.val
        (sig₂.chains i) (idx₂ i).val (idx₁ i).val = sig₁.chains i := by
  unfold wotsCPubkeyFromSig at hpk₁ hpk₂
  cases hmap₁ : wotsCMapDigest hs pkSeed d₁ nodeHeight nodeIndex sig₁.counter with
  | none => rw [hmap₁] at hpk₁; cases hpk₁
  | some idx₁ =>
    cases hmap₂ : wotsCMapDigest hs pkSeed d₂ nodeHeight nodeIndex sig₂.counter with
    | none => rw [hmap₂] at hpk₂; cases hpk₂
    | some idx₂ =>
      rw [hmap₁] at hpk₁; rw [hmap₂] at hpk₂
      injection hpk₁ with hT₁; injection hpk₂ with hT₂
      let rec₁ : Fin 32 → Hash α := fun i =>
        wotsCChainIter hs pkSeed nodeHeight nodeIndex i.val (sig₁.chains i) (idx₁ i).val wotsMaxIdx
      let rec₂ : Fin 32 → Hash α := fun i =>
        wotsCChainIter hs pkSeed nodeHeight nodeIndex i.val (sig₂.chains i) (idx₂ i).val wotsMaxIdx
      have hTeq : hs.T_sf pkSeed ⟨nodeHeight, nodeIndex⟩ rec₁ =
                  hs.T_sf pkSeed ⟨nodeHeight, nodeIndex⟩ rec₂ := hT₁.trans hT₂.symm
      have hval₁ := wotsCMapDigest_eq_some hmap₁
      have hval₂ := wotsCMapDigest_eq_some hmap₂
      by_cases hidx_eq : idx₁ = idx₂
      · exact Or.inl ⟨⟨nodeHeight, nodeIndex⟩, d₁, d₂, sig₁.counter, sig₂.counter, hne,
          by rw [hval₁.1, hval₂.1, hidx_eq]⟩
      · by_cases hchains : rec₁ = rec₂
        · have hne_val : (fun i => (idx₁ i).val) ≠ (fun i => (idx₂ i).val) :=
            fun heq => hidx_eq (funext fun i => Fin.ext (congrFun heq i))
          have hsum_eq : (∑ i : Fin 32, (idx₁ i).val) = (∑ i : Fin 32, (idx₂ i).val) := by
            change wotsCSumOf idx₁ = wotsCSumOf idx₂; rw [hval₁.2, hval₂.2]
          obtain ⟨i, hi⟩ := constant_sum_incomparable hsum_eq hne_val
          have htip : rec₁ i = rec₂ i := congrFun hchains i
          dsimp only [rec₁, rec₂] at htip
          unfold wotsCChainIter at htip
          rw [← chainIter_split hs pkSeed _ (sig₂.chains i) (Nat.le_of_lt hi)
                (Nat.le_of_lt_succ (idx₁ i).isLt)] at htip
          let midNode := wotsCChainIter hs pkSeed nodeHeight nodeIndex i.val
            (sig₂.chains i) (idx₂ i).val (idx₁ i).val
          by_cases hmid : midNode = sig₁.chains i
          · exact Or.inr (Or.inr (Or.inr ⟨idx₁, idx₂, i, rfl, rfl, hi, hmid⟩))
          · exact Or.inr (Or.inr (Or.inl (chainSteps_collision hs pkSeed _ (Ne.symm hmid) htip)))
        · exact Or.inr (Or.inl ⟨⟨nodeHeight, nodeIndex⟩, rec₁, rec₂, hchains, hTeq⟩)

end WotsC
end Shrincs
