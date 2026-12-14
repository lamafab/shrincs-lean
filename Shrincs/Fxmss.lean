import Shrincs.WotsC
import Shrincs.Xmss

/-!
# FXMSS: Flexible XMSS over WOTS+C (Stateful Path)

Stateful Merkle tree anchored at fixed root height `255` (`fxmssHeight`) with
WOTS+C leaves placed according to the signer's private `FxmssStructure` (BXMSS or
UXMSS). Reuses `merkleClimb` and `merkleClimb_collision` from `Shrincs.Xmss`, and
keeps the verifier (`fxmssPubkeyFromSig`) completely shape-agnostic.
-/

namespace Shrincs

section Fxmss

variable {α δ : Type}

/-! ### Recursive FXMSS Node Computation -/

/-- Fuel-indexed FXMSS node computation (`fuel = s.depth - nodeDepth`).
    Leaves sit at `fuel = 0` or on the unbalanced right spine (`shape = .unbalanced ∧ index = 1`). -/
def fxmssNodeAux (hs : CoreHashSystem α δ) (skSeed : SkSeed α) (pkSeed : PkSeed α)
    (s : FxmssStructure) : (fuel nodeHeight nodeIndex : Nat) → Hash α
  | 0, nodeHeight, nodeIndex =>
      wotsCPubkeyGen hs skSeed pkSeed nodeHeight nodeIndex s
  | fuel + 1, nodeHeight, nodeIndex =>
      if s.shape = .unbalanced ∧ nodeIndex = 1 then
        wotsCPubkeyGen hs skSeed pkSeed nodeHeight nodeIndex s
      else
        let lchild := fxmssNodeAux hs skSeed pkSeed s fuel (nodeHeight - 1) (2 * nodeIndex)
        let rchild := fxmssNodeAux hs skSeed pkSeed s fuel (nodeHeight - 1) (2 * nodeIndex + 1)
        hs.H pkSeed (.fxmssTree ⟨nodeHeight, nodeIndex⟩) lchild rchild

/-- `fxmss_node`: compute the FXMSS node at `(nodeHeight, nodeIndex)` for structure `s`. -/
def fxmssNode (hs : CoreHashSystem α δ) (skSeed : SkSeed α) (pkSeed : PkSeed α)
    (s : FxmssStructure) (nodeHeight nodeIndex : Nat) : Hash α :=
  fxmssNodeAux hs skSeed pkSeed s (s.depth - (fxmssHeight - nodeHeight)) nodeHeight nodeIndex

/-- Root hash of the stateful FXMSS tree (always at height `255`, index `0`). -/
def fxmssRoot (hs : CoreHashSystem α δ) (skSeed : SkSeed α) (pkSeed : PkSeed α)
    (s : FxmssStructure) : Hash α :=
  fxmssNode hs skSeed pkSeed s fxmssHeight 0

theorem fxmssNode_leaf (hs : CoreHashSystem α δ) (skSeed : SkSeed α) (pkSeed : PkSeed α)
    (s : FxmssStructure) {nodeHeight nodeIndex : Nat}
    (hleaf : fxmssHeight - nodeHeight = s.depth ∨ (s.shape = .unbalanced ∧ nodeIndex = 1)) :
    fxmssNode hs skSeed pkSeed s nodeHeight nodeIndex =
      wotsCPubkeyGen hs skSeed pkSeed nodeHeight nodeIndex s := by
  unfold fxmssNode
  rcases hleaf with hdepth | hspine
  · rw [hdepth, Nat.sub_self]; rfl
  · cases s.depth - (fxmssHeight - nodeHeight) with
    | zero => rfl
    | succ k => simp [fxmssNodeAux, hspine]

theorem fxmssNode_internal (hs : CoreHashSystem α δ) (skSeed : SkSeed α) (pkSeed : PkSeed α)
    {s : FxmssStructure} (hsValid : s.Valid)
    {nodeHeight nodeIndex : Nat}
    (hhi : nodeHeight ≤ fxmssHeight) (hdepth : fxmssHeight - nodeHeight < s.depth)
    (hnotSpine : ¬ (s.shape = .unbalanced ∧ nodeIndex = 1)) :
    fxmssNode hs skSeed pkSeed s nodeHeight nodeIndex =
      hs.H pkSeed (.fxmssTree ⟨nodeHeight, nodeIndex⟩)
        (fxmssNode hs skSeed pkSeed s (nodeHeight - 1) (2 * nodeIndex))
        (fxmssNode hs skSeed pkSeed s (nodeHeight - 1) (2 * nodeIndex + 1)) := by
  have hpos : 0 < nodeHeight := by have := hsValid.1; omega
  have hfuel : s.depth - (fxmssHeight - nodeHeight) =
      (s.depth - (fxmssHeight - (nodeHeight - 1))) + 1 := by omega
  unfold fxmssNode
  rw [hfuel]
  simp [fxmssNodeAux, hnotSpine]

/-! ### Stateful Leaf Selection (`shrincs_sf_leaf_select`) -/

/-- `shrincs_sf_leaf_select`: map `(sfStructure, stateCtr)` to the next WOTS+C leaf
    position `(height, index)`, or `none` if unavailable / exhausted. -/
def sfLeafSelect (s : FxmssStructure) (stateCtr : Option Nat) : Option LeafPos :=
  match stateCtr with
  | none => none
  | some ctr =>
      if s.depth = 0 then none
      else match s.shape with
        | .unbalanced =>
            if ctr = s.depth then some ⟨fxmssHeight - s.depth, 0⟩
            else if ctr < s.depth then some ⟨fxmssHeight - 1 - ctr, 1⟩
            else none
        | .balanced =>
            if ctr < 2 ^ s.depth then some ⟨fxmssHeight - s.depth, ctr⟩
            else none

/-- Total number of usable stateful WOTS+C leaves in an FXMSS structure `s`. -/
def fxmssLeafBudget (s : FxmssStructure) : Nat :=
  if s.depth = 0 then 0
  else match s.shape with
    | .unbalanced => s.depth + 1
    | .balanced   => 2 ^ s.depth

/-- Valid usable WOTS+C leaf position in FXMSS structure `s`. -/
structure ValidFxmssLeaf (s : FxmssStructure) (pos : LeafPos) : Prop where
  height_lt   : pos.height < fxmssHeight
  depth_le    : fxmssHeight - pos.height ≤ s.depth
  index_lt    : pos.index < 2 ^ (fxmssHeight - pos.height)
  is_leaf     : fxmssHeight - pos.height = s.depth ∨ (s.shape = .unbalanced ∧ pos.index = 1)
  ancestors_internal :
    ∀ k : Nat, 0 < k → k ≤ fxmssHeight - pos.height →
      ¬ (s.shape = .unbalanced ∧ pos.index / 2 ^ k = 1)

theorem sfLeafSelect_valid {s : FxmssStructure} (hsValid : s.Valid)
    {ctr : Nat} {pos : LeafPos} (hsel : sfLeafSelect s (some ctr) = some pos) :
    ValidFxmssLeaf s pos := by
  unfold sfLeafSelect at hsel; dsimp only at hsel
  by_cases hd : s.depth = 0
  · rw [if_pos hd] at hsel; cases hsel
  · rw [if_neg hd] at hsel
    have hd_le : s.depth ≤ fxmssHeight := hsValid.1
    cases hshape : s.shape with
    | unbalanced =>
        rw [hshape] at hsel; dsimp only at hsel
        split_ifs at hsel with hEq hLt
        · injection hsel with hpos; subst hpos
          have hdep : fxmssHeight - (fxmssHeight - s.depth) = s.depth := by omega
          refine ⟨by dsimp only; omega, by dsimp only; omega, ?_, Or.inl hdep, ?_⟩
          · dsimp only; rw [hdep]; exact Nat.pow_pos (by decide : 0 < 2)
          · intro k _ _ ⟨_, hdiv⟩; simp at hdiv
        · injection hsel with hpos; subst hpos
          have hdep : fxmssHeight - (fxmssHeight - 1 - ctr) = ctr + 1 := by omega
          refine ⟨by dsimp only; omega, by dsimp only; omega, ?_, Or.inr ⟨hshape, rfl⟩, ?_⟩
          · dsimp only; rw [hdep]
            have : 2 ^ 1 ≤ 2 ^ (ctr + 1) := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          · intro k hk _ ⟨_, hdiv⟩
            have hpow : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
            have hzero : 1 / 2 ^ k = 0 := Nat.div_eq_of_lt (by omega)
            dsimp only at hdiv; omega
    | balanced =>
        rw [hshape] at hsel; dsimp only at hsel
        split_ifs at hsel with hLt
        injection hsel with hpos; subst hpos
        have hdep : fxmssHeight - (fxmssHeight - s.depth) = s.depth := by omega
        refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; rwa [hdep], Or.inl hdep, ?_⟩
        intro _ _ _ ⟨hbal, _⟩; rw [hshape] at hbal; cases hbal

/-- Leaf-selection injectivity: distinct `stateCtr` values NEVER map to the same leaf. -/
theorem sfLeafSelect_injective {s : FxmssStructure} (hsValid : s.Valid)
    {c₁ c₂ : Nat} {pos : LeafPos}
    (h₁ : sfLeafSelect s (some c₁) = some pos)
    (h₂ : sfLeafSelect s (some c₂) = some pos) : c₁ = c₂ := by
  unfold sfLeafSelect at h₁ h₂; dsimp only at h₁ h₂
  by_cases hd : s.depth = 0
  · rw [if_pos hd] at h₁; cases h₁
  · rw [if_neg hd] at h₁ h₂
    have hd_le : s.depth ≤ fxmssHeight := hsValid.1
    cases hshape : s.shape with
    | unbalanced =>
        rw [hshape] at h₁ h₂; dsimp only at h₁ h₂
        split_ifs at h₁ with hEq₁ hLt₁ <;> split_ifs at h₂ with hEq₂ hLt₂
        · omega
        · injection h₁ with hp₁; injection h₂ with hp₂
          have := hp₁.trans hp₂.symm; injection this with _ hidx; omega
        · injection h₁ with hp₁; injection h₂ with hp₂
          have := hp₁.trans hp₂.symm; injection this with _ hidx; omega
        · injection h₁ with hp₁; injection h₂ with hp₂
          have := hp₁.trans hp₂.symm; injection this with hh _; omega
    | balanced =>
        rw [hshape] at h₁ h₂; dsimp only at h₁ h₂
        split_ifs at h₁ with hLt₁; split_ifs at h₂ with hLt₂
        injection h₁ with hp₁; injection h₂ with hp₂
        have := hp₁.trans hp₂.symm; injection this with _ hidx

theorem sfLeafSelect_isSome_iff (s : FxmssStructure) (ctr : Nat) :
    (sfLeafSelect s (some ctr)).isSome ↔ ctr < fxmssLeafBudget s := by
  unfold sfLeafSelect fxmssLeafBudget; dsimp only
  by_cases hd : s.depth = 0
  · simp [hd]
  · rw [if_neg hd, if_neg hd]
    cases s.shape with
    | unbalanced => dsimp only; split_ifs <;> simp <;> omega
    | balanced   => dsimp only; split_ifs with hLt <;> simp [hLt]

/-! ### FXMSS Signature Type, Sign, and Shape-Agnostic Verify -/

/-- Structured FXMSS signature at depth `leafDepth = 255 - leafHeight`. -/
structure FxmssSig (α : Type) (leafDepth : Nat) where
  wotsSig  : WotsCSig α
  authPath : Fin leafDepth → Hash α

/-- `fxmss_sign`: sign `digest` with WOTS+C at `(leafHeight, leafIndex)` and attach its auth path. -/
def fxmssSign (hs : CoreHashSystem α δ) (digest : MsgDigest δ)
    (skSeed : SkSeed α) (pkSeed : PkSeed α)
    (s : FxmssStructure) (leafHeight leafIndex : Nat) :
    Except WotsCGrindExhausted (FxmssSig α (fxmssHeight - leafHeight)) :=
  match wotsCSign hs digest skSeed pkSeed leafHeight leafIndex s with
  | .error e => .error e
  | .ok wsig =>
      .ok ⟨wsig, fun level =>
        fxmssNode hs skSeed pkSeed s (leafHeight + level.val)
          (siblingIndex (leafIndex / 2 ^ level.val))⟩

/-- `fxmss_pubkey_from_sig`: shape-agnostic FXMSS root recovery (independent of `FxmssStructure`). -/
def fxmssPubkeyFromSig (hs : CoreHashSystem α δ)
    (leafIndex leafHeight : Nat)
    (sig : FxmssSig α (fxmssHeight - leafHeight))
    (digest : MsgDigest δ) (pkSeed : PkSeed α) : Option (Hash α) :=
  match wotsCPubkeyFromSig hs sig.wotsSig digest pkSeed leafHeight leafIndex with
  | none => none
  | some leaf =>
      some (merkleClimb hs pkSeed (fun h idx => .fxmssTree ⟨h, idx⟩)
        (fxmssHeight - leafHeight) leafHeight leafIndex leaf sig.authPath)

/-! ### Completeness & Forgery Extraction (Uniform for BXMSS and UXMSS) -/

theorem fxmssClimb_complete (hs : CoreHashSystem α δ) (skSeed : SkSeed α) (pkSeed : PkSeed α)
    {s : FxmssStructure} (hsValid : s.Valid) :
    ∀ (steps startHeight startIdx : Nat),
      startHeight + steps ≤ fxmssHeight →
      fxmssHeight - startHeight ≤ s.depth →
      (∀ k : Nat, 0 < k → k ≤ steps → ¬ (s.shape = .unbalanced ∧ startIdx / 2 ^ k = 1)) →
      merkleClimb hs pkSeed (fun h idx => .fxmssTree ⟨h, idx⟩) steps startHeight startIdx
        (fxmssNode hs skSeed pkSeed s startHeight startIdx)
        (fun j => fxmssNode hs skSeed pkSeed s
          (startHeight + j.val) (siblingIndex (startIdx / 2 ^ j.val)))
      = fxmssNode hs skSeed pkSeed s (startHeight + steps) (startIdx / 2 ^ steps)
  | 0, _, _, _, _, _ => by simp [merkleClimb]
  | steps + 1, startHeight, startIdx, htop, hdep, hanc => by
      unfold merkleClimb; dsimp only
      have hparentNotSpine : ¬ (s.shape = .unbalanced ∧ startIdx / 2 = 1) := by
        simpa using hanc 1 (by omega) (by omega)
      have hparentEq :
          (if startIdx % 2 = 1 then
            hs.H pkSeed (.fxmssTree ⟨startHeight + 1, startIdx / 2⟩)
              (fxmssNode hs skSeed pkSeed s (startHeight + 0) (siblingIndex (startIdx / 2 ^ 0)))
              (fxmssNode hs skSeed pkSeed s startHeight startIdx)
          else
            hs.H pkSeed (.fxmssTree ⟨startHeight + 1, startIdx / 2⟩)
              (fxmssNode hs skSeed pkSeed s startHeight startIdx)
              (fxmssNode hs skSeed pkSeed s (startHeight + 0) (siblingIndex (startIdx / 2 ^ 0))))
          = fxmssNode hs skSeed pkSeed s (startHeight + 1) (startIdx / 2) := by
        simp only [Nat.add_zero, Nat.pow_zero, Nat.div_one]
        rw [fxmssNode_internal hs skSeed pkSeed hsValid (by omega) (by omega) hparentNotSpine,
            show startHeight + 1 - 1 = startHeight by omega]
        split_ifs with hodd
        · rw [siblingIndex_odd hodd]
          conv_lhs => rhs; rw [show startIdx = 2 * (startIdx / 2) + 1 by omega]
        · rw [siblingIndex_even (by omega)]
          conv_lhs => lhs; rw [show startIdx = 2 * (startIdx / 2) by omega]
      rw [hparentEq]
      have htail :
          (fun j : Fin steps =>
            fxmssNode hs skSeed pkSeed s
              (startHeight + j.succ.val) (siblingIndex (startIdx / 2 ^ j.succ.val)))
          =
          (fun j : Fin steps =>
            fxmssNode hs skSeed pkSeed s
              ((startHeight + 1) + j.val) (siblingIndex ((startIdx / 2) / 2 ^ j.val))) := by
        funext j
        rw [show startHeight + j.succ.val = (startHeight + 1) + j.val by simp [Fin.val_succ]; omega,
            Fin.val_succ, Nat.pow_succ', Nat.div_div_eq_div_mul]
      rw [htail]
      have hanc' :
          ∀ k : Nat, 0 < k → k ≤ steps → ¬ (s.shape = .unbalanced ∧ (startIdx / 2) / 2 ^ k = 1) := by
        intro k hk hle
        rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ']
        exact hanc (k + 1) (by omega) (by omega)
      rw [fxmssClimb_complete hs skSeed pkSeed hsValid steps (startHeight + 1) (startIdx / 2)
            (by omega) (by omega) hanc',
          show startHeight + 1 + steps = startHeight + (steps + 1) by omega,
          Nat.div_div_eq_div_mul, ← Nat.pow_succ']

/-- FXMSS completeness (uniform across both BXMSS and UXMSS). -/
theorem fxmss_complete (hs : CoreHashSystem α δ) (digest : MsgDigest δ)
    (skSeed : SkSeed α) (pkSeed : PkSeed α)
    {s : FxmssStructure} (hsValid : s.Valid) {pos : LeafPos} (hleaf : ValidFxmssLeaf s pos)
    {sig : FxmssSig α (fxmssHeight - pos.height)}
    (hsign : fxmssSign hs digest skSeed pkSeed s pos.height pos.index = .ok sig) :
    fxmssPubkeyFromSig hs pos.index pos.height sig digest pkSeed =
      some (fxmssRoot hs skSeed pkSeed s) := by
  unfold fxmssSign at hsign
  cases hwsig : wotsCSign hs digest skSeed pkSeed pos.height pos.index s with
  | error e => rw [hwsig] at hsign; cases hsign
  | ok wsig =>
    rw [hwsig] at hsign
    have hsig : ⟨wsig, fun level =>
        fxmssNode hs skSeed pkSeed s (pos.height + level.val)
          (siblingIndex (pos.index / 2 ^ level.val))⟩ = sig :=
      Except.ok.inj hsign
    subst hsig
    unfold fxmssPubkeyFromSig; dsimp only
    rw [wotsC_complete hs digest skSeed pkSeed pos.height pos.index s hwsig]
    dsimp only; apply congrArg some
    rw [← fxmssNode_leaf hs skSeed pkSeed s hleaf.is_leaf]
    have hclimb := fxmssClimb_complete hs skSeed pkSeed hsValid (fxmssHeight - pos.height)
      pos.height pos.index (by have := hleaf.height_lt; omega) hleaf.depth_le hleaf.ancestors_internal
    rw [show pos.height + (fxmssHeight - pos.height) = fxmssHeight by have := hleaf.height_lt; omega,
        Nat.div_eq_of_lt hleaf.index_lt] at hclimb
    exact hclimb

/-- FXMSS leaf binding: any verifying signature either yields an `H` collision or recovers
    the authentic WOTS+C public key at `pos`. -/
theorem fxmss_leaf_binding (hs : CoreHashSystem α δ)
    (skSeed : SkSeed α) (pkSeed : PkSeed α)
    {s : FxmssStructure} (hsValid : s.Valid) {pos : LeafPos} (hleaf : ValidFxmssLeaf s pos)
    (sig : FxmssSig α (fxmssHeight - pos.height)) (digest : MsgDigest δ)
    (hver : fxmssPubkeyFromSig hs pos.index pos.height sig digest pkSeed =
            some (fxmssRoot hs skSeed pkSeed s)) :
    hs.HCollision pkSeed ∨
    wotsCPubkeyFromSig hs sig.wotsSig digest pkSeed pos.height pos.index =
      some (wotsCPubkeyGen hs skSeed pkSeed pos.height pos.index s) := by
  unfold fxmssPubkeyFromSig at hver
  cases hw : wotsCPubkeyFromSig hs sig.wotsSig digest pkSeed pos.height pos.index with
  | none => rw [hw] at hver; cases hver
  | some recLeaf =>
    rw [hw] at hver; injection hver with hroot
    let trueLeaf := wotsCPubkeyGen hs skSeed pkSeed pos.height pos.index s
    by_cases heq : recLeaf = trueLeaf
    · exact Or.inr (by rw [heq])
    · refine Or.inl ?_
      have hclimb_true := fxmssClimb_complete hs skSeed pkSeed hsValid (fxmssHeight - pos.height)
        pos.height pos.index (by have := hleaf.height_lt; omega) hleaf.depth_le hleaf.ancestors_internal
      rw [show pos.height + (fxmssHeight - pos.height) = fxmssHeight by have := hleaf.height_lt; omega,
          Nat.div_eq_of_lt hleaf.index_lt, fxmssNode_leaf hs skSeed pkSeed s hleaf.is_leaf] at hclimb_true
      exact merkleClimb_collision hs pkSeed (fun h idx => .fxmssTree ⟨h, idx⟩)
        (fxmssHeight - pos.height) pos.height pos.index recLeaf trueLeaf sig.authPath _
        heq (hroot.trans hclimb_true.symm)

/-- Axiom-free FXMSS forgery extraction at a valid leaf `pos`. -/
theorem fxmss_forgery_extraction (hs : CoreHashSystem α δ)
    (skSeed : SkSeed α) (pkSeed : PkSeed α)
    {s : FxmssStructure} (hsValid : s.Valid) {pos : LeafPos} (hleaf : ValidFxmssLeaf s pos)
    (d₁ d₂ : MsgDigest δ) (sig₁ sig₂ : FxmssSig α (fxmssHeight - pos.height))
    (hne : (d₁, sig₁.wotsSig.counter) ≠ (d₂, sig₂.wotsSig.counter))
    (hver₁ : fxmssPubkeyFromSig hs pos.index pos.height sig₁ d₁ pkSeed =
             some (fxmssRoot hs skSeed pkSeed s))
    (hver₂ : fxmssPubkeyFromSig hs pos.index pos.height sig₂ d₂ pkSeed =
             some (fxmssRoot hs skSeed pkSeed s)) :
    hs.HCollision pkSeed ∨
    hs.HGrindIndexCollision pkSeed ∨
    hs.TsfCollision pkSeed ∨
    hs.FCollision pkSeed ∨
    ∃ (idx₁ idx₂ : Fin 32 → Fin 16) (i : Fin 32),
      wotsCMapDigest hs pkSeed d₁ pos.height pos.index sig₁.wotsSig.counter = some idx₁ ∧
      wotsCMapDigest hs pkSeed d₂ pos.height pos.index sig₂.wotsSig.counter = some idx₂ ∧
      (idx₂ i).val < (idx₁ i).val ∧
      wotsCChainIter hs pkSeed pos.height pos.index i.val
        (sig₂.wotsSig.chains i) (idx₂ i).val (idx₁ i).val = sig₁.wotsSig.chains i := by
  rcases fxmss_leaf_binding hs skSeed pkSeed hsValid hleaf sig₁ d₁ hver₁ with hH | hpk₁
  · exact Or.inl hH
  · rcases fxmss_leaf_binding hs skSeed pkSeed hsValid hleaf sig₂ d₂ hver₂ with hH | hpk₂
    · exact Or.inl hH
    · exact Or.inr (wotsC_forgery_extraction hs pkSeed pos.height pos.index
        d₁ d₂ sig₁.wotsSig sig₂.wotsSig _ hne hpk₁ hpk₂)

end Fxmss
end Shrincs
