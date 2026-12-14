import Shrincs.Address

/-!
# Cryptographic Domain Newtypes, Abstract Hash System, Shared Hash Chains, and Collision Witnesses

Explicit domain newtypes keep seeds, roots, nodes, randomizers, and digests distinct:
- `Hash α`       — a 16-byte tweakable-hash / PRF output (tree node, chain node, key).
- `PkSeed α`     — the 16-byte public salt shared by both stateful and stateless paths.
- `SkSeed α`     — the 16-byte secret seed used by `PRF` to derive OTS and FORS preimages.
- `SkPrf α`      — the 16-byte secret PRF key used to derive per-message randomizers.
- `Randomizer α` — the 16-byte per-message randomizer `R` carried in a signature.
- `OptRand α`    — optional hedging randomness for stateless `PRF_msg_sl`.
- `SlRoot α`     — the stateless hypertree root (`sl_root`).
- `SfRoot α`     — the stateful FXMSS root (`sf_root`).
- `MsgDigest δ`  — the 32-byte intermediate message digest on the stateful path (`H_msg_sf`).
- `GrindCounter` — the 16-bit WOTS+C grinding counter (`Fin (2 ^ 16)`).

This module also provides the shared one-way hash-chain primitive (`chainSteps` /
`chainIter`) and its additive/collision lemmas, reused by both `WotsTw` and `WotsC`
with their respective `FAdrs` contexts.
-/

namespace Shrincs

/-! ### Explicit Cryptographic Newtypes -/

/-- A 16-byte hash value (Merkle node, WOTS chain element, compressed public key). -/
structure Hash (α : Type) where
  val : α
  deriving DecidableEq, Repr

/-- Public seed (`pk_seed`, 16 bytes), absorbed into every tweakable hash and PRF call. -/
structure PkSeed (α : Type) where
  val : α
  deriving DecidableEq, Repr

/-- Secret seed (`sk_seed`, 16 bytes), used by `PRF` to derive all WOTS and FORS secret leaves. -/
structure SkSeed (α : Type) where
  val : α
  deriving DecidableEq, Repr

/-- Secret PRF key (`sk_prf`, 16 bytes), used to derive per-message randomizers. -/
structure SkPrf (α : Type) where
  val : α
  deriving DecidableEq, Repr

/-- Per-message randomizer (`R`, 16 bytes) included in signatures to randomize message hashing. -/
structure Randomizer (α : Type) where
  val : α
  deriving DecidableEq, Repr

/-- Optional additional randomness for hedged stateless signing (`opt_rand`, 16 bytes). -/
structure OptRand (α : Type) where
  val : α
  deriving DecidableEq, Repr

/-- Root hash of the stateless SLH-DSA hypertree (`sl_root`). -/
structure SlRoot (α : Type) where
  val : Hash α
  deriving DecidableEq, Repr

/-- Root hash of the stateful FXMSS tree (`sf_root`). -/
structure SfRoot (α : Type) where
  val : Hash α
  deriving DecidableEq, Repr

/-- 32-byte intermediate digest produced by `H_msg_sf` and signed by WOTS+C. -/
structure MsgDigest (δ : Type) where
  val : δ
  deriving DecidableEq, Repr

/-- 16-bit WOTS+C grinding counter (`0 .. 2^16 - 1`). -/
abbrev GrindCounter := Fin (2 ^ 16)

/-- Position of a leaf in the stateful FXMSS tree: height (`0..254`, root at `255`)
    and left-to-right index within that height layer. -/
structure LeafPos where
  height : Nat
  index  : Nat
  deriving DecidableEq, Repr

/-- Convert `PkSeed` into `OptRand` for deterministic SLH-DSA signing (`opt_rand = pk_seed`). -/
def PkSeed.asOptRand {α : Type} (pk : PkSeed α) : OptRand α := ⟨pk.val⟩

/-! ### Structured Message Binding Types -/

/-- Domain-separated contextualized message `(0x00 || len(ctx) || ctx || msg)` used by SLH-DSA. -/
structure ContextualizedMsg (Ctx Msg : Type) where
  ctx : Ctx
  msg : Msg
  deriving DecidableEq, Repr

/-- Stateless message cross-bound to the stateful root (`sf_root || msg`). -/
structure StatelessBoundMsg (α Msg : Type) where
  sfRoot : SfRoot α
  msg    : Msg
  deriving DecidableEq, Repr

/-- Stateful message cross-bound to context and stateless root
    (`0x00 || len(ctx) || ctx || sl_root || msg`). -/
structure StatefulBoundMsg (α Ctx Msg : Type) where
  ctx    : Ctx
  slRoot : SlRoot α
  msg    : Msg
  deriving DecidableEq, Repr

/-- Parsed output of `slh_dsa_digest_message`:
    - `forsIndices`: one leaf index in `[0, 2^13)` for each of the `10` FORS trees,
    - `treeIndex`: bottom-layer XMSS tree index in `[0, 2^36)`,
    - `leafIndex`: FORS / WOTS-TW keypair index within that XMSS tree in `[0, 2^9)`. -/
structure SlhDigest where
  forsIndices : Fin sphxForsCount → Fin (2 ^ sphxForsHeight)
  treeIndex   : Fin (2 ^ sphxTreeIdxBits)
  leafIndex   : Fin (2 ^ sphxXmssHeight)

/-! ### Error Types -/

/-- Error returned when WOTS+C grinding exhausts all `2^16` counters. -/
structure WotsCGrindExhausted where
  deriving DecidableEq, Repr

/-- Error returned when an `FxmssStructure` is invalid. -/
structure InvalidFxmssStructure where
  deriving DecidableEq, Repr

/-- Combined SHRINCS signing error. -/
inductive ShrincsError where
  | invalidFxmssStructure
  | wotsCGrindExhausted
  deriving DecidableEq, Repr

/-! ### Abstract Hash Primitives -/

/-- Core tweakable hash functions, PRF, and nibble extractors shared by all sub-schemes. -/
structure CoreHashSystem (α δ : Type) where
  /-- Stateless WOTS-TW public key compression (`T_sl`, 35 chains). -/
  T_sl : PkSeed α → WotsTwPkAdrs → (Fin wotsTwLen → Hash α) → Hash α
  /-- Stateful WOTS+C public key compression (`T_sf`, 32 chains). -/
  T_sf : PkSeed α → WotsCPkAdrs → (Fin wotsCLen → Hash α) → Hash α
  /-- FORS tree roots compression (`T_k`, 10 trees). -/
  T_k  : PkSeed α → ForsRootsAdrs → (Fin sphxForsCount → Hash α) → Hash α
  /-- Single-block tweakable hash (`F`) for WOTS chains and FORS leaves. -/
  F    : PkSeed α → FAdrs → Hash α → Hash α
  /-- Two-to-one tweakable Merkle compression (`H`) for XMSS, FXMSS, and FORS trees. -/
  H    : PkSeed α → HAdrs → Hash α → Hash α → Hash α
  /-- Grinding tweakable hash (`H_grind`) for WOTS+C. -/
  H_grind : PkSeed α → WotsCGrindAdrs → MsgDigest δ → GrindCounter → Hash α
  /-- Secret preimage derivation (`PRF`). -/
  PRF  : PkSeed α → SkSeed α → PrfAdrs → Hash α
  /-- Decompose a 16-byte hash into 32 4-bit nibbles (`base_2b(h, 4, 32)`).
      Shared by both WOTS-TW (`toWotsTwMsgIndexes`) and WOTS+C (`toWotsCIndexes`). -/
  toNibbles : Hash α → (Fin 32 → Fin 16)

/-- Message-level PRF and digest functions for a standalone SLH-DSA instance over
    messages of type `M` and contexts of type `Ctx`. -/
structure SlhMsgPrimitives (α Ctx M : Type) where
  PRF_msg_sl : SkPrf α → OptRand α → ContextualizedMsg Ctx M → Randomizer α
  H_msg_sl   : Randomizer α → PkSeed α → SlRoot α → ContextualizedMsg Ctx M → SlhDigest

/-- Full abstract hash system for composite SHRINCS, extending `CoreHashSystem`
    with both stateless and stateful message-level PRFs and digests. -/
structure HashSystem (α δ Ctx Msg : Type) extends CoreHashSystem α δ where
  /-- Stateless message primitives, explicitly cross-bound to `SfRoot`. -/
  slMsg : SlhMsgPrimitives α Ctx (StatelessBoundMsg α Msg)
  /-- Stateful per-message randomizer derivation (`PRF_msg_sf`), cross-bound to `SlRoot`. -/
  PRF_msg_sf : SkPrf α → PkSeed α → LeafPos → StatefulBoundMsg α Ctx Msg → Randomizer α
  /-- Stateful message digest (`H_msg_sf`), tweaked by `leafPos` and cross-bound to `SlRoot`. -/
  H_msg_sf : Randomizer α → PkSeed α → SfRoot α → LeafPos → StatefulBoundMsg α Ctx Msg → MsgDigest δ

/-! ### Explicit Collision Witnesses (Axiom-Free) -/

namespace CoreHashSystem

variable {α δ : Type} (hs : CoreHashSystem α δ)

/-- A collision in `F` under `pkSeed` at some fixed tweak `adrs`. -/
def FCollision (pkSeed : PkSeed α) : Prop :=
  ∃ (adrs : FAdrs) (x y : Hash α), x ≠ y ∧ hs.F pkSeed adrs x = hs.F pkSeed adrs y

/-- A collision in `H` under `pkSeed` at some fixed tweak `adrs`. -/
def HCollision (pkSeed : PkSeed α) : Prop :=
  ∃ (adrs : HAdrs) (l₁ r₁ l₂ r₂ : Hash α),
    (l₁, r₁) ≠ (l₂, r₂) ∧ hs.H pkSeed adrs l₁ r₁ = hs.H pkSeed adrs l₂ r₂

/-- A collision in `T_sl` under `pkSeed` at some fixed tweak `adrs`. -/
def TslCollision (pkSeed : PkSeed α) : Prop :=
  ∃ (adrs : WotsTwPkAdrs) (x y : Fin wotsTwLen → Hash α),
    x ≠ y ∧ hs.T_sl pkSeed adrs x = hs.T_sl pkSeed adrs y

/-- A collision in `T_sf` under `pkSeed` at some fixed tweak `adrs`. -/
def TsfCollision (pkSeed : PkSeed α) : Prop :=
  ∃ (adrs : WotsCPkAdrs) (x y : Fin wotsCLen → Hash α),
    x ≠ y ∧ hs.T_sf pkSeed adrs x = hs.T_sf pkSeed adrs y

/-- A collision in `T_k` under `pkSeed` at some fixed tweak `adrs`. -/
def TkCollision (pkSeed : PkSeed α) : Prop :=
  ∃ (adrs : ForsRootsAdrs) (x y : Fin sphxForsCount → Hash α),
    x ≠ y ∧ hs.T_k pkSeed adrs x = hs.T_k pkSeed adrs y

/-- A collision in `toNibbles ∘ H_grind` under `pkSeed` at some fixed tweak `adrs`. -/
def HGrindIndexCollision (pkSeed : PkSeed α) : Prop :=
  ∃ (adrs : WotsCGrindAdrs) (d₁ d₂ : MsgDigest δ) (c₁ c₂ : GrindCounter),
    (d₁, c₁) ≠ (d₂, c₂) ∧
    hs.toNibbles (hs.H_grind pkSeed adrs d₁ c₁) =
      hs.toNibbles (hs.H_grind pkSeed adrs d₂ c₂)

/-- Optional idealized collision-freedom hypothesis (a `Prop`, never an axiom). -/
structure CollisionFree (pkSeed : PkSeed α) : Prop where
  noF   : ¬ hs.FCollision pkSeed
  noH   : ¬ hs.HCollision pkSeed
  noTsl : ¬ hs.TslCollision pkSeed
  noTsf : ¬ hs.TsfCollision pkSeed
  noTk  : ¬ hs.TkCollision pkSeed

end CoreHashSystem

/-! ### Shared One-Way Hash Chain (Reused by WOTS-TW and WOTS+C) -/

section HashChain

variable {α δ : Type}

/-- Iterate `hs.F` for `steps` steps starting from chain index `start`, using `mkAdrs`
    to construct the domain-separated `FAdrs` tweak at each step. -/
def chainSteps (hs : CoreHashSystem α δ) (pkSeed : PkSeed α) (mkAdrs : Nat → FAdrs)
    (node : Hash α) (start : Nat) : Nat → Hash α
  | 0 => node
  | steps + 1 =>
      let prev := chainSteps hs pkSeed mkAdrs node start steps
      hs.F pkSeed (mkAdrs (start + steps)) prev

/-- Iterate a hash chain from `start` to `stop` (`start ≤ stop`). -/
def chainIter (hs : CoreHashSystem α δ) (pkSeed : PkSeed α) (mkAdrs : Nat → FAdrs)
    (node : Hash α) (start stop : Nat) : Hash α :=
  chainSteps hs pkSeed mkAdrs node start (stop - start)

theorem chainSteps_add (hs : CoreHashSystem α δ) (pkSeed : PkSeed α) (mkAdrs : Nat → FAdrs)
    (node : Hash α) (start s₁ s₂ : Nat) :
    chainSteps hs pkSeed mkAdrs (chainSteps hs pkSeed mkAdrs node start s₁) (start + s₁) s₂ =
      chainSteps hs pkSeed mkAdrs node start (s₁ + s₂) := by
  induction s₂ with
  | zero => rfl
  | succ k ih =>
      rw [Nat.add_succ]
      simp only [chainSteps, ih, Nat.add_assoc]
      rfl

/-- Splitting a hash chain at an intermediate step `mid` (`start ≤ mid ≤ stop`). -/
theorem chainIter_split (hs : CoreHashSystem α δ) (pkSeed : PkSeed α) (mkAdrs : Nat → FAdrs)
    (node : Hash α) {start mid stop : Nat} (h₁ : start ≤ mid) (h₂ : mid ≤ stop) :
    chainIter hs pkSeed mkAdrs (chainIter hs pkSeed mkAdrs node start mid) mid stop =
      chainIter hs pkSeed mkAdrs node start stop := by
  unfold chainIter
  have hmid : start + (mid - start) = mid := by omega
  have hsum : (mid - start) + (stop - mid) = stop - start := by omega
  have h := chainSteps_add hs pkSeed mkAdrs node start (mid - start) (stop - mid)
  rw [hmid, hsum] at h
  exact h

/-- If two distinct starting nodes converge after `steps` iterations of `F`,
    there is an explicit collision in `F`. -/
theorem chainSteps_collision (hs : CoreHashSystem α δ) (pkSeed : PkSeed α) (mkAdrs : Nat → FAdrs)
    {x y : Hash α} {start steps : Nat} (hne : x ≠ y)
    (heq : chainSteps hs pkSeed mkAdrs x start steps =
           chainSteps hs pkSeed mkAdrs y start steps) :
    hs.FCollision pkSeed := by
  induction steps with
  | zero => exact absurd heq hne
  | succ k ih =>
      simp only [chainSteps] at heq
      by_cases hprev :
          chainSteps hs pkSeed mkAdrs x start k = chainSteps hs pkSeed mkAdrs y start k
      · exact ih hprev
      · exact ⟨mkAdrs (start + k), _, _, hprev, heq⟩

end HashChain

end Shrincs
