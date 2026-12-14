import Shrincs.Fxmss
import Shrincs.SlhDsa

/-!
# SHRINCS: Composite Stateful (FXMSS) + Stateless (SLH-DSA) Signature Scheme

Combines both hash-based sub-schemes under a single 48-byte public key
`PK = (pk_seed, sl_root, sf_root)` with cross-binding between the two roots
and indicator-byte path dispatch (`255` stateless, `0..254` stateful).
-/

namespace Shrincs

section Scheme

variable {α δ Ctx Msg : Type} [DecidableEq α]

/-! ### Key and Signature Types -/

/-- 48-byte master key generation seed split into three 16-byte seeds. -/
structure ShrincsSeed (α : Type) where
  skSeed : SkSeed α
  skPrf  : SkPrf α
  pkSeed : PkSeed α
  deriving DecidableEq, Repr

/-- 48-byte SHRINCS public key: `pk_seed || sl_root || sf_root`. -/
structure ShrincsPublicKey (α : Type) where
  pkSeed : PkSeed α
  slRoot : SlRoot α
  sfRoot : SfRoot α
  deriving DecidableEq, Repr

/-- 82-byte SHRINCS secret key: `sk_seed || sk_prf || pk_seed || sl_root || sf_structure || sf_root`. -/
structure ShrincsSecretKey (α : Type) where
  skSeed      : SkSeed α
  skPrf       : SkPrf α
  pkSeed      : PkSeed α
  slRoot      : SlRoot α
  sfStructure : FxmssStructure
  sfRoot      : SfRoot α
  deriving DecidableEq, Repr

/-- Structured SHRINCS signature covering both signing paths. -/
inductive ShrincsSig (α : Type) where
  | stateless (sig : SlhDsaSig α)
  | stateful
      (leafHeight : Nat)
      (randomizer : Randomizer α)
      (leafIndex  : Nat)
      (fxmssSig   : FxmssSig α (fxmssHeight - leafHeight))

/-! ### Key Generation, Signing, and Verification -/

/-- `shrincs_keygen`: derive `sl_root` and `sf_root`, rejecting invalid FXMSS structures. -/
def shrincsKeygen (hs : HashSystem α δ Ctx Msg)
    (seed : ShrincsSeed α) (sfStructure : FxmssStructure) :
    Except InvalidFxmssStructure (ShrincsSecretKey α × ShrincsPublicKey α) :=
  if sfStructure.Valid then
    let slRoot := slhDsaKeygen hs.toCoreHashSystem seed.skSeed seed.pkSeed
    let sfRoot : SfRoot α := ⟨fxmssRoot hs.toCoreHashSystem seed.skSeed seed.pkSeed sfStructure⟩
    .ok (⟨seed.skSeed, seed.skPrf, seed.pkSeed, slRoot, sfStructure, sfRoot⟩,
         ⟨seed.pkSeed, slRoot, sfRoot⟩)
  else
    .error ⟨⟩

/-- `shrincs_pubkey_from_seckey`: extract `(pk_seed, sl_root, sf_root)` from a secret key. -/
def shrincsPubkeyFromSeckey (sk : ShrincsSecretKey α) : ShrincsPublicKey α :=
  ⟨sk.pkSeed, sk.slRoot, sk.sfRoot⟩

/-- `shrincs_sign`: sign `(message, ctx)` using stateful FXMSS when `sfLeafSelect` selects
    a leaf, or stateless SLH-DSA otherwise. Both paths cross-bind the opposite root. -/
def shrincsSign (hs : HashSystem α δ Ctx Msg)
    (message : Msg) (ctx : Ctx) (sk : ShrincsSecretKey α)
    (stateCtr : Option Nat) (optRand : Option (OptRand α)) :
    Except ShrincsError (ShrincsSig α) :=
  if sk.sfStructure.Valid then
    match sfLeafSelect sk.sfStructure stateCtr with
    | none =>
        let sig := slhDsaSign hs.toCoreHashSystem hs.slMsg ⟨sk.sfRoot, message⟩ ctx
          sk.skSeed sk.skPrf sk.pkSeed sk.slRoot optRand
        .ok (.stateless sig)
    | some pos =>
        let boundMsg : StatefulBoundMsg α Ctx Msg := ⟨ctx, sk.slRoot, message⟩
        let R := hs.PRF_msg_sf sk.skPrf sk.pkSeed pos boundMsg
        let digest := hs.H_msg_sf R sk.pkSeed sk.sfRoot pos boundMsg
        match fxmssSign hs.toCoreHashSystem digest sk.skSeed sk.pkSeed
                sk.sfStructure pos.height pos.index with
        | .error _ => .error .wotsCGrindExhausted
        | .ok fxSig => .ok (.stateful pos.height R pos.index fxSig)
  else
    .error .invalidFxmssStructure

/-- `shrincs_verify`: verify either a stateless or stateful SHRINCS signature against `pk`. -/
def shrincsVerify (hs : HashSystem α δ Ctx Msg)
    (message : Msg) (ctx : Ctx)
    (sig : ShrincsSig α) (pk : ShrincsPublicKey α) : Bool :=
  match sig with
  | .stateless slSig =>
      slhDsaVerify hs.toCoreHashSystem hs.slMsg ⟨pk.sfRoot, message⟩ ctx slSig pk.pkSeed pk.slRoot
  | .stateful leafHeight R leafIndex fxSig =>
      if leafHeight < fxmssHeight then
        let leafDepth := fxmssHeight - leafHeight
        if leafDepth < fxmssIndexBits ∧ ¬ (leafIndex < 2 ^ leafDepth) then
          false
        else
          let pos : LeafPos := ⟨leafHeight, leafIndex⟩
          let digest := hs.H_msg_sf R pk.pkSeed pk.sfRoot pos ⟨ctx, pk.slRoot, message⟩
          match fxmssPubkeyFromSig hs.toCoreHashSystem leafIndex leafHeight fxSig digest pk.pkSeed with
          | none => false
          | some root => decide (root = pk.sfRoot.val)
      else
        false

/-! ### Keygen, End-to-End Completeness, and Path Invariants -/

omit [DecidableEq α] in
theorem shrincsKeygen_valid_iff (hs : HashSystem α δ Ctx Msg)
    (seed : ShrincsSeed α) (s : FxmssStructure) :
    (∃ sk pk, shrincsKeygen hs seed s = .ok (sk, pk)) ↔ s.Valid := by
  unfold shrincsKeygen
  constructor
  · rintro ⟨sk, pk, h⟩; by_contra hnv; rw [if_neg hnv] at h; cases h
  · intro hv; rw [if_pos hv]; exact ⟨_, _, rfl⟩

omit [DecidableEq α] in
theorem shrincsPubkeyFromSeckey_keygen (hs : HashSystem α δ Ctx Msg)
    (seed : ShrincsSeed α) (s : FxmssStructure)
    {sk : ShrincsSecretKey α} {pk : ShrincsPublicKey α}
    (h : shrincsKeygen hs seed s = .ok (sk, pk)) :
    shrincsPubkeyFromSeckey sk = pk := by
  unfold shrincsKeygen at h
  split_ifs at h with hv
  injection h with hpair
  have hsk := congrArg Prod.fst hpair
  have hpk := congrArg Prod.snd hpair
  subst hsk; subst hpk; rfl

theorem shrincs_stateless_complete (hs : HashSystem α δ Ctx Msg)
    (seed : ShrincsSeed α) (s : FxmssStructure)
    (message : Msg) (ctx : Ctx)
    (stateCtr : Option Nat) (optRand : Option (OptRand α))
    {sk : ShrincsSecretKey α} {pk : ShrincsPublicKey α}
    (hkg : shrincsKeygen hs seed s = .ok (sk, pk))
    (hsel : sfLeafSelect s stateCtr = none) :
    ∃ slSig : SlhDsaSig α,
      shrincsSign hs message ctx sk stateCtr optRand = .ok (.stateless slSig) ∧
      shrincsVerify hs message ctx (.stateless slSig) pk = true := by
  unfold shrincsKeygen at hkg; split_ifs at hkg with hv
  injection hkg with hpair
  have hsk := congrArg Prod.fst hpair; have hpk := congrArg Prod.snd hpair
  subst hsk; subst hpk
  let slRoot := slhDsaKeygen hs.toCoreHashSystem seed.skSeed seed.pkSeed
  let sfRoot : SfRoot α := ⟨fxmssRoot hs.toCoreHashSystem seed.skSeed seed.pkSeed s⟩
  let slSig := slhDsaSign hs.toCoreHashSystem hs.slMsg ⟨sfRoot, message⟩ ctx
    seed.skSeed seed.skPrf seed.pkSeed slRoot optRand
  refine ⟨slSig, ?_, ?_⟩
  · unfold shrincsSign; dsimp only; rw [if_pos hv, hsel]
  · exact slhDsa_complete hs.toCoreHashSystem hs.slMsg
      ⟨sfRoot, message⟩ ctx seed.skSeed seed.skPrf seed.pkSeed optRand

theorem shrincs_stateful_complete (hs : HashSystem α δ Ctx Msg)
    (seed : ShrincsSeed α) (s : FxmssStructure)
    (message : Msg) (ctx : Ctx)
    (ctr : Nat) (optRand : Option (OptRand α))
    {sk : ShrincsSecretKey α} {pk : ShrincsPublicKey α}
    {pos : LeafPos} {sig : ShrincsSig α}
    (hkg : shrincsKeygen hs seed s = .ok (sk, pk))
    (hsel : sfLeafSelect s (some ctr) = some pos)
    (hsign : shrincsSign hs message ctx sk (some ctr) optRand = .ok sig) :
    shrincsVerify hs message ctx sig pk = true := by
  unfold shrincsKeygen at hkg; split_ifs at hkg with hv
  injection hkg with hpair
  have hsk := congrArg Prod.fst hpair; have hpk := congrArg Prod.snd hpair
  subst hsk; subst hpk
  have hleaf : ValidFxmssLeaf s pos := sfLeafSelect_valid hv hsel
  unfold shrincsSign at hsign; dsimp only at hsign
  rw [if_pos hv, hsel] at hsign; dsimp only at hsign
  cases hfx : fxmssSign hs.toCoreHashSystem
      (hs.H_msg_sf
        (hs.PRF_msg_sf seed.skPrf seed.pkSeed pos
          ⟨ctx, slhDsaKeygen hs.toCoreHashSystem seed.skSeed seed.pkSeed, message⟩)
        seed.pkSeed
        ⟨fxmssRoot hs.toCoreHashSystem seed.skSeed seed.pkSeed s⟩
        pos
        ⟨ctx, slhDsaKeygen hs.toCoreHashSystem seed.skSeed seed.pkSeed, message⟩)
      seed.skSeed seed.pkSeed s pos.height pos.index with
  | error e => rw [hfx] at hsign; cases hsign
  | ok fxSig =>
    rw [hfx] at hsign
    have hsig : ShrincsSig.stateful pos.height
        (hs.PRF_msg_sf seed.skPrf seed.pkSeed pos
          ⟨ctx, slhDsaKeygen hs.toCoreHashSystem seed.skSeed seed.pkSeed, message⟩)
        pos.index fxSig = sig :=
      Except.ok.inj hsign
    subst hsig
    unfold shrincsVerify; dsimp only
    rw [if_pos hleaf.height_lt]
    have hnotBad : ¬ (fxmssHeight - pos.height < fxmssIndexBits ∧
                      ¬ pos.index < 2 ^ (fxmssHeight - pos.height)) :=
      fun ⟨_, hnotlt⟩ => hnotlt hleaf.index_lt
    rw [if_neg hnotBad]
    rw [fxmss_complete hs.toCoreHashSystem _ seed.skSeed seed.pkSeed hv hleaf hfx]
    simp

/-- Unified end-to-end SHRINCS completeness covering both paths and both FXMSS shapes. -/
theorem shrincs_complete (hs : HashSystem α δ Ctx Msg)
    (seed : ShrincsSeed α) (s : FxmssStructure)
    (message : Msg) (ctx : Ctx)
    (stateCtr : Option Nat) (optRand : Option (OptRand α))
    {sk : ShrincsSecretKey α} {pk : ShrincsPublicKey α} {sig : ShrincsSig α}
    (hkg : shrincsKeygen hs seed s = .ok (sk, pk))
    (hsign : shrincsSign hs message ctx sk stateCtr optRand = .ok sig) :
    shrincsVerify hs message ctx sig pk = true := by
  cases hsel : sfLeafSelect s stateCtr with
  | none =>
      obtain ⟨slSig, hsign', hver'⟩ :=
        shrincs_stateless_complete hs seed s message ctx stateCtr optRand hkg hsel
      have heq : sig = .stateless slSig := by injection (hsign.symm.trans hsign')
      rwa [heq]
  | some pos =>
      cases stateCtr with
      | none => simp [sfLeafSelect] at hsel
      | some ctr => exact shrincs_stateful_complete hs seed s message ctx ctr optRand hkg hsel hsign

theorem shrincs_depth_zero_always_stateless (hs : HashSystem α δ Ctx Msg)
    (seed : ShrincsSeed α) (shape : FxmssShape)
    (message : Msg) (ctx : Ctx)
    (stateCtr : Option Nat) (optRand : Option (OptRand α))
    {sk : ShrincsSecretKey α} {pk : ShrincsPublicKey α}
    (hkg : shrincsKeygen hs seed ⟨shape, 0⟩ = .ok (sk, pk)) :
    ∃ slSig : SlhDsaSig α,
      shrincsSign hs message ctx sk stateCtr optRand = .ok (.stateless slSig) ∧
      shrincsVerify hs message ctx (.stateless slSig) pk = true := by
  have hsel : sfLeafSelect ⟨shape, 0⟩ stateCtr = none := by
    cases stateCtr <;> simp [sfLeafSelect]
  exact shrincs_stateless_complete hs seed ⟨shape, 0⟩ message ctx stateCtr optRand hkg hsel

theorem shrincs_stateful_indicator_lt_height (hs : HashSystem α δ Ctx Msg)
    (message : Msg) (ctx : Ctx) (pk : ShrincsPublicKey α)
    (leafHeight : Nat) (R : Randomizer α) (leafIndex : Nat)
    (fxSig : FxmssSig α (fxmssHeight - leafHeight))
    (hver : shrincsVerify hs message ctx (.stateful leafHeight R leafIndex fxSig) pk = true) :
    leafHeight < fxmssHeight := by
  unfold shrincsVerify at hver; dsimp only at hver
  by_contra hge; rw [if_neg hge] at hver; cases hver

end Scheme
end Shrincs
