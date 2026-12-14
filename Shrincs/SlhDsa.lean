import Shrincs.Fors
import Shrincs.Hypertree

/-!
# SLH-DSA: Stateless Hash-Based Signature Component (SHRINCS Parameters)

Custom-parameter NIST FIPS-205 SLH-DSA (`n = 16`, `w = 16`, `d = 5`, `h' = 9`,
`a = 13`, `k = 10`, total height `45`, budget `2^40`), polymorphic over message
type `M` so `Shrincs.Scheme` can instantiate `M := StatelessBoundMsg α Msg`.
-/

namespace Shrincs

section SlhDsa

variable {α δ Ctx M : Type} [DecidableEq α]

/-- Structured SLH-DSA signature: randomizer `R`, FORS signature, and 5-layer Hypertree signature. -/
structure SlhDsaSig (α : Type) where
  randomizer : Randomizer α
  forsSig    : ForsSig α
  htSig      : HypertreeSig α

/-- Stateless root generation (`sl_root = xmssRoot ... 4 0`). -/
def slhDsaKeygen (hs : CoreHashSystem α δ) (skSeed : SkSeed α) (pkSeed : PkSeed α) : SlRoot α :=
  ⟨hypertreeRoot hs skSeed pkSeed⟩

/-- `slh_dsa_sign`: sign `(ctx, message)` using FORS at layer 0 + 5-layer hypertree certification. -/
def slhDsaSign (hs : CoreHashSystem α δ) (mp : SlhMsgPrimitives α Ctx M)
    (message : M) (ctx : Ctx)
    (skSeed : SkSeed α) (skPrf : SkPrf α) (pkSeed : PkSeed α) (slRoot : SlRoot α)
    (optRand : Option (OptRand α)) : SlhDsaSig α :=
  let cmsg : ContextualizedMsg Ctx M := ⟨ctx, message⟩
  let R := mp.PRF_msg_sl skPrf (optRand.getD pkSeed.asOptRand) cmsg
  let dig := mp.H_msg_sl R pkSeed slRoot cmsg
  let forsSig := forsSign hs dig.forsIndices skSeed pkSeed 0 dig.treeIndex.val dig.leafIndex.val
  let forsPk := forsPubkeyFromSig hs forsSig dig.forsIndices pkSeed 0 dig.treeIndex.val dig.leafIndex.val
  let htSig := hypertreeSign hs forsPk skSeed pkSeed dig.treeIndex.val dig.leafIndex.val
  ⟨R, forsSig, htSig⟩

/-- `slh_dsa_verify`: recover FORS public key and verify the hypertree path against `slRoot`. -/
def slhDsaVerify (hs : CoreHashSystem α δ) (mp : SlhMsgPrimitives α Ctx M)
    (message : M) (ctx : Ctx) (sig : SlhDsaSig α)
    (pkSeed : PkSeed α) (slRoot : SlRoot α) : Bool :=
  let cmsg : ContextualizedMsg Ctx M := ⟨ctx, message⟩
  let dig := mp.H_msg_sl sig.randomizer pkSeed slRoot cmsg
  let forsPk := forsPubkeyFromSig hs sig.forsSig dig.forsIndices pkSeed 0 dig.treeIndex.val dig.leafIndex.val
  hypertreeVerify hs forsPk sig.htSig pkSeed dig.treeIndex.val dig.leafIndex.val slRoot

omit [DecidableEq α] in
theorem slhDsa_fors_pubkey_eq_gen (hs : CoreHashSystem α δ)
    (indices : Fin sphxForsCount → Fin (2 ^ sphxForsHeight))
    (skSeed : SkSeed α) (pkSeed : PkSeed α) (treeIdx leafIdx : Nat) :
    forsPubkeyFromSig hs
      (forsSign hs indices skSeed pkSeed 0 treeIdx leafIdx)
      indices pkSeed 0 treeIdx leafIdx
    = forsPubkeyGen hs skSeed pkSeed 0 treeIdx leafIdx :=
  fors_complete hs indices skSeed pkSeed 0 treeIdx leafIdx

/-- SLH-DSA completeness (both deterministic and hedged modes). -/
theorem slhDsa_complete (hs : CoreHashSystem α δ) (mp : SlhMsgPrimitives α Ctx M)
    (message : M) (ctx : Ctx)
    (skSeed : SkSeed α) (skPrf : SkPrf α) (pkSeed : PkSeed α)
    (optRand : Option (OptRand α)) :
    let slRoot := slhDsaKeygen hs skSeed pkSeed
    let sig := slhDsaSign hs mp message ctx skSeed skPrf pkSeed slRoot optRand
    slhDsaVerify hs mp message ctx sig pkSeed slRoot = true := by
  dsimp only [slhDsaKeygen, slhDsaSign, slhDsaVerify]
  set cmsg : ContextualizedMsg Ctx M := ⟨ctx, message⟩
  set R := mp.PRF_msg_sl skPrf (optRand.getD pkSeed.asOptRand) cmsg
  set dig := mp.H_msg_sl R pkSeed ⟨hypertreeRoot hs skSeed pkSeed⟩ cmsg
  exact hypertree_complete hs
    (forsPubkeyFromSig hs
      (forsSign hs dig.forsIndices skSeed pkSeed 0 dig.treeIndex.val dig.leafIndex.val)
      dig.forsIndices pkSeed 0 dig.treeIndex.val dig.leafIndex.val)
    skSeed pkSeed dig.treeIndex.isLt dig.leafIndex.isLt

end SlhDsa
end Shrincs
