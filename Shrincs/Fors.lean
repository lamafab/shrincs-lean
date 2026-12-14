import Shrincs.Xmss

/-!
# FORS: Forest of Random Subsets (Stateless Few-Time Signatures)

Forest of `10` parallel binary Merkle trees (`sphxForsCount`), each of height `13`
(`2^13 = 8,192` leaves per tree, `81,920` total) with forest-wide leaf indexing
`t * 2^13 + l`. Reuses `merkleClimb` and `merkleClimb_collision` from `Shrincs.Xmss`.
-/

namespace Shrincs

section Fors

variable {α δ : Type}

/-! ### Forest-Wide Node & Public Key Computation -/

/-- `fors_sk_gen`: derive the secret preimage at forest-wide leaf index `nodeIndex`. -/
def forsSkGen (hs : CoreHashSystem α δ) (skSeed : SkSeed α) (pkSeed : PkSeed α)
    (layer treeAddress keypairIndex nodeIndex : Nat) : Hash α :=
  hs.PRF pkSeed skSeed (.forsPrf ⟨layer, treeAddress, keypairIndex, nodeIndex⟩)

/-- `fors_node`: recursively compute the FORS node at `(nodeHeight, nodeIndex)`
    using forest-wide indexing. -/
def forsNode (hs : CoreHashSystem α δ) (skSeed : SkSeed α) (pkSeed : PkSeed α)
    (layer treeAddress keypairIndex : Nat) : (nodeHeight nodeIndex : Nat) → Hash α
  | 0, nodeIndex =>
      let preimage := forsSkGen hs skSeed pkSeed layer treeAddress keypairIndex nodeIndex
      hs.F pkSeed (.forsTree ⟨layer, treeAddress, keypairIndex, 0, nodeIndex⟩) preimage
  | h + 1, nodeIndex =>
      let lchild := forsNode hs skSeed pkSeed layer treeAddress keypairIndex h (2 * nodeIndex)
      let rchild := forsNode hs skSeed pkSeed layer treeAddress keypairIndex h (2 * nodeIndex + 1)
      hs.H pkSeed (.forsTree ⟨layer, treeAddress, keypairIndex, h + 1, nodeIndex⟩) lchild rchild

/-- FORS public key: compress all `10` tree roots via `T_k`. -/
def forsPubkeyGen (hs : CoreHashSystem α δ) (skSeed : SkSeed α) (pkSeed : PkSeed α)
    (layer treeAddress keypairIndex : Nat) : Hash α :=
  hs.T_k pkSeed ⟨layer, treeAddress, keypairIndex⟩ fun t =>
    forsNode hs skSeed pkSeed layer treeAddress keypairIndex sphxForsHeight t.val

/-! ### FORS Signature Type, Sign, and Verify -/

/-- One FORS tree's contribution: revealed leaf preimage + `13` sibling hashes. -/
structure ForsTreeSig (α : Type) where
  preimage : Hash α
  authPath : Fin sphxForsHeight → Hash α

/-- Full FORS signature across all `10` trees. -/
structure ForsSig (α : Type) where
  trees : Fin sphxForsCount → ForsTreeSig α

/-- Forest-wide leaf index of local leaf `l` in FORS tree `t`. -/
def forsLeafIndex (t : Fin sphxForsCount) (l : Fin (2 ^ sphxForsHeight)) : Nat :=
  t.val * 2 ^ sphxForsHeight + l.val

theorem forsLeafIndex_div (t : Fin sphxForsCount) (l : Fin (2 ^ sphxForsHeight)) :
    forsLeafIndex t l / 2 ^ sphxForsHeight = t.val := by
  unfold forsLeafIndex
  rw [Nat.mul_comm, Nat.mul_add_div (by decide : 0 < 2 ^ sphxForsHeight),
      Nat.div_eq_of_lt l.isLt, Nat.add_zero]

/-- `fors_sign`: reveal the indexed secret preimage and Merkle path in each of the `10` trees. -/
def forsSign (hs : CoreHashSystem α δ)
    (indices : Fin sphxForsCount → Fin (2 ^ sphxForsHeight))
    (skSeed : SkSeed α) (pkSeed : PkSeed α)
    (layer treeAddress keypairIndex : Nat) : ForsSig α :=
  ⟨fun t =>
    let leafIdx := forsLeafIndex t (indices t)
    ⟨forsSkGen hs skSeed pkSeed layer treeAddress keypairIndex leafIdx,
     fun j =>
       forsNode hs skSeed pkSeed layer treeAddress keypairIndex j.val
         (siblingIndex (leafIdx / 2 ^ j.val))⟩⟩

/-- `fors_pubkey_from_sig`: recover all `10` FORS tree roots and compress via `T_k`. -/
def forsPubkeyFromSig (hs : CoreHashSystem α δ) (sig : ForsSig α)
    (indices : Fin sphxForsCount → Fin (2 ^ sphxForsHeight))
    (pkSeed : PkSeed α) (layer treeAddress keypairIndex : Nat) : Hash α :=
  hs.T_k pkSeed ⟨layer, treeAddress, keypairIndex⟩ fun t =>
    let leafIdx := forsLeafIndex t (indices t)
    let leaf :=
      hs.F pkSeed (.forsTree ⟨layer, treeAddress, keypairIndex, 0, leafIdx⟩) (sig.trees t).preimage
    merkleClimb hs pkSeed (fun h idx => .forsTree ⟨layer, treeAddress, keypairIndex, h, idx⟩)
      sphxForsHeight 0 leafIdx leaf (sig.trees t).authPath

/-! ### Completeness & Preimage Extraction -/

theorem forsClimb_complete (hs : CoreHashSystem α δ) (skSeed : SkSeed α) (pkSeed : PkSeed α)
    (layer treeAddress keypairIndex : Nat) :
    ∀ (steps startHeight startIdx : Nat),
      merkleClimb hs pkSeed (fun h idx => .forsTree ⟨layer, treeAddress, keypairIndex, h, idx⟩)
        steps startHeight startIdx
        (forsNode hs skSeed pkSeed layer treeAddress keypairIndex startHeight startIdx)
        (fun j => forsNode hs skSeed pkSeed layer treeAddress keypairIndex
          (startHeight + j.val) (siblingIndex (startIdx / 2 ^ j.val)))
      = forsNode hs skSeed pkSeed layer treeAddress keypairIndex
          (startHeight + steps) (startIdx / 2 ^ steps)
  | 0, _, _ => by simp [merkleClimb]
  | steps + 1, startHeight, startIdx => by
      unfold merkleClimb; dsimp only
      have hparent :
          (if startIdx % 2 = 1 then
            hs.H pkSeed (.forsTree ⟨layer, treeAddress, keypairIndex, startHeight + 1, startIdx / 2⟩)
              (forsNode hs skSeed pkSeed layer treeAddress keypairIndex
                (startHeight + 0) (siblingIndex (startIdx / 2 ^ 0)))
              (forsNode hs skSeed pkSeed layer treeAddress keypairIndex startHeight startIdx)
          else
            hs.H pkSeed (.forsTree ⟨layer, treeAddress, keypairIndex, startHeight + 1, startIdx / 2⟩)
              (forsNode hs skSeed pkSeed layer treeAddress keypairIndex startHeight startIdx)
              (forsNode hs skSeed pkSeed layer treeAddress keypairIndex
                (startHeight + 0) (siblingIndex (startIdx / 2 ^ 0))))
          = forsNode hs skSeed pkSeed layer treeAddress keypairIndex (startHeight + 1) (startIdx / 2) := by
        simp only [Nat.add_zero, Nat.pow_zero, Nat.div_one]
        split_ifs with hodd
        · rw [siblingIndex_odd hodd]
          conv_lhs => rhs; rw [show startIdx = 2 * (startIdx / 2) + 1 by omega]
          rfl
        · rw [siblingIndex_even (by omega)]
          conv_lhs => lhs; rw [show startIdx = 2 * (startIdx / 2) by omega]
          rfl
      rw [hparent]
      have htail :
          (fun j : Fin steps =>
            forsNode hs skSeed pkSeed layer treeAddress keypairIndex
              (startHeight + j.succ.val) (siblingIndex (startIdx / 2 ^ j.succ.val)))
          =
          (fun j : Fin steps =>
            forsNode hs skSeed pkSeed layer treeAddress keypairIndex
              ((startHeight + 1) + j.val) (siblingIndex ((startIdx / 2) / 2 ^ j.val))) := by
        funext j
        rw [show startHeight + j.succ.val = (startHeight + 1) + j.val by simp [Fin.val_succ]; omega,
            Fin.val_succ, Nat.pow_succ', Nat.div_div_eq_div_mul]
      rw [htail, forsClimb_complete hs skSeed pkSeed layer treeAddress keypairIndex
            steps (startHeight + 1) (startIdx / 2),
          show startHeight + 1 + steps = startHeight + (steps + 1) by omega,
          Nat.div_div_eq_div_mul, ← Nat.pow_succ']

/-- FORS completeness: `forsPubkeyFromSig` applied to `forsSign` recovers `forsPubkeyGen`. -/
theorem fors_complete (hs : CoreHashSystem α δ)
    (indices : Fin sphxForsCount → Fin (2 ^ sphxForsHeight))
    (skSeed : SkSeed α) (pkSeed : PkSeed α)
    (layer treeAddress keypairIndex : Nat) :
    forsPubkeyFromSig hs
      (forsSign hs indices skSeed pkSeed layer treeAddress keypairIndex)
      indices pkSeed layer treeAddress keypairIndex
    = forsPubkeyGen hs skSeed pkSeed layer treeAddress keypairIndex := by
  unfold forsPubkeyFromSig forsPubkeyGen forsSign
  congr 1; funext t; dsimp only
  have hclimb := forsClimb_complete hs skSeed pkSeed layer treeAddress keypairIndex
    sphxForsHeight 0 (forsLeafIndex t (indices t))
  simp only [Nat.zero_add] at hclimb
  change merkleClimb hs pkSeed (fun h idx => .forsTree ⟨layer, treeAddress, keypairIndex, h, idx⟩)
    sphxForsHeight 0 (forsLeafIndex t (indices t))
    (forsNode hs skSeed pkSeed layer treeAddress keypairIndex 0 (forsLeafIndex t (indices t))) _ = _
  rw [hclimb, forsLeafIndex_div]

/-- Axiom-free FORS binding / preimage extraction: a verifying FORS signature yields a
    `T_k`, `H`, or `F` collision, or reveals the authentic secret preimage in every tree. -/
theorem fors_binding_extraction (hs : CoreHashSystem α δ)
    (skSeed : SkSeed α) (pkSeed : PkSeed α)
    (layer treeAddress keypairIndex : Nat)
    (indices : Fin sphxForsCount → Fin (2 ^ sphxForsHeight))
    (sig : ForsSig α)
    (hver : forsPubkeyFromSig hs sig indices pkSeed layer treeAddress keypairIndex =
            forsPubkeyGen hs skSeed pkSeed layer treeAddress keypairIndex) :
    hs.TkCollision pkSeed ∨
    hs.HCollision pkSeed ∨
    hs.FCollision pkSeed ∨
    ∀ t : Fin sphxForsCount,
      (sig.trees t).preimage =
        forsSkGen hs skSeed pkSeed layer treeAddress keypairIndex (forsLeafIndex t (indices t)) := by
  let recRoots : Fin sphxForsCount → Hash α := fun t =>
    let leafIdx := forsLeafIndex t (indices t)
    let leaf := hs.F pkSeed (.forsTree ⟨layer, treeAddress, keypairIndex, 0, leafIdx⟩) (sig.trees t).preimage
    merkleClimb hs pkSeed (fun h idx => .forsTree ⟨layer, treeAddress, keypairIndex, h, idx⟩)
      sphxForsHeight 0 leafIdx leaf (sig.trees t).authPath
  let trueRoots : Fin sphxForsCount → Hash α := fun t =>
    forsNode hs skSeed pkSeed layer treeAddress keypairIndex sphxForsHeight t.val
  by_cases hroots : recRoots = trueRoots
  · by_cases hall :
        ∀ t : Fin sphxForsCount,
          (sig.trees t).preimage =
            forsSkGen hs skSeed pkSeed layer treeAddress keypairIndex (forsLeafIndex t (indices t))
    · exact Or.inr (Or.inr (Or.inr hall))
    · push Not at hall
      obtain ⟨t, ht⟩ := hall
      let leafIdx := forsLeafIndex t (indices t)
      let recLeaf :=
        hs.F pkSeed (.forsTree ⟨layer, treeAddress, keypairIndex, 0, leafIdx⟩) (sig.trees t).preimage
      let trueLeaf :=
        hs.F pkSeed (.forsTree ⟨layer, treeAddress, keypairIndex, 0, leafIdx⟩)
          (forsSkGen hs skSeed pkSeed layer treeAddress keypairIndex leafIdx)
      by_cases hleaf : recLeaf = trueLeaf
      · exact Or.inr (Or.inr (Or.inl
          ⟨.forsTree ⟨layer, treeAddress, keypairIndex, 0, leafIdx⟩, _, _, ht, hleaf⟩))
      · refine Or.inr (Or.inl ?_)
        have hroot_t : recRoots t = trueRoots t := congrFun hroots t
        have hclimb_true := forsClimb_complete hs skSeed pkSeed layer treeAddress keypairIndex
          sphxForsHeight 0 leafIdx
        simp only [Nat.zero_add] at hclimb_true
        rw [forsLeafIndex_div] at hclimb_true
        exact merkleClimb_collision hs pkSeed
          (fun h idx => .forsTree ⟨layer, treeAddress, keypairIndex, h, idx⟩)
          sphxForsHeight 0 leafIdx recLeaf trueLeaf (sig.trees t).authPath _
          hleaf (hroot_t.trans hclimb_true.symm)
  · exact Or.inl ⟨⟨layer, treeAddress, keypairIndex⟩, recRoots, trueRoots, hroots, hver⟩

end Fors
end Shrincs
