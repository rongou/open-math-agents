import OMAStatements.S_mo_193658

/-!
# Counterexample to the Bilu-Linial signing conjecture (MathOverflow 193658)

We disprove the Bilu-Linial signing conjecture for `d = 3` by constructing an explicit finite
simple 3-regular graph, following the finite truncated construction of Beiruty
(arXiv:2611.37383, Proposition 1, Remark 3, and Lemma 3) together with the finite tree energy
profile inspired by Xu (arXiv:2609.15591, Lemma 6.1).

First, we build a finite simple graph `coreGraph` of maximum degree at most 3:
* an upper complete binary tree `BinTree 127` of height 127 (levels 0 through 127);
* for each child slot `k : Leaf 128` below level 127, a vertex `leafO k` joined to its parent
  in `BinTree 127` and to a triangle `(triT k, triL k, triR k)` via `(leafO k, triT k)`;
* three attached complete binary trees `BinTree 126` of height 126 rooted at `leafO k`, `triL k`,
  and `triR k`.

Second, we complete `coreGraph` to a 3-regular finite simple graph `fullGraph` on `VCore × Fin 4`
by attaching a `(3 - coreGraph.degree u)`-regular graph on `Fin 4` along each vertex fiber.

Third, given any signing `s` of `fullGraph`, we restrict `s` to layer `0` (`VCore × {0}`) and
apply vertex switching to both `s` and `-s` so that all non-bottom-triangle edges of `coreGraph`
receive sign `+1`, while the bottom edges `(triL k, triR k)` receive `±σ k`. Summing the
quadratic-form energies `2 * sqrt 2 * ‖f‖² - fᵀ A f` for explicit twin test vectors `f(±σ)`
yields `-28 * sqrt 2 < 0`, so at least one vector violates the Bilu-Linial bound.
-/

noncomputable section

open Finset

namespace MO193658Proof

/-! ### Complete binary trees and leaves -/

private inductive BinTree : ℕ → Type
  | root (n : ℕ) : BinTree n
  | left {n : ℕ} : BinTree n → BinTree (n + 1)
  | right {n : ℕ} : BinTree n → BinTree (n + 1)
  deriving DecidableEq

private inductive Leaf : ℕ → Type
  | here : Leaf 0
  | left {n : ℕ} : Leaf n → Leaf (n + 1)
  | right {n : ℕ} : Leaf n → Leaf (n + 1)
  deriving DecidableEq

private def binTreeZeroEquiv : BinTree 0 ≃ Unit where
  toFun _ := ()
  invFun _ := .root 0
  left_inv u := by cases u; rfl
  right_inv u := by cases u; rfl

private def binTreeSuccEquiv (n : ℕ) : BinTree (n + 1) ≃ Unit ⊕ BinTree n ⊕ BinTree n where
  toFun
    | .root _ => Sum.inl ()
    | .left u => Sum.inr (Sum.inl u)
    | .right u => Sum.inr (Sum.inr u)
  invFun
    | Sum.inl () => .root (n + 1)
    | Sum.inr (Sum.inl u) => .left u
    | Sum.inr (Sum.inr u) => .right u
  left_inv u := by cases u <;> rfl
  right_inv x := by rcases x with ⟨⟩ | (u | u) <;> rfl

private instance instFintypeBinTree : (n : ℕ) → Fintype (BinTree n)
  | 0 => Fintype.ofEquiv Unit binTreeZeroEquiv.symm
  | n + 1 =>
    letI := instFintypeBinTree n
    Fintype.ofEquiv (Unit ⊕ BinTree n ⊕ BinTree n) (binTreeSuccEquiv n).symm

private def leafZeroEquiv : Leaf 0 ≃ Unit where
  toFun _ := ()
  invFun _ := .here
  left_inv l := by cases l; rfl
  right_inv u := by cases u; rfl

private def leafSuccEquiv (n : ℕ) : Leaf (n + 1) ≃ Leaf n ⊕ Leaf n where
  toFun
    | .left l => Sum.inl l
    | .right l => Sum.inr l
  invFun
    | Sum.inl l => .left l
    | Sum.inr l => .right l
  left_inv l := by cases l <;> rfl
  right_inv x := by rcases x with l | l <;> rfl

private instance instFintypeLeaf : (n : ℕ) → Fintype (Leaf n)
  | 0 => Fintype.ofEquiv Unit leafZeroEquiv.symm
  | n + 1 =>
    letI := instFintypeLeaf n
    Fintype.ofEquiv (Leaf n ⊕ Leaf n) (leafSuccEquiv n).symm

private lemma sum_binTree_zero (g : BinTree 0 → ℝ) :
    (∑ u : BinTree 0, g u) = g (.root 0) := by
  rw [Fintype.sum_equiv binTreeZeroEquiv g (fun _ => g (.root 0))]
  · simp
  · intro u; cases u; rfl

private lemma sum_binTree_succ (n : ℕ) (g : BinTree (n + 1) → ℝ) :
    (∑ u : BinTree (n + 1), g u) =
      g (.root (n + 1)) + (∑ u : BinTree n, g (.left u)) + ∑ u : BinTree n, g (.right u) := by
  rw [Fintype.sum_equiv (binTreeSuccEquiv n) g
    (fun x => match x with
      | Sum.inl () => g (.root (n + 1))
      | Sum.inr (Sum.inl u) => g (.left u)
      | Sum.inr (Sum.inr u) => g (.right u))]
  · simp [Fintype.sum_sum_type, add_assoc]
  · intro u; cases u <;> rfl

private lemma sum_leaf_zero (g : Leaf 0 → ℝ) :
    (∑ l : Leaf 0, g l) = g .here := by
  rw [Fintype.sum_equiv leafZeroEquiv g (fun _ => g .here)]
  · simp
  · intro l; cases l; rfl

private lemma sum_leaf_succ (n : ℕ) (g : Leaf (n + 1) → ℝ) :
    (∑ l : Leaf (n + 1), g l) =
      (∑ l : Leaf n, g (.left l)) + ∑ l : Leaf n, g (.right l) := by
  rw [Fintype.sum_equiv (leafSuccEquiv n) g
    (fun x => match x with | Sum.inl l => g (.left l) | Sum.inr l => g (.right l))]
  · simp [Fintype.sum_sum_type]
  · intro l; cases l <;> rfl

private lemma sum_leaf_const (n : ℕ) (C : ℝ) :
    (∑ _l : Leaf n, C) = (2 : ℝ) ^ n * C := by
  induction n with
  | zero =>
    rw [sum_leaf_zero]
    simp
  | succ n ih =>
    rw [sum_leaf_succ, ih, pow_succ]
    ring

private def BinTree.depth : {n : ℕ} → BinTree n → ℕ
  | _, .root _ => 0
  | _, .left u => u.depth + 1
  | _, .right u => u.depth + 1

private def Leaf.toTree : {n : ℕ} → Leaf n → BinTree n
  | 0, .here => .root 0
  | _ + 1, .left l => .left l.toTree
  | _ + 1, .right l => .right l.toTree

private lemma leaf_toTree_depth : {n : ℕ} → (l : Leaf n) → l.toTree.depth = n
  | 0, .here => rfl
  | _ + 1, .left l => congrArg Nat.succ (leaf_toTree_depth l)
  | _ + 1, .right l => congrArg Nat.succ (leaf_toTree_depth l)

private def Leaf.parent : {n : ℕ} → Leaf (n + 1) → Leaf n
  | _, .left l => l
  | _, .right l => l

private def BinTree.toLeaf? : {n : ℕ} → BinTree n → Option (Leaf n)
  | 0, .root 0 => some .here
  | _ + 1, .root _ => none
  | _ + 1, .left u => u.toLeaf?.map .left
  | _ + 1, .right u => u.toLeaf?.map .right

private lemma toLeaf?_eq_some_iff :
    {n : ℕ} → (u : BinTree n) → (l : Leaf n) → u.toLeaf? = some l ↔ l.toTree = u
  | 0, .root 0, .here => by simp [BinTree.toLeaf?, Leaf.toTree]
  | _ + 1, .root _, .left _ => by simp [BinTree.toLeaf?, Leaf.toTree]
  | _ + 1, .root _, .right _ => by simp [BinTree.toLeaf?, Leaf.toTree]
  | _ + 1, .left u, .left l => by
    simpa [BinTree.toLeaf?, Leaf.toTree] using toLeaf?_eq_some_iff u l
  | _ + 1, .left _, .right _ => by simp [BinTree.toLeaf?, Leaf.toTree]
  | _ + 1, .right _, .left _ => by simp [BinTree.toLeaf?, Leaf.toTree]
  | _ + 1, .right u, .right l => by
    simpa [BinTree.toLeaf?, Leaf.toTree] using toLeaf?_eq_some_iff u l

private lemma leaf_parent_toTree_eq_iff (u : BinTree 127) (k : Leaf 128) :
    k.parent.toTree = u ↔ match u.toLeaf? with
      | some l => k = .left l ∨ k = .right l
      | none => False := by
  cases h : u.toLeaf? with
  | none =>
    simp only [iff_false]
    intro hk
    have hsome : u.toLeaf? = some k.parent := (toLeaf?_eq_some_iff u k.parent).2 hk
    rw [h] at hsome
    cases hsome
  | some l =>
    cases k with
    | left k' =>
      have hk' : k'.toTree = u ↔ k' = l := by
        rw [← toLeaf?_eq_some_iff u k', h]
        simp [eq_comm]
      simpa [Leaf.parent] using hk'
    | right k' =>
      have hk' : k'.toTree = u ↔ k' = l := by
        rw [← toLeaf?_eq_some_iff u k', h]
        simp [eq_comm]
      simpa [Leaf.parent] using hk'

/-! ### Adjacency and degree bounds on binary trees -/

private def treeAdjB : {n : ℕ} → BinTree n → BinTree n → Bool
  | 0, _, _ => false
  | _ + 1, .root _, .left v => match v with | .root _ => true | _ => false
  | _ + 1, .root _, .right v => match v with | .root _ => true | _ => false
  | _ + 1, .left u, .root _ => match u with | .root _ => true | _ => false
  | _ + 1, .right u, .root _ => match u with | .root _ => true | _ => false
  | _ + 1, .left u, .left v => treeAdjB u v
  | _ + 1, .right u, .right v => treeAdjB u v
  | _ + 1, _, _ => false

private lemma treeAdjB_root_left {n : ℕ} (v : BinTree n) :
    treeAdjB (.root (n + 1)) (.left v) = decide (v = .root n) := by
  cases v <;> simp [treeAdjB]

private lemma treeAdjB_root_right {n : ℕ} (v : BinTree n) :
    treeAdjB (.root (n + 1)) (.right v) = decide (v = .root n) := by
  cases v <;> simp [treeAdjB]

private lemma treeAdjB_left_root {n : ℕ} (u : BinTree n) :
    treeAdjB (.left u) (.root (n + 1)) = decide (u = .root n) := by
  cases u <;> simp [treeAdjB]

private lemma treeAdjB_right_root {n : ℕ} (u : BinTree n) :
    treeAdjB (.right u) (.root (n + 1)) = decide (u = .root n) := by
  cases u <;> simp [treeAdjB]

private lemma treeAdjB_left_left {n : ℕ} (u v : BinTree n) :
    treeAdjB (.left u) (.left v) = treeAdjB u v := by
  rfl

private lemma treeAdjB_right_right {n : ℕ} (u v : BinTree n) :
    treeAdjB (.right u) (.right v) = treeAdjB u v := by
  rfl

private lemma treeAdjB_symm : {n : ℕ} → (u v : BinTree n) → treeAdjB u v = treeAdjB v u
  | 0, .root 0, .root 0 => rfl
  | _ + 1, .root _, .root _ => rfl
  | _ + 1, .root _, .left v => by rw [treeAdjB_root_left, treeAdjB_left_root]
  | _ + 1, .root _, .right v => by rw [treeAdjB_root_right, treeAdjB_right_root]
  | _ + 1, .left u, .root _ => by rw [treeAdjB_left_root, treeAdjB_root_left]
  | _ + 1, .right u, .root _ => by rw [treeAdjB_right_root, treeAdjB_root_right]
  | _ + 1, .left u, .left v => by
    rw [treeAdjB_left_left, treeAdjB_left_left]
    exact treeAdjB_symm u v
  | _ + 1, .left u, .right v => by simp [treeAdjB]
  | _ + 1, .right u, .left v => by simp [treeAdjB]
  | _ + 1, .right u, .right v => by
    rw [treeAdjB_right_right, treeAdjB_right_right]
    exact treeAdjB_symm u v

private lemma treeAdjB_irrefl : {n : ℕ} → (u : BinTree n) → treeAdjB u u = false
  | 0, .root 0 => rfl
  | _ + 1, .root _ => rfl
  | _ + 1, .left u => by
    rw [treeAdjB_left_left]
    exact treeAdjB_irrefl u
  | _ + 1, .right u => by
    rw [treeAdjB_right_right]
    exact treeAdjB_irrefl u

private def treeNbrs : {n : ℕ} → BinTree n → Finset (BinTree n)
  | 0, _ => ∅
  | n + 1, .root _ => {.left (.root n), .right (.root n)}
  | n + 1, .left u =>
    (if u = .root n then {.root (n + 1)} else ∅) ∪ (treeNbrs u).image .left
  | n + 1, .right u =>
    (if u = .root n then {.root (n + 1)} else ∅) ∪ (treeNbrs u).image .right

private lemma mem_treeNbrs_iff :
    {n : ℕ} → (u v : BinTree n) → v ∈ treeNbrs u ↔ treeAdjB u v = true
  | 0, u, v => by cases u; cases v; simp [treeNbrs, treeAdjB]
  | n + 1, .root _, .root _ => by simp [treeNbrs, treeAdjB]
  | n + 1, .root _, .left v => by
    simp only [treeNbrs, mem_insert, mem_singleton, treeAdjB_root_left, decide_eq_true_eq]
    constructor
    · rintro (h | h)
      · exact BinTree.left.inj h
      · cases h
    · intro h; left; exact congrArg BinTree.left h
  | n + 1, .root _, .right v => by
    simp only [treeNbrs, mem_insert, mem_singleton, treeAdjB_root_right, decide_eq_true_eq]
    constructor
    · rintro (h | h)
      · cases h
      · exact BinTree.right.inj h
    · intro h; right; exact congrArg BinTree.right h
  | n + 1, .left u, .root _ => by
    simp only [treeNbrs, mem_union, mem_image, treeAdjB_left_root, decide_eq_true_eq]
    constructor
    · rintro (h | ⟨w, _, hw⟩)
      · by_cases hu : u = .root n
        · exact hu
        · simp [hu] at h
      · cases hw
    · intro hu; left; simp [hu]
  | n + 1, .right u, .root _ => by
    simp only [treeNbrs, mem_union, mem_image, treeAdjB_right_root, decide_eq_true_eq]
    constructor
    · rintro (h | ⟨w, _, hw⟩)
      · by_cases hu : u = .root n
        · exact hu
        · simp [hu] at h
      · cases hw
    · intro hu; left; simp [hu]
  | n + 1, .left u, .left v => by
    simp only [treeNbrs, mem_union, mem_image, treeAdjB_left_left]
    constructor
    · rintro (h | ⟨w, hw, hweq⟩)
      · by_cases hu : u = .root n <;> simp [hu] at h
      · cases BinTree.left.inj hweq
        exact (mem_treeNbrs_iff u v).1 hw
    · intro h; right; exact ⟨v, (mem_treeNbrs_iff u v).2 h, rfl⟩
  | n + 1, .left u, .right _ => by
    simp only [treeNbrs, mem_union, mem_image, treeAdjB]
    constructor
    · rintro (h | ⟨w, _, hw⟩)
      · by_cases hu : u = .root n <;> simp [hu] at h
      · cases hw
    · intro h; cases h
  | n + 1, .right u, .left _ => by
    simp only [treeNbrs, mem_union, mem_image, treeAdjB]
    constructor
    · rintro (h | ⟨w, _, hw⟩)
      · by_cases hu : u = .root n <;> simp [hu] at h
      · cases hw
    · intro h; cases h
  | n + 1, .right u, .right v => by
    simp only [treeNbrs, mem_union, mem_image, treeAdjB_right_right]
    constructor
    · rintro (h | ⟨w, hw, hweq⟩)
      · by_cases hu : u = .root n <;> simp [hu] at h
      · cases BinTree.right.inj hweq
        exact (mem_treeNbrs_iff u v).1 hw
    · intro h; right; exact ⟨v, (mem_treeNbrs_iff u v).2 h, rfl⟩

private lemma card_treeNbrs_root_le : {n : ℕ} → (treeNbrs (.root n)).card ≤ 2
  | 0 => by simp [treeNbrs]
  | _ + 1 => by
    unfold treeNbrs
    exact le_trans (card_insert_le _ _) (by simp)

private lemma card_treeNbrs_le : {n : ℕ} → (u : BinTree n) → (treeNbrs u).card ≤ 3
  | 0, .root 0 => by simp [treeNbrs]
  | n + 1, .root _ => le_trans (card_treeNbrs_root_le) (by decide)
  | n + 1, .left u => by
    unfold treeNbrs
    refine le_trans (card_union_le _ _) ?_
    refine le_trans (Nat.add_le_add_left card_image_le _) ?_
    by_cases hu : u = .root n
    · subst hu
      have hroot := card_treeNbrs_root_le (n := n)
      simp only [ite_true, card_singleton]
      omega
    · simp only [hu, ite_false, card_empty, zero_add]
      exact card_treeNbrs_le u
  | n + 1, .right u => by
    unfold treeNbrs
    refine le_trans (card_union_le _ _) ?_
    refine le_trans (Nat.add_le_add_left card_image_le _) ?_
    by_cases hu : u = .root n
    · subst hu
      have hroot := card_treeNbrs_root_le (n := n)
      simp only [ite_true, card_singleton]
      omega
    · simp only [hu, ite_false, card_empty, zero_add]
      exact card_treeNbrs_le u

private lemma card_treeNbrs_leaf_le :
    {n : ℕ} → (u : BinTree n) → u.toLeaf?.isSome → (treeNbrs u).card ≤ 1
  | 0, .root 0, _ => by simp [treeNbrs]
  | _ + 1, .root _, h => by simp [BinTree.toLeaf?] at h
  | n + 1, .left u, h => by
    have hu_leaf : u.toLeaf?.isSome := by simpa [BinTree.toLeaf?] using h
    unfold treeNbrs
    refine le_trans (card_union_le _ _) ?_
    refine le_trans (Nat.add_le_add_left card_image_le _) ?_
    cases n with
    | zero =>
      cases u
      simp [treeNbrs]
    | succ m =>
      have hu_ne : u ≠ .root (m + 1) := by
        intro heq
        rw [heq] at hu_leaf
        simp [BinTree.toLeaf?] at hu_leaf
      simp only [hu_ne, ite_false, card_empty, zero_add]
      exact card_treeNbrs_leaf_le u hu_leaf
  | n + 1, .right u, h => by
    have hu_leaf : u.toLeaf?.isSome := by simpa [BinTree.toLeaf?] using h
    unfold treeNbrs
    refine le_trans (card_union_le _ _) ?_
    refine le_trans (Nat.add_le_add_left card_image_le _) ?_
    cases n with
    | zero =>
      cases u
      simp [treeNbrs]
    | succ m =>
      have hu_ne : u ≠ .root (m + 1) := by
        intro heq
        rw [heq] at hu_leaf
        simp [BinTree.toLeaf?] at hu_leaf
      simp only [hu_ne, ite_false, card_empty, zero_add]
      exact card_treeNbrs_leaf_le u hu_leaf

/-! ### Summation formulas over binary trees -/

private lemma sum_binTree_level (n : ℕ) (φ : ℕ → ℝ) :
    (∑ u : BinTree n, φ u.depth) = ∑ d ∈ range (n + 1), (2 : ℝ) ^ d * φ d := by
  induction n generalizing φ with
  | zero =>
    rw [sum_binTree_zero]
    simp [BinTree.depth]
  | succ n ih =>
    rw [sum_binTree_succ]
    simp only [BinTree.depth]
    rw [ih (fun d => φ (d + 1))]
    have hmul :
        (∑ d ∈ range (n + 1), (2 : ℝ) ^ d * φ (d + 1)) +
          ∑ d ∈ range (n + 1), (2 : ℝ) ^ d * φ (d + 1) =
          ∑ d ∈ range (n + 1), (2 : ℝ) ^ (d + 1) * φ (d + 1) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl (fun d _ => ?_)
      rw [pow_succ']
      ring
    rw [add_assoc, hmul, sum_range_succ' (fun d => (2 : ℝ) ^ d * φ d) (n + 1)]
    simp [add_comm]

private lemma sum_binTree_edges (n : ℕ) (ψ : ℕ → ℝ) :
    (∑ u : BinTree n, ∑ v : BinTree n,
      (if treeAdjB u v = true then ψ u.depth * ψ v.depth else 0)) =
      2 * ∑ d ∈ range n, (2 : ℝ) ^ (d + 1) * ψ d * ψ (d + 1) := by
  induction n generalizing ψ with
  | zero =>
    rw [sum_binTree_zero]
    simp [treeAdjB]
  | succ n ih =>
    rw [sum_binTree_succ]
    have hroot :
        (∑ v : BinTree (n + 1),
          (if treeAdjB (BinTree.root (n + 1)) v = true then
            ψ (BinTree.root (n + 1)).depth * ψ v.depth else 0)) =
          2 * ψ 0 * ψ 1 := by
      rw [sum_binTree_succ]
      simp [treeAdjB, treeAdjB_root_left, treeAdjB_root_right, BinTree.depth]
      ring
    have hleft :
        (∑ u : BinTree n, ∑ v : BinTree (n + 1),
          (if treeAdjB (BinTree.left u) v = true then
            ψ (BinTree.left u).depth * ψ v.depth else 0)) =
          ψ 1 * ψ 0 +
            ∑ u : BinTree n, ∑ v : BinTree n,
              (if treeAdjB u v = true then ψ (u.depth + 1) * ψ (v.depth + 1) else 0) := by
      have h1 :
          ∀ u : BinTree n,
            (∑ v : BinTree (n + 1),
              (if treeAdjB (BinTree.left u) v = true then
                ψ (BinTree.left u).depth * ψ v.depth else 0)) =
              (if u = .root n then ψ 1 * ψ 0 else 0) +
                ∑ v : BinTree n,
                  (if treeAdjB u v = true then ψ (u.depth + 1) * ψ (v.depth + 1) else 0) := by
        intro u
        rw [sum_binTree_succ]
        have hd0 : (BinTree.root (n + 1)).depth = 0 := rfl
        have hdu : (BinTree.left u).depth = u.depth + 1 := rfl
        have hdv : ∀ v : BinTree n, (BinTree.left v).depth = v.depth + 1 := fun _ => rfl
        have hfalse : ∀ v : BinTree n, treeAdjB (BinTree.left u) (BinTree.right v) = false :=
          fun _ => rfl
        simp_rw [treeAdjB_left_root, treeAdjB_left_left, hfalse, hd0, hdu, hdv]
        simp only [Bool.false_eq_true, ite_false, Finset.sum_const_zero, add_zero, decide_eq_true_eq]
        split_ifs with hu
        · subst hu; simp [BinTree.depth]
        · rfl
      simp_rw [h1, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
    have hright :
        (∑ u : BinTree n, ∑ v : BinTree (n + 1),
          (if treeAdjB (BinTree.right u) v = true then
            ψ (BinTree.right u).depth * ψ v.depth else 0)) =
          ψ 1 * ψ 0 +
            ∑ u : BinTree n, ∑ v : BinTree n,
              (if treeAdjB u v = true then ψ (u.depth + 1) * ψ (v.depth + 1) else 0) := by
      have h1 :
          ∀ u : BinTree n,
            (∑ v : BinTree (n + 1),
              (if treeAdjB (BinTree.right u) v = true then
                ψ (BinTree.right u).depth * ψ v.depth else 0)) =
              (if u = .root n then ψ 1 * ψ 0 else 0) +
                ∑ v : BinTree n,
                  (if treeAdjB u v = true then ψ (u.depth + 1) * ψ (v.depth + 1) else 0) := by
        intro u
        rw [sum_binTree_succ]
        have hd0 : (BinTree.root (n + 1)).depth = 0 := rfl
        have hdu : (BinTree.right u).depth = u.depth + 1 := rfl
        have hdv : ∀ v : BinTree n, (BinTree.right v).depth = v.depth + 1 := fun _ => rfl
        have hfalse : ∀ v : BinTree n, treeAdjB (BinTree.right u) (BinTree.left v) = false :=
          fun _ => rfl
        simp_rw [treeAdjB_right_root, treeAdjB_right_right, hfalse, hd0, hdu, hdv]
        simp only [Bool.false_eq_true, ite_false, Finset.sum_const_zero, add_zero,
          decide_eq_true_eq]
        split_ifs with hu
        · subst hu; simp [BinTree.depth]
        · rfl
      simp_rw [h1, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
    rw [hroot, hleft, hright, ih (fun d => ψ (d + 1))]
    have hshift :
        (2 * ∑ d ∈ range n, (2 : ℝ) ^ (d + 1) * ψ (d + 1) * ψ (d + 2)) +
          (2 * ∑ d ∈ range n, (2 : ℝ) ^ (d + 1) * ψ (d + 1) * ψ (d + 2)) =
          2 * ∑ d ∈ range n, (2 : ℝ) ^ (d + 2) * ψ (d + 1) * ψ (d + 2) := by
      rw [← mul_add, ← sum_add_distrib]
      congr 1
      refine sum_congr rfl (fun d _ => ?_)
      rw [pow_succ']
      ring
    rw [show (2 * ψ 0 * ψ 1 + (ψ 1 * ψ 0 + 2 * ∑ d ∈ range n, (2 : ℝ) ^ (d + 1) * ψ (d + 1) * ψ (d + 2)) +
        (ψ 1 * ψ 0 + 2 * ∑ d ∈ range n, (2 : ℝ) ^ (d + 1) * ψ (d + 1) * ψ (d + 2))) =
        4 * ψ 0 * ψ 1 +
          ((2 * ∑ d ∈ range n, (2 : ℝ) ^ (d + 1) * ψ (d + 1) * ψ (d + 2)) +
            (2 * ∑ d ∈ range n, (2 : ℝ) ^ (d + 1) * ψ (d + 1) * ψ (d + 2))) by ring]
    rw [hshift, sum_range_succ' (fun d => (2 : ℝ) ^ (d + 1) * ψ d * ψ (d + 1)) n]
    simp only [zero_add, pow_one]
    ring

/-! ### Core graph construction -/

private inductive VCore : Type
  | upper : BinTree 127 → VCore
  | leafO : Leaf 128 → VCore
  | triT : Leaf 128 → VCore
  | triL : Leaf 128 → VCore
  | triR : Leaf 128 → VCore
  | branchO : Leaf 128 → BinTree 126 → VCore
  | branchL : Leaf 128 → BinTree 126 → VCore
  | branchR : Leaf 128 → BinTree 126 → VCore
  deriving DecidableEq

private abbrev VCoreRepr : Type :=
  BinTree 127 ⊕
  Leaf 128 ⊕
  Leaf 128 ⊕
  Leaf 128 ⊕
  Leaf 128 ⊕
  (Leaf 128 × BinTree 126) ⊕
  (Leaf 128 × BinTree 126) ⊕
  (Leaf 128 × BinTree 126)

private def vCoreEquiv : VCore ≃ VCoreRepr where
  toFun
    | .upper u => Sum.inl u
    | .leafO k => Sum.inr (Sum.inl k)
    | .triT k => Sum.inr (Sum.inr (Sum.inl k))
    | .triL k => Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))
    | .triR k => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
    | .branchO k u => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, u))))))
    | .branchL k u => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, u)))))))
    | .branchR k u => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (k, u)))))))
  invFun
    | Sum.inl u => .upper u
    | Sum.inr (Sum.inl k) => .leafO k
    | Sum.inr (Sum.inr (Sum.inl k)) => .triT k
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) => .triL k
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))) => .triR k
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, u)))))) => .branchO k u
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, u))))))) => .branchL k u
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (k, u))))))) => .branchR k u
  left_inv v := by cases v <;> rfl
  right_inv x := by
    rcases x with u | k | k | k | k | ⟨k, u⟩ | ⟨k, u⟩ | ⟨k, u⟩ <;> rfl

private instance : Fintype VCore :=
  Fintype.ofEquiv VCoreRepr vCoreEquiv.symm

private lemma sum_vcore (g : VCore → ℝ) :
    (∑ v : VCore, g v) =
      (∑ u : BinTree 127, g (.upper u)) +
      (∑ k : Leaf 128, g (.leafO k)) +
      (∑ k : Leaf 128, g (.triT k)) +
      (∑ k : Leaf 128, g (.triL k)) +
      (∑ k : Leaf 128, g (.triR k)) +
      (∑ k : Leaf 128, ∑ u : BinTree 126, g (.branchO k u)) +
      (∑ k : Leaf 128, ∑ u : BinTree 126, g (.branchL k u)) +
      (∑ k : Leaf 128, ∑ u : BinTree 126, g (.branchR k u)) := by
  rw [Fintype.sum_equiv vCoreEquiv g
    (fun x => match x with
      | Sum.inl u => g (.upper u)
      | Sum.inr (Sum.inl k) => g (.leafO k)
      | Sum.inr (Sum.inr (Sum.inl k)) => g (.triT k)
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) => g (.triL k)
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))) => g (.triR k)
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, u)))))) => g (.branchO k u)
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, u))))))) => g (.branchL k u)
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (k, u))))))) => g (.branchR k u))]
  · simp [Fintype.sum_sum_type, Fintype.sum_prod_type, add_assoc]
  · intro v; cases v <;> rfl

private def coreDirB : VCore → VCore → Bool
  | .upper u, .upper v => treeAdjB u v
  | .upper u, .leafO k => decide (k.parent.toTree = u)
  | .leafO k1, .triT k2 => decide (k1 = k2)
  | .triT k1, .triL k2 => decide (k1 = k2)
  | .triT k1, .triR k2 => decide (k1 = k2)
  | .triL k1, .triR k2 => decide (k1 = k2)
  | .leafO k1, .branchO k2 u => decide (k1 = k2 ∧ u = .root 126)
  | .triL k1, .branchL k2 u => decide (k1 = k2 ∧ u = .root 126)
  | .triR k1, .branchR k2 u => decide (k1 = k2 ∧ u = .root 126)
  | .branchO k1 u, .branchO k2 v => decide (k1 = k2) && treeAdjB u v
  | .branchL k1 u, .branchL k2 v => decide (k1 = k2) && treeAdjB u v
  | .branchR k1 u, .branchR k2 v => decide (k1 = k2) && treeAdjB u v
  | _, _ => false

private def coreAdjB (u v : VCore) : Bool :=
  coreDirB u v || coreDirB v u

private lemma coreAdjB_symm (u v : VCore) : coreAdjB u v = coreAdjB v u :=
  Bool.or_comm _ _

private lemma coreAdjB_irrefl (u : VCore) : coreAdjB u u = false := by
  cases u with
  | upper u => simp [coreAdjB, coreDirB, treeAdjB_irrefl]
  | leafO k => simp [coreAdjB, coreDirB]
  | triT k => simp [coreAdjB, coreDirB]
  | triL k => simp [coreAdjB, coreDirB]
  | triR k => simp [coreAdjB, coreDirB]
  | branchO k u => simp [coreAdjB, coreDirB, treeAdjB_irrefl]
  | branchL k u => simp [coreAdjB, coreDirB, treeAdjB_irrefl]
  | branchR k u => simp [coreAdjB, coreDirB, treeAdjB_irrefl]

private def coreGraph : SimpleGraph VCore where
  Adj u v := coreAdjB u v = true
  symm := ⟨fun u v h => by rw [coreAdjB_symm]; exact h⟩
  loopless := ⟨fun u h => by rw [coreAdjB_irrefl] at h; exact Bool.false_ne_true h⟩

private instance : DecidableRel coreGraph.Adj := fun u v =>
  inferInstanceAs (Decidable (coreAdjB u v = true))

private def coreNbrs : VCore → Finset VCore
  | .upper u =>
    ((treeNbrs u).image .upper) ∪
      (match u.toLeaf? with
       | some l => {.leafO (.left l), .leafO (.right l)}
       | none => ∅)
  | .leafO k => {.upper k.parent.toTree, .triT k, .branchO k (.root 126)}
  | .triT k => {.leafO k, .triL k, .triR k}
  | .triL k => {.triT k, .triR k, .branchL k (.root 126)}
  | .triR k => {.triT k, .triL k, .branchR k (.root 126)}
  | .branchO k u =>
    (if u = .root 126 then {.leafO k} else ∅) ∪ (treeNbrs u).image (.branchO k)
  | .branchL k u =>
    (if u = .root 126 then {.triL k} else ∅) ∪ (treeNbrs u).image (.branchL k)
  | .branchR k u =>
    (if u = .root 126 then {.triR k} else ∅) ∪ (treeNbrs u).image (.branchR k)

private lemma decide_and_treeAdjB_symm {k1 k2 : Leaf 128} {u1 u2 : BinTree 126} :
    (decide (k1 = k2) && treeAdjB u1 u2 || decide (k2 = k1) && treeAdjB u2 u1) =
      (decide (k1 = k2) && treeAdjB u1 u2) := by
  by_cases hk : k1 = k2
  · subst hk; simp [treeAdjB_symm]
  · simp [hk, Ne.symm hk]

private lemma mem_coreNbrs_iff (u v : VCore) :
    v ∈ coreNbrs u ↔ coreGraph.Adj u v := by
  change v ∈ coreNbrs u ↔ coreAdjB u v = true
  cases u with
  | upper u =>
    cases v with
    | upper v =>
      have h1 : VCore.upper v ∉ (match u.toLeaf? with
          | some l => ({VCore.leafO (.left l), VCore.leafO (.right l)} : Finset VCore)
          | none => ∅) := by
        cases u.toLeaf? <;> simp
      simp only [coreNbrs, mem_union, h1, or_false, mem_image, coreAdjB, coreDirB,
        Bool.or_eq_true]
      constructor
      · rintro ⟨w, hw, hweq⟩
        cases VCore.upper.inj hweq
        left; exact (mem_treeNbrs_iff u v).1 hw
      · intro h
        refine ⟨v, (mem_treeNbrs_iff u v).2 ?_, rfl⟩
        rcases h with h | h
        · exact h
        · rw [treeAdjB_symm]; exact h
    | leafO k =>
      have h1 : VCore.leafO k ∉ ((treeNbrs u).image VCore.upper) := by simp
      simp only [coreNbrs, mem_union, h1, false_or, coreAdjB, coreDirB, Bool.or_false,
        decide_eq_true_eq]
      rw [leaf_parent_toTree_eq_iff u k]
      cases u.toLeaf? <;> simp
    | triT _ | triL _ | triR _ | branchO _ _ | branchL _ _ | branchR _ _ =>
      simp only [coreNbrs, mem_union, mem_image, coreAdjB, coreDirB, Bool.or_self]
      cases u.toLeaf? <;> simp
  | leafO k =>
    cases v with
    | upper u =>
      simp only [coreNbrs, mem_insert, mem_singleton, coreAdjB, coreDirB, Bool.false_or,
        decide_eq_true_eq]
      constructor
      · rintro (h | h | h)
        · exact (VCore.upper.inj h).symm
        · cases h
        · cases h
      · intro h; left; exact congrArg VCore.upper h.symm
    | triT k2 =>
      simp only [coreNbrs, mem_insert, mem_singleton, coreAdjB, coreDirB, Bool.or_false,
        decide_eq_true_eq]
      constructor
      · rintro (h | h | h)
        · cases h
        · exact (VCore.triT.inj h).symm
        · cases h
      · intro h; right; left; exact congrArg VCore.triT h.symm
    | branchO k2 u =>
      simp only [coreNbrs, mem_insert, mem_singleton, coreAdjB, coreDirB, Bool.or_false,
        decide_eq_true_eq]
      constructor
      · rintro (h | h | h)
        · cases h
        · cases h
        · rcases VCore.branchO.inj h with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, rfl⟩; right; right; rfl
    | _ => simp [coreNbrs, coreAdjB, coreDirB]
  | triT k =>
    cases v with
    | leafO k2 =>
      simp only [coreNbrs, mem_insert, mem_singleton, coreAdjB, coreDirB, Bool.false_or,
        decide_eq_true_eq]
      constructor
      · rintro (h | h | h)
        · exact VCore.leafO.inj h
        · cases h
        · cases h
      · intro h; left; exact congrArg VCore.leafO h
    | triL k2 =>
      simp only [coreNbrs, mem_insert, mem_singleton, coreAdjB, coreDirB, Bool.or_false,
        decide_eq_true_eq]
      constructor
      · rintro (h | h | h)
        · cases h
        · exact (VCore.triL.inj h).symm
        · cases h
      · intro h; right; left; exact congrArg VCore.triL h.symm
    | triR k2 =>
      simp only [coreNbrs, mem_insert, mem_singleton, coreAdjB, coreDirB, Bool.or_false,
        decide_eq_true_eq]
      constructor
      · rintro (h | h | h)
        · cases h
        · cases h
        · exact (VCore.triR.inj h).symm
      · intro h; right; right; exact congrArg VCore.triR h.symm
    | _ => simp [coreNbrs, coreAdjB, coreDirB]
  | triL k =>
    cases v with
    | triT k2 =>
      simp only [coreNbrs, mem_insert, mem_singleton, coreAdjB, coreDirB, Bool.false_or,
        decide_eq_true_eq]
      constructor
      · rintro (h | h | h)
        · exact VCore.triT.inj h
        · cases h
        · cases h
      · intro h; left; exact congrArg VCore.triT h
    | triR k2 =>
      simp only [coreNbrs, mem_insert, mem_singleton, coreAdjB, coreDirB, Bool.or_false,
        decide_eq_true_eq]
      constructor
      · rintro (h | h | h)
        · cases h
        · exact (VCore.triR.inj h).symm
        · cases h
      · intro h; right; left; exact congrArg VCore.triR h.symm
    | branchL k2 u =>
      simp only [coreNbrs, mem_insert, mem_singleton, coreAdjB, coreDirB, Bool.or_false,
        decide_eq_true_eq]
      constructor
      · rintro (h | h | h)
        · cases h
        · cases h
        · rcases VCore.branchL.inj h with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, rfl⟩; right; right; rfl
    | _ => simp [coreNbrs, coreAdjB, coreDirB]
  | triR k =>
    cases v with
    | triT k2 =>
      simp only [coreNbrs, mem_insert, mem_singleton, coreAdjB, coreDirB, Bool.false_or,
        decide_eq_true_eq]
      constructor
      · rintro (h | h | h)
        · exact VCore.triT.inj h
        · cases h
        · cases h
      · intro h; left; exact congrArg VCore.triT h
    | triL k2 =>
      simp only [coreNbrs, mem_insert, mem_singleton, coreAdjB, coreDirB, Bool.false_or,
        decide_eq_true_eq]
      constructor
      · rintro (h | h | h)
        · cases h
        · exact VCore.triL.inj h
        · cases h
      · intro h; right; left; exact congrArg VCore.triL h
    | branchR k2 u =>
      simp only [coreNbrs, mem_insert, mem_singleton, coreAdjB, coreDirB, Bool.or_false,
        decide_eq_true_eq]
      constructor
      · rintro (h | h | h)
        · cases h
        · cases h
        · rcases VCore.branchR.inj h with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, rfl⟩; right; right; rfl
    | _ => simp [coreNbrs, coreAdjB, coreDirB]
  | branchO k u =>
    cases v with
    | leafO k2 =>
      simp only [coreNbrs, mem_union, mem_image, coreAdjB, coreDirB, Bool.false_or,
        decide_eq_true_eq]
      by_cases hu : u = .root 126
      · subst hu
        simp only [ite_true, mem_singleton, and_true]
        constructor
        · rintro (h | ⟨w, _, hw⟩)
          · exact VCore.leafO.inj h
          · cases hw
        · intro h; left; exact congrArg VCore.leafO h
      · simp [hu]
    | branchO k2 v =>
      simp only [coreNbrs, mem_union, mem_image, coreAdjB, coreDirB, decide_and_treeAdjB_symm,
        Bool.and_eq_true, decide_eq_true_eq]
      have h1 : VCore.branchO k2 v ∉ (if u = .root 126 then ({VCore.leafO k} : Finset VCore) else ∅) := by
        split_ifs <;> simp
      simp only [h1, false_or]
      constructor
      · rintro ⟨w, hw, hweq⟩
        rcases VCore.branchO.inj hweq with ⟨rfl, rfl⟩
        exact ⟨rfl, (mem_treeNbrs_iff u w).1 hw⟩
      · rintro ⟨rfl, hw⟩
        exact ⟨v, (mem_treeNbrs_iff u v).2 hw, rfl⟩
    | _ =>
      simp only [coreNbrs, mem_union, mem_image, coreAdjB, coreDirB, Bool.or_false]
      split_ifs <;> simp
  | branchL k u =>
    cases v with
    | triL k2 =>
      simp only [coreNbrs, mem_union, mem_image, coreAdjB, coreDirB, Bool.false_or,
        decide_eq_true_eq]
      by_cases hu : u = .root 126
      · subst hu
        simp only [ite_true, mem_singleton, and_true]
        constructor
        · rintro (h | ⟨w, _, hw⟩)
          · exact VCore.triL.inj h
          · cases hw
        · intro h; left; exact congrArg VCore.triL h
      · simp [hu]
    | branchL k2 v =>
      simp only [coreNbrs, mem_union, mem_image, coreAdjB, coreDirB, decide_and_treeAdjB_symm,
        Bool.and_eq_true, decide_eq_true_eq]
      have h1 : VCore.branchL k2 v ∉ (if u = .root 126 then ({VCore.triL k} : Finset VCore) else ∅) := by
        split_ifs <;> simp
      simp only [h1, false_or]
      constructor
      · rintro ⟨w, hw, hweq⟩
        rcases VCore.branchL.inj hweq with ⟨rfl, rfl⟩
        exact ⟨rfl, (mem_treeNbrs_iff u w).1 hw⟩
      · rintro ⟨rfl, hw⟩
        exact ⟨v, (mem_treeNbrs_iff u v).2 hw, rfl⟩
    | _ =>
      simp only [coreNbrs, mem_union, mem_image, coreAdjB, coreDirB, Bool.or_false]
      split_ifs <;> simp
  | branchR k u =>
    cases v with
    | triR k2 =>
      simp only [coreNbrs, mem_union, mem_image, coreAdjB, coreDirB, Bool.false_or,
        decide_eq_true_eq]
      by_cases hu : u = .root 126
      · subst hu
        simp only [ite_true, mem_singleton, and_true]
        constructor
        · rintro (h | ⟨w, _, hw⟩)
          · exact VCore.triR.inj h
          · cases hw
        · intro h; left; exact congrArg VCore.triR h
      · simp [hu]
    | branchR k2 v =>
      simp only [coreNbrs, mem_union, mem_image, coreAdjB, coreDirB, decide_and_treeAdjB_symm,
        Bool.and_eq_true, decide_eq_true_eq]
      have h1 : VCore.branchR k2 v ∉ (if u = .root 126 then ({VCore.triR k} : Finset VCore) else ∅) := by
        split_ifs <;> simp
      simp only [h1, false_or]
      constructor
      · rintro ⟨w, hw, hweq⟩
        rcases VCore.branchR.inj hweq with ⟨rfl, rfl⟩
        exact ⟨rfl, (mem_treeNbrs_iff u w).1 hw⟩
      · rintro ⟨rfl, hw⟩
        exact ⟨v, (mem_treeNbrs_iff u v).2 hw, rfl⟩
    | _ =>
      simp only [coreNbrs, mem_union, mem_image, coreAdjB, coreDirB, Bool.or_false]
      split_ifs <;> simp

private lemma coreGraph_degree_le (v : VCore) : coreGraph.degree v ≤ 3 := by
  have hnf : coreGraph.neighborFinset v = coreNbrs v := by
    ext w
    rw [SimpleGraph.mem_neighborFinset, mem_coreNbrs_iff]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf]
  cases v with
  | upper u =>
    unfold coreNbrs
    refine le_trans (card_union_le _ _) ?_
    refine le_trans (Nat.add_le_add_right card_image_le _) ?_
    cases h : u.toLeaf? with
    | none =>
      dsimp only
      rw [card_empty, add_zero]
      exact card_treeNbrs_le u
    | some l =>
      dsimp only
      have hl : (treeNbrs u).card ≤ 1 := card_treeNbrs_leaf_le u (by simp [h])
      have h2 : ({VCore.leafO (.left l), VCore.leafO (.right l)} : Finset VCore).card ≤ 2 :=
        le_trans (card_insert_le _ _) (by simp)
      omega
  | leafO k =>
    unfold coreNbrs
    exact le_trans (card_insert_le _ _) (Nat.succ_le_succ (le_trans (card_insert_le _ _) (by simp)))
  | triT k =>
    unfold coreNbrs
    exact le_trans (card_insert_le _ _) (Nat.succ_le_succ (le_trans (card_insert_le _ _) (by simp)))
  | triL k =>
    unfold coreNbrs
    exact le_trans (card_insert_le _ _) (Nat.succ_le_succ (le_trans (card_insert_le _ _) (by simp)))
  | triR k =>
    unfold coreNbrs
    exact le_trans (card_insert_le _ _) (Nat.succ_le_succ (le_trans (card_insert_le _ _) (by simp)))
  | branchO k u =>
    unfold coreNbrs
    refine le_trans (card_union_le _ _) ?_
    refine le_trans (Nat.add_le_add_left card_image_le _) ?_
    by_cases hu : u = .root 126
    · subst hu
      have hr := card_treeNbrs_root_le (n := 126)
      simp only [ite_true, card_singleton]
      omega
    · simp only [hu, ite_false, card_empty, zero_add]
      exact card_treeNbrs_le u
  | branchL k u =>
    unfold coreNbrs
    refine le_trans (card_union_le _ _) ?_
    refine le_trans (Nat.add_le_add_left card_image_le _) ?_
    by_cases hu : u = .root 126
    · subst hu
      have hr := card_treeNbrs_root_le (n := 126)
      simp only [ite_true, card_singleton]
      omega
    · simp only [hu, ite_false, card_empty, zero_add]
      exact card_treeNbrs_le u
  | branchR k u =>
    unfold coreNbrs
    refine le_trans (card_union_le _ _) ?_
    refine le_trans (Nat.add_le_add_left card_image_le _) ?_
    by_cases hu : u = .root 126
    · subst hu
      have hr := card_treeNbrs_root_le (n := 126)
      simp only [ite_true, card_singleton]
      omega
    · simp only [hu, ite_false, card_empty, zero_add]
      exact card_treeNbrs_le u

/-! ### 3-regular completion on `VCore × Fin 4` -/

private def reg4AdjB (r : ℕ) (i j : Fin 4) : Bool :=
  if r = 0 then false
  else if r = 1 then (i.val / 2 == j.val / 2) && (i != j)
  else if r = 2 then ((i.val + 1) % 4 == j.val) || ((j.val + 1) % 4 == i.val)
  else i != j

private lemma reg4AdjB_symm (r : ℕ) (i j : Fin 4) : reg4AdjB r i j = reg4AdjB r j i := by
  unfold reg4AdjB
  split_ifs
  · rfl
  · fin_cases i <;> fin_cases j <;> decide
  · fin_cases i <;> fin_cases j <;> decide
  · fin_cases i <;> fin_cases j <;> decide

private lemma reg4AdjB_irrefl (r : ℕ) (i : Fin 4) : reg4AdjB r i i = false := by
  unfold reg4AdjB
  split_ifs
  · rfl
  · fin_cases i <;> decide
  · fin_cases i <;> decide
  · fin_cases i <;> decide

private def reg4Graph (r : ℕ) : SimpleGraph (Fin 4) where
  Adj i j := reg4AdjB r i j = true
  symm := ⟨fun i j h => by rw [reg4AdjB_symm]; exact h⟩
  loopless := ⟨fun i h => by rw [reg4AdjB_irrefl] at h; exact Bool.false_ne_true h⟩

private instance (r : ℕ) : DecidableRel (reg4Graph r).Adj := fun i j =>
  inferInstanceAs (Decidable (reg4AdjB r i j = true))

private def reg4Nbrs (r : ℕ) (i : Fin 4) : Finset (Fin 4) :=
  Finset.univ.filter (fun j => reg4AdjB r i j = true)

private lemma reg4Graph_degree {r : ℕ} (hr : r ≤ 3) (i : Fin 4) :
    (reg4Graph r).degree i = r := by
  have hdeg : (reg4Graph r).degree i = (reg4Nbrs r i).card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext j
    simp only [SimpleGraph.mem_neighborFinset, reg4Nbrs, mem_filter, mem_univ, true_and]
    rfl
  rw [hdeg]
  rcases Nat.le_succ_iff.1 hr with hr2 | rfl
  · rcases Nat.le_succ_iff.1 hr2 with hr1 | rfl
    · rcases Nat.le_succ_iff.1 hr1 with hr0 | rfl
      · obtain rfl : r = 0 := Nat.le_zero.1 hr0
        fin_cases i <;> decide
      · fin_cases i <;> decide
    · fin_cases i <;> decide
  · fin_cases i <;> decide

private abbrev VFull : Type := VCore × Fin 4

private def fullAdjB (p q : VFull) : Bool :=
  (decide (p.2 = q.2) && coreAdjB p.1 q.1) ||
  (decide (p.1 = q.1) && reg4AdjB (3 - coreGraph.degree p.1) p.2 q.2)

private lemma fullAdjB_symm (p q : VFull) : fullAdjB p q = fullAdjB q p := by
  rcases p with ⟨u, i⟩
  rcases q with ⟨v, j⟩
  simp only [fullAdjB]
  congr 1
  · simp [eq_comm, coreAdjB_symm]
  · by_cases huv : u = v
    · subst huv; simp [reg4AdjB_symm]
    · simp [huv, ne_comm]

private lemma fullAdjB_irrefl (p : VFull) : fullAdjB p p = false := by
  simp [fullAdjB, coreAdjB_irrefl, reg4AdjB_irrefl]

private def fullGraph : SimpleGraph VFull where
  Adj p q := fullAdjB p q = true
  symm := ⟨fun p q h => by rw [fullAdjB_symm]; exact h⟩
  loopless := ⟨fun p h => by rw [fullAdjB_irrefl] at h; exact Bool.false_ne_true h⟩

private instance : DecidableRel fullGraph.Adj := fun p q =>
  inferInstanceAs (Decidable (fullAdjB p q = true))

private def fullNbrs (u : VCore) (i : Fin 4) : Finset VFull :=
  (coreNbrs u).image (fun v => (v, i)) ∪
    (reg4Nbrs (3 - coreGraph.degree u) i).image (fun j => (u, j))

private lemma fullGraph_neighborFinset (u : VCore) (i : Fin 4) :
    fullGraph.neighborFinset (u, i) = fullNbrs u i := by
  ext ⟨v, j⟩
  simp only [SimpleGraph.mem_neighborFinset, fullNbrs, mem_union, mem_image]
  change fullAdjB (u, i) (v, j) = true ↔ _
  simp only [fullAdjB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro (⟨rfl, huv⟩ | ⟨rfl, hij⟩)
    · left; exact ⟨v, (mem_coreNbrs_iff u v).2 huv, rfl⟩
    · right; exact ⟨j, by simp [reg4Nbrs, hij], rfl⟩
  · rintro (⟨w, hw, hweq⟩ | ⟨j', hj', hjeq⟩)
    · rcases Prod.ext_iff.1 hweq with ⟨rfl, rfl⟩
      left; exact ⟨rfl, (mem_coreNbrs_iff u w).1 hw⟩
    · rcases Prod.ext_iff.1 hjeq with ⟨rfl, rfl⟩
      right
      simp only [reg4Nbrs, mem_filter, mem_univ, true_and] at hj'
      exact ⟨rfl, hj'⟩

private lemma fullGraph_regular : fullGraph.IsRegularOfDegree 3 := by
  intro ⟨u, i⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, fullGraph_neighborFinset, fullNbrs]
  have hdisj :
      Disjoint ((coreNbrs u).image (fun v => (v, i)))
        ((reg4Nbrs (3 - coreGraph.degree u) i).image (fun j => (u, j))) := by
    rw [Finset.disjoint_left]
    rintro ⟨v, j⟩ h1 h2
    simp only [mem_image] at h1 h2
    rcases h1 with ⟨w, hw, hweq⟩
    rcases h2 with ⟨j', _, hjeq⟩
    rcases Prod.ext_iff.1 hweq with ⟨rfl, rfl⟩
    have hu : w = u := (Prod.ext_iff.1 hjeq).1.symm
    rw [hu] at hw
    have hadj := (mem_coreNbrs_iff u u).1 hw
    exact coreGraph.loopless.irrefl u hadj
  have hc1 : ((coreNbrs u).image (fun v => (v, i))).card = coreGraph.degree u := by
    rw [card_image_of_injective _ (fun a b h => (Prod.ext_iff.1 h).1)]
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact congrArg Finset.card (Finset.ext fun w => by rw [SimpleGraph.mem_neighborFinset, mem_coreNbrs_iff])
  have hc2 :
      ((reg4Nbrs (3 - coreGraph.degree u) i).image (fun j => (u, j))).card =
        3 - coreGraph.degree u := by
    rw [card_image_of_injective _ (fun a b h => (Prod.ext_iff.1 h).2)]
    have hr := reg4Graph_degree (Nat.sub_le 3 (coreGraph.degree u)) i
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hr
    convert hr using 2
    ext j
    simp only [SimpleGraph.mem_neighborFinset, reg4Nbrs, mem_filter, mem_univ, true_and]
    rfl
  rw [card_union_of_disjoint hdisj, hc1, hc2]
  have hdeg := coreGraph_degree_le u
  omega

/-! ### Vertex switching -/

private def treeSwitch : {n : ℕ} → (BinTree n → BinTree n → ℤ) → ℤ → BinTree n → ℤ
  | 0, _, rootSign, _ => rootSign
  | n + 1, _, rootSign, .root _ => rootSign
  | n + 1, base, rootSign, .left u =>
    let rs := rootSign * base (.root (n + 1)) (.left (.root n))
    treeSwitch (fun a b => base (.left a) (.left b)) rs u
  | n + 1, base, rootSign, .right u =>
    let rs := rootSign * base (.root (n + 1)) (.right (.root n))
    treeSwitch (fun a b => base (.right a) (.right b)) rs u

private lemma treeSwitch_root :
    {n : ℕ} → (base : BinTree n → BinTree n → ℤ) → (rs : ℤ) →
      treeSwitch base rs (.root n) = rs
  | 0, _, _ => rfl
  | _ + 1, _, _ => rfl

private lemma treeSwitch_sq :
    {n : ℕ} → (base : BinTree n → BinTree n → ℤ) →
      (hbase : ∀ u v, treeAdjB u v = true → base u v * base u v = 1) →
      (rs : ℤ) → (hrs : rs * rs = 1) →
      (u : BinTree n) → treeSwitch base rs u * treeSwitch base rs u = 1
  | 0, _, _, _, hrs, .root 0 => hrs
  | _ + 1, _, _, _, hrs, .root _ => hrs
  | n + 1, base, hbase, rs, hrs, .left u => by
    refine treeSwitch_sq (fun a b => base (.left a) (.left b))
      (fun a b hab => hbase (.left a) (.left b) (by simpa [treeAdjB_left_left] using hab))
      (rs * base (.root (n + 1)) (.left (.root n))) ?_ u
    have he : treeAdjB (.root (n + 1)) (.left (.root n)) = true := by simp [treeAdjB]
    have h1 := hbase _ _ he
    calc
      (rs * base (.root (n + 1)) (.left (.root n))) *
          (rs * base (.root (n + 1)) (.left (.root n)))
          = (rs * rs) * (base (.root (n + 1)) (.left (.root n)) *
              base (.root (n + 1)) (.left (.root n))) := by ring
      _ = 1 * 1 := by rw [hrs, h1]
      _ = 1 := by ring
  | n + 1, base, hbase, rs, hrs, .right u => by
    refine treeSwitch_sq (fun a b => base (.right a) (.right b))
      (fun a b hab => hbase (.right a) (.right b) (by simpa [treeAdjB_right_right] using hab))
      (rs * base (.root (n + 1)) (.right (.root n))) ?_ u
    have he : treeAdjB (.root (n + 1)) (.right (.root n)) = true := by simp [treeAdjB]
    have h1 := hbase _ _ he
    calc
      (rs * base (.root (n + 1)) (.right (.root n))) *
          (rs * base (.root (n + 1)) (.right (.root n)))
          = (rs * rs) * (base (.root (n + 1)) (.right (.root n)) *
              base (.root (n + 1)) (.right (.root n))) := by ring
      _ = 1 * 1 := by rw [hrs, h1]
      _ = 1 := by ring

private lemma treeSwitch_edge :
    {n : ℕ} → (base : BinTree n → BinTree n → ℤ) →
      (hsymm : ∀ u v, base u v = base v u) →
      (hunit : ∀ u v, treeAdjB u v = true → base u v * base u v = 1) →
      (rs : ℤ) → (hrs : rs * rs = 1) →
      (u v : BinTree n) → treeAdjB u v = true →
      treeSwitch base rs u * base u v * treeSwitch base rs v = 1
  | 0, _, _, _, _, _, .root 0, .root 0, h => by simp [treeAdjB] at h
  | n + 1, base, hsymm, hunit, rs, hrs, .root _, .left v, h => by
    rw [treeAdjB_root_left, decide_eq_true_eq] at h
    subst h
    simp only [treeSwitch]
    rw [treeSwitch_root]
    have he : treeAdjB (.root (n + 1)) (.left (.root n)) = true := by simp [treeAdjB]
    have hb := hunit _ _ he
    calc
      rs * base (.root (n + 1)) (.left (.root n)) *
          (rs * base (.root (n + 1)) (.left (.root n)))
          = (rs * rs) * (base (.root (n + 1)) (.left (.root n)) *
              base (.root (n + 1)) (.left (.root n))) := by ring
      _ = 1 := by rw [hrs, hb]; ring
  | n + 1, base, hsymm, hunit, rs, hrs, .root _, .right v, h => by
    rw [treeAdjB_root_right, decide_eq_true_eq] at h
    subst h
    simp only [treeSwitch]
    rw [treeSwitch_root]
    have he : treeAdjB (.root (n + 1)) (.right (.root n)) = true := by simp [treeAdjB]
    have hb := hunit _ _ he
    calc
      rs * base (.root (n + 1)) (.right (.root n)) *
          (rs * base (.root (n + 1)) (.right (.root n)))
          = (rs * rs) * (base (.root (n + 1)) (.right (.root n)) *
              base (.root (n + 1)) (.right (.root n))) := by ring
      _ = 1 := by rw [hrs, hb]; ring
  | n + 1, base, hsymm, hunit, rs, hrs, .left u, .root _, h => by
    rw [treeAdjB_left_root, decide_eq_true_eq] at h
    subst h
    simp only [treeSwitch]
    rw [treeSwitch_root, hsymm (.left (.root n)) (.root (n + 1))]
    have he : treeAdjB (.root (n + 1)) (.left (.root n)) = true := by simp [treeAdjB]
    have hb := hunit _ _ he
    calc
      (rs * base (.root (n + 1)) (.left (.root n))) *
          base (.root (n + 1)) (.left (.root n)) * rs
          = (rs * rs) * (base (.root (n + 1)) (.left (.root n)) *
              base (.root (n + 1)) (.left (.root n))) := by ring
      _ = 1 := by rw [hrs, hb]; ring
  | n + 1, base, hsymm, hunit, rs, hrs, .right u, .root _, h => by
    rw [treeAdjB_right_root, decide_eq_true_eq] at h
    subst h
    simp only [treeSwitch]
    rw [treeSwitch_root, hsymm (.right (.root n)) (.root (n + 1))]
    have he : treeAdjB (.root (n + 1)) (.right (.root n)) = true := by simp [treeAdjB]
    have hb := hunit _ _ he
    calc
      (rs * base (.root (n + 1)) (.right (.root n))) *
          base (.root (n + 1)) (.right (.root n)) * rs
          = (rs * rs) * (base (.root (n + 1)) (.right (.root n)) *
              base (.root (n + 1)) (.right (.root n))) := by ring
      _ = 1 := by rw [hrs, hb]; ring
  | n + 1, base, hsymm, hunit, rs, hrs, .left u, .left v, h => by
    rw [treeAdjB_left_left] at h
    refine treeSwitch_edge (fun a b => base (.left a) (.left b))
      (fun a b => hsymm _ _)
      (fun a b hab => hunit (.left a) (.left b) (by simpa [treeAdjB_left_left] using hab))
      (rs * base (.root (n + 1)) (.left (.root n))) ?_ u v h
    have he : treeAdjB (.root (n + 1)) (.left (.root n)) = true := by simp [treeAdjB]
    have hb := hunit _ _ he
    calc
      (rs * base (.root (n + 1)) (.left (.root n))) *
          (rs * base (.root (n + 1)) (.left (.root n)))
          = (rs * rs) * (base (.root (n + 1)) (.left (.root n)) *
              base (.root (n + 1)) (.left (.root n))) := by ring
      _ = 1 := by rw [hrs, hb]; ring
  | n + 1, base, hsymm, hunit, rs, hrs, .right u, .right v, h => by
    rw [treeAdjB_right_right] at h
    refine treeSwitch_edge (fun a b => base (.right a) (.right b))
      (fun a b => hsymm _ _)
      (fun a b hab => hunit (.right a) (.right b) (by simpa [treeAdjB_right_right] using hab))
      (rs * base (.root (n + 1)) (.right (.root n))) ?_ u v h
    have he : treeAdjB (.root (n + 1)) (.right (.root n)) = true := by simp [treeAdjB]
    have hb := hunit _ _ he
    calc
      (rs * base (.root (n + 1)) (.right (.root n))) *
          (rs * base (.root (n + 1)) (.right (.root n)))
          = (rs * rs) * (base (.root (n + 1)) (.right (.root n)) *
              base (.root (n + 1)) (.right (.root n))) := by ring
      _ = 1 := by rw [hrs, hb]; ring
  | _ + 1, _, _, _, _, _, .root _, .root _, h => by simp [treeAdjB] at h
  | _ + 1, _, _, _, _, _, .left _, .right _, h => by simp [treeAdjB] at h
  | _ + 1, _, _, _, _, _, .right _, .left _, h => by simp [treeAdjB] at h

private def switchUpper (s : VCore → VCore → ℤ) (u : BinTree 127) : ℤ :=
  treeSwitch (fun a b => s (.upper a) (.upper b)) 1 u

private def switchO (s : VCore → VCore → ℤ) (k : Leaf 128) : ℤ :=
  switchUpper s k.parent.toTree * s (.upper k.parent.toTree) (.leafO k)

private def switchT (s : VCore → VCore → ℤ) (k : Leaf 128) : ℤ :=
  switchO s k * s (.leafO k) (.triT k)

private def switchL (s : VCore → VCore → ℤ) (k : Leaf 128) : ℤ :=
  switchT s k * s (.triT k) (.triL k)

private def switchR (s : VCore → VCore → ℤ) (k : Leaf 128) : ℤ :=
  switchT s k * s (.triT k) (.triR k)

private def coreSwitch (s : VCore → VCore → ℤ) : VCore → ℤ
  | .upper u => switchUpper s u
  | .leafO k => switchO s k
  | .triT k => switchT s k
  | .triL k => switchL s k
  | .triR k => switchR s k
  | .branchO k u =>
    treeSwitch (fun a b => s (.branchO k a) (.branchO k b))
      (switchO s k * s (.leafO k) (.branchO k (.root 126))) u
  | .branchL k u =>
    treeSwitch (fun a b => s (.branchL k a) (.branchL k b))
      (switchL s k * s (.triL k) (.branchL k (.root 126))) u
  | .branchR k u =>
    treeSwitch (fun a b => s (.branchR k a) (.branchR k b))
      (switchR s k * s (.triR k) (.branchR k (.root 126))) u

private def triFlux (s : VCore → VCore → ℤ) (k : Leaf 128) : ℤ :=
  s (.triT k) (.triL k) * s (.triL k) (.triR k) * s (.triR k) (.triT k)

private def canonSign (τ : Leaf 128 → ℤ) : VCore → VCore → ℤ
  | .triL k1, .triR k2 => if k1 = k2 then τ k1 else 1
  | .triR k1, .triL k2 => if k1 = k2 then τ k1 else 1
  | _, _ => 1

private lemma coreSwitch_sq (s : VCore → VCore → ℤ)
    (hs : OMA.S_mo_193658.IsSigning s) (v : VCore) :
    coreSwitch s v * coreSwitch s v = 1 := by
  have hsq : ∀ a b, s a b * s a b = 1 := fun a b => by
    rcases (hs a b).2 with h | h <;> simp [h]
  have hUp : ∀ u, switchUpper s u * switchUpper s u = 1 := fun u =>
    treeSwitch_sq (fun a b => s (.upper a) (.upper b)) (fun a b _ => hsq _ _) 1 rfl u
  have hO : ∀ k, switchO s k * switchO s k = 1 := fun k => by
    unfold switchO
    calc
      (switchUpper s k.parent.toTree * s (.upper k.parent.toTree) (.leafO k)) *
          (switchUpper s k.parent.toTree * s (.upper k.parent.toTree) (.leafO k))
          = (switchUpper s k.parent.toTree * switchUpper s k.parent.toTree) *
              (s (.upper k.parent.toTree) (.leafO k) * s (.upper k.parent.toTree) (.leafO k)) := by ring
      _ = 1 := by rw [hUp, hsq]; ring
  have hT : ∀ k, switchT s k * switchT s k = 1 := fun k => by
    unfold switchT
    calc
      (switchO s k * s (.leafO k) (.triT k)) * (switchO s k * s (.leafO k) (.triT k))
          = (switchO s k * switchO s k) * (s (.leafO k) (.triT k) * s (.leafO k) (.triT k)) := by ring
      _ = 1 := by rw [hO, hsq]; ring
  have hL : ∀ k, switchL s k * switchL s k = 1 := fun k => by
    unfold switchL
    calc
      (switchT s k * s (.triT k) (.triL k)) * (switchT s k * s (.triT k) (.triL k))
          = (switchT s k * switchT s k) * (s (.triT k) (.triL k) * s (.triT k) (.triL k)) := by ring
      _ = 1 := by rw [hT, hsq]; ring
  have hR : ∀ k, switchR s k * switchR s k = 1 := fun k => by
    unfold switchR
    calc
      (switchT s k * s (.triT k) (.triR k)) * (switchT s k * s (.triT k) (.triR k))
          = (switchT s k * switchT s k) * (s (.triT k) (.triR k) * s (.triT k) (.triR k)) := by ring
      _ = 1 := by rw [hT, hsq]; ring
  cases v with
  | upper u => exact hUp u
  | leafO k => exact hO k
  | triT k => exact hT k
  | triL k => exact hL k
  | triR k => exact hR k
  | branchO k u =>
    refine treeSwitch_sq _ (fun a b _ => hsq _ _) _ ?_ u
    calc
      (switchO s k * s (.leafO k) (.branchO k (.root 126))) *
          (switchO s k * s (.leafO k) (.branchO k (.root 126)))
          = (switchO s k * switchO s k) *
              (s (.leafO k) (.branchO k (.root 126)) * s (.leafO k) (.branchO k (.root 126))) := by ring
      _ = 1 := by rw [hO, hsq]; ring
  | branchL k u =>
    refine treeSwitch_sq _ (fun a b _ => hsq _ _) _ ?_ u
    calc
      (switchL s k * s (.triL k) (.branchL k (.root 126))) *
          (switchL s k * s (.triL k) (.branchL k (.root 126)))
          = (switchL s k * switchL s k) *
              (s (.triL k) (.branchL k (.root 126)) * s (.triL k) (.branchL k (.root 126))) := by ring
      _ = 1 := by rw [hL, hsq]; ring
  | branchR k u =>
    refine treeSwitch_sq _ (fun a b _ => hsq _ _) _ ?_ u
    calc
      (switchR s k * s (.triR k) (.branchR k (.root 126))) *
          (switchR s k * s (.triR k) (.branchR k (.root 126)))
          = (switchR s k * switchR s k) *
              (s (.triR k) (.branchR k (.root 126)) * s (.triR k) (.branchR k (.root 126))) := by ring
      _ = 1 := by rw [hR, hsq]; ring

private lemma coreSwitch_edge (s : VCore → VCore → ℤ)
    (hs : OMA.S_mo_193658.IsSigning s) {u v : VCore} (huv : coreGraph.Adj u v) :
    coreSwitch s u * s u v * coreSwitch s v = canonSign (triFlux s) u v := by
  have hsymm : ∀ a b, s a b = s b a := fun a b => (hs a b).1
  have hsq : ∀ a b, s a b * s a b = 1 := fun a b => by
    rcases (hs a b).2 with h | h <;> simp [h]
  have hUp : ∀ a, switchUpper s a * switchUpper s a = 1 := fun a =>
    coreSwitch_sq s hs (.upper a)
  have hO : ∀ k, switchO s k * switchO s k = 1 := fun k =>
    coreSwitch_sq s hs (.leafO k)
  have hT : ∀ k, switchT s k * switchT s k = 1 := fun k =>
    coreSwitch_sq s hs (.triT k)
  have hL : ∀ k, switchL s k * switchL s k = 1 := fun k =>
    coreSwitch_sq s hs (.triL k)
  have hR : ∀ k, switchR s k * switchR s k = 1 := fun k =>
    coreSwitch_sq s hs (.triR k)
  change coreAdjB u v = true at huv
  cases u with
  | upper u0 =>
    cases v with
    | upper v0 =>
      simp only [coreAdjB, coreDirB] at huv
      rw [Bool.or_eq_true] at huv
      have huv' : treeAdjB u0 v0 = true := by
        rcases huv with h | h
        · exact h
        · rw [treeAdjB_symm]; exact h
      exact treeSwitch_edge (fun a b => s (.upper a) (.upper b))
        (fun a b => hsymm _ _) (fun a b _ => hsq _ _) 1 rfl u0 v0 huv'
    | leafO k =>
      simp only [coreAdjB, coreDirB, Bool.or_false, decide_eq_true_eq] at huv
      subst huv
      simp only [coreSwitch, switchO, canonSign]
      calc
        switchUpper s k.parent.toTree * s (.upper k.parent.toTree) (.leafO k) *
            (switchUpper s k.parent.toTree * s (.upper k.parent.toTree) (.leafO k))
            = (switchUpper s k.parent.toTree * switchUpper s k.parent.toTree) *
                (s (.upper k.parent.toTree) (.leafO k) * s (.upper k.parent.toTree) (.leafO k)) := by ring
        _ = 1 := by rw [hUp, hsq]; ring
    | triT _ | triL _ | triR _ | branchO _ _ | branchL _ _ | branchR _ _ =>
      simp [coreAdjB, coreDirB] at huv
  | leafO k1 =>
    cases v with
    | upper v0 =>
      simp only [coreAdjB, coreDirB, Bool.false_or, decide_eq_true_eq] at huv
      subst huv
      simp only [coreSwitch, switchO, canonSign]
      rw [hsymm (.leafO k1) (.upper k1.parent.toTree)]
      calc
        switchUpper s k1.parent.toTree * s (.upper k1.parent.toTree) (.leafO k1) *
            s (.upper k1.parent.toTree) (.leafO k1) * switchUpper s k1.parent.toTree
            = (switchUpper s k1.parent.toTree * switchUpper s k1.parent.toTree) *
                (s (.upper k1.parent.toTree) (.leafO k1) * s (.upper k1.parent.toTree) (.leafO k1)) := by ring
        _ = 1 := by rw [hUp, hsq]; ring
    | triT k2 =>
      simp only [coreAdjB, coreDirB, Bool.or_false, decide_eq_true_eq] at huv
      subst huv
      simp only [coreSwitch, switchT, canonSign]
      calc
        switchO s k1 * s (.leafO k1) (.triT k1) * (switchO s k1 * s (.leafO k1) (.triT k1))
            = (switchO s k1 * switchO s k1) *
                (s (.leafO k1) (.triT k1) * s (.leafO k1) (.triT k1)) := by ring
        _ = 1 := by rw [hO, hsq]; ring
    | branchO k2 v0 =>
      simp only [coreAdjB, coreDirB, Bool.or_false, decide_eq_true_eq] at huv
      rcases huv with ⟨rfl, rfl⟩
      simp only [coreSwitch, treeSwitch_root, canonSign]
      calc
        switchO s k1 * s (.leafO k1) (.branchO k1 (.root 126)) *
            (switchO s k1 * s (.leafO k1) (.branchO k1 (.root 126)))
            = (switchO s k1 * switchO s k1) *
                (s (.leafO k1) (.branchO k1 (.root 126)) *
                  s (.leafO k1) (.branchO k1 (.root 126))) := by ring
        _ = 1 := by rw [hO, hsq]; ring
    | leafO _ | triL _ | triR _ | branchL _ _ | branchR _ _ =>
      simp [coreAdjB, coreDirB] at huv
  | triT k1 =>
    cases v with
    | leafO k2 =>
      simp only [coreAdjB, coreDirB, Bool.false_or, decide_eq_true_eq] at huv
      subst huv
      simp only [coreSwitch, switchT, canonSign]
      rw [hsymm (.triT k2) (.leafO k2)]
      calc
        switchO s k2 * s (.leafO k2) (.triT k2) * s (.leafO k2) (.triT k2) * switchO s k2
            = (switchO s k2 * switchO s k2) *
                (s (.leafO k2) (.triT k2) * s (.leafO k2) (.triT k2)) := by ring
        _ = 1 := by rw [hO, hsq]; ring
    | triL k2 =>
      simp only [coreAdjB, coreDirB, Bool.or_false, decide_eq_true_eq] at huv
      subst huv
      simp only [coreSwitch, switchL, canonSign]
      calc
        switchT s k1 * s (.triT k1) (.triL k1) * (switchT s k1 * s (.triT k1) (.triL k1))
            = (switchT s k1 * switchT s k1) *
                (s (.triT k1) (.triL k1) * s (.triT k1) (.triL k1)) := by ring
        _ = 1 := by rw [hT, hsq]; ring
    | triR k2 =>
      simp only [coreAdjB, coreDirB, Bool.or_false, decide_eq_true_eq] at huv
      subst huv
      simp only [coreSwitch, switchR, canonSign]
      calc
        switchT s k1 * s (.triT k1) (.triR k1) * (switchT s k1 * s (.triT k1) (.triR k1))
            = (switchT s k1 * switchT s k1) *
                (s (.triT k1) (.triR k1) * s (.triT k1) (.triR k1)) := by ring
        _ = 1 := by rw [hT, hsq]; ring
    | upper _ | triT _ | branchO _ _ | branchL _ _ | branchR _ _ =>
      simp [coreAdjB, coreDirB] at huv
  | triL k1 =>
    cases v with
    | triT k2 =>
      simp only [coreAdjB, coreDirB, Bool.false_or, decide_eq_true_eq] at huv
      subst huv
      simp only [coreSwitch, switchL, canonSign]
      rw [hsymm (.triL k2) (.triT k2)]
      calc
        switchT s k2 * s (.triT k2) (.triL k2) * s (.triT k2) (.triL k2) * switchT s k2
            = (switchT s k2 * switchT s k2) *
                (s (.triT k2) (.triL k2) * s (.triT k2) (.triL k2)) := by ring
        _ = 1 := by rw [hT, hsq]; ring
    | triR k2 =>
      simp only [coreAdjB, coreDirB, Bool.or_false, decide_eq_true_eq] at huv
      subst huv
      simp only [coreSwitch, switchL, switchR, canonSign, ite_true, triFlux]
      rw [hsymm (.triT k1) (.triR k1)]
      calc
        switchT s k1 * s (.triT k1) (.triL k1) * s (.triL k1) (.triR k1) *
            (switchT s k1 * s (.triR k1) (.triT k1))
            = (switchT s k1 * switchT s k1) *
                (s (.triT k1) (.triL k1) * s (.triL k1) (.triR k1) * s (.triR k1) (.triT k1)) := by ring
        _ = s (.triT k1) (.triL k1) * s (.triL k1) (.triR k1) * s (.triR k1) (.triT k1) := by
          rw [hT, one_mul]
    | branchL k2 v0 =>
      simp only [coreAdjB, coreDirB, Bool.or_false, decide_eq_true_eq] at huv
      rcases huv with ⟨rfl, rfl⟩
      simp only [coreSwitch, treeSwitch_root, canonSign]
      calc
        switchL s k1 * s (.triL k1) (.branchL k1 (.root 126)) *
            (switchL s k1 * s (.triL k1) (.branchL k1 (.root 126)))
            = (switchL s k1 * switchL s k1) *
                (s (.triL k1) (.branchL k1 (.root 126)) *
                  s (.triL k1) (.branchL k1 (.root 126))) := by ring
        _ = 1 := by rw [hL, hsq]; ring
    | upper _ | leafO _ | triL _ | branchO _ _ | branchR _ _ =>
      simp [coreAdjB, coreDirB] at huv
  | triR k1 =>
    cases v with
    | triT k2 =>
      simp only [coreAdjB, coreDirB, Bool.false_or, decide_eq_true_eq] at huv
      subst huv
      simp only [coreSwitch, switchR, canonSign]
      rw [hsymm (.triR k2) (.triT k2)]
      calc
        switchT s k2 * s (.triT k2) (.triR k2) * s (.triT k2) (.triR k2) * switchT s k2
            = (switchT s k2 * switchT s k2) *
                (s (.triT k2) (.triR k2) * s (.triT k2) (.triR k2)) := by ring
        _ = 1 := by rw [hT, hsq]; ring
    | triL k2 =>
      simp only [coreAdjB, coreDirB, Bool.false_or, decide_eq_true_eq] at huv
      subst huv
      simp only [coreSwitch, switchL, switchR, canonSign, ite_true, triFlux]
      rw [hsymm (.triR k2) (.triL k2), hsymm (.triT k2) (.triR k2)]
      calc
        switchT s k2 * s (.triR k2) (.triT k2) * s (.triL k2) (.triR k2) *
            (switchT s k2 * s (.triT k2) (.triL k2))
            = (switchT s k2 * switchT s k2) *
                (s (.triT k2) (.triL k2) * s (.triL k2) (.triR k2) * s (.triR k2) (.triT k2)) := by ring
        _ = s (.triT k2) (.triL k2) * s (.triL k2) (.triR k2) * s (.triR k2) (.triT k2) := by
          rw [hT, one_mul]
    | branchR k2 v0 =>
      simp only [coreAdjB, coreDirB, Bool.or_false, decide_eq_true_eq] at huv
      rcases huv with ⟨rfl, rfl⟩
      simp only [coreSwitch, treeSwitch_root, canonSign]
      calc
        switchR s k1 * s (.triR k1) (.branchR k1 (.root 126)) *
            (switchR s k1 * s (.triR k1) (.branchR k1 (.root 126)))
            = (switchR s k1 * switchR s k1) *
                (s (.triR k1) (.branchR k1 (.root 126)) *
                  s (.triR k1) (.branchR k1 (.root 126))) := by ring
        _ = 1 := by rw [hR, hsq]; ring
    | upper _ | leafO _ | triR _ | branchO _ _ | branchL _ _ =>
      simp [coreAdjB, coreDirB] at huv
  | branchO k1 u0 =>
    cases v with
    | leafO k2 =>
      simp only [coreAdjB, coreDirB, Bool.false_or, decide_eq_true_eq] at huv
      rcases huv with ⟨rfl, rfl⟩
      simp only [coreSwitch, treeSwitch_root, canonSign]
      rw [hsymm (.branchO k2 (.root 126)) (.leafO k2)]
      calc
        switchO s k2 * s (.leafO k2) (.branchO k2 (.root 126)) *
            s (.leafO k2) (.branchO k2 (.root 126)) * switchO s k2
            = (switchO s k2 * switchO s k2) *
                (s (.leafO k2) (.branchO k2 (.root 126)) *
                  s (.leafO k2) (.branchO k2 (.root 126))) := by ring
        _ = 1 := by rw [hO, hsq]; ring
    | branchO k2 v0 =>
      simp only [coreAdjB, coreDirB, decide_and_treeAdjB_symm, Bool.and_eq_true,
        decide_eq_true_eq] at huv
      rcases huv with ⟨rfl, huv'⟩
      simp only [coreSwitch, canonSign]
      refine treeSwitch_edge (fun a b => s (.branchO k1 a) (.branchO k1 b))
        (fun a b => hsymm _ _) (fun a b _ => hsq _ _)
        (switchO s k1 * s (.leafO k1) (.branchO k1 (.root 126))) ?_ u0 v0 huv'
      calc
        (switchO s k1 * s (.leafO k1) (.branchO k1 (.root 126))) *
            (switchO s k1 * s (.leafO k1) (.branchO k1 (.root 126)))
            = (switchO s k1 * switchO s k1) *
                (s (.leafO k1) (.branchO k1 (.root 126)) *
                  s (.leafO k1) (.branchO k1 (.root 126))) := by ring
        _ = 1 := by rw [hO, hsq]; ring
    | upper _ | triT _ | triL _ | triR _ | branchL _ _ | branchR _ _ =>
      simp [coreAdjB, coreDirB] at huv
  | branchL k1 u0 =>
    cases v with
    | triL k2 =>
      simp only [coreAdjB, coreDirB, Bool.false_or, decide_eq_true_eq] at huv
      rcases huv with ⟨rfl, rfl⟩
      simp only [coreSwitch, treeSwitch_root, canonSign]
      rw [hsymm (.branchL k2 (.root 126)) (.triL k2)]
      calc
        switchL s k2 * s (.triL k2) (.branchL k2 (.root 126)) *
            s (.triL k2) (.branchL k2 (.root 126)) * switchL s k2
            = (switchL s k2 * switchL s k2) *
                (s (.triL k2) (.branchL k2 (.root 126)) *
                  s (.triL k2) (.branchL k2 (.root 126))) := by ring
        _ = 1 := by rw [hL, hsq]; ring
    | branchL k2 v0 =>
      simp only [coreAdjB, coreDirB, decide_and_treeAdjB_symm, Bool.and_eq_true,
        decide_eq_true_eq] at huv
      rcases huv with ⟨rfl, huv'⟩
      simp only [coreSwitch, canonSign]
      refine treeSwitch_edge (fun a b => s (.branchL k1 a) (.branchL k1 b))
        (fun a b => hsymm _ _) (fun a b _ => hsq _ _)
        (switchL s k1 * s (.triL k1) (.branchL k1 (.root 126))) ?_ u0 v0 huv'
      calc
        (switchL s k1 * s (.triL k1) (.branchL k1 (.root 126))) *
            (switchL s k1 * s (.triL k1) (.branchL k1 (.root 126)))
            = (switchL s k1 * switchL s k1) *
                (s (.triL k1) (.branchL k1 (.root 126)) *
                  s (.triL k1) (.branchL k1 (.root 126))) := by ring
        _ = 1 := by rw [hL, hsq]; ring
    | upper _ | leafO _ | triT _ | triR _ | branchO _ _ | branchR _ _ =>
      simp [coreAdjB, coreDirB] at huv
  | branchR k1 u0 =>
    cases v with
    | triR k2 =>
      simp only [coreAdjB, coreDirB, Bool.false_or, decide_eq_true_eq] at huv
      rcases huv with ⟨rfl, rfl⟩
      simp only [coreSwitch, treeSwitch_root, canonSign]
      rw [hsymm (.branchR k2 (.root 126)) (.triR k2)]
      calc
        switchR s k2 * s (.triR k2) (.branchR k2 (.root 126)) *
            s (.triR k2) (.branchR k2 (.root 126)) * switchR s k2
            = (switchR s k2 * switchR s k2) *
                (s (.triR k2) (.branchR k2 (.root 126)) *
                  s (.triR k2) (.branchR k2 (.root 126))) := by ring
        _ = 1 := by rw [hR, hsq]; ring
    | branchR k2 v0 =>
      simp only [coreAdjB, coreDirB, decide_and_treeAdjB_symm, Bool.and_eq_true,
        decide_eq_true_eq] at huv
      rcases huv with ⟨rfl, huv'⟩
      simp only [coreSwitch, canonSign]
      refine treeSwitch_edge (fun a b => s (.branchR k1 a) (.branchR k1 b))
        (fun a b => hsymm _ _) (fun a b _ => hsq _ _)
        (switchR s k1 * s (.triR k1) (.branchR k1 (.root 126))) ?_ u0 v0 huv'
      calc
        (switchR s k1 * s (.triR k1) (.branchR k1 (.root 126))) *
            (switchR s k1 * s (.triR k1) (.branchR k1 (.root 126)))
            = (switchR s k1 * switchR s k1) *
                (s (.triR k1) (.branchR k1 (.root 126)) *
                  s (.triR k1) (.branchR k1 (.root 126))) := by ring
        _ = 1 := by rw [hR, hsq]; ring
    | upper _ | leafO _ | triT _ | triL _ | branchO _ _ | branchL _ _ =>
      simp [coreAdjB, coreDirB] at huv

/-! ### Test vectors and energy evaluation -/

private def bConst : ℝ := (Real.sqrt 2)⁻¹
private def rConst : ℝ := 2 * Real.sqrt 2
private def aConst : ℝ := (128 : ℝ) * bConst ^ 127

private lemma bConst_sq : bConst ^ 2 = 1 / 2 := by
  unfold bConst
  rw [inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private lemma two_mul_bConst : 2 * bConst = Real.sqrt 2 := by
  unfold bConst
  have hs : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  field_simp [hs]
  rw [Real.sq_sqrt (by norm_num)]

private lemma rConst_eq_four_b : rConst = 4 * bConst := by
  unfold rConst
  rw [← two_mul_bConst]
  ring

private lemma two_pow_mul_bpow_sq (d : ℕ) : (2 : ℝ) ^ d * (bConst ^ d) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm d 2, pow_mul, bConst_sq, ← mul_pow]
  norm_num

private lemma two_pow_succ_mul_bpow (d : ℕ) :
    (2 : ℝ) ^ (d + 1) * bConst ^ d * bConst ^ (d + 1) = 2 * bConst := by
  calc
    (2 : ℝ) ^ (d + 1) * bConst ^ d * bConst ^ (d + 1)
        = (2 : ℝ) * ((2 : ℝ) ^ d * (bConst ^ d) ^ 2) * bConst := by
          rw [pow_succ', pow_succ']; ring
    _ = 2 * 1 * bConst := by rw [two_pow_mul_bpow_sq]
    _ = 2 * bConst := by ring

private lemma two_pow_128_mul_aConst_sq :
    (2 : ℝ) ^ 128 * aConst ^ 2 = 2 * 128 ^ 2 := by
  unfold aConst
  calc
    (2 : ℝ) ^ 128 * ((128 : ℝ) * bConst ^ 127) ^ 2
        = (128 : ℝ) ^ 2 * 2 * ((2 : ℝ) ^ 127 * (bConst ^ 127) ^ 2) := by
          rw [pow_succ (2 : ℝ) 127]; ring
    _ = (128 : ℝ) ^ 2 * 2 * 1 := by rw [two_pow_mul_bpow_sq]
    _ = 2 * 128 ^ 2 := by ring

private def branchCoeff (c : ℝ) (d : ℕ) : ℝ :=
  c * (((127 : ℝ) - (d : ℝ)) / 128) * bConst ^ (d + 1)

private def testVec (τ : Leaf 128 → ℤ) : VCore → ℝ
  | .upper u => ((u.depth : ℝ) + 1) * bConst ^ u.depth
  | .leafO k => aConst * (bConst + (τ k : ℝ) * bConst ^ 6)
  | .triT k => aConst * (bConst ^ 2 + (τ k : ℝ) * bConst ^ 5)
  | .triL k => aConst * (bConst ^ 3 + (τ k : ℝ) * bConst ^ 4)
  | .triR k => aConst * (bConst ^ 3 + (τ k : ℝ) * bConst ^ 4)
  | .branchO k u => branchCoeff (aConst * (bConst + (τ k : ℝ) * bConst ^ 6)) u.depth
  | .branchL k u => branchCoeff (aConst * (bConst ^ 3 + (τ k : ℝ) * bConst ^ 4)) u.depth
  | .branchR k u => branchCoeff (aConst * (bConst ^ 3 + (τ k : ℝ) * bConst ^ 4)) u.depth

private lemma sum_upper_poly (M : ℕ) :
    (∑ d ∈ range (M + 1), ((d : ℝ) + 1) ^ 2) -
      ∑ d ∈ range M, ((d : ℝ) + 1) * ((d : ℝ) + 2) =
      ((M : ℝ) + 1) * ((M : ℝ) + 2) / 2 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ (fun d => ((d : ℝ) + 1) ^ 2) (M + 1),
        sum_range_succ (fun d => ((d : ℝ) + 1) * ((d : ℝ) + 2)) M]
    push_cast
    linarith

private lemma sum_branch_poly (H : ℕ) :
    2 * (∑ d ∈ range (H + 1), (((H : ℝ) + 1) - (d : ℝ)) ^ 2) -
      2 * (∑ d ∈ range H, (((H : ℝ) + 1) - (d : ℝ)) * (((H : ℝ) - (d : ℝ)))) =
      ((H : ℝ) + 1) * ((H : ℝ) + 2) := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [sum_range_succ' (fun d => (((H + 1 : ℕ) : ℝ) + 1 - (d : ℝ)) ^ 2) (H + 1),
        sum_range_succ' (fun d => (((H + 1 : ℕ) : ℝ) + 1 - (d : ℝ)) * (((H + 1 : ℕ) : ℝ) - (d : ℝ))) H]
    have h1 :
        ∑ d ∈ range (H + 1), (((H + 1 : ℕ) : ℝ) + 1 - ((d + 1 : ℕ) : ℝ)) ^ 2 =
          ∑ d ∈ range (H + 1), (((H : ℝ) + 1) - (d : ℝ)) ^ 2 := by
      refine sum_congr rfl (fun d _ => ?_)
      push_cast; ring_nf
    have h2 :
        ∑ d ∈ range H, (((H + 1 : ℕ) : ℝ) + 1 - ((d + 1 : ℕ) : ℝ)) * (((H + 1 : ℕ) : ℝ) - ((d + 1 : ℕ) : ℝ)) =
          ∑ d ∈ range H, (((H : ℝ) + 1) - (d : ℝ)) * ((H : ℝ) - (d : ℝ)) := by
      refine sum_congr rfl (fun d _ => ?_)
      push_cast; ring_nf
    rw [h1, h2]
    push_cast
    linarith

private lemma upper_energy :
    rConst * (∑ u : BinTree 127, (testVec τ (.upper u)) ^ 2) -
      (∑ u : BinTree 127, ∑ v : BinTree 127,
        (if treeAdjB u v = true then testVec τ (.upper u) * testVec τ (.upper v) else 0)) =
      16512 * Real.sqrt 2 := by
  have hv :
      (∑ u : BinTree 127, (testVec τ (.upper u)) ^ 2) =
        ∑ d ∈ range 128, ((d : ℝ) + 1) ^ 2 := by
    have h0 :
        (∑ u : BinTree 127, (testVec τ (.upper u)) ^ 2) =
          ∑ u : BinTree 127, (((u.depth : ℝ) + 1) ^ 2 * (bConst ^ u.depth) ^ 2) := by
      refine sum_congr rfl (fun u _ => ?_)
      simp [testVec, mul_pow]
    rw [h0, sum_binTree_level 127 (fun d => ((d : ℝ) + 1) ^ 2 * (bConst ^ d) ^ 2)]
    refine sum_congr rfl (fun d _ => ?_)
    calc
      (2 : ℝ) ^ d * (((d : ℝ) + 1) ^ 2 * (bConst ^ d) ^ 2)
          = ((d : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ d * (bConst ^ d) ^ 2) := by ring
      _ = ((d : ℝ) + 1) ^ 2 * 1 := by rw [two_pow_mul_bpow_sq]
      _ = ((d : ℝ) + 1) ^ 2 := by ring
  have he :
      (∑ u : BinTree 127, ∑ v : BinTree 127,
        (if treeAdjB u v = true then testVec τ (.upper u) * testVec τ (.upper v) else 0)) =
        (4 * bConst) * ∑ d ∈ range 127, ((d : ℝ) + 1) * ((d : ℝ) + 2) := by
    have h0 := sum_binTree_edges 127 (fun d => ((d : ℝ) + 1) * bConst ^ d)
    have hlhs :
        (∑ u : BinTree 127, ∑ v : BinTree 127,
          (if treeAdjB u v = true then testVec τ (.upper u) * testVec τ (.upper v) else 0)) =
          ∑ u : BinTree 127, ∑ v : BinTree 127,
            (if treeAdjB u v = true then
              (((u.depth : ℝ) + 1) * bConst ^ u.depth) * (((v.depth : ℝ) + 1) * bConst ^ v.depth)
            else 0) := rfl
    rw [hlhs, h0, Finset.mul_sum, Finset.mul_sum]
    refine sum_congr rfl (fun d _ => ?_)
    calc
      2 * ((2 : ℝ) ^ (d + 1) * (((d : ℝ) + 1) * bConst ^ d) * ((((d + 1 : ℕ) : ℝ) + 1) * bConst ^ (d + 1)))
          = 2 * ((2 : ℝ) ^ (d + 1) * bConst ^ d * bConst ^ (d + 1)) *
              (((d : ℝ) + 1) * ((d : ℝ) + 2)) := by push_cast; ring
      _ = 2 * (2 * bConst) * (((d : ℝ) + 1) * ((d : ℝ) + 2)) := by rw [two_pow_succ_mul_bpow]
      _ = 4 * bConst * (((d : ℝ) + 1) * ((d : ℝ) + 2)) := by ring
  rw [hv, he, rConst_eq_four_b, ← mul_sub]
  have hpoly := sum_upper_poly 127
  push_cast at hpoly
  rw [hpoly, ← two_mul_bConst]
  ring

private lemma branch_energy (c : ℝ) :
    rConst * (∑ u : BinTree 126, (branchCoeff c u.depth) ^ 2) -
      (∑ u : BinTree 126, ∑ v : BinTree 126,
        (if treeAdjB u v = true then branchCoeff c u.depth * branchCoeff c v.depth else 0)) -
      2 * (c * branchCoeff c 0) =
      -(127 / 128 : ℝ) * bConst * c ^ 2 := by
  have hv :
      (∑ u : BinTree 126, (branchCoeff c u.depth) ^ 2) =
        (c ^ 2 * bConst ^ 2 / 128 ^ 2) * ∑ d ∈ range 127, ((127 : ℝ) - (d : ℝ)) ^ 2 := by
    have h0 :
        (∑ u : BinTree 126, (branchCoeff c u.depth) ^ 2) =
          ∑ u : BinTree 126,
            (c * (((127 : ℝ) - (u.depth : ℝ)) / 128) * bConst ^ (u.depth + 1)) ^ 2 := rfl
    rw [h0, sum_binTree_level 126 (fun d => (c * (((127 : ℝ) - (d : ℝ)) / 128) * bConst ^ (d + 1)) ^ 2)]
    rw [Finset.mul_sum]
    refine sum_congr rfl (fun d _ => ?_)
    calc
      (2 : ℝ) ^ d * (c * (((127 : ℝ) - (d : ℝ)) / 128) * bConst ^ (d + 1)) ^ 2
          = (c ^ 2 * bConst ^ 2 / 128 ^ 2) * ((127 : ℝ) - (d : ℝ)) ^ 2 *
              ((2 : ℝ) ^ d * (bConst ^ d) ^ 2) := by
            rw [pow_succ']; ring
      _ = (c ^ 2 * bConst ^ 2 / 128 ^ 2) * ((127 : ℝ) - (d : ℝ)) ^ 2 * 1 := by
          rw [two_pow_mul_bpow_sq]
      _ = (c ^ 2 * bConst ^ 2 / 128 ^ 2) * ((127 : ℝ) - (d : ℝ)) ^ 2 := by ring
  have he :
      (∑ u : BinTree 126, ∑ v : BinTree 126,
        (if treeAdjB u v = true then branchCoeff c u.depth * branchCoeff c v.depth else 0)) =
        (c ^ 2 * bConst / 128 ^ 2) *
          (2 * ∑ d ∈ range 126, ((127 : ℝ) - (d : ℝ)) * ((126 : ℝ) - (d : ℝ))) := by
    have h0 := sum_binTree_edges 126 (fun d => branchCoeff c d)
    have hlhs :
        (∑ u : BinTree 126, ∑ v : BinTree 126,
          (if treeAdjB u v = true then branchCoeff c u.depth * branchCoeff c v.depth else 0)) =
          2 * ∑ d ∈ range 126, (2 : ℝ) ^ (d + 1) * branchCoeff c d * branchCoeff c (d + 1) := h0
    rw [hlhs, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine sum_congr rfl (fun d _ => ?_)
    unfold branchCoeff
    calc
      2 * ((2 : ℝ) ^ (d + 1) * (c * (((127 : ℝ) - (d : ℝ)) / 128) * bConst ^ (d + 1)) *
          (c * (((127 : ℝ) - ((d + 1 : ℕ) : ℝ)) / 128) * bConst ^ ((d + 1) + 1)))
          = (c ^ 2 / 128 ^ 2) * 2 * ((127 : ℝ) - (d : ℝ)) * ((126 : ℝ) - (d : ℝ)) *
              ((2 : ℝ) ^ (d + 1) * bConst ^ d * bConst ^ (d + 1)) * bConst ^ 2 := by
            push_cast; rw [pow_succ' bConst d, pow_succ' bConst (d + 1)]; ring
      _ = (c ^ 2 / 128 ^ 2) * 2 * ((127 : ℝ) - (d : ℝ)) * ((126 : ℝ) - (d : ℝ)) *
              (2 * bConst) * (1 / 2) := by
            rw [two_pow_succ_mul_bpow, bConst_sq]
      _ = (c ^ 2 * bConst / 128 ^ 2) * (2 * (((127 : ℝ) - (d : ℝ)) * ((126 : ℝ) - (d : ℝ)))) := by
            ring
  have hconn :
      2 * (c * branchCoeff c 0) =
        (c ^ 2 * bConst / 128 ^ 2) * (2 * 128 * 127) := by
    unfold branchCoeff
    simp only [Nat.cast_zero, sub_zero, zero_add, pow_one]
    ring
  rw [hv, he, hconn, rConst_eq_four_b, bConst_sq]
  have hpoly :
      2 * ∑ d ∈ range 127, ((127 : ℝ) - (d : ℝ)) ^ 2 -
        2 * ∑ d ∈ range 126, ((127 : ℝ) - (d : ℝ)) * ((126 : ℝ) - (d : ℝ)) =
        127 * 128 := by
    have hp := sum_branch_poly 126
    push_cast at hp
    have hc1 : (126 : ℝ) + 1 = 127 := by norm_num
    have hc2 : (126 : ℝ) + 2 = 128 := by norm_num
    rw [hc1, hc2] at hp
    exact hp
  have hrhs :
      4 * bConst * (c ^ 2 * (1 / 2) / 128 ^ 2 * ∑ d ∈ range 127, (127 - (d : ℝ)) ^ 2) -
        c ^ 2 * bConst / 128 ^ 2 * (2 * ∑ d ∈ range 126, (127 - (d : ℝ)) * (126 - (d : ℝ))) -
        c ^ 2 * bConst / 128 ^ 2 * (2 * 128 * 127) =
        (c ^ 2 * bConst / 128 ^ 2) *
          (2 * ∑ d ∈ range 127, (127 - (d : ℝ)) ^ 2 -
            2 * ∑ d ∈ range 126, (127 - (d : ℝ)) * (126 - (d : ℝ)) - 2 * 128 * 127) := by
    ring
  rw [hrhs, hpoly]
  ring

private lemma v_sum_upper (g : VCore → ℝ) (τ : Leaf 128 → ℤ) (u0 : BinTree 127) :
    (∑ v : VCore, (if coreAdjB (.upper u0) v = true then (canonSign τ (.upper u0) v : ℝ) * g (.upper u0) * g v else 0)) =
      (∑ v0 : BinTree 127, (if treeAdjB u0 v0 = true then g (.upper u0) * g (.upper v0) else 0)) +
      (∑ k : Leaf 128, (if k.parent.toTree = u0 then g (.upper u0) * g (.leafO k) else 0)) := by
  rw [sum_vcore]
  have h1 :
      (∑ v0 : BinTree 127, (if coreAdjB (.upper u0) (.upper v0) = true then
        (canonSign τ (.upper u0) (.upper v0) : ℝ) * g (.upper u0) * g (.upper v0) else 0)) =
        ∑ v0 : BinTree 127, (if treeAdjB u0 v0 = true then g (.upper u0) * g (.upper v0) else 0) := by
    refine sum_congr rfl (fun v0 _ => ?_)
    simp [coreAdjB, coreDirB, canonSign, treeAdjB_symm]
  have h2 :
      (∑ k : Leaf 128, (if coreAdjB (.upper u0) (.leafO k) = true then
        (canonSign τ (.upper u0) (.leafO k) : ℝ) * g (.upper u0) * g (.leafO k) else 0)) =
        ∑ k : Leaf 128, (if k.parent.toTree = u0 then g (.upper u0) * g (.leafO k) else 0) := by
    refine sum_congr rfl (fun k _ => ?_)
    simp [coreAdjB, coreDirB, canonSign]
  have h3 : (∑ k : Leaf 128, (if coreAdjB (.upper u0) (.triT k) = true then
      (canonSign τ (.upper u0) (.triT k) : ℝ) * g (.upper u0) * g (.triT k) else 0)) = 0 := by
    simp [coreAdjB, coreDirB]
  have h4 : (∑ k : Leaf 128, (if coreAdjB (.upper u0) (.triL k) = true then
      (canonSign τ (.upper u0) (.triL k) : ℝ) * g (.upper u0) * g (.triL k) else 0)) = 0 := by
    simp [coreAdjB, coreDirB]
  have h5 : (∑ k : Leaf 128, (if coreAdjB (.upper u0) (.triR k) = true then
      (canonSign τ (.upper u0) (.triR k) : ℝ) * g (.upper u0) * g (.triR k) else 0)) = 0 := by
    simp [coreAdjB, coreDirB]
  have h6 : (∑ k : Leaf 128, ∑ v0 : BinTree 126, (if coreAdjB (.upper u0) (.branchO k v0) = true then
      (canonSign τ (.upper u0) (.branchO k v0) : ℝ) * g (.upper u0) * g (.branchO k v0) else 0)) = 0 := by
    simp [coreAdjB, coreDirB]
  have h7 : (∑ k : Leaf 128, ∑ v0 : BinTree 126, (if coreAdjB (.upper u0) (.branchL k v0) = true then
      (canonSign τ (.upper u0) (.branchL k v0) : ℝ) * g (.upper u0) * g (.branchL k v0) else 0)) = 0 := by
    simp [coreAdjB, coreDirB]
  have h8 : (∑ k : Leaf 128, ∑ v0 : BinTree 126, (if coreAdjB (.upper u0) (.branchR k v0) = true then
      (canonSign τ (.upper u0) (.branchR k v0) : ℝ) * g (.upper u0) * g (.branchR k v0) else 0)) = 0 := by
    simp [coreAdjB, coreDirB]
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  ring

private lemma v_sum_leafO (g : VCore → ℝ) (τ : Leaf 128 → ℤ) (k : Leaf 128) :
    (∑ v : VCore, (if coreAdjB (.leafO k) v = true then (canonSign τ (.leafO k) v : ℝ) * g (.leafO k) * g v else 0)) =
      g (.leafO k) * g (.upper k.parent.toTree) +
      g (.leafO k) * g (.triT k) +
      g (.leafO k) * g (.branchO k (.root 126)) := by
  rw [sum_vcore]
  have h1 :
      (∑ u0 : BinTree 127, (if coreAdjB (.leafO k) (.upper u0) = true then
        (canonSign τ (.leafO k) (.upper u0) : ℝ) * g (.leafO k) * g (.upper u0) else 0)) =
        g (.leafO k) * g (.upper k.parent.toTree) := by
    have heq :
        (∑ u0 : BinTree 127, (if coreAdjB (.leafO k) (.upper u0) = true then
          (canonSign τ (.leafO k) (.upper u0) : ℝ) * g (.leafO k) * g (.upper u0) else 0)) =
          ∑ u0 : BinTree 127, (if u0 = k.parent.toTree then g (.leafO k) * g (.upper u0) else 0) := by
      refine sum_congr rfl (fun u0 _ => ?_)
      simp [coreAdjB, coreDirB, canonSign, eq_comm]
    rw [heq, sum_ite_eq']
    simp
  have h2 : (∑ k2 : Leaf 128, (if coreAdjB (.leafO k) (.leafO k2) = true then
      (canonSign τ (.leafO k) (.leafO k2) : ℝ) * g (.leafO k) * g (.leafO k2) else 0)) = 0 := by
    simp [coreAdjB, coreDirB]
  have h3 :
      (∑ k2 : Leaf 128, (if coreAdjB (.leafO k) (.triT k2) = true then
        (canonSign τ (.leafO k) (.triT k2) : ℝ) * g (.leafO k) * g (.triT k2) else 0)) =
        g (.leafO k) * g (.triT k) := by
    have heq :
        (∑ k2 : Leaf 128, (if coreAdjB (.leafO k) (.triT k2) = true then
          (canonSign τ (.leafO k) (.triT k2) : ℝ) * g (.leafO k) * g (.triT k2) else 0)) =
          ∑ k2 : Leaf 128, (if k2 = k then g (.leafO k) * g (.triT k2) else 0) := by
      refine sum_congr rfl (fun k2 _ => ?_)
      simp [coreAdjB, coreDirB, canonSign, eq_comm]
    rw [heq, sum_ite_eq']
    simp
  have h4 : (∑ k2 : Leaf 128, (if coreAdjB (.leafO k) (.triL k2) = true then
      (canonSign τ (.leafO k) (.triL k2) : ℝ) * g (.leafO k) * g (.triL k2) else 0)) = 0 := by
    simp [coreAdjB, coreDirB]
  have h5 : (∑ k2 : Leaf 128, (if coreAdjB (.leafO k) (.triR k2) = true then
      (canonSign τ (.leafO k) (.triR k2) : ℝ) * g (.leafO k) * g (.triR k2) else 0)) = 0 := by
    simp [coreAdjB, coreDirB]
  have h6 :
      (∑ k2 : Leaf 128, ∑ u0 : BinTree 126, (if coreAdjB (.leafO k) (.branchO k2 u0) = true then
        (canonSign τ (.leafO k) (.branchO k2 u0) : ℝ) * g (.leafO k) * g (.branchO k2 u0) else 0)) =
        g (.leafO k) * g (.branchO k (.root 126)) := by
    have heq :
        (∑ k2 : Leaf 128, ∑ u0 : BinTree 126, (if coreAdjB (.leafO k) (.branchO k2 u0) = true then
          (canonSign τ (.leafO k) (.branchO k2 u0) : ℝ) * g (.leafO k) * g (.branchO k2 u0) else 0)) =
          ∑ k2 : Leaf 128, (if k2 = k then
            ∑ u0 : BinTree 126, (if u0 = .root 126 then g (.leafO k) * g (.branchO k2 u0) else 0) else 0) := by
      refine sum_congr rfl (fun k2 _ => ?_)
      by_cases hk : k2 = k
      · subst hk; simp [coreAdjB, coreDirB, canonSign]
      · simp [coreAdjB, coreDirB, hk, Ne.symm hk]
    rw [heq, sum_ite_eq']
    simp [sum_ite_eq']
  have h7 : (∑ k2 : Leaf 128, ∑ u0 : BinTree 126, (if coreAdjB (.leafO k) (.branchL k2 u0) = true then
      (canonSign τ (.leafO k) (.branchL k2 u0) : ℝ) * g (.leafO k) * g (.branchL k2 u0) else 0)) = 0 := by
    simp [coreAdjB, coreDirB]
  have h8 : (∑ k2 : Leaf 128, ∑ u0 : BinTree 126, (if coreAdjB (.leafO k) (.branchR k2 u0) = true then
      (canonSign τ (.leafO k) (.branchR k2 u0) : ℝ) * g (.leafO k) * g (.branchR k2 u0) else 0)) = 0 := by
    simp [coreAdjB, coreDirB]
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  ring

private lemma v_sum_triT (g : VCore → ℝ) (τ : Leaf 128 → ℤ) (k : Leaf 128) :
    (∑ v : VCore, (if coreAdjB (.triT k) v = true then (canonSign τ (.triT k) v : ℝ) * g (.triT k) * g v else 0)) =
      g (.triT k) * g (.leafO k) + g (.triT k) * g (.triL k) + g (.triT k) * g (.triR k) := by
  rw [sum_vcore]
  have h1 : (∑ u0 : BinTree 127, (if coreAdjB (.triT k) (.upper u0) = true then
      (canonSign τ (.triT k) (.upper u0) : ℝ) * g (.triT k) * g (.upper u0) else 0)) = 0 := by
    simp [coreAdjB, coreDirB]
  have h2 :
      (∑ k2 : Leaf 128, (if coreAdjB (.triT k) (.leafO k2) = true then
        (canonSign τ (.triT k) (.leafO k2) : ℝ) * g (.triT k) * g (.leafO k2) else 0)) =
        g (.triT k) * g (.leafO k) := by
    have heq :
        (∑ k2 : Leaf 128, (if coreAdjB (.triT k) (.leafO k2) = true then
          (canonSign τ (.triT k) (.leafO k2) : ℝ) * g (.triT k) * g (.leafO k2) else 0)) =
          ∑ k2 : Leaf 128, (if k2 = k then g (.triT k) * g (.leafO k2) else 0) := by
      refine sum_congr rfl (fun k2 _ => ?_)
      simp [coreAdjB, coreDirB, canonSign, eq_comm]
    rw [heq, sum_ite_eq']
    simp
  have h3 : (∑ k2 : Leaf 128, (if coreAdjB (.triT k) (.triT k2) = true then
      (canonSign τ (.triT k) (.triT k2) : ℝ) * g (.triT k) * g (.triT k2) else 0)) = 0 := by
    simp [coreAdjB, coreDirB]
  have h4 :
      (∑ k2 : Leaf 128, (if coreAdjB (.triT k) (.triL k2) = true then
        (canonSign τ (.triT k) (.triL k2) : ℝ) * g (.triT k) * g (.triL k2) else 0)) =
        g (.triT k) * g (.triL k) := by
    have heq :
        (∑ k2 : Leaf 128, (if coreAdjB (.triT k) (.triL k2) = true then
          (canonSign τ (.triT k) (.triL k2) : ℝ) * g (.triT k) * g (.triL k2) else 0)) =
          ∑ k2 : Leaf 128, (if k2 = k then g (.triT k) * g (.triL k2) else 0) := by
      refine sum_congr rfl (fun k2 _ => ?_)
      simp [coreAdjB, coreDirB, canonSign, eq_comm]
    rw [heq, sum_ite_eq']
    simp
  have h5 :
      (∑ k2 : Leaf 128, (if coreAdjB (.triT k) (.triR k2) = true then
        (canonSign τ (.triT k) (.triR k2) : ℝ) * g (.triT k) * g (.triR k2) else 0)) =
        g (.triT k) * g (.triR k) := by
    have heq :
        (∑ k2 : Leaf 128, (if coreAdjB (.triT k) (.triR k2) = true then
          (canonSign τ (.triT k) (.triR k2) : ℝ) * g (.triT k) * g (.triR k2) else 0)) =
          ∑ k2 : Leaf 128, (if k2 = k then g (.triT k) * g (.triR k2) else 0) := by
      refine sum_congr rfl (fun k2 _ => ?_)
      simp [coreAdjB, coreDirB, canonSign, eq_comm]
    rw [heq, sum_ite_eq']
    simp
  have h6 : (∑ k2 : Leaf 128, ∑ u0 : BinTree 126, (if coreAdjB (.triT k) (.branchO k2 u0) = true then
      (canonSign τ (.triT k) (.branchO k2 u0) : ℝ) * g (.triT k) * g (.branchO k2 u0) else 0)) = 0 := by
    simp [coreAdjB, coreDirB]
  have h7 : (∑ k2 : Leaf 128, ∑ u0 : BinTree 126, (if coreAdjB (.triT k) (.branchL k2 u0) = true then
      (canonSign τ (.triT k) (.branchL k2 u0) : ℝ) * g (.triT k) * g (.branchL k2 u0) else 0)) = 0 := by
    simp [coreAdjB, coreDirB]
  have h8 : (∑ k2 : Leaf 128, ∑ u0 : BinTree 126, (if coreAdjB (.triT k) (.branchR k2 u0) = true then
      (canonSign τ (.triT k) (.branchR k2 u0) : ℝ) * g (.triT k) * g (.branchR k2 u0) else 0)) = 0 := by
    simp [coreAdjB, coreDirB]
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  ring

private lemma v_sum_triL (g : VCore → ℝ) (τ : Leaf 128 → ℤ) (k : Leaf 128) :
    (∑ v : VCore, (if coreAdjB (.triL k) v = true then (canonSign τ (.triL k) v : ℝ) * g (.triL k) * g v else 0)) =
      g (.triL k) * g (.triT k) +
      (τ k : ℝ) * g (.triL k) * g (.triR k) +
      g (.triL k) * g (.branchL k (.root 126)) := by
  rw [sum_vcore]
  have h1 : (∑ u0 : BinTree 127, (if coreAdjB (.triL k) (.upper u0) = true then
      (canonSign τ (.triL k) (.upper u0) : ℝ) * g (.triL k) * g (.upper u0) else 0)) = 0 := by
    simp [coreAdjB, coreDirB]
  have h2 : (∑ k2 : Leaf 128, (if coreAdjB (.triL k) (.leafO k2) = true then
      (canonSign τ (.triL k) (.leafO k2) : ℝ) * g (.triL k) * g (.leafO k2) else 0)) = 0 := by
    simp [coreAdjB, coreDirB]
  have h3 :
      (∑ k2 : Leaf 128, (if coreAdjB (.triL k) (.triT k2) = true then
        (canonSign τ (.triL k) (.triT k2) : ℝ) * g (.triL k) * g (.triT k2) else 0)) =
        g (.triL k) * g (.triT k) := by
    have heq :
        (∑ k2 : Leaf 128, (if coreAdjB (.triL k) (.triT k2) = true then
          (canonSign τ (.triL k) (.triT k2) : ℝ) * g (.triL k) * g (.triT k2) else 0)) =
          ∑ k2 : Leaf 128, (if k2 = k then g (.triL k) * g (.triT k2) else 0) := by
      refine sum_congr rfl (fun k2 _ => ?_)
      simp [coreAdjB, coreDirB, canonSign, eq_comm]
    rw [heq, sum_ite_eq']
    simp
  have h4 : (∑ k2 : Leaf 128, (if coreAdjB (.triL k) (.triL k2) = true then
      (canonSign τ (.triL k) (.triL k2) : ℝ) * g (.triL k) * g (.triL k2) else 0)) = 0 := by
    simp [coreAdjB, coreDirB]
  have h5 :
      (∑ k2 : Leaf 128, (if coreAdjB (.triL k) (.triR k2) = true then
        (canonSign τ (.triL k) (.triR k2) : ℝ) * g (.triL k) * g (.triR k2) else 0)) =
        (τ k : ℝ) * g (.triL k) * g (.triR k) := by
    have heq :
        (∑ k2 : Leaf 128, (if coreAdjB (.triL k) (.triR k2) = true then
          (canonSign τ (.triL k) (.triR k2) : ℝ) * g (.triL k) * g (.triR k2) else 0)) =
          ∑ k2 : Leaf 128, (if k2 = k then (τ k : ℝ) * g (.triL k) * g (.triR k2) else 0) := by
      refine sum_congr rfl (fun k2 _ => ?_)
      by_cases hk : k = k2
      · subst hk; simp [coreAdjB, coreDirB, canonSign]
      · simp [coreAdjB, coreDirB, hk, Ne.symm hk]
    rw [heq, sum_ite_eq']
    simp
  have h6 : (∑ k2 : Leaf 128, ∑ u0 : BinTree 126, (if coreAdjB (.triL k) (.branchO k2 u0) = true then
      (canonSign τ (.triL k) (.branchO k2 u0) : ℝ) * g (.triL k) * g (.branchO k2 u0) else 0)) = 0 := by
    simp [coreAdjB, coreDirB]
  have h7 :
      (∑ k2 : Leaf 128, ∑ u0 : BinTree 126, (if coreAdjB (.triL k) (.branchL k2 u0) = true then
        (canonSign τ (.triL k) (.branchL k2 u0) : ℝ) * g (.triL k) * g (.branchL k2 u0) else 0)) =
        g (.triL k) * g (.branchL k (.root 126)) := by
    have heq :
        (∑ k2 : Leaf 128, ∑ u0 : BinTree 126, (if coreAdjB (.triL k) (.branchL k2 u0) = true then
          (canonSign τ (.triL k) (.branchL k2 u0) : ℝ) * g (.triL k) * g (.branchL k2 u0) else 0)) =
          ∑ k2 : Leaf 128, (if k2 = k then
            ∑ u0 : BinTree 126, (if u0 = .root 126 then g (.triL k) * g (.branchL k2 u0) else 0) else 0) := by
      refine sum_congr rfl (fun k2 _ => ?_)
      by_cases hk : k2 = k
      · subst hk; simp [coreAdjB, coreDirB, canonSign]
      · simp [coreAdjB, coreDirB, hk, Ne.symm hk]
    rw [heq, sum_ite_eq']
    simp [sum_ite_eq']
  have h8 : (∑ k2 : Leaf 128, ∑ u0 : BinTree 126, (if coreAdjB (.triL k) (.branchR k2 u0) = true then
      (canonSign τ (.triL k) (.branchR k2 u0) : ℝ) * g (.triL k) * g (.branchR k2 u0) else 0)) = 0 := by
    simp [coreAdjB, coreDirB]
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  ring

private lemma v_sum_triR (g : VCore → ℝ) (τ : Leaf 128 → ℤ) (k : Leaf 128) :
    (∑ v : VCore, (if coreAdjB (.triR k) v = true then (canonSign τ (.triR k) v : ℝ) * g (.triR k) * g v else 0)) =
      g (.triR k) * g (.triT k) +
      (τ k : ℝ) * g (.triR k) * g (.triL k) +
      g (.triR k) * g (.branchR k (.root 126)) := by
  rw [sum_vcore]
  have h1 : (∑ u0 : BinTree 127, (if coreAdjB (.triR k) (.upper u0) = true then
      (canonSign τ (.triR k) (.upper u0) : ℝ) * g (.triR k) * g (.upper u0) else 0)) = 0 := by
    simp [coreAdjB, coreDirB]
  have h2 : (∑ k2 : Leaf 128, (if coreAdjB (.triR k) (.leafO k2) = true then
      (canonSign τ (.triR k) (.leafO k2) : ℝ) * g (.triR k) * g (.leafO k2) else 0)) = 0 := by
    simp [coreAdjB, coreDirB]
  have h3 :
      (∑ k2 : Leaf 128, (if coreAdjB (.triR k) (.triT k2) = true then
        (canonSign τ (.triR k) (.triT k2) : ℝ) * g (.triR k) * g (.triT k2) else 0)) =
        g (.triR k) * g (.triT k) := by
    have heq :
        (∑ k2 : Leaf 128, (if coreAdjB (.triR k) (.triT k2) = true then
          (canonSign τ (.triR k) (.triT k2) : ℝ) * g (.triR k) * g (.triT k2) else 0)) =
          ∑ k2 : Leaf 128, (if k2 = k then g (.triR k) * g (.triT k2) else 0) := by
      refine sum_congr rfl (fun k2 _ => ?_)
      simp [coreAdjB, coreDirB, canonSign, eq_comm]
    rw [heq, sum_ite_eq']
    simp
  have h4 :
      (∑ k2 : Leaf 128, (if coreAdjB (.triR k) (.triL k2) = true then
        (canonSign τ (.triR k) (.triL k2) : ℝ) * g (.triR k) * g (.triL k2) else 0)) =
        (τ k : ℝ) * g (.triR k) * g (.triL k) := by
    have heq :
        (∑ k2 : Leaf 128, (if coreAdjB (.triR k) (.triL k2) = true then
          (canonSign τ (.triR k) (.triL k2) : ℝ) * g (.triR k) * g (.triL k2) else 0)) =
          ∑ k2 : Leaf 128, (if k2 = k then (τ k : ℝ) * g (.triR k) * g (.triL k2) else 0) := by
      refine sum_congr rfl (fun k2 _ => ?_)
      by_cases hk : k = k2
      · subst hk; simp [coreAdjB, coreDirB, canonSign]
      · simp [coreAdjB, coreDirB, Ne.symm hk]
    rw [heq, sum_ite_eq']
    simp
  have h5 : (∑ k2 : Leaf 128, (if coreAdjB (.triR k) (.triR k2) = true then
      (canonSign τ (.triR k) (.triR k2) : ℝ) * g (.triR k) * g (.triR k2) else 0)) = 0 := by
    simp [coreAdjB, coreDirB]
  have h6 : (∑ k2 : Leaf 128, ∑ u0 : BinTree 126, (if coreAdjB (.triR k) (.branchO k2 u0) = true then
      (canonSign τ (.triR k) (.branchO k2 u0) : ℝ) * g (.triR k) * g (.branchO k2 u0) else 0)) = 0 := by
    simp [coreAdjB, coreDirB]
  have h7 : (∑ k2 : Leaf 128, ∑ u0 : BinTree 126, (if coreAdjB (.triR k) (.branchL k2 u0) = true then
      (canonSign τ (.triR k) (.branchL k2 u0) : ℝ) * g (.triR k) * g (.branchL k2 u0) else 0)) = 0 := by
    simp [coreAdjB, coreDirB]
  have h8 :
      (∑ k2 : Leaf 128, ∑ u0 : BinTree 126, (if coreAdjB (.triR k) (.branchR k2 u0) = true then
        (canonSign τ (.triR k) (.branchR k2 u0) : ℝ) * g (.triR k) * g (.branchR k2 u0) else 0)) =
        g (.triR k) * g (.branchR k (.root 126)) := by
    have heq :
        (∑ k2 : Leaf 128, ∑ u0 : BinTree 126, (if coreAdjB (.triR k) (.branchR k2 u0) = true then
          (canonSign τ (.triR k) (.branchR k2 u0) : ℝ) * g (.triR k) * g (.branchR k2 u0) else 0)) =
          ∑ k2 : Leaf 128, (if k2 = k then
            ∑ u0 : BinTree 126, (if u0 = .root 126 then g (.triR k) * g (.branchR k2 u0) else 0) else 0) := by
      refine sum_congr rfl (fun k2 _ => ?_)
      by_cases hk : k2 = k
      · subst hk; simp [coreAdjB, coreDirB, canonSign]
      · simp [coreAdjB, coreDirB, hk, Ne.symm hk]
    rw [heq, sum_ite_eq']
    simp [sum_ite_eq']
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  ring

private lemma v_sum_branchO (g : VCore → ℝ) (τ : Leaf 128 → ℤ) (k : Leaf 128) (u0 : BinTree 126) :
    (∑ v : VCore, (if coreAdjB (.branchO k u0) v = true then (canonSign τ (.branchO k u0) v : ℝ) * g (.branchO k u0) * g v else 0)) =
      (if u0 = .root 126 then g (.branchO k (.root 126)) * g (.leafO k) else 0) +
      ∑ v0 : BinTree 126, (if treeAdjB u0 v0 = true then g (.branchO k u0) * g (.branchO k v0) else 0) := by
  rw [sum_vcore]
  have h1 : (∑ w : BinTree 127, (if coreAdjB (.branchO k u0) (.upper w) = true then
      (canonSign τ (.branchO k u0) (.upper w) : ℝ) * g (.branchO k u0) * g (.upper w) else 0)) = 0 := by
    simp [coreAdjB, coreDirB]
  have h2 :
      (∑ k2 : Leaf 128, (if coreAdjB (.branchO k u0) (.leafO k2) = true then
        (canonSign τ (.branchO k u0) (.leafO k2) : ℝ) * g (.branchO k u0) * g (.leafO k2) else 0)) =
        (if u0 = .root 126 then g (.branchO k (.root 126)) * g (.leafO k) else 0) := by
    have heq :
        (∑ k2 : Leaf 128, (if coreAdjB (.branchO k u0) (.leafO k2) = true then
          (canonSign τ (.branchO k u0) (.leafO k2) : ℝ) * g (.branchO k u0) * g (.leafO k2) else 0)) =
          ∑ k2 : Leaf 128, (if k2 = k then
            (if u0 = .root 126 then g (.branchO k (.root 126)) * g (.leafO k2) else 0) else 0) := by
      refine sum_congr rfl (fun k2 _ => ?_)
      by_cases hk : k2 = k
      · subst hk
        by_cases hu : u0 = .root 126
        · subst hu; simp [coreAdjB, coreDirB, canonSign]
        · simp [coreAdjB, coreDirB, hu]
      · simp [coreAdjB, coreDirB, hk]
    rw [heq, sum_ite_eq']
    simp
  have h3 : (∑ k2 : Leaf 128, (if coreAdjB (.branchO k u0) (.triT k2) = true then
      (canonSign τ (.branchO k u0) (.triT k2) : ℝ) * g (.branchO k u0) * g (.triT k2) else 0)) = 0 := by
    simp [coreAdjB, coreDirB]
  have h4 : (∑ k2 : Leaf 128, (if coreAdjB (.branchO k u0) (.triL k2) = true then
      (canonSign τ (.branchO k u0) (.triL k2) : ℝ) * g (.branchO k u0) * g (.triL k2) else 0)) = 0 := by
    simp [coreAdjB, coreDirB]
  have h5 : (∑ k2 : Leaf 128, (if coreAdjB (.branchO k u0) (.triR k2) = true then
      (canonSign τ (.branchO k u0) (.triR k2) : ℝ) * g (.branchO k u0) * g (.triR k2) else 0)) = 0 := by
    simp [coreAdjB, coreDirB]
  have h6 :
      (∑ k2 : Leaf 128, ∑ v0 : BinTree 126, (if coreAdjB (.branchO k u0) (.branchO k2 v0) = true then
        (canonSign τ (.branchO k u0) (.branchO k2 v0) : ℝ) * g (.branchO k u0) * g (.branchO k2 v0) else 0)) =
        ∑ v0 : BinTree 126, (if treeAdjB u0 v0 = true then g (.branchO k u0) * g (.branchO k v0) else 0) := by
    have heq :
        (∑ k2 : Leaf 128, ∑ v0 : BinTree 126, (if coreAdjB (.branchO k u0) (.branchO k2 v0) = true then
          (canonSign τ (.branchO k u0) (.branchO k2 v0) : ℝ) * g (.branchO k u0) * g (.branchO k2 v0) else 0)) =
          ∑ k2 : Leaf 128, (if k2 = k then
            ∑ v0 : BinTree 126, (if treeAdjB u0 v0 = true then g (.branchO k u0) * g (.branchO k2 v0) else 0) else 0) := by
      refine sum_congr rfl (fun k2 _ => ?_)
      by_cases hk : k2 = k
      · subst hk; simp [coreAdjB, coreDirB, canonSign, treeAdjB_symm]
      · simp [coreAdjB, coreDirB, hk, Ne.symm hk]
    rw [heq, sum_ite_eq']
    simp
  have h7 : (∑ k2 : Leaf 128, ∑ v0 : BinTree 126, (if coreAdjB (.branchO k u0) (.branchL k2 v0) = true then
      (canonSign τ (.branchO k u0) (.branchL k2 v0) : ℝ) * g (.branchO k u0) * g (.branchL k2 v0) else 0)) = 0 := by
    simp [coreAdjB, coreDirB]
  have h8 : (∑ k2 : Leaf 128, ∑ v0 : BinTree 126, (if coreAdjB (.branchO k u0) (.branchR k2 v0) = true then
      (canonSign τ (.branchO k u0) (.branchR k2 v0) : ℝ) * g (.branchO k u0) * g (.branchR k2 v0) else 0)) = 0 := by
    simp [coreAdjB, coreDirB]
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  ring

private lemma v_sum_branchL (g : VCore → ℝ) (τ : Leaf 128 → ℤ) (k : Leaf 128) (u0 : BinTree 126) :
    (∑ v : VCore, (if coreAdjB (.branchL k u0) v = true then (canonSign τ (.branchL k u0) v : ℝ) * g (.branchL k u0) * g v else 0)) =
      (if u0 = .root 126 then g (.branchL k (.root 126)) * g (.triL k) else 0) +
      ∑ v0 : BinTree 126, (if treeAdjB u0 v0 = true then g (.branchL k u0) * g (.branchL k v0) else 0) := by
  rw [sum_vcore]
  have h1 : (∑ w : BinTree 127, (if coreAdjB (.branchL k u0) (.upper w) = true then
      (canonSign τ (.branchL k u0) (.upper w) : ℝ) * g (.branchL k u0) * g (.upper w) else 0)) = 0 := by
    simp [coreAdjB, coreDirB]
  have h2 : (∑ k2 : Leaf 128, (if coreAdjB (.branchL k u0) (.leafO k2) = true then
      (canonSign τ (.branchL k u0) (.leafO k2) : ℝ) * g (.branchL k u0) * g (.leafO k2) else 0)) = 0 := by
    simp [coreAdjB, coreDirB]
  have h3 : (∑ k2 : Leaf 128, (if coreAdjB (.branchL k u0) (.triT k2) = true then
      (canonSign τ (.branchL k u0) (.triT k2) : ℝ) * g (.branchL k u0) * g (.triT k2) else 0)) = 0 := by
    simp [coreAdjB, coreDirB]
  have h4 :
      (∑ k2 : Leaf 128, (if coreAdjB (.branchL k u0) (.triL k2) = true then
        (canonSign τ (.branchL k u0) (.triL k2) : ℝ) * g (.branchL k u0) * g (.triL k2) else 0)) =
        (if u0 = .root 126 then g (.branchL k (.root 126)) * g (.triL k) else 0) := by
    have heq :
        (∑ k2 : Leaf 128, (if coreAdjB (.branchL k u0) (.triL k2) = true then
          (canonSign τ (.branchL k u0) (.triL k2) : ℝ) * g (.branchL k u0) * g (.triL k2) else 0)) =
          ∑ k2 : Leaf 128, (if k2 = k then
            (if u0 = .root 126 then g (.branchL k (.root 126)) * g (.triL k2) else 0) else 0) := by
      refine sum_congr rfl (fun k2 _ => ?_)
      by_cases hk : k2 = k
      · subst hk
        by_cases hu : u0 = .root 126
        · subst hu; simp [coreAdjB, coreDirB, canonSign]
        · simp [coreAdjB, coreDirB, hu]
      · simp [coreAdjB, coreDirB, hk]
    rw [heq, sum_ite_eq']
    simp
  have h5 : (∑ k2 : Leaf 128, (if coreAdjB (.branchL k u0) (.triR k2) = true then
      (canonSign τ (.branchL k u0) (.triR k2) : ℝ) * g (.branchL k u0) * g (.triR k2) else 0)) = 0 := by
    simp [coreAdjB, coreDirB]
  have h6 : (∑ k2 : Leaf 128, ∑ v0 : BinTree 126, (if coreAdjB (.branchL k u0) (.branchO k2 v0) = true then
      (canonSign τ (.branchL k u0) (.branchO k2 v0) : ℝ) * g (.branchL k u0) * g (.branchO k2 v0) else 0)) = 0 := by
    simp [coreAdjB, coreDirB]
  have h7 :
      (∑ k2 : Leaf 128, ∑ v0 : BinTree 126, (if coreAdjB (.branchL k u0) (.branchL k2 v0) = true then
        (canonSign τ (.branchL k u0) (.branchL k2 v0) : ℝ) * g (.branchL k u0) * g (.branchL k2 v0) else 0)) =
        ∑ v0 : BinTree 126, (if treeAdjB u0 v0 = true then g (.branchL k u0) * g (.branchL k v0) else 0) := by
    have heq :
        (∑ k2 : Leaf 128, ∑ v0 : BinTree 126, (if coreAdjB (.branchL k u0) (.branchL k2 v0) = true then
          (canonSign τ (.branchL k u0) (.branchL k2 v0) : ℝ) * g (.branchL k u0) * g (.branchL k2 v0) else 0)) =
          ∑ k2 : Leaf 128, (if k2 = k then
            ∑ v0 : BinTree 126, (if treeAdjB u0 v0 = true then g (.branchL k u0) * g (.branchL k2 v0) else 0) else 0) := by
      refine sum_congr rfl (fun k2 _ => ?_)
      by_cases hk : k2 = k
      · subst hk; simp [coreAdjB, coreDirB, canonSign, treeAdjB_symm]
      · simp [coreAdjB, coreDirB, hk, Ne.symm hk]
    rw [heq, sum_ite_eq']
    simp
  have h8 : (∑ k2 : Leaf 128, ∑ v0 : BinTree 126, (if coreAdjB (.branchL k u0) (.branchR k2 v0) = true then
      (canonSign τ (.branchL k u0) (.branchR k2 v0) : ℝ) * g (.branchL k u0) * g (.branchR k2 v0) else 0)) = 0 := by
    simp [coreAdjB, coreDirB]
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  ring

private lemma v_sum_branchR (g : VCore → ℝ) (τ : Leaf 128 → ℤ) (k : Leaf 128) (u0 : BinTree 126) :
    (∑ v : VCore, (if coreAdjB (.branchR k u0) v = true then (canonSign τ (.branchR k u0) v : ℝ) * g (.branchR k u0) * g v else 0)) =
      (if u0 = .root 126 then g (.branchR k (.root 126)) * g (.triR k) else 0) +
      ∑ v0 : BinTree 126, (if treeAdjB u0 v0 = true then g (.branchR k u0) * g (.branchR k v0) else 0) := by
  rw [sum_vcore]
  have h1 : (∑ w : BinTree 127, (if coreAdjB (.branchR k u0) (.upper w) = true then
      (canonSign τ (.branchR k u0) (.upper w) : ℝ) * g (.branchR k u0) * g (.upper w) else 0)) = 0 := by
    simp [coreAdjB, coreDirB]
  have h2 : (∑ k2 : Leaf 128, (if coreAdjB (.branchR k u0) (.leafO k2) = true then
      (canonSign τ (.branchR k u0) (.leafO k2) : ℝ) * g (.branchR k u0) * g (.leafO k2) else 0)) = 0 := by
    simp [coreAdjB, coreDirB]
  have h3 : (∑ k2 : Leaf 128, (if coreAdjB (.branchR k u0) (.triT k2) = true then
      (canonSign τ (.branchR k u0) (.triT k2) : ℝ) * g (.branchR k u0) * g (.triT k2) else 0)) = 0 := by
    simp [coreAdjB, coreDirB]
  have h4 : (∑ k2 : Leaf 128, (if coreAdjB (.branchR k u0) (.triL k2) = true then
      (canonSign τ (.branchR k u0) (.triL k2) : ℝ) * g (.branchR k u0) * g (.triL k2) else 0)) = 0 := by
    simp [coreAdjB, coreDirB]
  have h5 :
      (∑ k2 : Leaf 128, (if coreAdjB (.branchR k u0) (.triR k2) = true then
        (canonSign τ (.branchR k u0) (.triR k2) : ℝ) * g (.branchR k u0) * g (.triR k2) else 0)) =
        (if u0 = .root 126 then g (.branchR k (.root 126)) * g (.triR k) else 0) := by
    have heq :
        (∑ k2 : Leaf 128, (if coreAdjB (.branchR k u0) (.triR k2) = true then
          (canonSign τ (.branchR k u0) (.triR k2) : ℝ) * g (.branchR k u0) * g (.triR k2) else 0)) =
          ∑ k2 : Leaf 128, (if k2 = k then
            (if u0 = .root 126 then g (.branchR k (.root 126)) * g (.triR k2) else 0) else 0) := by
      refine sum_congr rfl (fun k2 _ => ?_)
      by_cases hk : k2 = k
      · subst hk
        by_cases hu : u0 = .root 126
        · subst hu; simp [coreAdjB, coreDirB, canonSign]
        · simp [coreAdjB, coreDirB, hu]
      · simp [coreAdjB, coreDirB, hk]
    rw [heq, sum_ite_eq']
    simp
  have h6 : (∑ k2 : Leaf 128, ∑ v0 : BinTree 126, (if coreAdjB (.branchR k u0) (.branchO k2 v0) = true then
      (canonSign τ (.branchR k u0) (.branchO k2 v0) : ℝ) * g (.branchR k u0) * g (.branchO k2 v0) else 0)) = 0 := by
    simp [coreAdjB, coreDirB]
  have h7 : (∑ k2 : Leaf 128, ∑ v0 : BinTree 126, (if coreAdjB (.branchR k u0) (.branchL k2 v0) = true then
      (canonSign τ (.branchR k u0) (.branchL k2 v0) : ℝ) * g (.branchR k u0) * g (.branchL k2 v0) else 0)) = 0 := by
    simp [coreAdjB, coreDirB]
  have h8 :
      (∑ k2 : Leaf 128, ∑ v0 : BinTree 126, (if coreAdjB (.branchR k u0) (.branchR k2 v0) = true then
        (canonSign τ (.branchR k u0) (.branchR k2 v0) : ℝ) * g (.branchR k u0) * g (.branchR k2 v0) else 0)) =
        ∑ v0 : BinTree 126, (if treeAdjB u0 v0 = true then g (.branchR k u0) * g (.branchR k v0) else 0) := by
    have heq :
        (∑ k2 : Leaf 128, ∑ v0 : BinTree 126, (if coreAdjB (.branchR k u0) (.branchR k2 v0) = true then
          (canonSign τ (.branchR k u0) (.branchR k2 v0) : ℝ) * g (.branchR k u0) * g (.branchR k2 v0) else 0)) =
          ∑ k2 : Leaf 128, (if k2 = k then
            ∑ v0 : BinTree 126, (if treeAdjB u0 v0 = true then g (.branchR k u0) * g (.branchR k2 v0) else 0) else 0) := by
      refine sum_congr rfl (fun k2 _ => ?_)
      by_cases hk : k2 = k
      · subst hk; simp [coreAdjB, coreDirB, canonSign, treeAdjB_symm]
      · simp [coreAdjB, coreDirB, hk, Ne.symm hk]
    rw [heq, sum_ite_eq']
    simp
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  ring

private def kEnergy (t : ℝ) : ℝ :=
  rConst * ((aConst * (bConst + t * bConst ^ 6)) ^ 2 +
    (aConst * (bConst ^ 2 + t * bConst ^ 5)) ^ 2 +
    2 * (aConst * (bConst ^ 3 + t * bConst ^ 4)) ^ 2) -
  2 * aConst * (aConst * (bConst + t * bConst ^ 6)) -
  2 * (aConst * (bConst + t * bConst ^ 6)) * (aConst * (bConst ^ 2 + t * bConst ^ 5)) -
  4 * (aConst * (bConst ^ 2 + t * bConst ^ 5)) * (aConst * (bConst ^ 3 + t * bConst ^ 4)) -
  2 * t * (aConst * (bConst ^ 3 + t * bConst ^ 4)) ^ 2 -
  (127 / 128 : ℝ) * bConst * ((aConst * (bConst + t * bConst ^ 6)) ^ 2 +
    2 * (aConst * (bConst ^ 3 + t * bConst ^ 4)) ^ 2)

private lemma kEnergy_add_neg (s : ℝ) (hs : s * s = 1) :
    kEnergy s + kEnergy (-s) = -(8263 / 4096 : ℝ) * aConst ^ 2 * bConst := by
  unfold kEnergy
  rw [rConst_eq_four_b]
  have hs2 : s ^ 2 = 1 := by simpa [sq] using hs
  have hb4 : bConst ^ 4 = 1 / 4 := by
    calc bConst ^ 4 = (bConst ^ 2) ^ 2 := by ring
    _ = (1 / 2) ^ 2 := by rw [bConst_sq]
    _ = 1 / 4 := by norm_num
  have hb6 : bConst ^ 6 = 1 / 8 := by
    calc bConst ^ 6 = (bConst ^ 2) ^ 3 := by ring
    _ = (1 / 2) ^ 3 := by rw [bConst_sq]
    _ = 1 / 8 := by norm_num
  have hb8 : bConst ^ 8 = 1 / 16 := by
    calc bConst ^ 8 = (bConst ^ 2) ^ 4 := by ring
    _ = (1 / 2) ^ 4 := by rw [bConst_sq]
    _ = 1 / 16 := by norm_num
  have hb10 : bConst ^ 10 = 1 / 32 := by
    calc bConst ^ 10 = (bConst ^ 2) ^ 5 := by ring
    _ = (1 / 2) ^ 5 := by rw [bConst_sq]
    _ = 1 / 32 := by norm_num
  have hb12 : bConst ^ 12 = 1 / 64 := by
    calc bConst ^ 12 = (bConst ^ 2) ^ 6 := by ring
    _ = (1 / 2) ^ 6 := by rw [bConst_sq]
    _ = 1 / 64 := by norm_num
  have hpoly :
      4 * bConst * ((aConst * (bConst + s * bConst ^ 6)) ^ 2 +
          (aConst * (bConst ^ 2 + s * bConst ^ 5)) ^ 2 +
          2 * (aConst * (bConst ^ 3 + s * bConst ^ 4)) ^ 2) -
        2 * aConst * (aConst * (bConst + s * bConst ^ 6)) -
        2 * (aConst * (bConst + s * bConst ^ 6)) * (aConst * (bConst ^ 2 + s * bConst ^ 5)) -
        4 * (aConst * (bConst ^ 2 + s * bConst ^ 5)) * (aConst * (bConst ^ 3 + s * bConst ^ 4)) -
        2 * s * (aConst * (bConst ^ 3 + s * bConst ^ 4)) ^ 2 -
        127 / 128 * bConst * ((aConst * (bConst + s * bConst ^ 6)) ^ 2 +
          2 * (aConst * (bConst ^ 3 + s * bConst ^ 4)) ^ 2) +
      (4 * bConst * ((aConst * (bConst + -s * bConst ^ 6)) ^ 2 +
          (aConst * (bConst ^ 2 + -s * bConst ^ 5)) ^ 2 +
          2 * (aConst * (bConst ^ 3 + -s * bConst ^ 4)) ^ 2) -
        2 * aConst * (aConst * (bConst + -s * bConst ^ 6)) -
        2 * (aConst * (bConst + -s * bConst ^ 6)) * (aConst * (bConst ^ 2 + -s * bConst ^ 5)) -
        4 * (aConst * (bConst ^ 2 + -s * bConst ^ 5)) * (aConst * (bConst ^ 3 + -s * bConst ^ 4)) -
        2 * -s * (aConst * (bConst ^ 3 + -s * bConst ^ 4)) ^ 2 -
        127 / 128 * bConst * ((aConst * (bConst + -s * bConst ^ 6)) ^ 2 +
          2 * (aConst * (bConst ^ 3 + -s * bConst ^ 4)) ^ 2)) =
      aConst ^ 2 * bConst * (
        8 * (bConst ^ 2 + s ^ 2 * bConst ^ 12 + bConst ^ 4 + s ^ 2 * bConst ^ 10 +
          2 * bConst ^ 6 + 2 * s ^ 2 * bConst ^ 8) -
        4 - 4 * (bConst ^ 2 + s ^ 2 * bConst ^ 10) - 8 * (bConst ^ 4 + s ^ 2 * bConst ^ 8) -
        8 * s ^ 2 * bConst ^ 6 -
        (127 / 64) * (bConst ^ 2 + s ^ 2 * bConst ^ 12 + 2 * bConst ^ 6 + 2 * s ^ 2 * bConst ^ 8)
      ) := by
    ring
  rw [hpoly, hs2, bConst_sq, hb4, hb6, hb8, hb10, hb12]
  ring

private lemma core_energy_eq (τ : Leaf 128 → ℤ) :
    rConst * (∑ u : VCore, (testVec τ u) ^ 2) -
      (∑ u : VCore, ∑ v : VCore,
        testVec τ u * OMA.S_mo_193658.signingMatrix coreGraph (canonSign τ) u v * testVec τ v) =
      16512 * Real.sqrt 2 + ∑ k : Leaf 128, kEnergy (τ k : ℝ) := by
  have hmat :
      (∑ u : VCore, ∑ v : VCore,
        testVec τ u * OMA.S_mo_193658.signingMatrix coreGraph (canonSign τ) u v * testVec τ v) =
      ∑ u : VCore, ∑ v : VCore,
        (if coreAdjB u v = true then (canonSign τ u v : ℝ) * testVec τ u * testVec τ v else 0) := by
    refine sum_congr rfl (fun u _ => sum_congr rfl (fun v _ => ?_))
    unfold OMA.S_mo_193658.signingMatrix
    have hadj : coreGraph.Adj u v ↔ coreAdjB u v = true := Iff.rfl
    simp_rw [hadj]
    split_ifs <;> ring
  rw [hmat, sum_vcore (fun u => (testVec τ u) ^ 2), sum_vcore (fun u => ∑ v : VCore,
    (if coreAdjB u v = true then (canonSign τ u v : ℝ) * testVec τ u * testVec τ v else 0))]
  simp_rw [v_sum_upper (testVec τ) τ, v_sum_leafO (testVec τ) τ, v_sum_triT (testVec τ) τ,
    v_sum_triL (testVec τ) τ, v_sum_triR (testVec τ) τ, v_sum_branchO (testVec τ) τ,
    v_sum_branchL (testVec τ) τ, v_sum_branchR (testVec τ) τ]
  simp only [sum_add_distrib]
  have ha127 : ((127 : ℝ) + 1) * bConst ^ 127 = aConst := by
    unfold aConst; ring
  have hcross1 :
      (∑ u0 : BinTree 127, ∑ k : Leaf 128,
        (if k.parent.toTree = u0 then testVec τ (.upper u0) * testVec τ (.leafO k) else 0)) =
      ∑ k : Leaf 128, aConst * testVec τ (.leafO k) := by
    rw [Finset.sum_comm]
    refine sum_congr rfl (fun k _ => ?_)
    have heq :
        (∑ u0 : BinTree 127, (if k.parent.toTree = u0 then testVec τ (.upper u0) * testVec τ (.leafO k) else 0)) =
          ∑ u0 : BinTree 127, (if u0 = k.parent.toTree then testVec τ (.upper u0) * testVec τ (.leafO k) else 0) := by
      refine sum_congr rfl (fun u0 _ => by simp [eq_comm])
    rw [heq, sum_ite_eq']
    simp only [mem_univ, ite_true, testVec, leaf_toTree_depth, Nat.cast_ofNat]
    rw [ha127]
  have hcross2 :
      (∑ k : Leaf 128, testVec τ (.leafO k) * testVec τ (.upper k.parent.toTree)) =
      ∑ k : Leaf 128, aConst * testVec τ (.leafO k) := by
    refine sum_congr rfl (fun k _ => ?_)
    simp only [testVec, leaf_toTree_depth, Nat.cast_ofNat]
    rw [ha127]
    ring
  have hbO_conn :
      (∑ k : Leaf 128, ∑ u0 : BinTree 126,
        (if u0 = .root 126 then testVec τ (.branchO k (.root 126)) * testVec τ (.leafO k) else 0)) =
      ∑ k : Leaf 128, testVec τ (.leafO k) * branchCoeff (testVec τ (.leafO k)) 0 := by
    refine sum_congr rfl (fun k _ => ?_)
    rw [sum_ite_eq']
    simp only [mem_univ, ite_true, testVec, BinTree.depth]
    ring
  have hbL_conn :
      (∑ k : Leaf 128, ∑ u0 : BinTree 126,
        (if u0 = .root 126 then testVec τ (.branchL k (.root 126)) * testVec τ (.triL k) else 0)) =
      ∑ k : Leaf 128, testVec τ (.triL k) * branchCoeff (testVec τ (.triL k)) 0 := by
    refine sum_congr rfl (fun k _ => ?_)
    rw [sum_ite_eq']
    simp only [mem_univ, ite_true, testVec, BinTree.depth]
    ring
  have hbR_conn :
      (∑ k : Leaf 128, ∑ u0 : BinTree 126,
        (if u0 = .root 126 then testVec τ (.branchR k (.root 126)) * testVec τ (.triR k) else 0)) =
      ∑ k : Leaf 128, testVec τ (.triR k) * branchCoeff (testVec τ (.triR k)) 0 := by
    refine sum_congr rfl (fun k _ => ?_)
    rw [sum_ite_eq']
    simp only [mem_univ, ite_true, testVec, BinTree.depth]
    ring
  rw [hcross1, hcross2, hbO_conn, hbL_conn, hbR_conn]
  have hU := upper_energy (τ := τ)
  have hbO :
      (∑ k : Leaf 128, (rConst * ∑ u0 : BinTree 126, (testVec τ (.branchO k u0)) ^ 2 -
        ∑ u0 : BinTree 126, ∑ v0 : BinTree 126,
          (if treeAdjB u0 v0 = true then testVec τ (.branchO k u0) * testVec τ (.branchO k v0) else 0) -
        2 * (testVec τ (.leafO k) * branchCoeff (testVec τ (.leafO k)) 0))) =
      ∑ k : Leaf 128, -(127 / 128 : ℝ) * bConst * (testVec τ (.leafO k)) ^ 2 :=
    sum_congr rfl (fun k _ => branch_energy (testVec τ (.leafO k)))
  have hbL :
      (∑ k : Leaf 128, (rConst * ∑ u0 : BinTree 126, (testVec τ (.branchL k u0)) ^ 2 -
        ∑ u0 : BinTree 126, ∑ v0 : BinTree 126,
          (if treeAdjB u0 v0 = true then testVec τ (.branchL k u0) * testVec τ (.branchL k v0) else 0) -
        2 * (testVec τ (.triL k) * branchCoeff (testVec τ (.triL k)) 0))) =
      ∑ k : Leaf 128, -(127 / 128 : ℝ) * bConst * (testVec τ (.triL k)) ^ 2 :=
    sum_congr rfl (fun k _ => branch_energy (testVec τ (.triL k)))
  have hbR :
      (∑ k : Leaf 128, (rConst * ∑ u0 : BinTree 126, (testVec τ (.branchR k u0)) ^ 2 -
        ∑ u0 : BinTree 126, ∑ v0 : BinTree 126,
          (if treeAdjB u0 v0 = true then testVec τ (.branchR k u0) * testVec τ (.branchR k v0) else 0) -
        2 * (testVec τ (.triR k) * branchCoeff (testVec τ (.triR k)) 0))) =
      ∑ k : Leaf 128, -(127 / 128 : ℝ) * bConst * (testVec τ (.triR k)) ^ 2 :=
    sum_congr rfl (fun k _ => branch_energy (testVec τ (.triR k)))
  have hbo' :
      (∑ k : Leaf 128, testVec τ (.leafO k) * testVec τ (.branchO k (.root 126))) =
      ∑ k : Leaf 128, testVec τ (.leafO k) * branchCoeff (testVec τ (.leafO k)) 0 := rfl
  have hbl' :
      (∑ k : Leaf 128, testVec τ (.triL k) * testVec τ (.branchL k (.root 126))) =
      ∑ k : Leaf 128, testVec τ (.triL k) * branchCoeff (testVec τ (.triL k)) 0 := rfl
  have hbr' :
      (∑ k : Leaf 128, testVec τ (.triR k) * testVec τ (.branchR k (.root 126))) =
      ∑ k : Leaf 128, testVec τ (.triR k) * branchCoeff (testVec τ (.triR k)) 0 := rfl
  rw [hbo', hbl', hbr']
  set U := rConst * ∑ u : BinTree 127, testVec τ (.upper u) ^ 2 -
    ∑ u : BinTree 127, ∑ v0 : BinTree 127,
      (if treeAdjB u v0 = true then testVec τ (.upper u) * testVec τ (.upper v0) else 0)
  set BO := ∑ k : Leaf 128, (rConst * ∑ u0 : BinTree 126, testVec τ (.branchO k u0) ^ 2 -
    ∑ u0 : BinTree 126, ∑ v0 : BinTree 126,
      (if treeAdjB u0 v0 = true then testVec τ (.branchO k u0) * testVec τ (.branchO k v0) else 0) -
    2 * (testVec τ (.leafO k) * branchCoeff (testVec τ (.leafO k)) 0))
  set BL := ∑ k : Leaf 128, (rConst * ∑ u0 : BinTree 126, testVec τ (.branchL k u0) ^ 2 -
    ∑ u0 : BinTree 126, ∑ v0 : BinTree 126,
      (if treeAdjB u0 v0 = true then testVec τ (.branchL k u0) * testVec τ (.branchL k v0) else 0) -
    2 * (testVec τ (.triL k) * branchCoeff (testVec τ (.triL k)) 0))
  set BR := ∑ k : Leaf 128, (rConst * ∑ u0 : BinTree 126, testVec τ (.branchR k u0) ^ 2 -
    ∑ u0 : BinTree 126, ∑ v0 : BinTree 126,
      (if treeAdjB u0 v0 = true then testVec τ (.branchR k u0) * testVec τ (.branchR k v0) else 0) -
    2 * (testVec τ (.triR k) * branchCoeff (testVec τ (.triR k)) 0))
  have hsplit :
      rConst *
          ((∑ u : BinTree 127, testVec τ (.upper u) ^ 2) + (∑ k : Leaf 128, testVec τ (.leafO k) ^ 2) +
            (∑ k : Leaf 128, testVec τ (.triT k) ^ 2) + (∑ k : Leaf 128, testVec τ (.triL k) ^ 2) +
            (∑ k : Leaf 128, testVec τ (.triR k) ^ 2) +
            (∑ k : Leaf 128, ∑ u : BinTree 126, testVec τ (.branchO k u) ^ 2) +
            (∑ k : Leaf 128, ∑ u : BinTree 126, testVec τ (.branchL k u) ^ 2) +
            ∑ k : Leaf 128, ∑ u : BinTree 126, testVec τ (.branchR k u) ^ 2) -
        ((∑ u : BinTree 127, ∑ v0 : BinTree 127,
            if treeAdjB u v0 = true then testVec τ (.upper u) * testVec τ (.upper v0) else 0) +
          (∑ k : Leaf 128, aConst * testVec τ (.leafO k)) +
          ((∑ k : Leaf 128, aConst * testVec τ (.leafO k)) +
            (∑ k : Leaf 128, testVec τ (.leafO k) * testVec τ (.triT k)) +
            ∑ k : Leaf 128, testVec τ (.leafO k) * branchCoeff (testVec τ (.leafO k)) 0) +
          ((∑ k : Leaf 128, testVec τ (.triT k) * testVec τ (.leafO k)) +
            (∑ k : Leaf 128, testVec τ (.triT k) * testVec τ (.triL k)) +
            ∑ k : Leaf 128, testVec τ (.triT k) * testVec τ (.triR k)) +
          ((∑ k : Leaf 128, testVec τ (.triL k) * testVec τ (.triT k)) +
            (∑ k : Leaf 128, (τ k : ℝ) * testVec τ (.triL k) * testVec τ (.triR k)) +
            ∑ k : Leaf 128, testVec τ (.triL k) * branchCoeff (testVec τ (.triL k)) 0) +
          ((∑ k : Leaf 128, testVec τ (.triR k) * testVec τ (.triT k)) +
            (∑ k : Leaf 128, (τ k : ℝ) * testVec τ (.triR k) * testVec τ (.triL k)) +
            ∑ k : Leaf 128, testVec τ (.triR k) * branchCoeff (testVec τ (.triR k)) 0) +
          ((∑ k : Leaf 128, testVec τ (.leafO k) * branchCoeff (testVec τ (.leafO k)) 0) +
            ∑ k : Leaf 128, ∑ u0 : BinTree 126, ∑ v0 : BinTree 126,
              if treeAdjB u0 v0 = true then testVec τ (.branchO k u0) * testVec τ (.branchO k v0) else 0) +
          ((∑ k : Leaf 128, testVec τ (.triL k) * branchCoeff (testVec τ (.triL k)) 0) +
            ∑ k : Leaf 128, ∑ u0 : BinTree 126, ∑ v0 : BinTree 126,
              if treeAdjB u0 v0 = true then testVec τ (.branchL k u0) * testVec τ (.branchL k v0) else 0) +
          ((∑ k : Leaf 128, testVec τ (.triR k) * branchCoeff (testVec τ (.triR k)) 0) +
            ∑ k : Leaf 128, ∑ u0 : BinTree 126, ∑ v0 : BinTree 126,
              if treeAdjB u0 v0 = true then testVec τ (.branchR k u0) * testVec τ (.branchR k v0) else 0)) =
      U + BO + BL + BR +
      ∑ k : Leaf 128, (
        rConst * (testVec τ (.leafO k) ^ 2 + testVec τ (.triT k) ^ 2 +
          testVec τ (.triL k) ^ 2 + testVec τ (.triR k) ^ 2) -
        2 * aConst * testVec τ (.leafO k) -
        2 * testVec τ (.leafO k) * testVec τ (.triT k) -
        2 * testVec τ (.triT k) * testVec τ (.triL k) -
        2 * testVec τ (.triT k) * testVec τ (.triR k) -
        2 * (τ k : ℝ) * testVec τ (.triL k) * testVec τ (.triR k)) := by
    have hBO_exp :
        BO = rConst * (∑ k : Leaf 128, ∑ u0 : BinTree 126, testVec τ (.branchO k u0) ^ 2) -
          (∑ k : Leaf 128, ∑ u0 : BinTree 126, ∑ v0 : BinTree 126,
            if treeAdjB u0 v0 = true then testVec τ (.branchO k u0) * testVec τ (.branchO k v0) else 0) -
          2 * ∑ k : Leaf 128, testVec τ (.leafO k) * branchCoeff (testVec τ (.leafO k)) 0 := by
      simp only [BO, sum_sub_distrib, ← Finset.mul_sum]
    have hBL_exp :
        BL = rConst * (∑ k : Leaf 128, ∑ u0 : BinTree 126, testVec τ (.branchL k u0) ^ 2) -
          (∑ k : Leaf 128, ∑ u0 : BinTree 126, ∑ v0 : BinTree 126,
            if treeAdjB u0 v0 = true then testVec τ (.branchL k u0) * testVec τ (.branchL k v0) else 0) -
          2 * ∑ k : Leaf 128, testVec τ (.triL k) * branchCoeff (testVec τ (.triL k)) 0 := by
      simp only [BL, sum_sub_distrib, ← Finset.mul_sum]
    have hBR_exp :
        BR = rConst * (∑ k : Leaf 128, ∑ u0 : BinTree 126, testVec τ (.branchR k u0) ^ 2) -
          (∑ k : Leaf 128, ∑ u0 : BinTree 126, ∑ v0 : BinTree 126,
            if treeAdjB u0 v0 = true then testVec τ (.branchR k u0) * testVec τ (.branchR k v0) else 0) -
          2 * ∑ k : Leaf 128, testVec τ (.triR k) * branchCoeff (testVec τ (.triR k)) 0 := by
      simp only [BR, sum_sub_distrib, ← Finset.mul_sum]
    have htri1 :
        (∑ k : Leaf 128, testVec τ (.triT k) * testVec τ (.leafO k)) =
        ∑ k : Leaf 128, testVec τ (.leafO k) * testVec τ (.triT k) :=
      sum_congr rfl (fun k _ => mul_comm _ _)
    have htri2 :
        (∑ k : Leaf 128, testVec τ (.triL k) * testVec τ (.triT k)) =
        ∑ k : Leaf 128, testVec τ (.triT k) * testVec τ (.triL k) :=
      sum_congr rfl (fun k _ => mul_comm _ _)
    have htri3 :
        (∑ k : Leaf 128, testVec τ (.triR k) * testVec τ (.triT k)) =
        ∑ k : Leaf 128, testVec τ (.triT k) * testVec τ (.triR k) :=
      sum_congr rfl (fun k _ => mul_comm _ _)
    have htri4 :
        (∑ k : Leaf 128, (τ k : ℝ) * testVec τ (.triR k) * testVec τ (.triL k)) =
        ∑ k : Leaf 128, (τ k : ℝ) * testVec τ (.triL k) * testVec τ (.triR k) :=
      sum_congr rfl (fun k _ => by ring)
    have hK_exp :
        (∑ k : Leaf 128, (
          rConst * (testVec τ (.leafO k) ^ 2 + testVec τ (.triT k) ^ 2 +
            testVec τ (.triL k) ^ 2 + testVec τ (.triR k) ^ 2) -
          2 * aConst * testVec τ (.leafO k) -
          2 * testVec τ (.leafO k) * testVec τ (.triT k) -
          2 * testVec τ (.triT k) * testVec τ (.triL k) -
          2 * testVec τ (.triT k) * testVec τ (.triR k) -
          2 * (τ k : ℝ) * testVec τ (.triL k) * testVec τ (.triR k))) =
        rConst * ((∑ k : Leaf 128, testVec τ (.leafO k) ^ 2) + (∑ k : Leaf 128, testVec τ (.triT k) ^ 2) +
          (∑ k : Leaf 128, testVec τ (.triL k) ^ 2) + (∑ k : Leaf 128, testVec τ (.triR k) ^ 2)) -
        2 * (∑ k : Leaf 128, aConst * testVec τ (.leafO k)) -
        2 * (∑ k : Leaf 128, testVec τ (.leafO k) * testVec τ (.triT k)) -
        2 * (∑ k : Leaf 128, testVec τ (.triT k) * testVec τ (.triL k)) -
        2 * (∑ k : Leaf 128, testVec τ (.triT k) * testVec τ (.triR k)) -
        2 * (∑ k : Leaf 128, (τ k : ℝ) * testVec τ (.triL k) * testVec τ (.triR k)) := by
      simp only [sum_sub_distrib, sum_add_distrib, mul_add, ← Finset.mul_sum, mul_assoc]
    rw [hBO_exp, hBL_exp, hBR_exp, hK_exp, htri1, htri2, htri3, htri4]
    dsimp only [U]
    ring
  rw [hsplit]
  change U + BO + BL + BR + _ = _
  rw [hU, hbO, hbL, hbR]
  rw [add_assoc (16512 * Real.sqrt 2), ← sum_add_distrib, add_assoc (16512 * Real.sqrt 2),
    ← sum_add_distrib, add_assoc (16512 * Real.sqrt 2), ← sum_add_distrib]
  refine congrArg (16512 * Real.sqrt 2 + ·) (sum_congr rfl (fun k _ => ?_))
  simp only [testVec, kEnergy]
  ring

private lemma twin_energy_sum_neg (σ : Leaf 128 → ℤ)
    (hσ : ∀ k, σ k * σ k = 1) :
    (rConst * (∑ u : VCore, (testVec σ u) ^ 2) -
      (∑ u : VCore, ∑ v : VCore,
        testVec σ u * OMA.S_mo_193658.signingMatrix coreGraph (canonSign σ) u v * testVec σ v)) +
    (rConst * (∑ u : VCore, (testVec (fun k => -σ k) u) ^ 2) -
      (∑ u : VCore, ∑ v : VCore,
        testVec (fun k => -σ k) u * OMA.S_mo_193658.signingMatrix coreGraph (canonSign (fun k => -σ k)) u v *
          testVec (fun k => -σ k) v)) =
      -28 * Real.sqrt 2 := by
  rw [core_energy_eq σ, core_energy_eq (fun k => -σ k)]
  have hsum :
      (∑ k : Leaf 128, kEnergy (σ k : ℝ)) +
        (∑ k : Leaf 128, kEnergy ((-σ k : ℤ) : ℝ)) =
        -33052 * Real.sqrt 2 := by
    rw [← sum_add_distrib]
    have heach :
        (∑ k : Leaf 128, (kEnergy (σ k : ℝ) + kEnergy ((-σ k : ℤ) : ℝ))) =
          ∑ _k : Leaf 128, (-(8263 / 4096 : ℝ) * aConst ^ 2 * bConst) := by
      refine sum_congr rfl (fun k _ => ?_)
      push_cast
      refine kEnergy_add_neg (σ k : ℝ) ?_
      exact_mod_cast hσ k
    rw [heach, sum_leaf_const]
    calc
      (2 : ℝ) ^ 128 * (-(8263 / 4096 : ℝ) * aConst ^ 2 * bConst)
          = -(8263 / 4096 : ℝ) * ((2 : ℝ) ^ 128 * aConst ^ 2) * bConst := by ring
      _ = -(8263 / 4096 : ℝ) * (2 * 128 ^ 2) * bConst := by rw [two_pow_128_mul_aConst_sq]
      _ = -33052 * (2 * bConst) := by ring
      _ = -33052 * Real.sqrt 2 := by rw [two_mul_bConst]
  calc
    16512 * Real.sqrt 2 + (∑ k : Leaf 128, kEnergy (σ k : ℝ)) +
        (16512 * Real.sqrt 2 + ∑ k : Leaf 128, kEnergy ((-σ k : ℤ) : ℝ))
        = 33024 * Real.sqrt 2 + ((∑ k : Leaf 128, kEnergy (σ k : ℝ)) +
            ∑ k : Leaf 128, kEnergy ((-σ k : ℤ) : ℝ)) := by ring
    _ = 33024 * Real.sqrt 2 + (-33052 * Real.sqrt 2) := by rw [hsum]
    _ = -28 * Real.sqrt 2 := by ring

end MO193658Proof

open MO193658Proof Finset in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_193658.main) := by
  intro hmain
  obtain ⟨s, hs, hbound⟩ := hmain VFull fullGraph 3 (by decide) fullGraph_regular
  let s0 : VCore → VCore → ℤ := fun u v => s (u, 0) (v, 0)
  have hs0 : OMA.S_mo_193658.IsSigning s0 := fun u v => hs (u, 0) (v, 0)
  let σ : Leaf 128 → ℤ := triFlux s0
  have hσ_sq : ∀ k, σ k * σ k = 1 := fun k => by
    have hsq : ∀ a b, s0 a b * s0 a b = 1 := fun a b => by
      rcases (hs0 a b).2 with h | h <;> simp [h]
    simp only [σ, triFlux]
    calc
      (s0 (.triT k) (.triL k) * s0 (.triL k) (.triR k) * s0 (.triR k) (.triT k)) *
          (s0 (.triT k) (.triL k) * s0 (.triL k) (.triR k) * s0 (.triR k) (.triT k))
          = (s0 (.triT k) (.triL k) * s0 (.triT k) (.triL k)) *
              (s0 (.triL k) (.triR k) * s0 (.triL k) (.triR k)) *
              (s0 (.triR k) (.triT k) * s0 (.triR k) (.triT k)) := by ring
      _ = 1 := by rw [hsq, hsq, hsq]; ring
  let ns0 : VCore → VCore → ℤ := fun u v => -s0 u v
  have hns0 : OMA.S_mo_193658.IsSigning ns0 := fun u v => by
    rcases hs0 u v with ⟨hsym, h1 | h1⟩
    · exact ⟨by simp [ns0, hsym], Or.inr (by simp [ns0, h1])⟩
    · exact ⟨by simp [ns0, hsym], Or.inl (by simp [ns0, h1])⟩
  have hflux_neg : triFlux ns0 = fun k => -σ k := by
    ext k
    simp only [triFlux, ns0, σ]
    ring
  have hneg_sum := twin_energy_sum_neg σ hσ_sq
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have havg_lt :
      (rConst * (∑ u : VCore, (testVec σ u) ^ 2) -
        (∑ u : VCore, ∑ v : VCore,
          testVec σ u * OMA.S_mo_193658.signingMatrix coreGraph (canonSign σ) u v * testVec σ v)) < 0 ∨
      (rConst * (∑ u : VCore, (testVec (fun k => -σ k) u) ^ 2) -
        (∑ u : VCore, ∑ v : VCore,
          testVec (fun k => -σ k) u * OMA.S_mo_193658.signingMatrix coreGraph (canonSign (fun k => -σ k)) u v *
            testVec (fun k => -σ k) v)) < 0 := by
    by_contra hnot
    push Not at hnot
    linarith
  have lift_quad :
      ∀ (f : VCore → ℝ),
        let x : VFull → ℝ := fun p => if p.2 = 0 then f p.1 else 0
        (∑ p : VFull, x p ^ 2) = (∑ u : VCore, f u ^ 2) ∧
        (∑ p : VFull, ∑ q : VFull, x p * OMA.S_mo_193658.signingMatrix fullGraph s p q * x q) =
          (∑ u : VCore, ∑ v : VCore, f u * OMA.S_mo_193658.signingMatrix coreGraph s0 u v * f v) := by
    intro f x
    constructor
    · rw [Fintype.sum_prod_type]
      refine sum_congr rfl (fun u _ => ?_)
      simp [x]
    · rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      have h1 :
          (∑ u : VCore, ∑ i : Fin 4, ∑ v : VCore, ∑ j : Fin 4,
            x (u, i) * OMA.S_mo_193658.signingMatrix fullGraph s (u, i) (v, j) * x (v, j)) =
            ∑ u : VCore, ∑ v : VCore,
              f u * OMA.S_mo_193658.signingMatrix fullGraph s (u, 0) (v, 0) * f v := by
        refine sum_congr rfl (fun u _ => ?_)
        have hi :
            (∑ i : Fin 4, ∑ v : VCore, ∑ j : Fin 4,
              x (u, i) * OMA.S_mo_193658.signingMatrix fullGraph s (u, i) (v, j) * x (v, j)) =
              ∑ v : VCore, ∑ j : Fin 4,
                f u * OMA.S_mo_193658.signingMatrix fullGraph s (u, 0) (v, j) * x (v, j) := by
          have :
              (∑ i : Fin 4, ∑ v : VCore, ∑ j : Fin 4,
                x (u, i) * OMA.S_mo_193658.signingMatrix fullGraph s (u, i) (v, j) * x (v, j)) =
                ∑ i : Fin 4, (if i = 0 then ∑ v : VCore, ∑ j : Fin 4,
                  f u * OMA.S_mo_193658.signingMatrix fullGraph s (u, 0) (v, j) * x (v, j) else 0) := by
            refine sum_congr rfl (fun i _ => ?_)
            by_cases hi0 : i = 0
            · subst hi0; simp [x]
            · simp [x, hi0]
          rw [this, sum_ite_eq']
          simp
        rw [hi]
        refine sum_congr rfl (fun v _ => ?_)
        have hj :
            (∑ j : Fin 4, f u * OMA.S_mo_193658.signingMatrix fullGraph s (u, 0) (v, j) * x (v, j)) =
              f u * OMA.S_mo_193658.signingMatrix fullGraph s (u, 0) (v, 0) * f v := by
          have :
              (∑ j : Fin 4, f u * OMA.S_mo_193658.signingMatrix fullGraph s (u, 0) (v, j) * x (v, j)) =
                ∑ j : Fin 4, (if j = 0 then
                  f u * OMA.S_mo_193658.signingMatrix fullGraph s (u, 0) (v, 0) * f v else 0) := by
            refine sum_congr rfl (fun j _ => ?_)
            by_cases hj0 : j = 0
            · subst hj0; simp [x]
            · simp [x, hj0]
          rw [this, sum_ite_eq']
          simp
        exact hj
      rw [h1]
      refine sum_congr rfl (fun u _ => sum_congr rfl (fun v _ => ?_))
      unfold OMA.S_mo_193658.signingMatrix
      have hadj : fullGraph.Adj (u, 0) (v, 0) ↔ coreGraph.Adj u v := by
        have hf : fullGraph.Adj (u, 0) (v, 0) ↔ fullAdjB (u, 0) (v, 0) = true := Iff.rfl
        have hc : coreGraph.Adj u v ↔ coreAdjB u v = true := Iff.rfl
        rw [hf, hc]
        simp [fullAdjB, reg4AdjB_irrefl]
      by_cases h : coreGraph.Adj u v
      · have h' : fullGraph.Adj (u, 0) (v, 0) := hadj.2 h
        simp [h, h', s0]
      · have h' : ¬ fullGraph.Adj (u, 0) (v, 0) := mt hadj.1 h
        simp [h, h']
  have hr2 : 2 * Real.sqrt (((3 : ℕ) : ℝ) - 1) = rConst := by
    norm_num [rConst]
  rcases havg_lt with hpos | hneg
  · let f : VCore → ℝ := fun u => (coreSwitch s0 u : ℝ) * testVec σ u
    let x : VFull → ℝ := fun p => if p.2 = 0 then f p.1 else 0
    have hb := hbound x
    rw [hr2] at hb
    obtain ⟨hnorm, hquad⟩ := lift_quad f
    rw [hnorm, hquad] at hb
    have hfnorm : (∑ u : VCore, f u ^ 2) = ∑ u : VCore, (testVec σ u) ^ 2 := by
      refine sum_congr rfl (fun u _ => ?_)
      have hsq : (coreSwitch s0 u : ℝ) ^ 2 = 1 := by
        exact_mod_cast (show coreSwitch s0 u ^ 2 = 1 by rw [sq]; exact coreSwitch_sq s0 hs0 u)
      calc
        f u ^ 2 = (coreSwitch s0 u : ℝ) ^ 2 * (testVec σ u) ^ 2 := by simp [f, mul_pow]
        _ = (testVec σ u) ^ 2 := by rw [hsq, one_mul]
    have hfquad :
        (∑ u : VCore, ∑ v : VCore, f u * OMA.S_mo_193658.signingMatrix coreGraph s0 u v * f v) =
          ∑ u : VCore, ∑ v : VCore,
            testVec σ u * OMA.S_mo_193658.signingMatrix coreGraph (canonSign σ) u v * testVec σ v := by
      refine sum_congr rfl (fun u _ => sum_congr rfl (fun v _ => ?_))
      unfold OMA.S_mo_193658.signingMatrix
      by_cases huv : coreGraph.Adj u v
      · have hsw := coreSwitch_edge s0 hs0 huv
        have hswR : (coreSwitch s0 u : ℝ) * (s0 u v : ℝ) * (coreSwitch s0 v : ℝ) =
            (canonSign σ u v : ℝ) := by
          exact_mod_cast hsw
        simp only [huv, ite_true, f]
        calc
          ((coreSwitch s0 u : ℝ) * testVec σ u) * (s0 u v : ℝ) *
              ((coreSwitch s0 v : ℝ) * testVec σ v)
              = testVec σ u * ((coreSwitch s0 u : ℝ) * (s0 u v : ℝ) * (coreSwitch s0 v : ℝ)) *
                  testVec σ v := by ring
          _ = testVec σ u * (canonSign σ u v : ℝ) * testVec σ v := by rw [hswR]
      · simp [huv]
    rw [hfnorm, hfquad] at hb
    have hle := le_trans (le_abs_self _) hb
    linarith
  · let f : VCore → ℝ := fun u => (coreSwitch ns0 u : ℝ) * testVec (fun k => -σ k) u
    let x : VFull → ℝ := fun p => if p.2 = 0 then f p.1 else 0
    have hb := hbound x
    rw [hr2] at hb
    obtain ⟨hnorm, hquad⟩ := lift_quad f
    rw [hnorm, hquad] at hb
    have hfnorm : (∑ u : VCore, f u ^ 2) = ∑ u : VCore, (testVec (fun k => -σ k) u) ^ 2 := by
      refine sum_congr rfl (fun u _ => ?_)
      have hsq : (coreSwitch ns0 u : ℝ) ^ 2 = 1 := by
        exact_mod_cast (show coreSwitch ns0 u ^ 2 = 1 by rw [sq]; exact coreSwitch_sq ns0 hns0 u)
      calc
        f u ^ 2 = (coreSwitch ns0 u : ℝ) ^ 2 * (testVec (fun k => -σ k) u) ^ 2 := by
          simp [f, mul_pow]
        _ = (testVec (fun k => -σ k) u) ^ 2 := by rw [hsq, one_mul]
    have hfquad :
        -(∑ u : VCore, ∑ v : VCore, f u * OMA.S_mo_193658.signingMatrix coreGraph s0 u v * f v) =
          ∑ u : VCore, ∑ v : VCore,
            testVec (fun k => -σ k) u *
              OMA.S_mo_193658.signingMatrix coreGraph (canonSign (fun k => -σ k)) u v *
              testVec (fun k => -σ k) v := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl (fun u _ => ?_)
      rw [← sum_neg_distrib]
      refine sum_congr rfl (fun v _ => ?_)
      unfold OMA.S_mo_193658.signingMatrix
      by_cases huv : coreGraph.Adj u v
      · have hsw := coreSwitch_edge ns0 hns0 huv
        rw [hflux_neg] at hsw
        have hswR : (coreSwitch ns0 u : ℝ) * (ns0 u v : ℝ) * (coreSwitch ns0 v : ℝ) =
            (canonSign (fun k => -σ k) u v : ℝ) := by
          exact_mod_cast hsw
        simp only [huv, ite_true, f]
        calc
          -(((coreSwitch ns0 u : ℝ) * testVec (fun k => -σ k) u) * (s0 u v : ℝ) *
              ((coreSwitch ns0 v : ℝ) * testVec (fun k => -σ k) v))
              = testVec (fun k => -σ k) u *
                  ((coreSwitch ns0 u : ℝ) * ((-s0 u v : ℤ) : ℝ) * (coreSwitch ns0 v : ℝ)) *
                  testVec (fun k => -σ k) v := by push_cast; ring
          _ = testVec (fun k => -σ k) u * (canonSign (fun k => -σ k) u v : ℝ) *
                testVec (fun k => -σ k) v := by
              change testVec (fun k => -σ k) u *
                ((coreSwitch ns0 u : ℝ) * (ns0 u v : ℝ) * (coreSwitch ns0 v : ℝ)) *
                testVec (fun k => -σ k) v = _
              rw [hswR]
      · simp [huv]
    have hle := le_trans (neg_le_abs _) hb
    rw [hfnorm, hfquad] at hle
    linarith
