import OMAStatements.S_wpc_dynamic_optimality
import Mathlib.Data.List.Pairwise
import Mathlib.Order.Compare

-- Reduction wpc-dynamic-optimality.R3 of step wpc-dynamic-optimality
-- Credit: @bigdegenenergy

/-!
# Static Optimality Special-Case Reduction for Splay Trees

Reduces Sleator and Tarjan's Dynamic Optimality Conjecture (1985, Section 7, Conjecture 1)
to two complementary components after unconditionally discharging BST inorder-preservation
of `splayUp` and totality of `splayCost` on valid binary search trees:

1. `H1` (**Sleator–Tarjan Static Optimality Theorem**, 1985, Theorem 2): On every request
   sequence that accesses every key of `Fin n` at least once, a splay tree starting in any
   valid BST shape is `O(1)`-competitive (with `O(n)` initialization allowance) against the
   static search cost of every static valid BST `staticTree` on `Fin n`.
2. `H2` (**Strictly Dynamic and Sparse-Access Remainder**): The complementary open regime
   in which either at least one key in `Fin n` is never accessed, or the offline execution
   uses rotations to achieve strictly lower cost than every static BST on `Fin n` (including
   Knuth's optimal static binary search tree).
-/

open OMA.S_wpc_dynamic_optimality

namespace OMA.R_wpc_dynamic_optimality_R3

private lemma splayUp_inorder {α : Type} (key : α) :
    ∀ (anc : List (Frame α)) (l r : Tree α),
      (splayUp key l r anc).inorder =
        anc.foldl
          (fun acc f => Frame.casesOn f (fun p s => acc ++ p :: s.inorder)
            (fun s p => s.inorder ++ p :: acc))
          (l.inorder ++ key :: r.inorder) := by
  intro anc
  induction hlen : anc.length using Nat.strong_induction_on generalizing anc with
  | h k ih =>
    intro l r
    match anc with
    | [] => rfl
    | [.fromLeft p s] =>
      simp only [splayUp, Tree.inorder, List.foldl_cons, List.foldl_nil,
        List.append_assoc, List.cons_append]
    | [.fromRight s p] =>
      simp only [splayUp, Tree.inorder, List.foldl_cons, List.foldl_nil,
        List.append_assoc, List.cons_append]
    | .fromLeft p s :: .fromLeft g u :: rest =>
      simp only [splayUp, List.foldl_cons]
      rw [ih rest.length (by subst hlen; simp; omega) rest rfl]
      simp only [Tree.inorder, List.append_assoc, List.cons_append]
    | .fromRight s p :: .fromRight u g :: rest =>
      simp only [splayUp, List.foldl_cons]
      rw [ih rest.length (by subst hlen; simp; omega) rest rfl]
      simp only [Tree.inorder, List.append_assoc, List.cons_append]
    | .fromLeft p s :: .fromRight u g :: rest =>
      simp only [splayUp, List.foldl_cons]
      rw [ih rest.length (by subst hlen; simp; omega) rest rfl]
      simp only [Tree.inorder, List.append_assoc, List.cons_append]
    | .fromRight s p :: .fromLeft g u :: rest =>
      simp only [splayUp, List.foldl_cons]
      rw [ih rest.length (by subst hlen; simp; omega) rest rfl]
      simp only [Tree.inorder, List.append_assoc, List.cons_append]

private lemma search_of_sorted_mem {n : ℕ} (target : Fin n) (t : Tree (Fin n)) :
    t.inorder.Pairwise (· < ·) → target ∈ t.inorder →
    ∀ anc : List (Frame (Fin n)),
      ∃ hit : SearchHit (Fin n),
        search target t anc = some hit ∧
        hit.ancestors.foldl
          (fun acc f => Frame.casesOn f (fun p s => acc ++ p :: s.inorder)
            (fun s p => s.inorder ++ p :: acc))
          (hit.left.inorder ++ hit.key :: hit.right.inorder) =
        anc.foldl
          (fun acc f => Frame.casesOn f (fun p s => acc ++ p :: s.inorder)
            (fun s p => s.inorder ++ p :: acc))
          t.inorder := by
  induction t with
  | empty =>
    intro _ hmem
    simp [Tree.inorder] at hmem
  | node l k r ihl ihr =>
    intro hsort hmem anc
    simp only [Tree.inorder] at hsort hmem
    rw [List.pairwise_append] at hsort
    rcases hsort with ⟨hl_sort, hkr_sort, hl_lt_kr⟩
    rw [List.pairwise_cons] at hkr_sort
    rcases hkr_sort with ⟨hk_lt_r, hr_sort⟩
    rcases lt_trichotomy target k with hlt | heq | hgt
    · have hcmp : compare target k = .lt := compare_lt_iff_lt.mpr hlt
      have hmem_l : target ∈ l.inorder := by
        rcases List.mem_append.mp hmem with hl | hkr
        · exact hl
        · rcases List.mem_cons.mp hkr with rfl | hr
          · exact absurd hlt (lt_irrefl _)
          · exact absurd (lt_trans hlt (hk_lt_r target hr)) (lt_irrefl _)
      obtain ⟨hit, hsearch, hfr⟩ := ihl hl_sort hmem_l (.fromLeft k r :: anc)
      refine ⟨hit, ?_, ?_⟩
      · simp only [search, hcmp]
        exact hsearch
      · simpa only [List.foldl_cons, Tree.inorder] using hfr
    · have hcmp : compare target k = .eq := compare_eq_iff_eq.mpr heq
      refine ⟨⟨l, k, r, anc⟩, ?_, rfl⟩
      simp only [search, hcmp]
    · have hcmp : compare target k = .gt := compare_gt_iff_gt.mpr hgt
      have hmem_r : target ∈ r.inorder := by
        rcases List.mem_append.mp hmem with hl | hkr
        · have htk : target < k := hl_lt_kr target hl k List.mem_cons_self
          exact absurd (lt_trans hgt htk) (lt_irrefl _)
        · rcases List.mem_cons.mp hkr with rfl | hr
          · exact absurd hgt (lt_irrefl _)
          · exact hr
      obtain ⟨hit, hsearch, hfr⟩ := ihr hr_sort hmem_r (.fromRight l k :: anc)
      refine ⟨hit, ?_, ?_⟩
      · simp only [search, hcmp]
        exact hsearch
      · simpa only [List.foldl_cons, Tree.inorder] using hfr

private lemma pairwise_lt_finRange (n : ℕ) : (List.finRange n).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.getElem_finRange, Fin.lt_def]
  exact hij

private lemma exists_splayCost_of_isBST {n : ℕ} (requests : List (Fin n)) :
    ∀ initial : Tree (Fin n), IsBST initial → ∃ cost : ℕ, splayCost requests initial = some cost := by
  induction requests with
  | nil =>
    intro _ _
    exact ⟨0, rfl⟩
  | cons target rest ih =>
    intro initial hbst
    have hsort : initial.inorder.Pairwise (· < ·) := by
      rw [hbst]
      exact pairwise_lt_finRange n
    have hmem : target ∈ initial.inorder := by
      rw [hbst]
      exact List.mem_finRange target
    obtain ⟨hit, hsearch, hfr⟩ := search_of_sorted_mem target initial hsort hmem []
    have hnext_bst : IsBST (splayUp hit.key hit.left hit.right hit.ancestors) := by
      unfold IsBST
      rw [splayUp_inorder]
      exact hfr.trans hbst
    obtain ⟨rem, hrem⟩ := ih (splayUp hit.key hit.left hit.right hit.ancestors) hnext_bst
    refine ⟨1 + 2 * hit.ancestors.length + rem, ?_⟩
    simp [splayCost, hsearch, hrem]

/-- Sleator and Tarjan's Static Optimality Theorem (1985, Theorem 2):
when every key in `Fin n` is accessed at least once, a splay tree starting in any valid BST
shape performs within `O(1)` of the search cost of every static valid BST `staticTree`
(plus `O(n)` initialization). -/
def H1 : Prop :=
  ∃ C D : ℕ, 0 < C ∧
    ∀ (n : ℕ) (initial staticTree : Tree (Fin n)) (requests : List (Fin n)) (cost : ℕ),
      IsBST initial → IsBST staticTree → (∀ x : Fin n, x ∈ requests) →
        splayCost requests initial = some cost →
          cost ≤ C * (requests.map fun x =>
            ((search x staticTree []).map fun hit => 1 + hit.ancestors.length).getD 0).sum + D * n

/-- Complementary open regime of the Dynamic Optimality Conjecture: either at least one key
in `Fin n` is never accessed, or the offline execution uses rotations to achieve strictly lower
cost than every static valid BST on `Fin n`. -/
def H2 : Prop :=
  ∃ C D : ℕ, 0 < C ∧
    ∀ (n : ℕ) (initial : Tree (Fin n)) (requests : List (Fin n)) (cost : ℕ),
      IsBST initial → splayCost requests initial = some cost →
        ∀ (offlineInitial : Tree (Fin n)) (offlineCost : ℕ),
          IsBST offlineInitial → OfflineRun offlineInitial requests offlineCost →
            ((∃ x : Fin n, x ∉ requests) ∨
              ∀ staticTree : Tree (Fin n), IsBST staticTree →
                offlineCost < (requests.map fun x =>
                  ((search x staticTree []).map fun hit =>
                    1 + hit.ancestors.length).getD 0).sum) →
            cost ≤ C * offlineCost + D * n

theorem main : H1 → H2 → type_of% @OMA.S_wpc_dynamic_optimality.main := by
  intro h1 h2
  obtain ⟨C₁, D₁, hC₁, hStatic⟩ := h1
  obtain ⟨C₂, D₂, _, hRem⟩ := h2
  refine ⟨max C₁ C₂, max D₁ D₂, lt_of_lt_of_le hC₁ (Nat.le_max_left C₁ C₂), ?_⟩
  intro n initial requests hinit
  obtain ⟨cost, hcost⟩ := exists_splayCost_of_isBST requests initial hinit
  refine ⟨cost, hcost, ?_⟩
  intro offlineInitial offlineCost hoffBST hrun
  by_cases hsurj : ∀ x : Fin n, x ∈ requests
  · by_cases hbeat : ∃ staticTree : Tree (Fin n),
        IsBST staticTree ∧
        (requests.map fun x =>
          ((search x staticTree []).map fun hit =>
            1 + hit.ancestors.length).getD 0).sum ≤ offlineCost
    · obtain ⟨staticTree, hstBST, hstLe⟩ := hbeat
      have hle₁ := hStatic n initial staticTree requests cost hinit hstBST hsurj hcost
      calc cost
        _ ≤ C₁ * (requests.map fun x =>
              ((search x staticTree []).map fun hit =>
                1 + hit.ancestors.length).getD 0).sum + D₁ * n := hle₁
        _ ≤ C₁ * offlineCost + D₁ * n :=
            Nat.add_le_add_right (Nat.mul_le_mul_left C₁ hstLe) (D₁ * n)
        _ ≤ max C₁ C₂ * offlineCost + max D₁ D₂ * n :=
            Nat.add_le_add
              (Nat.mul_le_mul_right offlineCost (Nat.le_max_left C₁ C₂))
              (Nat.mul_le_mul_right n (Nat.le_max_left D₁ D₂))
    · have hallLt : ∀ staticTree : Tree (Fin n),
          IsBST staticTree →
          offlineCost < (requests.map fun x =>
            ((search x staticTree []).map fun hit =>
              1 + hit.ancestors.length).getD 0).sum := by
        intro staticTree hstBST
        exact Nat.lt_of_not_ge fun hle => hbeat ⟨staticTree, hstBST, hle⟩
      have hle₂ :=
        hRem n initial requests cost hinit hcost offlineInitial offlineCost hoffBST hrun
          (Or.inr hallLt)
      calc cost
        _ ≤ C₂ * offlineCost + D₂ * n := hle₂
        _ ≤ max C₁ C₂ * offlineCost + max D₁ D₂ * n :=
            Nat.add_le_add
              (Nat.mul_le_mul_right offlineCost (Nat.le_max_right C₁ C₂))
              (Nat.mul_le_mul_right n (Nat.le_max_right D₁ D₂))
  · have hle₂ :=
      hRem n initial requests cost hinit hcost offlineInitial offlineCost hoffBST hrun
        (Or.inl (Classical.not_forall.mp hsurj))
    calc cost
      _ ≤ C₂ * offlineCost + D₂ * n := hle₂
      _ ≤ max C₁ C₂ * offlineCost + max D₁ D₂ * n :=
          Nat.add_le_add
            (Nat.mul_le_mul_right offlineCost (Nat.le_max_right C₁ C₂))
            (Nat.mul_le_mul_right n (Nat.le_max_right D₁ D₂))

end OMA.R_wpc_dynamic_optimality_R3
