import OMAStatements.S_oeis_a250881
import Mathlib

-- Proof of the formulas of OEIS A250881 (statement by @ivillar).
-- Idea: the conditions only involve consecutive lines, so the count is a walk count on lines (transfer matrix).
-- The lines are grouped into classes such that the number of successors in each class depends only on the class
-- (checked by decide); the class counts V n c then satisfy an explicit linear system, from which the recurrence
-- follows by linear algebra, and the g.f. and the closed form follow from the recurrence and initial values.

namespace OMAA250881Helpers

open OMA.S_oeis_a250881

/-- The lines of the array (the states of the transfer matrix). -/
abbrev R := Fin 5 → Fin 4

abbrev ok (_r : R) : Prop := True

abbrev ini (_r : R) : Prop := True

/-- Quantifier-free form of `BlockOK`: the two conditions for each of the 4 pairs of consecutive rows. -/
def BlockFast (u v : Fin 5 → Fin 4) : Prop :=
  (((v 0 : ℤ) - (u 0 : ℤ) ≤ (v 1 : ℤ) - (u 1 : ℤ)) ∧ (u 1 : ℕ) + (u 0 : ℕ) ≤ (v 1 : ℕ) + (v 0 : ℕ)) ∧
  (((v 1 : ℤ) - (u 1 : ℤ) ≤ (v 2 : ℤ) - (u 2 : ℤ)) ∧ (u 2 : ℕ) + (u 1 : ℕ) ≤ (v 2 : ℕ) + (v 1 : ℕ)) ∧
  (((v 2 : ℤ) - (u 2 : ℤ) ≤ (v 3 : ℤ) - (u 3 : ℤ)) ∧ (u 3 : ℕ) + (u 2 : ℕ) ≤ (v 3 : ℕ) + (v 2 : ℕ)) ∧
  (((v 3 : ℤ) - (u 3 : ℤ) ≤ (v 4 : ℤ) - (u 4 : ℤ)) ∧ (u 4 : ℕ) + (u 3 : ℕ) ≤ (v 4 : ℕ) + (v 3 : ℕ))

instance (u v : Fin 5 → Fin 4) : Decidable (BlockFast u v) := by unfold BlockFast; infer_instance

theorem blk_iff (u v : Fin 5 → Fin 4) : BlockOK u v ↔ BlockFast u v := by
  unfold BlockOK BlockFast
  constructor
  · intro h
    exact ⟨h 0 1 (by decide), h 1 2 (by decide), h 2 3 (by decide), h 3 4 (by decide)⟩
  · rintro ⟨h0, h1, h2, h3⟩ i i' e1
    have hi : (i : ℕ) < 4 := by have := i'.isLt; omega
    have hi1 : (i : ℕ) + 1 < 5 := by omega
    have e1' : i' = ⟨i + 1, hi1⟩ := Fin.ext e1
    subst e1'
    obtain ⟨iv, hiv⟩ := i
    have hi' : iv < 4 := hi
    interval_cases iv
    · exact h0
    · exact h1
    · exact h2
    · exact h3

abbrev compat (r s : R) : Prop := BlockFast r s

abbrev Walk {n : ℕ} (x : Fin (n + 1) → R) : Prop :=
  (∀ i, ok (x i)) ∧ ∀ i : Fin n, compat (x i.castSucc) (x i.succ)

theorem walk_cons (n : ℕ) (r : R) (y : Fin (n + 1) → R) :
    Walk (Fin.cons r y : Fin (n + 2) → R) ↔ ok r ∧ compat r (y 0) ∧ Walk y := by
  simp only [Walk, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, Fin.castSucc_zero,
    ← Fin.succ_castSucc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨h1, ?_, h2, h4⟩
    simpa using h3
  · rintro ⟨h1, h3, h2, h4⟩
    refine ⟨⟨h1, h2⟩, ?_, h4⟩
    simpa using h3

def F (n : ℕ) (s : R) : ℕ := ∑ y : Fin (n + 1) → R, if Walk y ∧ y 0 = s then 1 else 0

theorem F_zero (s : R) : F 0 s = if ok s then 1 else 0 := by
  unfold F
  rw [← (Equiv.funUnique (Fin 1) R).symm.sum_comp]
  have h : ∀ r : R, (if Walk ((Equiv.funUnique (Fin 1) R).symm r) ∧
      (Equiv.funUnique (Fin 1) R).symm r 0 = s then 1 else 0) = if r = s then (if ok s then 1 else 0) else 0 := by
    intro r
    simp only [Equiv.funUnique_symm_apply, Walk, IsEmpty.forall_iff, and_true]
    by_cases hr : r = s
    · subst hr; simp
    · simp [hr]
  rw [Finset.sum_congr rfl (fun r _ => h r), Finset.sum_ite_eq']
  simp

theorem F_succ (n : ℕ) (s : R) :
    F (n + 1) s = ∑ t : R, if ok s ∧ compat s t then F n t else 0 := by
  have lhs : F (n + 1) s = ∑ y : Fin (n + 1) → R, if ok s ∧ compat s (y 0) ∧ Walk y then 1 else 0 := by
    unfold F
    rw [← (Fin.consEquiv (fun _ : Fin (n + 2) => R)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    have h : ∀ r : R, (if Walk ((Fin.consEquiv (fun _ : Fin (n + 2) => R)) (r, y)) ∧
        (Fin.consEquiv (fun _ : Fin (n + 2) => R)) (r, y) 0 = s then 1 else 0) =
        if r = s then (if ok s ∧ compat s (y 0) ∧ Walk y then 1 else 0) else 0 := by
      intro r
      rw [show (Fin.consEquiv (fun _ : Fin (n + 2) => R)) (r, y) = (Fin.cons r y : Fin (n + 2) → R)
        from rfl]
      simp only [walk_cons, Fin.cons_zero]
      by_cases hr : r = s
      · subst hr
        rw [if_pos rfl]
        exact if_congr ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩ rfl rfl
      · rw [if_neg hr, if_neg (show ¬((ok r ∧ compat r (y 0) ∧ Walk y) ∧ r = s) from fun h => hr h.2)]
    rw [Finset.sum_congr rfl (fun r _ => h r), Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
  rw [lhs]
  unfold F
  have h2 : ∀ t : R, (if ok s ∧ compat s t then
      ∑ y : Fin (n + 1) → R, (if Walk y ∧ y 0 = t then 1 else 0) else 0) =
      ∑ y : Fin (n + 1) → R, if y 0 = t then (if ok s ∧ compat s (y 0) ∧ Walk y then 1 else 0) else 0 := by
    intro t
    split_ifs with ht
    · apply Finset.sum_congr rfl
      intro y _
      by_cases hy : y 0 = t
      · subst hy
        rw [if_pos (rfl : y 0 = y 0)]
        exact if_congr ⟨fun h => ⟨ht.1, ht.2, h.1⟩, fun h => ⟨h.2.2, rfl⟩⟩ rfl rfl
      · rw [if_neg hy, if_neg (show ¬(Walk y ∧ y 0 = t) from fun h => hy h.2)]
    · symm
      apply Finset.sum_eq_zero
      intro y _
      by_cases hy : y 0 = t
      · subst hy; rw [if_pos rfl, if_neg (fun h => ht ⟨h.1, h.2.1⟩)]
      · rw [if_neg hy]
  rw [Finset.sum_congr rfl (fun t _ => h2 t), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]

theorem good_iff (n : ℕ) (x : Fin (n + 1) → R) : Good x ↔ Walk x ∧ ini (x 0) := by
  unfold Good
  constructor
  · intro h2
    exact ⟨⟨fun _ => trivial, fun i => (blk_iff _ _).mp (h2 i.castSucc i.succ (by simp))⟩, trivial⟩
  · rintro ⟨⟨-, h2⟩, -⟩
    intro i j hij
    have hi : (i : ℕ) < n := by have := j.isLt; omega
    have e1 : (⟨i, hi⟩ : Fin n).castSucc = i := Fin.ext rfl
    have e2 : (⟨i, hi⟩ : Fin n).succ = j := Fin.ext (by simp [hij])
    have := h2 ⟨i, hi⟩
    rw [e1, e2] at this
    exact (blk_iff _ _).mpr (this)

/-- The class table, indexed by the entries of a line. -/
noncomputable def clsT : List (List (List (List (List ℕ)))) :=
  [[[[[0, 1, 2, 3], [4, 1, 2, 3], [5, 6, 2, 3], [7, 8, 9, 3]], [[10, 1, 2, 3], [4, 1, 2, 3], [5, 6, 2, 3], [7, 8, 9, 3]], [[11, 12, 2, 3], [13, 12, 2, 3], [5, 6, 2, 3], [7, 8, 9, 3]], [[14, 15, 16, 3], [17, 15, 16, 3], [18, 19, 16, 3], [7, 8, 9, 3]]], [[[20, 1, 2, 3], [4, 1, 2, 3], [5, 6, 2, 3], [7, 8, 9, 3]], [[10, 1, 2, 3], [4, 1, 2, 3], [5, 6, 2, 3], [7, 8, 9, 3]], [[11, 12, 2, 3], [13, 12, 2, 3], [5, 6, 2, 3], [7, 8, 9, 3]], [[14, 15, 16, 3], [17, 15, 16, 3], [18, 19, 16, 3], [7, 8, 9, 3]]], [[[21, 22, 2, 3], [23, 22, 2, 3], [5, 6, 2, 3], [7, 8, 9, 3]], [[24, 22, 2, 3], [23, 22, 2, 3], [5, 6, 2, 3], [7, 8, 9, 3]], [[11, 12, 2, 3], [13, 12, 2, 3], [5, 6, 2, 3], [7, 8, 9, 3]], [[14, 15, 16, 3], [17, 15, 16, 3], [18, 19, 16, 3], [7, 8, 9, 3]]], [[[25, 26, 27, 3], [28, 26, 27, 3], [29, 30, 27, 3], [7, 8, 9, 3]], [[31, 26, 27, 3], [28, 26, 27, 3], [29, 30, 27, 3], [7, 8, 9, 3]], [[32, 33, 27, 3], [34, 33, 27, 3], [29, 30, 27, 3], [7, 8, 9, 3]], [[14, 15, 16, 3], [17, 15, 16, 3], [18, 19, 16, 3], [7, 8, 9, 3]]]], [[[[35, 36, 37, 3], [38, 36, 37, 3], [39, 40, 37, 3], [7, 8, 9, 3]], [[41, 36, 37, 3], [38, 36, 37, 3], [39, 40, 37, 3], [7, 8, 9, 3]], [[42, 43, 37, 3], [44, 43, 37, 3], [39, 40, 37, 3], [7, 8, 9, 3]], [[14, 15, 16, 3], [17, 15, 16, 3], [18, 19, 16, 3], [7, 8, 9, 3]]], [[[45, 36, 37, 3], [38, 36, 37, 3], [39, 40, 37, 3], [7, 8, 9, 3]], [[41, 36, 37, 3], [38, 36, 37, 3], [39, 40, 37, 3], [7, 8, 9, 3]], [[42, 43, 37, 3], [44, 43, 37, 3], [39, 40, 37, 3], [7, 8, 9, 3]], [[14, 15, 16, 3], [17, 15, 16, 3], [18, 19, 16, 3], [7, 8, 9, 3]]], [[[46, 47, 37, 3], [48, 47, 37, 3], [39, 40, 37, 3], [7, 8, 9, 3]], [[49, 47, 37, 3], [48, 47, 37, 3], [39, 40, 37, 3], [7, 8, 9, 3]], [[42, 43, 37, 3], [44, 43, 37, 3], [39, 40, 37, 3], [7, 8, 9, 3]], [[14, 15, 16, 3], [17, 15, 16, 3], [18, 19, 16, 3], [7, 8, 9, 3]]], [[[25, 26, 27, 3], [28, 26, 27, 3], [29, 30, 27, 3], [7, 8, 9, 3]], [[31, 26, 27, 3], [28, 26, 27, 3], [29, 30, 27, 3], [7, 8, 9, 3]], [[32, 33, 27, 3], [34, 33, 27, 3], [29, 30, 27, 3], [7, 8, 9, 3]], [[14, 15, 16, 3], [17, 15, 16, 3], [18, 19, 16, 3], [7, 8, 9, 3]]]], [[[[35, 36, 37, 3], [38, 36, 37, 3], [39, 40, 37, 3], [7, 8, 9, 3]], [[41, 36, 37, 3], [38, 36, 37, 3], [39, 40, 37, 3], [7, 8, 9, 3]], [[42, 43, 37, 3], [44, 43, 37, 3], [39, 40, 37, 3], [7, 8, 9, 3]], [[14, 15, 16, 3], [17, 15, 16, 3], [18, 19, 16, 3], [7, 8, 9, 3]]], [[[45, 36, 37, 3], [38, 36, 37, 3], [39, 40, 37, 3], [7, 8, 9, 3]], [[41, 36, 37, 3], [38, 36, 37, 3], [39, 40, 37, 3], [7, 8, 9, 3]], [[42, 43, 37, 3], [44, 43, 37, 3], [39, 40, 37, 3], [7, 8, 9, 3]], [[14, 15, 16, 3], [17, 15, 16, 3], [18, 19, 16, 3], [7, 8, 9, 3]]], [[[46, 47, 37, 3], [48, 47, 37, 3], [39, 40, 37, 3], [7, 8, 9, 3]], [[49, 47, 37, 3], [48, 47, 37, 3], [39, 40, 37, 3], [7, 8, 9, 3]], [[42, 43, 37, 3], [44, 43, 37, 3], [39, 40, 37, 3], [7, 8, 9, 3]], [[14, 15, 16, 3], [17, 15, 16, 3], [18, 19, 16, 3], [7, 8, 9, 3]]], [[[25, 26, 27, 3], [28, 26, 27, 3], [29, 30, 27, 3], [7, 8, 9, 3]], [[31, 26, 27, 3], [28, 26, 27, 3], [29, 30, 27, 3], [7, 8, 9, 3]], [[32, 33, 27, 3], [34, 33, 27, 3], [29, 30, 27, 3], [7, 8, 9, 3]], [[14, 15, 16, 3], [17, 15, 16, 3], [18, 19, 16, 3], [7, 8, 9, 3]]]], [[[[0, 1, 2, 3], [4, 1, 2, 3], [5, 6, 2, 3], [7, 8, 9, 3]], [[10, 1, 2, 3], [4, 1, 2, 3], [5, 6, 2, 3], [7, 8, 9, 3]], [[11, 12, 2, 3], [13, 12, 2, 3], [5, 6, 2, 3], [7, 8, 9, 3]], [[14, 15, 16, 3], [17, 15, 16, 3], [18, 19, 16, 3], [7, 8, 9, 3]]], [[[20, 1, 2, 3], [4, 1, 2, 3], [5, 6, 2, 3], [7, 8, 9, 3]], [[10, 1, 2, 3], [4, 1, 2, 3], [5, 6, 2, 3], [7, 8, 9, 3]], [[11, 12, 2, 3], [13, 12, 2, 3], [5, 6, 2, 3], [7, 8, 9, 3]], [[14, 15, 16, 3], [17, 15, 16, 3], [18, 19, 16, 3], [7, 8, 9, 3]]], [[[21, 22, 2, 3], [23, 22, 2, 3], [5, 6, 2, 3], [7, 8, 9, 3]], [[24, 22, 2, 3], [23, 22, 2, 3], [5, 6, 2, 3], [7, 8, 9, 3]], [[11, 12, 2, 3], [13, 12, 2, 3], [5, 6, 2, 3], [7, 8, 9, 3]], [[14, 15, 16, 3], [17, 15, 16, 3], [18, 19, 16, 3], [7, 8, 9, 3]]], [[[25, 26, 27, 3], [28, 26, 27, 3], [29, 30, 27, 3], [7, 8, 9, 3]], [[31, 26, 27, 3], [28, 26, 27, 3], [29, 30, 27, 3], [7, 8, 9, 3]], [[32, 33, 27, 3], [34, 33, 27, 3], [29, 30, 27, 3], [7, 8, 9, 3]], [[14, 15, 16, 3], [17, 15, 16, 3], [18, 19, 16, 3], [7, 8, 9, 3]]]]]

/-- The class of a line: lines of the same class have the same number of successors in each class. -/
noncomputable def cls (r : R) : ℕ := (((((clsT).getD (r 0 : ℕ) []).getD (r 1 : ℕ) []).getD (r 2 : ℕ) []).getD (r 3 : ℕ) []).getD (r 4 : ℕ) 0

/-- Mt i j: the number of successors in class j of a line of class i. -/
noncomputable def Mt (i j : ℕ) : ℕ :=
  (([[1, 4, 10, 35, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, 4, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 1, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, 4, 15, 1, 0, 3, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 1, 5, 0, 1, 1, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 1, 5, 0, 0, 1, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 2, 7, 25, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    [0, 0, 3, 13, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 3, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 2, 9, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 2, 9, 0, 0, 1, 0, 0, 4, 0, 0, 1, 1, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 3, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 2, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 2, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 3, 9, 31, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    [0, 0, 6, 22, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 0, 0, 0, 2, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 3, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 3, 12, 0, 0, 2, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 5, 19, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 4, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 6, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 3, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 3, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 5, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 5, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, 5, 44, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 1, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 1, 19, 0, 0, 1, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 1, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 6, 0, 0, 0, 0, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 6, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 2, 32, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 9, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 4, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0],
    [0, 0, 3, 40, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 3, 12, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0],
    [0, 0, 0, 28, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 0, 0],
    [0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    [0, 0, 0, 15, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 3, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 1, 0],
    [0, 0, 0, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 3, 0, 0, 0, 5, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 1]] : List (List ℕ)).getD i []).getD j 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- V n c: the number of walks of n + 1 lines starting at a given line of class c. -/
noncomputable def V : ℕ → ℕ → ℕ
  | 0, c => ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] : List ℕ).getD c 0
  | n + 1, c => ∑ j ∈ Finset.range 50, Mt c j * V n j

theorem V_s0 (n : ℕ) : V (n + 1) 0 = V n 0 + 4 * V n 1 + 10 * V n 2 + 35 * V n 3 + V n 36 + 5 * V n 37 := by
  simp only [V]
  simp only [Mt, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero,
    List.getD_cons_succ, zero_mul, one_mul, zero_add, add_zero]
theorem V_s1 (n : ℕ) : V (n + 1) 1 = V n 1 + 4 * V n 2 + 15 * V n 3 + V n 37 := by
  simp only [V]
  simp only [Mt, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero,
    List.getD_cons_succ, zero_mul, one_mul, zero_add, add_zero]
theorem V_s2 (n : ℕ) : V (n + 1) 2 = V n 2 + 5 * V n 3 := by
  simp only [V]
  simp only [Mt, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero,
    List.getD_cons_succ, zero_mul, one_mul, zero_add, add_zero]
theorem V_s3 (n : ℕ) : V (n + 1) 3 = V n 3 := by
  simp only [V]
  simp only [Mt, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero,
    List.getD_cons_succ, zero_mul, one_mul, zero_add, add_zero]
theorem V_s4 (n : ℕ) : V (n + 1) 4 = V n 1 + 4 * V n 2 + 15 * V n 3 + V n 4 + 3 * V n 6 + 10 * V n 9 + V n 37 + V n 40 := by
  simp only [V]
  simp only [Mt, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero,
    List.getD_cons_succ, zero_mul, one_mul, zero_add, add_zero]
theorem V_s5 (n : ℕ) : V (n + 1) 5 = V n 2 + 5 * V n 3 + V n 5 + V n 6 + 4 * V n 8 + 4 * V n 9 := by
  simp only [V]
  simp only [Mt, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero,
    List.getD_cons_succ, zero_mul, one_mul, zero_add, add_zero]
theorem V_s6 (n : ℕ) : V (n + 1) 6 = V n 2 + 5 * V n 3 + V n 6 + 4 * V n 9 := by
  simp only [V]
  simp only [Mt, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero,
    List.getD_cons_succ, zero_mul, one_mul, zero_add, add_zero]
theorem V_s7 (n : ℕ) : V (n + 1) 7 = V n 3 + V n 7 + V n 8 + V n 9 := by
  simp only [V]
  simp only [Mt, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero,
    List.getD_cons_succ, zero_mul, one_mul, zero_add, add_zero]
theorem V_s8 (n : ℕ) : V (n + 1) 8 = V n 3 + V n 8 + V n 9 := by
  simp only [V]
  simp only [Mt, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero,
    List.getD_cons_succ, zero_mul, one_mul, zero_add, add_zero]
theorem V_s9 (n : ℕ) : V (n + 1) 9 = V n 3 + V n 9 := by
  simp only [V]
  simp only [Mt, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero,
    List.getD_cons_succ, zero_mul, one_mul, zero_add, add_zero]
theorem V_s10 (n : ℕ) : V (n + 1) 10 = 2 * V n 1 + 7 * V n 2 + 25 * V n 3 + V n 10 + 2 * V n 12 + 6 * V n 16 + 2 * V n 37 + V n 43 := by
  simp only [V]
  simp only [Mt, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero,
    List.getD_cons_succ, zero_mul, one_mul, zero_add, add_zero]
theorem V_s11 (n : ℕ) : V (n + 1) 11 = 3 * V n 2 + 13 * V n 3 + V n 11 + 2 * V n 12 + 3 * V n 15 + 6 * V n 16 := by
  simp only [V]
  simp only [Mt, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero,
    List.getD_cons_succ, zero_mul, one_mul, zero_add, add_zero]
theorem V_s12 (n : ℕ) : V (n + 1) 12 = 2 * V n 2 + 9 * V n 3 + V n 12 + 3 * V n 16 := by
  simp only [V]
  simp only [Mt, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero,
    List.getD_cons_succ, zero_mul, one_mul, zero_add, add_zero]
theorem V_s13 (n : ℕ) : V (n + 1) 13 = 2 * V n 2 + 9 * V n 3 + V n 6 + 4 * V n 9 + V n 12 + V n 13 + 3 * V n 16 + 3 * V n 19 := by
  simp only [V]
  simp only [Mt, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero,
    List.getD_cons_succ, zero_mul, one_mul, zero_add, add_zero]
theorem V_s14 (n : ℕ) : V (n + 1) 14 = 4 * V n 3 + V n 14 + 2 * V n 15 + 3 * V n 16 := by
  simp only [V]
  simp only [Mt, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero,
    List.getD_cons_succ, zero_mul, one_mul, zero_add, add_zero]
theorem V_s15 (n : ℕ) : V (n + 1) 15 = 3 * V n 3 + V n 15 + 2 * V n 16 := by
  simp only [V]
  simp only [Mt, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero,
    List.getD_cons_succ, zero_mul, one_mul, zero_add, add_zero]
theorem V_s16 (n : ℕ) : V (n + 1) 16 = 2 * V n 3 + V n 16 := by
  simp only [V]
  simp only [Mt, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero,
    List.getD_cons_succ, zero_mul, one_mul, zero_add, add_zero]
theorem V_s17 (n : ℕ) : V (n + 1) 17 = 3 * V n 3 + V n 9 + V n 15 + 2 * V n 16 + V n 17 + V n 19 := by
  simp only [V]
  simp only [Mt, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero,
    List.getD_cons_succ, zero_mul, one_mul, zero_add, add_zero]
theorem V_s18 (n : ℕ) : V (n + 1) 18 = 2 * V n 3 + V n 8 + V n 9 + V n 16 + V n 18 + V n 19 := by
  simp only [V]
  simp only [Mt, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero,
    List.getD_cons_succ, zero_mul, one_mul, zero_add, add_zero]
theorem V_s19 (n : ℕ) : V (n + 1) 19 = 2 * V n 3 + V n 9 + V n 16 + V n 19 := by
  simp only [V]
  simp only [Mt, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero,
    List.getD_cons_succ, zero_mul, one_mul, zero_add, add_zero]
theorem V_s20 (n : ℕ) : V (n + 1) 20 = 3 * V n 1 + 9 * V n 2 + 31 * V n 3 + V n 20 + V n 22 + 3 * V n 27 + 3 * V n 37 + V n 47 := by
  simp only [V]
  simp only [Mt, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero,
    List.getD_cons_succ, zero_mul, one_mul, zero_add, add_zero]
theorem V_s21 (n : ℕ) : V (n + 1) 21 = 6 * V n 2 + 22 * V n 3 + V n 21 + 3 * V n 22 + 2 * V n 26 + 6 * V n 27 := by
  simp only [V]
  simp only [Mt, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero,
    List.getD_cons_succ, zero_mul, one_mul, zero_add, add_zero]
theorem V_s22 (n : ℕ) : V (n + 1) 22 = 3 * V n 2 + 12 * V n 3 + V n 22 + 2 * V n 27 := by
  simp only [V]
  simp only [Mt, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero,
    List.getD_cons_succ, zero_mul, one_mul, zero_add, add_zero]
theorem V_s23 (n : ℕ) : V (n + 1) 23 = 3 * V n 2 + 12 * V n 3 + 2 * V n 6 + 7 * V n 9 + V n 22 + V n 23 + 2 * V n 27 + 2 * V n 30 := by
  simp only [V]
  simp only [Mt, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero,
    List.getD_cons_succ, zero_mul, one_mul, zero_add, add_zero]
theorem V_s24 (n : ℕ) : V (n + 1) 24 = 5 * V n 2 + 19 * V n 3 + V n 12 + 3 * V n 16 + 2 * V n 22 + V n 24 + 4 * V n 27 + 2 * V n 33 := by
  simp only [V]
  simp only [Mt, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero,
    List.getD_cons_succ, zero_mul, one_mul, zero_add, add_zero]
theorem V_s25 (n : ℕ) : V (n + 1) 25 = 10 * V n 3 + V n 25 + 3 * V n 26 + 6 * V n 27 := by
  simp only [V]
  simp only [Mt, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero,
    List.getD_cons_succ, zero_mul, one_mul, zero_add, add_zero]
theorem V_s26 (n : ℕ) : V (n + 1) 26 = 6 * V n 3 + V n 26 + 3 * V n 27 := by
  simp only [V]
  simp only [Mt, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero,
    List.getD_cons_succ, zero_mul, one_mul, zero_add, add_zero]
theorem V_s27 (n : ℕ) : V (n + 1) 27 = 3 * V n 3 + V n 27 := by
  simp only [V]
  simp only [Mt, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero,
    List.getD_cons_succ, zero_mul, one_mul, zero_add, add_zero]
theorem V_s28 (n : ℕ) : V (n + 1) 28 = 6 * V n 3 + 3 * V n 9 + V n 26 + 3 * V n 27 + V n 28 + 2 * V n 30 := by
  simp only [V]
  simp only [Mt, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero,
    List.getD_cons_succ, zero_mul, one_mul, zero_add, add_zero]
theorem V_s29 (n : ℕ) : V (n + 1) 29 = 3 * V n 3 + 2 * V n 8 + 2 * V n 9 + V n 27 + V n 29 + V n 30 := by
  simp only [V]
  simp only [Mt, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero,
    List.getD_cons_succ, zero_mul, one_mul, zero_add, add_zero]
theorem V_s30 (n : ℕ) : V (n + 1) 30 = 3 * V n 3 + 2 * V n 9 + V n 27 + V n 30 := by
  simp only [V]
  simp only [Mt, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero,
    List.getD_cons_succ, zero_mul, one_mul, zero_add, add_zero]
theorem V_s31 (n : ℕ) : V (n + 1) 31 = 9 * V n 3 + V n 16 + 2 * V n 26 + 5 * V n 27 + V n 31 + V n 33 := by
  simp only [V]
  simp only [Mt, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero,
    List.getD_cons_succ, zero_mul, one_mul, zero_add, add_zero]
theorem V_s32 (n : ℕ) : V (n + 1) 32 = 7 * V n 3 + V n 15 + 2 * V n 16 + 3 * V n 27 + V n 32 + 2 * V n 33 := by
  simp only [V]
  simp only [Mt, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero,
    List.getD_cons_succ, zero_mul, one_mul, zero_add, add_zero]
theorem V_s33 (n : ℕ) : V (n + 1) 33 = 5 * V n 3 + V n 16 + 2 * V n 27 + V n 33 := by
  simp only [V]
  simp only [Mt, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero,
    List.getD_cons_succ, zero_mul, one_mul, zero_add, add_zero]
theorem V_s34 (n : ℕ) : V (n + 1) 34 = 5 * V n 3 + 2 * V n 9 + V n 16 + V n 19 + 2 * V n 27 + V n 30 + V n 33 + V n 34 := by
  simp only [V]
  simp only [Mt, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero,
    List.getD_cons_succ, zero_mul, one_mul, zero_add, add_zero]
theorem V_s35 (n : ℕ) : V (n + 1) 35 = V n 1 + 5 * V n 2 + 44 * V n 3 + V n 35 + 5 * V n 36 + 14 * V n 37 := by
  simp only [V]
  simp only [Mt, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero,
    List.getD_cons_succ, zero_mul, one_mul, zero_add, add_zero]
theorem V_s36 (n : ℕ) : V (n + 1) 36 = V n 2 + 19 * V n 3 + V n 36 + 5 * V n 37 := by
  simp only [V]
  simp only [Mt, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero,
    List.getD_cons_succ, zero_mul, one_mul, zero_add, add_zero]
theorem V_s37 (n : ℕ) : V (n + 1) 37 = 6 * V n 3 + V n 37 := by
  simp only [V]
  simp only [Mt, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero,
    List.getD_cons_succ, zero_mul, one_mul, zero_add, add_zero]
theorem V_s38 (n : ℕ) : V (n + 1) 38 = V n 2 + 19 * V n 3 + V n 6 + 13 * V n 9 + V n 36 + 5 * V n 37 + V n 38 + 4 * V n 40 := by
  simp only [V]
  simp only [Mt, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero,
    List.getD_cons_succ, zero_mul, one_mul, zero_add, add_zero]
theorem V_s39 (n : ℕ) : V (n + 1) 39 = 6 * V n 3 + 5 * V n 8 + 5 * V n 9 + V n 37 + V n 39 + V n 40 := by
  simp only [V]
  simp only [Mt, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero,
    List.getD_cons_succ, zero_mul, one_mul, zero_add, add_zero]
theorem V_s40 (n : ℕ) : V (n + 1) 40 = 6 * V n 3 + 5 * V n 9 + V n 37 + V n 40 := by
  simp only [V]
  simp only [Mt, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero,
    List.getD_cons_succ, zero_mul, one_mul, zero_add, add_zero]
theorem V_s41 (n : ℕ) : V (n + 1) 41 = 2 * V n 2 + 32 * V n 3 + V n 12 + 8 * V n 16 + 2 * V n 36 + 9 * V n 37 + V n 41 + 3 * V n 43 := by
  simp only [V]
  simp only [Mt, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero,
    List.getD_cons_succ, zero_mul, one_mul, zero_add, add_zero]
theorem V_s42 (n : ℕ) : V (n + 1) 42 = 16 * V n 3 + 4 * V n 15 + 8 * V n 16 + 3 * V n 37 + V n 42 + 2 * V n 43 := by
  simp only [V]
  simp only [Mt, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero,
    List.getD_cons_succ, zero_mul, one_mul, zero_add, add_zero]
theorem V_s43 (n : ℕ) : V (n + 1) 43 = 11 * V n 3 + 4 * V n 16 + 2 * V n 37 + V n 43 := by
  simp only [V]
  simp only [Mt, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero,
    List.getD_cons_succ, zero_mul, one_mul, zero_add, add_zero]
theorem V_s44 (n : ℕ) : V (n + 1) 44 = 11 * V n 3 + 5 * V n 9 + 4 * V n 16 + 4 * V n 19 + 2 * V n 37 + V n 40 + V n 43 + V n 44 := by
  simp only [V]
  simp only [Mt, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero,
    List.getD_cons_succ, zero_mul, one_mul, zero_add, add_zero]
theorem V_s45 (n : ℕ) : V (n + 1) 45 = 3 * V n 2 + 40 * V n 3 + V n 22 + 4 * V n 27 + 3 * V n 36 + 12 * V n 37 + V n 45 + 2 * V n 47 := by
  simp only [V]
  simp only [Mt, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero,
    List.getD_cons_succ, zero_mul, one_mul, zero_add, add_zero]
theorem V_s46 (n : ℕ) : V (n + 1) 46 = 28 * V n 3 + 3 * V n 26 + 9 * V n 27 + 6 * V n 37 + V n 46 + 3 * V n 47 := by
  simp only [V]
  simp only [Mt, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero,
    List.getD_cons_succ, zero_mul, one_mul, zero_add, add_zero]
theorem V_s47 (n : ℕ) : V (n + 1) 47 = 15 * V n 3 + 3 * V n 27 + 3 * V n 37 + V n 47 := by
  simp only [V]
  simp only [Mt, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero,
    List.getD_cons_succ, zero_mul, one_mul, zero_add, add_zero]
theorem V_s48 (n : ℕ) : V (n + 1) 48 = 15 * V n 3 + 9 * V n 9 + 3 * V n 27 + 3 * V n 30 + 3 * V n 37 + 2 * V n 40 + V n 47 + V n 48 := by
  simp only [V]
  simp only [Mt, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero,
    List.getD_cons_succ, zero_mul, one_mul, zero_add, add_zero]
theorem V_s49 (n : ℕ) : V (n + 1) 49 = 24 * V n 3 + 4 * V n 16 + 6 * V n 27 + 3 * V n 33 + 5 * V n 37 + V n 43 + 2 * V n 47 + V n 49 := by
  simp only [V]
  simp only [Mt, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero,
    List.getD_cons_succ, zero_mul, one_mul, zero_add, add_zero]

theorem cls_lt : ∀ t : R, cls t < 50 := by decide +kernel

theorem sum_cls (g : ℕ → ℕ) (P : R → Prop) [DecidablePred P] :
    (∑ t : R, if P t then g (cls t) else 0) =
      ∑ c ∈ Finset.range 50, (Finset.univ.filter (fun t : R => cls t = c ∧ P t)).card * g c := by
  have h1 : ∀ t : R, (if P t then g (cls t) else 0) =
      ∑ c ∈ Finset.range 50, if cls t = c ∧ P t then g c else 0 := by
    intro t
    rw [Finset.sum_eq_single (cls t)]
    · by_cases hp : P t <;> simp [hp]
    · intro c _ hc
      rw [if_neg]
      exact fun h => hc h.1.symm
    · intro h
      exact absurd (Finset.mem_range.mpr (cls_lt t)) h
  rw [Finset.sum_congr rfl (fun t _ => h1 t), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]

/-- The lines, numbered by their base-4 digits. -/
abbrev E : R ≃ Fin (4 ^ 5) := finFunctionFinEquiv

/-- The line with digit code x. -/
def dec (x : ℕ) : R := fun i => ⟨x / 4 ^ (i : ℕ) % 4, Nat.mod_lt _ (by norm_num)⟩

theorem E_symm (a : Fin (4 ^ 5)) : E.symm a = dec a := by
  funext i
  exact Fin.ext rfl

theorem dec_E (t : R) : dec (E t : ℕ) = t := by
  rw [← E_symm, Equiv.symm_apply_apply]

/-- mem c: the codes of the lines of class c. -/
noncomputable def mem (c : ℕ) : List ℕ :=
  ([[0, 3],
    [256, 259, 260, 263, 272, 275, 276, 279, 320, 323, 324, 327, 336, 339, 340, 343],
    [512, 515, 516, 519, 520, 523, 528, 531, 532, 535, 536, 539, 544, 547, 548, 551, 552, 555, 576, 579, 580, 583, 584, 587, 592, 595, 596, 599, 600, 603, 608, 611, 612, 615, 616, 619, 640, 643, 644, 647, 648, 651, 656, 659, 660, 663, 664, 667, 672, 675, 676, 679, 680, 683],
    [768, 769, 770, 771, 772, 773, 774, 775, 776, 777, 778, 779, 780, 781, 782, 783, 784, 785, 786, 787, 788, 789, 790, 791, 792, 793, 794, 795, 796, 797, 798, 799, 800, 801, 802, 803, 804, 805, 806, 807, 808, 809, 810, 811, 812, 813, 814, 815, 816, 817, 818, 819, 820, 821, 822, 823, 824, 825, 826, 827, 828, 829, 830, 831, 832, 833, 834, 835, 836, 837, 838, 839, 840, 841, 842, 843, 844, 845, 846, 847, 848, 849, 850, 851, 852, 853, 854, 855, 856, 857, 858, 859, 860, 861, 862, 863, 864, 865, 866, 867, 868, 869, 870, 871, 872, 873, 874, 875, 876, 877, 878, 879, 880, 881, 882, 883, 884, 885, 886, 887, 888, 889, 890, 891, 892, 893, 894, 895, 896, 897, 898, 899, 900, 901, 902, 903, 904, 905, 906, 907, 908, 909, 910, 911, 912, 913, 914, 915, 916, 917, 918, 919, 920, 921, 922, 923, 924, 925, 926, 927, 928, 929, 930, 931, 932, 933, 934, 935, 936, 937, 938, 939, 940, 941, 942, 943, 944, 945, 946, 947, 948, 949, 950, 951, 952, 953, 954, 955, 956, 957, 958, 959, 960, 961, 962, 963, 964, 965, 966, 967, 968, 969, 970, 971, 972, 973, 974, 975, 976, 977, 978, 979, 980, 981, 982, 983, 984, 985, 986, 987, 988, 989, 990, 991, 992, 993, 994, 995, 996, 997, 998, 999, 1000, 1001, 1002, 1003, 1004, 1005, 1006, 1007, 1008, 1009, 1010, 1011, 1012, 1013, 1014, 1015, 1016, 1017, 1018, 1019, 1020, 1021, 1022, 1023],
    [64, 67, 68, 71, 80, 83, 84, 87],
    [128, 131, 132, 135, 136, 139, 144, 147, 148, 151, 152, 155, 160, 163, 164, 167, 168, 171],
    [384, 387, 388, 391, 392, 395, 400, 403, 404, 407, 408, 411, 416, 419, 420, 423, 424, 427],
    [192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255],
    [448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511],
    [704, 705, 706, 707, 708, 709, 710, 711, 712, 713, 714, 715, 716, 717, 718, 719, 720, 721, 722, 723, 724, 725, 726, 727, 728, 729, 730, 731, 732, 733, 734, 735, 736, 737, 738, 739, 740, 741, 742, 743, 744, 745, 746, 747, 748, 749, 750, 751, 752, 753, 754, 755, 756, 757, 758, 759, 760, 761, 762, 763, 764, 765, 766, 767],
    [16, 19, 20, 23],
    [32, 35, 36, 39, 40, 43],
    [288, 291, 292, 295, 296, 299, 352, 355, 356, 359, 360, 363],
    [96, 99, 100, 103, 104, 107],
    [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63],
    [304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383],
    [560, 561, 562, 563, 564, 565, 566, 567, 568, 569, 570, 571, 572, 573, 574, 575, 624, 625, 626, 627, 628, 629, 630, 631, 632, 633, 634, 635, 636, 637, 638, 639, 688, 689, 690, 691, 692, 693, 694, 695, 696, 697, 698, 699, 700, 701, 702, 703],
    [112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127],
    [176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191],
    [432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 443, 444, 445, 446, 447],
    [4, 7],
    [8, 11],
    [264, 267, 280, 283, 328, 331, 344, 347],
    [72, 75, 88, 91],
    [24, 27],
    [12, 13, 14, 15],
    [268, 269, 270, 271, 284, 285, 286, 287, 332, 333, 334, 335, 348, 349, 350, 351],
    [524, 525, 526, 527, 540, 541, 542, 543, 556, 557, 558, 559, 588, 589, 590, 591, 604, 605, 606, 607, 620, 621, 622, 623, 652, 653, 654, 655, 668, 669, 670, 671, 684, 685, 686, 687],
    [76, 77, 78, 79, 92, 93, 94, 95],
    [140, 141, 142, 143, 156, 157, 158, 159, 172, 173, 174, 175],
    [396, 397, 398, 399, 412, 413, 414, 415, 428, 429, 430, 431],
    [28, 29, 30, 31],
    [44, 45, 46, 47],
    [300, 301, 302, 303, 364, 365, 366, 367],
    [108, 109, 110, 111],
    [1, 2],
    [257, 258, 261, 262, 273, 274, 277, 278, 321, 322, 325, 326, 337, 338, 341, 342],
    [513, 514, 517, 518, 521, 522, 529, 530, 533, 534, 537, 538, 545, 546, 549, 550, 553, 554, 577, 578, 581, 582, 585, 586, 593, 594, 597, 598, 601, 602, 609, 610, 613, 614, 617, 618, 641, 642, 645, 646, 649, 650, 657, 658, 661, 662, 665, 666, 673, 674, 677, 678, 681, 682],
    [65, 66, 69, 70, 81, 82, 85, 86],
    [129, 130, 133, 134, 137, 138, 145, 146, 149, 150, 153, 154, 161, 162, 165, 166, 169, 170],
    [385, 386, 389, 390, 393, 394, 401, 402, 405, 406, 409, 410, 417, 418, 421, 422, 425, 426],
    [17, 18, 21, 22],
    [33, 34, 37, 38, 41, 42],
    [289, 290, 293, 294, 297, 298, 353, 354, 357, 358, 361, 362],
    [97, 98, 101, 102, 105, 106],
    [5, 6],
    [9, 10],
    [265, 266, 281, 282, 329, 330, 345, 346],
    [73, 74, 89, 90],
    [25, 26]] : List (List ℕ)).getD c []

theorem mem_nodup : ∀ c < 50, (mem c).Nodup := by decide +kernel

theorem mem_sound : ∀ c < 50, ∀ x ∈ mem c, x < 4 ^ 5 ∧ cls (dec x) = c := by decide +kernel

theorem mem_complete : ∀ x < 4 ^ 5, x ∈ mem (cls (dec x)) := by decide +kernel

theorem card_cls (c : ℕ) (hc : c < 50) (P : R → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun u : R => cls u = c ∧ P u)).card =
      ((mem c).filter (fun x => P (dec x))).length := by
  have hn := List.toFinset_card_of_nodup ((mem_nodup c hc).filter (fun x => decide (P (dec x))))
  rw [← hn]
  apply Finset.card_bij (fun u _ => ((E u : Fin (4 ^ 5)) : ℕ))
  · intro u hu
    rw [Finset.mem_filter] at hu
    rw [List.mem_toFinset, List.mem_filter]
    refine ⟨?_, ?_⟩
    · have h := mem_complete (E u : ℕ) (E u).isLt
      rw [dec_E, hu.2.1] at h
      exact h
    · rw [dec_E]
      exact decide_eq_true hu.2.2
  · intro u1 _ u2 _ h
    exact E.injective (Fin.ext h)
  · intro x hx
    rw [List.mem_toFinset, List.mem_filter] at hx
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hs1, hs2⟩ := mem_sound c hc x hx1
    have e : E.symm ⟨x, hs1⟩ = dec x := E_symm ⟨x, hs1⟩
    have he : E (dec x) = ⟨x, hs1⟩ := (congrArg E e).symm.trans (Equiv.apply_symm_apply E ⟨x, hs1⟩)
    refine ⟨dec x, ?_, congrArg Fin.val he⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hs2, of_decide_eq_true hx2⟩

theorem cntL_0 : ∀ a < 4 ^ 5, a / 27 = 0 → ∀ c < 50,
    ((mem c).filter (fun x => ok (dec a) ∧ compat (dec a) (dec x))).length = Mt (cls (dec a)) c := by
  decide +kernel

theorem cntL_1 : ∀ a < 4 ^ 5, a / 27 = 1 → ∀ c < 50,
    ((mem c).filter (fun x => ok (dec a) ∧ compat (dec a) (dec x))).length = Mt (cls (dec a)) c := by
  decide +kernel

theorem cntL_2 : ∀ a < 4 ^ 5, a / 27 = 2 → ∀ c < 50,
    ((mem c).filter (fun x => ok (dec a) ∧ compat (dec a) (dec x))).length = Mt (cls (dec a)) c := by
  decide +kernel

theorem cntL_3 : ∀ a < 4 ^ 5, a / 27 = 3 → ∀ c < 50,
    ((mem c).filter (fun x => ok (dec a) ∧ compat (dec a) (dec x))).length = Mt (cls (dec a)) c := by
  decide +kernel

theorem cntL_4 : ∀ a < 4 ^ 5, a / 27 = 4 → ∀ c < 50,
    ((mem c).filter (fun x => ok (dec a) ∧ compat (dec a) (dec x))).length = Mt (cls (dec a)) c := by
  decide +kernel

theorem cntL_5 : ∀ a < 4 ^ 5, a / 27 = 5 → ∀ c < 50,
    ((mem c).filter (fun x => ok (dec a) ∧ compat (dec a) (dec x))).length = Mt (cls (dec a)) c := by
  decide +kernel

theorem cntL_6 : ∀ a < 4 ^ 5, a / 27 = 6 → ∀ c < 50,
    ((mem c).filter (fun x => ok (dec a) ∧ compat (dec a) (dec x))).length = Mt (cls (dec a)) c := by
  decide +kernel

theorem cntL_7 : ∀ a < 4 ^ 5, a / 27 = 7 → ∀ c < 50,
    ((mem c).filter (fun x => ok (dec a) ∧ compat (dec a) (dec x))).length = Mt (cls (dec a)) c := by
  decide +kernel

theorem cntL_8 : ∀ a < 4 ^ 5, a / 27 = 8 → ∀ c < 50,
    ((mem c).filter (fun x => ok (dec a) ∧ compat (dec a) (dec x))).length = Mt (cls (dec a)) c := by
  decide +kernel

theorem cntL_9 : ∀ a < 4 ^ 5, a / 27 = 9 → ∀ c < 50,
    ((mem c).filter (fun x => ok (dec a) ∧ compat (dec a) (dec x))).length = Mt (cls (dec a)) c := by
  decide +kernel

theorem cntL_10 : ∀ a < 4 ^ 5, a / 27 = 10 → ∀ c < 50,
    ((mem c).filter (fun x => ok (dec a) ∧ compat (dec a) (dec x))).length = Mt (cls (dec a)) c := by
  decide +kernel

theorem cntL_11 : ∀ a < 4 ^ 5, a / 27 = 11 → ∀ c < 50,
    ((mem c).filter (fun x => ok (dec a) ∧ compat (dec a) (dec x))).length = Mt (cls (dec a)) c := by
  decide +kernel

theorem cntL_12 : ∀ a < 4 ^ 5, a / 27 = 12 → ∀ c < 50,
    ((mem c).filter (fun x => ok (dec a) ∧ compat (dec a) (dec x))).length = Mt (cls (dec a)) c := by
  decide +kernel

theorem cntL_13 : ∀ a < 4 ^ 5, a / 27 = 13 → ∀ c < 50,
    ((mem c).filter (fun x => ok (dec a) ∧ compat (dec a) (dec x))).length = Mt (cls (dec a)) c := by
  decide +kernel

theorem cntL_14 : ∀ a < 4 ^ 5, a / 27 = 14 → ∀ c < 50,
    ((mem c).filter (fun x => ok (dec a) ∧ compat (dec a) (dec x))).length = Mt (cls (dec a)) c := by
  decide +kernel

theorem cntL_15 : ∀ a < 4 ^ 5, a / 27 = 15 → ∀ c < 50,
    ((mem c).filter (fun x => ok (dec a) ∧ compat (dec a) (dec x))).length = Mt (cls (dec a)) c := by
  decide +kernel

theorem cntL_16 : ∀ a < 4 ^ 5, a / 27 = 16 → ∀ c < 50,
    ((mem c).filter (fun x => ok (dec a) ∧ compat (dec a) (dec x))).length = Mt (cls (dec a)) c := by
  decide +kernel

theorem cntL_17 : ∀ a < 4 ^ 5, a / 27 = 17 → ∀ c < 50,
    ((mem c).filter (fun x => ok (dec a) ∧ compat (dec a) (dec x))).length = Mt (cls (dec a)) c := by
  decide +kernel

theorem cntL_18 : ∀ a < 4 ^ 5, a / 27 = 18 → ∀ c < 50,
    ((mem c).filter (fun x => ok (dec a) ∧ compat (dec a) (dec x))).length = Mt (cls (dec a)) c := by
  decide +kernel

theorem cntL_19 : ∀ a < 4 ^ 5, a / 27 = 19 → ∀ c < 50,
    ((mem c).filter (fun x => ok (dec a) ∧ compat (dec a) (dec x))).length = Mt (cls (dec a)) c := by
  decide +kernel

theorem cntL_20 : ∀ a < 4 ^ 5, a / 27 = 20 → ∀ c < 50,
    ((mem c).filter (fun x => ok (dec a) ∧ compat (dec a) (dec x))).length = Mt (cls (dec a)) c := by
  decide +kernel

theorem cntL_21 : ∀ a < 4 ^ 5, a / 27 = 21 → ∀ c < 50,
    ((mem c).filter (fun x => ok (dec a) ∧ compat (dec a) (dec x))).length = Mt (cls (dec a)) c := by
  decide +kernel

theorem cntL_22 : ∀ a < 4 ^ 5, a / 27 = 22 → ∀ c < 50,
    ((mem c).filter (fun x => ok (dec a) ∧ compat (dec a) (dec x))).length = Mt (cls (dec a)) c := by
  decide +kernel

theorem cntL_23 : ∀ a < 4 ^ 5, a / 27 = 23 → ∀ c < 50,
    ((mem c).filter (fun x => ok (dec a) ∧ compat (dec a) (dec x))).length = Mt (cls (dec a)) c := by
  decide +kernel

theorem cntL_24 : ∀ a < 4 ^ 5, a / 27 = 24 → ∀ c < 50,
    ((mem c).filter (fun x => ok (dec a) ∧ compat (dec a) (dec x))).length = Mt (cls (dec a)) c := by
  decide +kernel

theorem cntL_25 : ∀ a < 4 ^ 5, a / 27 = 25 → ∀ c < 50,
    ((mem c).filter (fun x => ok (dec a) ∧ compat (dec a) (dec x))).length = Mt (cls (dec a)) c := by
  decide +kernel

theorem cntL_26 : ∀ a < 4 ^ 5, a / 27 = 26 → ∀ c < 50,
    ((mem c).filter (fun x => ok (dec a) ∧ compat (dec a) (dec x))).length = Mt (cls (dec a)) c := by
  decide +kernel

theorem cntL_27 : ∀ a < 4 ^ 5, a / 27 = 27 → ∀ c < 50,
    ((mem c).filter (fun x => ok (dec a) ∧ compat (dec a) (dec x))).length = Mt (cls (dec a)) c := by
  decide +kernel

theorem cntL_28 : ∀ a < 4 ^ 5, a / 27 = 28 → ∀ c < 50,
    ((mem c).filter (fun x => ok (dec a) ∧ compat (dec a) (dec x))).length = Mt (cls (dec a)) c := by
  decide +kernel

theorem cntL_29 : ∀ a < 4 ^ 5, a / 27 = 29 → ∀ c < 50,
    ((mem c).filter (fun x => ok (dec a) ∧ compat (dec a) (dec x))).length = Mt (cls (dec a)) c := by
  decide +kernel

theorem cntL_30 : ∀ a < 4 ^ 5, a / 27 = 30 → ∀ c < 50,
    ((mem c).filter (fun x => ok (dec a) ∧ compat (dec a) (dec x))).length = Mt (cls (dec a)) c := by
  decide +kernel

theorem cntL_31 : ∀ a < 4 ^ 5, a / 27 = 31 → ∀ c < 50,
    ((mem c).filter (fun x => ok (dec a) ∧ compat (dec a) (dec x))).length = Mt (cls (dec a)) c := by
  decide +kernel

theorem cntL_32 : ∀ a < 4 ^ 5, a / 27 = 32 → ∀ c < 50,
    ((mem c).filter (fun x => ok (dec a) ∧ compat (dec a) (dec x))).length = Mt (cls (dec a)) c := by
  decide +kernel

theorem cntL_33 : ∀ a < 4 ^ 5, a / 27 = 33 → ∀ c < 50,
    ((mem c).filter (fun x => ok (dec a) ∧ compat (dec a) (dec x))).length = Mt (cls (dec a)) c := by
  decide +kernel

theorem cntL_34 : ∀ a < 4 ^ 5, a / 27 = 34 → ∀ c < 50,
    ((mem c).filter (fun x => ok (dec a) ∧ compat (dec a) (dec x))).length = Mt (cls (dec a)) c := by
  decide +kernel

theorem cntL_35 : ∀ a < 4 ^ 5, a / 27 = 35 → ∀ c < 50,
    ((mem c).filter (fun x => ok (dec a) ∧ compat (dec a) (dec x))).length = Mt (cls (dec a)) c := by
  decide +kernel

theorem cntL_36 : ∀ a < 4 ^ 5, a / 27 = 36 → ∀ c < 50,
    ((mem c).filter (fun x => ok (dec a) ∧ compat (dec a) (dec x))).length = Mt (cls (dec a)) c := by
  decide +kernel

theorem cntL_37 : ∀ a < 4 ^ 5, a / 27 = 37 → ∀ c < 50,
    ((mem c).filter (fun x => ok (dec a) ∧ compat (dec a) (dec x))).length = Mt (cls (dec a)) c := by
  decide +kernel

theorem chunk_lt : ∀ a < 4 ^ 5, a / 27 < 38 := by decide +kernel

theorem cntL (a : ℕ) (ha : a < 4 ^ 5) : ∀ c < 50,
    ((mem c).filter (fun x => ok (dec a) ∧ compat (dec a) (dec x))).length = Mt (cls (dec a)) c := by
  have h := chunk_lt a ha
  generalize hq : a / 27 = q at h
  interval_cases q
  · exact cntL_0 a ha hq
  · exact cntL_1 a ha hq
  · exact cntL_2 a ha hq
  · exact cntL_3 a ha hq
  · exact cntL_4 a ha hq
  · exact cntL_5 a ha hq
  · exact cntL_6 a ha hq
  · exact cntL_7 a ha hq
  · exact cntL_8 a ha hq
  · exact cntL_9 a ha hq
  · exact cntL_10 a ha hq
  · exact cntL_11 a ha hq
  · exact cntL_12 a ha hq
  · exact cntL_13 a ha hq
  · exact cntL_14 a ha hq
  · exact cntL_15 a ha hq
  · exact cntL_16 a ha hq
  · exact cntL_17 a ha hq
  · exact cntL_18 a ha hq
  · exact cntL_19 a ha hq
  · exact cntL_20 a ha hq
  · exact cntL_21 a ha hq
  · exact cntL_22 a ha hq
  · exact cntL_23 a ha hq
  · exact cntL_24 a ha hq
  · exact cntL_25 a ha hq
  · exact cntL_26 a ha hq
  · exact cntL_27 a ha hq
  · exact cntL_28 a ha hq
  · exact cntL_29 a ha hq
  · exact cntL_30 a ha hq
  · exact cntL_31 a ha hq
  · exact cntL_32 a ha hq
  · exact cntL_33 a ha hq
  · exact cntL_34 a ha hq
  · exact cntL_35 a ha hq
  · exact cntL_36 a ha hq
  · exact cntL_37 a ha hq

theorem cnt (s : R) (c : ℕ) (hc : c < 50) :
    (Finset.univ.filter (fun t : R => cls t = c ∧ (ok s ∧ compat s t))).card = Mt (cls s) c := by
  rw [card_cls c hc (fun t => ok s ∧ compat s t)]
  have h := cntL (E s : ℕ) (E s).isLt c hc
  rw [dec_E] at h
  exact h


theorem cnt0 : ∀ s : R, (if ok s then 1 else 0) = V 0 (cls s) := by decide +kernel

theorem tcntL : ∀ c < 50, ((mem c).filter (fun x => ini (dec x))).length =
    ([2, 16, 54, 256, 8, 18, 18, 64, 64, 64, 4, 6, 12, 6, 16, 32, 48, 16, 16, 16, 2, 2, 8, 4, 2, 4, 16, 36, 8, 12, 12, 4, 4, 8, 4, 2, 16, 54, 8, 18, 18, 4, 6, 12, 6, 2, 2, 8, 4, 2] : List ℕ).getD c 0 := by decide +kernel

theorem tcnt (c : ℕ) (hc : c < 50) : (Finset.univ.filter (fun t : R => cls t = c ∧ ini t)).card =
    ([2, 16, 54, 256, 8, 18, 18, 64, 64, 64, 4, 6, 12, 6, 16, 32, 48, 16, 16, 16, 2, 2, 8, 4, 2, 4, 16, 36, 8, 12, 12, 4, 4, 8, 4, 2, 16, 54, 8, 18, 18, 4, 6, 12, 6, 2, 2, 8, 4, 2] : List ℕ).getD c 0 := by
  rw [card_cls c hc (fun t => ini t)]
  exact tcntL c hc

/-- Left-nested sum f 0 + f 1 + ... + f (k-1), unfolding definitionally. -/
def sumTo : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | k + 1, f => sumTo k f + f k

theorem sum_range_sumTo (f : ℕ → ℕ) (k : ℕ) : (∑ c ∈ Finset.range k, f c) = sumTo k f := by
  induction k with
  | zero => simp [sumTo]
  | succ k ih => simp [sumTo, Finset.sum_range_succ, ih]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem step (n : ℕ) : ∀ i < 50, (∑ c ∈ Finset.range 50, Mt i c * V n c) = V (n + 1) i := by
  intro i hi
  rfl

theorem F_eq (n : ℕ) : ∀ s : R, F n s = V n (cls s) := by
  induction n with
  | zero => intro s; rw [F_zero]; exact cnt0 s
  | succ n ih =>
    intro s
    rw [F_succ]
    simp only [ih]
    rw [sum_cls (V n) (fun t => ok s ∧ compat s t), ← step n (cls s) (cls_lt s)]
    apply Finset.sum_congr rfl
    intro c hc
    rw [cnt s c (Finset.mem_range.mp hc)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- U n: the number of arrays with n + 1 lines. -/
noncomputable def U (n : ℕ) : ℕ := 0 + 2 * V n 0 + 16 * V n 1 + 54 * V n 2 + 256 * V n 3 + 8 * V n 4 + 18 * V n 5 + 18 * V n 6 + 64 * V n 7 + 64 * V n 8 + 64 * V n 9 + 4 * V n 10 + 6 * V n 11 + 12 * V n 12 + 6 * V n 13 + 16 * V n 14 + 32 * V n 15 + 48 * V n 16 + 16 * V n 17 + 16 * V n 18 + 16 * V n 19 + 2 * V n 20 + 2 * V n 21 + 8 * V n 22 + 4 * V n 23 + 2 * V n 24 + 4 * V n 25 + 16 * V n 26 + 36 * V n 27 + 8 * V n 28 + 12 * V n 29 + 12 * V n 30 + 4 * V n 31 + 4 * V n 32 + 8 * V n 33 + 4 * V n 34 + 2 * V n 35 + 16 * V n 36 + 54 * V n 37 + 8 * V n 38 + 18 * V n 39 + 18 * V n 40 + 4 * V n 41 + 6 * V n 42 + 12 * V n 43 + 6 * V n 44 + 2 * V n 45 + 2 * V n 46 + 8 * V n 47 + 4 * V n 48 + 2 * V n 49

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem usum (n : ℕ) : (∑ c ∈ Finset.range 50, ([2, 16, 54, 256, 8, 18, 18, 64, 64, 64, 4, 6, 12, 6, 16, 32, 48, 16, 16, 16, 2, 2, 8, 4, 2, 4, 16, 36, 8, 12, 12, 4, 4, 8, 4, 2, 16, 54, 8, 18, 18, 4, 6, 12, 6, 2, 2, 8, 4, 2] : List ℕ).getD c 0 * V n c) = U n := by
  rw [sum_range_sumTo]
  rfl

theorem a_eq (n : ℕ) : a n = U n := by
  unfold a
  rw [Nat.card_congr (Equiv.subtypeEquivRight (good_iff n)), Nat.card_eq_fintype_card,
    Fintype.card_subtype, Finset.card_filter]
  have h1 : (∑ x : Fin (n + 1) → R, if Walk x ∧ ini (x 0) then 1 else 0) =
      ∑ s : R, if ini s then F n s else 0 := by
    unfold F
    have h2 : ∀ s : R, (if ini s then ∑ y : Fin (n + 1) → R, (if Walk y ∧ y 0 = s then 1 else 0)
        else 0) = ∑ y : Fin (n + 1) → R, if y 0 = s then (if Walk y ∧ ini (y 0) then 1 else 0)
          else 0 := by
      intro s
      split_ifs with hs
      · apply Finset.sum_congr rfl
        intro y _
        by_cases hy : y 0 = s
        · subst hy; simp [hs]
        · simp [hy]
      · symm
        apply Finset.sum_eq_zero
        intro y _
        by_cases hy : y 0 = s
        · subst hy; rw [if_pos rfl, if_neg (fun h => hs h.2)]
        · rw [if_neg hy]
    rw [Finset.sum_congr rfl (fun s _ => h2 s), Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.sum_ite_eq]
    simp
  rw [h1]
  simp only [F_eq]
  rw [sum_cls (V n) (fun t => ini t), ← usum n]
  apply Finset.sum_congr rfl
  intro c hc
  rw [tcnt c (Finset.mem_range.mp hc)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem up0 (n : ℕ) : U n = 2 * V n 0 + 16 * V n 1 + 54 * V n 2 + 256 * V n 3 + 8 * V n 4 + 18 * V n 5 + 18 * V n 6 + 64 * V n 7 + 64 * V n 8 + 64 * V n 9 + 4 * V n 10 + 6 * V n 11 + 12 * V n 12 + 6 * V n 13 + 16 * V n 14 + 32 * V n 15 + 48 * V n 16 + 16 * V n 17 + 16 * V n 18 + 16 * V n 19 + 2 * V n 20 + 2 * V n 21 + 8 * V n 22 + 4 * V n 23 + 2 * V n 24 + 4 * V n 25 + 16 * V n 26 + 36 * V n 27 + 8 * V n 28 + 12 * V n 29 + 12 * V n 30 + 4 * V n 31 + 4 * V n 32 + 8 * V n 33 + 4 * V n 34 + 2 * V n 35 + 16 * V n 36 + 54 * V n 37 + 8 * V n 38 + 18 * V n 39 + 18 * V n 40 + 4 * V n 41 + 6 * V n 42 + 12 * V n 43 + 6 * V n 44 + 2 * V n 45 + 2 * V n 46 + 8 * V n 47 + 4 * V n 48 + 2 * V n 49 := by
  unfold U
  ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem up1 (n : ℕ) : U (n + 1) = 2 * V n 0 + 48 * V n 1 + 412 * V n 2 + 4682 * V n 3 + 8 * V n 4 + 18 * V n 5 + 82 * V n 6 + 64 * V n 7 + 330 * V n 8 + 946 * V n 9 + 4 * V n 10 + 6 * V n 11 + 44 * V n 12 + 6 * V n 13 + 16 * V n 14 + 126 * V n 15 + 528 * V n 16 + 16 * V n 17 + 16 * V n 18 + 94 * V n 19 + 2 * V n 20 + 2 * V n 21 + 26 * V n 22 + 4 * V n 23 + 2 * V n 24 + 4 * V n 25 + 54 * V n 26 + 336 * V n 27 + 8 * V n 28 + 12 * V n 29 + 64 * V n 30 + 4 * V n 31 + 4 * V n 32 + 34 * V n 33 + 4 * V n 34 + 2 * V n 35 + 50 * V n 36 + 458 * V n 37 + 8 * V n 38 + 18 * V n 39 + 90 * V n 40 + 4 * V n 41 + 6 * V n 42 + 48 * V n 43 + 6 * V n 44 + 2 * V n 45 + 2 * V n 46 + 28 * V n 47 + 4 * V n 48 + 2 * V n 49 := by
  rw [up0 (n + 1)]
  simp only [V_s0, V_s1, V_s2, V_s3, V_s4, V_s5, V_s6, V_s7, V_s8, V_s9, V_s10, V_s11, V_s12, V_s13, V_s14, V_s15, V_s16, V_s17, V_s18, V_s19, V_s20, V_s21, V_s22, V_s23, V_s24, V_s25, V_s26, V_s27, V_s28, V_s29, V_s30, V_s31, V_s32, V_s33, V_s34, V_s35, V_s36, V_s37, V_s38, V_s39, V_s40, V_s41, V_s42, V_s43, V_s44, V_s45, V_s46, V_s47, V_s48, V_s49]
  ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem up2 (n : ℕ) : U (n + 2) = 2 * V n 0 + 80 * V n 1 + 1114 * V n 2 + 20360 * V n 3 + 8 * V n 4 + 18 * V n 5 + 146 * V n 6 + 64 * V n 7 + 596 * V n 8 + 2892 * V n 9 + 4 * V n 10 + 6 * V n 11 + 76 * V n 12 + 6 * V n 13 + 16 * V n 14 + 220 * V n 15 + 1540 * V n 16 + 16 * V n 17 + 16 * V n 18 + 172 * V n 19 + 2 * V n 20 + 2 * V n 21 + 44 * V n 22 + 4 * V n 23 + 2 * V n 24 + 4 * V n 25 + 92 * V n 26 + 950 * V n 27 + 8 * V n 28 + 12 * V n 29 + 116 * V n 30 + 4 * V n 31 + 4 * V n 32 + 60 * V n 33 + 4 * V n 34 + 2 * V n 35 + 84 * V n 36 + 1268 * V n 37 + 8 * V n 38 + 18 * V n 39 + 162 * V n 40 + 4 * V n 41 + 6 * V n 42 + 84 * V n 43 + 6 * V n 44 + 2 * V n 45 + 2 * V n 46 + 48 * V n 47 + 4 * V n 48 + 2 * V n 49 := by
  rw [show n + 2 = (n + 1) + 1 from rfl, up1 (n + 1)]
  simp only [V_s0, V_s1, V_s2, V_s3, V_s4, V_s5, V_s6, V_s7, V_s8, V_s9, V_s10, V_s11, V_s12, V_s13, V_s14, V_s15, V_s16, V_s17, V_s18, V_s19, V_s20, V_s21, V_s22, V_s23, V_s24, V_s25, V_s26, V_s27, V_s28, V_s29, V_s30, V_s31, V_s32, V_s33, V_s34, V_s35, V_s36, V_s37, V_s38, V_s39, V_s40, V_s41, V_s42, V_s43, V_s44, V_s45, V_s46, V_s47, V_s48, V_s49]
  ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem up3 (n : ℕ) : U (n + 3) = 2 * V n 0 + 112 * V n 1 + 2160 * V n 2 + 54516 * V n 3 + 8 * V n 4 + 18 * V n 5 + 210 * V n 6 + 64 * V n 7 + 862 * V n 8 + 5902 * V n 9 + 4 * V n 10 + 6 * V n 11 + 108 * V n 12 + 6 * V n 13 + 16 * V n 14 + 314 * V n 15 + 3084 * V n 16 + 16 * V n 17 + 16 * V n 18 + 250 * V n 19 + 2 * V n 20 + 2 * V n 21 + 62 * V n 22 + 4 * V n 23 + 2 * V n 24 + 4 * V n 25 + 130 * V n 26 + 1878 * V n 27 + 8 * V n 28 + 12 * V n 29 + 168 * V n 30 + 4 * V n 31 + 4 * V n 32 + 86 * V n 33 + 4 * V n 34 + 2 * V n 35 + 118 * V n 36 + 2484 * V n 37 + 8 * V n 38 + 18 * V n 39 + 234 * V n 40 + 4 * V n 41 + 6 * V n 42 + 120 * V n 43 + 6 * V n 44 + 2 * V n 45 + 2 * V n 46 + 68 * V n 47 + 4 * V n 48 + 2 * V n 49 := by
  rw [show n + 3 = (n + 1) + 2 from rfl, up2 (n + 1)]
  simp only [V_s0, V_s1, V_s2, V_s3, V_s4, V_s5, V_s6, V_s7, V_s8, V_s9, V_s10, V_s11, V_s12, V_s13, V_s14, V_s15, V_s16, V_s17, V_s18, V_s19, V_s20, V_s21, V_s22, V_s23, V_s24, V_s25, V_s26, V_s27, V_s28, V_s29, V_s30, V_s31, V_s32, V_s33, V_s34, V_s35, V_s36, V_s37, V_s38, V_s39, V_s40, V_s41, V_s42, V_s43, V_s44, V_s45, V_s46, V_s47, V_s48, V_s49]
  ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem up4 (n : ℕ) : U (n + 4) = 2 * V n 0 + 144 * V n 1 + 3550 * V n 2 + 114376 * V n 3 + 8 * V n 4 + 18 * V n 5 + 274 * V n 6 + 64 * V n 7 + 1128 * V n 8 + 9976 * V n 9 + 4 * V n 10 + 6 * V n 11 + 140 * V n 12 + 6 * V n 13 + 16 * V n 14 + 408 * V n 15 + 5160 * V n 16 + 16 * V n 17 + 16 * V n 18 + 328 * V n 19 + 2 * V n 20 + 2 * V n 21 + 80 * V n 22 + 4 * V n 23 + 2 * V n 24 + 4 * V n 25 + 168 * V n 26 + 3120 * V n 27 + 8 * V n 28 + 12 * V n 29 + 220 * V n 30 + 4 * V n 31 + 4 * V n 32 + 112 * V n 33 + 4 * V n 34 + 2 * V n 35 + 152 * V n 36 + 4106 * V n 37 + 8 * V n 38 + 18 * V n 39 + 306 * V n 40 + 4 * V n 41 + 6 * V n 42 + 156 * V n 43 + 6 * V n 44 + 2 * V n 45 + 2 * V n 46 + 88 * V n 47 + 4 * V n 48 + 2 * V n 49 := by
  rw [show n + 4 = (n + 1) + 3 from rfl, up3 (n + 1)]
  simp only [V_s0, V_s1, V_s2, V_s3, V_s4, V_s5, V_s6, V_s7, V_s8, V_s9, V_s10, V_s11, V_s12, V_s13, V_s14, V_s15, V_s16, V_s17, V_s18, V_s19, V_s20, V_s21, V_s22, V_s23, V_s24, V_s25, V_s26, V_s27, V_s28, V_s29, V_s30, V_s31, V_s32, V_s33, V_s34, V_s35, V_s36, V_s37, V_s38, V_s39, V_s40, V_s41, V_s42, V_s43, V_s44, V_s45, V_s46, V_s47, V_s48, V_s49]
  ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem up5 (n : ℕ) : U (n + 5) = 2 * V n 0 + 176 * V n 1 + 5284 * V n 2 + 207166 * V n 3 + 8 * V n 4 + 18 * V n 5 + 338 * V n 6 + 64 * V n 7 + 1394 * V n 8 + 15114 * V n 9 + 4 * V n 10 + 6 * V n 11 + 172 * V n 12 + 6 * V n 13 + 16 * V n 14 + 502 * V n 15 + 7768 * V n 16 + 16 * V n 17 + 16 * V n 18 + 406 * V n 19 + 2 * V n 20 + 2 * V n 21 + 98 * V n 22 + 4 * V n 23 + 2 * V n 24 + 4 * V n 25 + 206 * V n 26 + 4676 * V n 27 + 8 * V n 28 + 12 * V n 29 + 272 * V n 30 + 4 * V n 31 + 4 * V n 32 + 138 * V n 33 + 4 * V n 34 + 2 * V n 35 + 186 * V n 36 + 6134 * V n 37 + 8 * V n 38 + 18 * V n 39 + 378 * V n 40 + 4 * V n 41 + 6 * V n 42 + 192 * V n 43 + 6 * V n 44 + 2 * V n 45 + 2 * V n 46 + 108 * V n 47 + 4 * V n 48 + 2 * V n 49 := by
  rw [show n + 5 = (n + 1) + 4 from rfl, up4 (n + 1)]
  simp only [V_s0, V_s1, V_s2, V_s3, V_s4, V_s5, V_s6, V_s7, V_s8, V_s9, V_s10, V_s11, V_s12, V_s13, V_s14, V_s15, V_s16, V_s17, V_s18, V_s19, V_s20, V_s21, V_s22, V_s23, V_s24, V_s25, V_s26, V_s27, V_s28, V_s29, V_s30, V_s31, V_s32, V_s33, V_s34, V_s35, V_s36, V_s37, V_s38, V_s39, V_s40, V_s41, V_s42, V_s43, V_s44, V_s45, V_s46, V_s47, V_s48, V_s49]
  ring

theorem a_v1 : a 1 = 8736 := by
  rw [a_eq]; decide +kernel

theorem a_v2 : a 2 = 30360 := by
  rw [a_eq]; decide +kernel

theorem a_v3 : a 3 = 73122 := by
  rw [a_eq]; decide +kernel

theorem a_v4 : a 4 = 144248 := by
  rw [a_eq]; decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem a_rec : ∀ m : ℕ, 5 ≤ m → (a m : ℤ) = 4 * (a (m - 1) : ℤ) - 6 * (a (m - 2) : ℤ) + 4 * (a (m - 3) : ℤ) - (a (m - 4) : ℤ) := by
  intro m hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 5 := ⟨m - 5, by omega⟩
  rw [show k + 5 - 1 = k + 4 by omega, show k + 5 - 2 = k + 3 by omega, show k + 5 - 3 = k + 2 by omega, show k + 5 - 4 = k + 1 by omega]
  rw [a_eq (k + 5), a_eq (k + 4), a_eq (k + 3), a_eq (k + 2), a_eq (k + 1)]
  rw [up5 k, up4 k, up3 k, up2 k, up1 k]
  push_cast
  ring

theorem gf_eq : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) = G := by
  rw [G, PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
  set F' := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ))
  have e1 : F' * ((1 - PowerSeries.X) ^ 4) = F' - PowerSeries.C (4 : ℚ) * (PowerSeries.X ^ 1 * F') + PowerSeries.C (6 : ℚ) * (PowerSeries.X ^ 2 * F') - PowerSeries.C (4 : ℚ) * (PowerSeries.X ^ 3 * F') + PowerSeries.X ^ 4 * F' := by
    simp only [map_ofNat]
    ring
  have e2 : (2 * PowerSeries.X * (4368 - 2292 * PowerSeries.X + 2049 * PowerSeries.X ^ 2 - 512 * PowerSeries.X ^ 3) : PowerSeries ℚ) = PowerSeries.C (8736 : ℚ) * PowerSeries.X ^ 1 - PowerSeries.C (4584 : ℚ) * PowerSeries.X ^ 2 + PowerSeries.C (4098 : ℚ) * PowerSeries.X ^ 3 - PowerSeries.C (1024 : ℚ) * PowerSeries.X ^ 4 := by
    simp only [map_ofNat]
    ring
  rw [e1, e2]
  ext n
  simp only [F', map_sub, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow]
  by_cases hn : n ≤ 4
  · interval_cases n <;> norm_num [a_v1, a_v2, a_v3, a_v4]
  · obtain ⟨j, rfl⟩ : ∃ j, n = j + 5 := ⟨n - 5, by omega⟩
    have h := a_rec (j + 5) (by omega)
    rw [show j + 5 - 1 = j + 4 by omega, show j + 5 - 2 = j + 3 by omega, show j + 5 - 3 = j + 2 by omega, show j + 5 - 4 = j + 1 by omega] at h
    have q : (a (j + 5) : ℚ) = 4 * (a (j + 4) : ℚ) - 6 * (a (j + 3) : ℚ) + 4 * (a (j + 2) : ℚ) - (a (j + 1) : ℚ) := by exact_mod_cast h
    simp
    linear_combination q

theorem closed0 : ∀ n : ℕ, 1 ≤ n → (a n : ℚ) = (3613 / 3) * (n : ℚ) ^ 3 + 3343 * (n : ℚ) ^ 2 + (9494 / 3) * (n : ℚ) + 1024 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases hlt : n < 5
    · interval_cases n <;> norm_num [a_v1, a_v2, a_v3, a_v4]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
      have h1 := ih (k + 4) (by omega) (by omega)
      have h2 := ih (k + 3) (by omega) (by omega)
      have h3 := ih (k + 2) (by omega) (by omega)
      have h4 := ih (k + 1) (by omega) (by omega)
      have hr := a_rec (k + 5) (by omega)
      rw [show k + 5 - 1 = k + 4 by omega, show k + 5 - 2 = k + 3 by omega, show k + 5 - 3 = k + 2 by omega, show k + 5 - 4 = k + 1 by omega] at hr
      have q : (a (k + 5) : ℚ) = 4 * (a (k + 4) : ℚ) - 6 * (a (k + 3) : ℚ) + 4 * (a (k + 2) : ℚ) - (a (k + 1) : ℚ) := by exact_mod_cast hr
      rw [q, h1, h2, h3, h4]
      push_cast
      ring

end OMAA250881Helpers

open OMA.S_oeis_a250881 OMAA250881Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a250881.main :=
  ⟨a_rec, gf_eq, closed0⟩
