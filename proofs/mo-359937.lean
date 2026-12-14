import OMAStatements.S_mo_359937
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open OMA.S_mo_359937

-- The n = 3 instance of the counterexample from @physbuzz (#10339).
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_359937.main) := by
  intro h
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j => if i = j then -1 / 3 else 2 / 3
  have ht : A.transpose = A := by
    ext i j
    simp [A, eq_comm]
  have ho : A * A = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three,
        Fin.ext_iff, -Fin.val_eq_zero_iff]
  have hd (i j : Fin 3) : A i j ≠ 0 := by
    by_cases e : i = j <;> norm_num [A, e]
  -- Every entry is nonzero, so a nonempty row block forces all columns into T.
  have hb : ¬ HasBlockDecomposition A := by
    rintro ⟨S, T, ⟨i, hi⟩, hs, hcard, hz⟩
    have hu : T = Finset.univ := Finset.eq_univ_of_forall fun j => by
      by_contra hm
      exact hd i j (hz i j (Or.inl ⟨hi, hm⟩))
    rw [hu, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  have hr (i j : Fin 3) : ∑ k, A i k ^ 3 * A j k = ∑ k, A j k ^ 3 * A i k := by
    fin_cases i <;> fin_cases j <;>
      norm_num [A, Fin.sum_univ_three, Fin.ext_iff, -Fin.val_eq_zero_iff]
  have hc (i j : Fin 3) : ∑ k, A k i ^ 3 * A k j = ∑ k, A k j ^ 3 * A k i := by
    rw [← ht]
    exact hr i j
  have hm := h 3 A (by rw [ht, ho]) (by rw [ht, ho]) hb hr hc 0 0 0 1 (hd 0 0) (hd 0 1)
  norm_num [A, abs_of_pos, abs_of_neg] at hm
