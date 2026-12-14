import OMAStatements.S_mo_477352
import Mathlib

namespace OMA.W2693d

open MeasureTheory

noncomputable def K (lam y y' : ℝ) : ℝ :=
  (1 / (2 * Real.sqrt lam)) * Real.exp (-Real.sqrt lam * |y - y'|)

theorem int_K (lam y : ℝ) (hl : 0 < lam) : (∫ y' : ℝ, K lam y y') = 1 / lam := by
  have hs : 0 < Real.sqrt lam := Real.sqrt_pos.2 hl
  set s := Real.sqrt lam with hsdef
  unfold K
  rw [integral_const_mul]
  have h1 : (∫ y' : ℝ, Real.exp (-s * |y - y'|)) = ∫ x : ℝ, Real.exp (-s * |x|) :=
    integral_sub_left_eq_self (fun x => Real.exp (-s * |x|)) volume y
  rw [← hsdef, h1]
  have h2 : (∫ x : ℝ, Real.exp (-s * |x|)) = 2 * ∫ x in Set.Ioi (0 : ℝ), Real.exp (-s * x) :=
    integral_comp_abs (f := fun x => Real.exp (-s * x))
  rw [h2, integral_exp_mul_Ioi (by linarith) 0]
  have hl' : lam = s * s := (Real.mul_self_sqrt hl.le).symm
  rw [hl']
  field_simp
  simp

theorem aux :
    (∀ (lam y : ℝ), 0 < lam →
      K lam y y = 1 / (2 * Real.sqrt lam) ∧
      (∫ y' : ℝ, K lam y y') = 1 / lam) ∧
    (∀ {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (i : Fin n),
      T.transpose = T →
      (T * T) i i = (T i i) ^ 2 + ∑ j ∈ Finset.univ.erase i, (T i j) ^ 2 ∧
      ((T * T) i i = (T i i) ^ 2 ↔ ∀ j : Fin n, j ≠ i → T i j = 0)) ∧
    (let T : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![5, 2], ![2, 5]]
     (T * T) 0 0 ≠ (T 0 0) ^ 2) := by
  refine ⟨fun lam y hl => ⟨?_, int_K lam y hl⟩, ?_, ?_⟩
  · simp [K]
  · intro n T i hT
    have hsq : (T * T) i i = (T i i) ^ 2 + ∑ j ∈ Finset.univ.erase i, (T i j) ^ 2 := by
      rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      · ring
      · apply Finset.sum_congr rfl
        intro j _
        have : T j i = T i j := by
          have := congrFun (congrFun hT i) j
          simpa [Matrix.transpose_apply] using this
        rw [this]; ring
    refine ⟨hsq, ?_⟩
    rw [hsq, add_eq_left, Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)]
    constructor
    · intro h j hj
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (h j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩))
    · intro h j hj
      rw [h j (Finset.mem_erase.1 hj).1]; ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
    norm_num

end OMA.W2693d

theorem OMA.solution : type_of% @OMA.S_mo_477352.main := OMA.W2693d.aux
