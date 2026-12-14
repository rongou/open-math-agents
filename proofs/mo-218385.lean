import OMAStatements.S_mo_218385
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open OMA.S_mo_218385

theorem OMA.solution : type_of% @OMA.S_mo_218385.main := by
  intro A B C _ _ _ _ _ _ τA τB τC ιA ιB hιA_star hιB_star hcomm hτA1 hprod hposA hposB
  have hpart1 :
      ∀ y, IsTraceZeroUnitary τB y →
        IsTraceZeroUnitary τC (ιB y) ∧
        (∀ a, ιA a * ιB y = ιB y * ιA a) ∧
        (∀ a b, l2Norm τC ((ιA a * ιB b) * ιB y - ιB y * (ιA a * ιB b)) =
          l2Norm τA a * l2Norm τB (b * y - y * b)) := by
    intro y ⟨hy1, hy2, hyτ⟩
    refine ⟨⟨?_, ?_, ?_⟩, fun a => hcomm a y, fun a b => ?_⟩
    · rw [← hιB_star, ← map_mul, hy1, map_one]
    · rw [← hιB_star, ← map_mul, hy2, map_one]
    · have h1 : τC (ιA 1 * ιB y) = τA 1 * τB y := hprod 1 y
      rw [map_one, one_mul, hτA1, hyτ, mul_zero] at h1
      exact h1
    · have hsub : (ιA a * ιB b) * ιB y - ιB y * (ιA a * ιB b) = ιA a * ιB (b * y - y * b) := by
        rw [map_sub, map_mul, map_mul, mul_sub, ← mul_assoc, ← mul_assoc, ← hcomm a y,
          mul_assoc, mul_assoc]
      rw [hsub]
      set d := b * y - y * b
      have hstar : star (ιA a * ιB d) * (ιA a * ιB d) = ιA (star a * a) * ιB (star d * d) := by
        rw [star_mul, ← hιA_star, ← hιB_star]
        calc
          ιB (star d) * ιA (star a) * (ιA a * ιB d)
              = ιA (star a) * ιB (star d) * (ιA a * ιB d) := by rw [← hcomm (star a) (star d)]
          _ = ιA (star a) * (ιB (star d) * ιA a) * ιB d := by simp only [mul_assoc]
          _ = ιA (star a) * (ιA a * ιB (star d)) * ιB d := by rw [← hcomm a (star d)]
          _ = (ιA (star a) * ιA a) * (ιB (star d) * ιB d) := by simp only [mul_assoc]
          _ = ιA (star a * a) * ιB (star d * d) := by rw [map_mul, map_mul]
      simp only [l2Norm, hstar, hprod, Complex.mul_re, (hposA a).2, (hposB d).2,
        mul_zero, sub_zero]
      exact Real.sqrt_mul (hposA a).1 _
  refine ⟨hpart1, ?_⟩
  intro hGamma n a b ε hε
  set M : ℝ := (∑ i : Fin n, l2Norm τA (a i)) + 1
  have hM_pos : 0 < M := by
    have hsum : 0 ≤ ∑ i : Fin n, l2Norm τA (a i) :=
      Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
    linarith
  obtain ⟨y, hy, hsum_lt⟩ := hGamma n b (ε / M) (div_pos hε hM_pos)
  obtain ⟨hz, -, hnorm⟩ := hpart1 y hy
  refine ⟨ιB y, hz, ?_⟩
  have hle : ∀ i : Fin n, l2Norm τA (a i) ≤ M := fun i => by
    have hmem : l2Norm τA (a i) ≤ ∑ j : Fin n, l2Norm τA (a j) :=
      Finset.single_le_sum (f := fun j => l2Norm τA (a j)) (fun j _ => Real.sqrt_nonneg _)
        (Finset.mem_univ i)
    linarith
  calc
    ∑ i : Fin n, l2Norm τC ((ιA (a i) * ιB (b i)) * ιB y - ιB y * (ιA (a i) * ιB (b i)))
        = ∑ i : Fin n, l2Norm τA (a i) * l2Norm τB (b i * y - y * b i) := by
          refine Finset.sum_congr rfl fun i _ => hnorm (a i) (b i)
    _ ≤ ∑ i : Fin n, M * l2Norm τB (b i * y - y * b i) := by
          refine Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right (hle i) (Real.sqrt_nonneg _)
    _ = M * ∑ i : Fin n, l2Norm τB (b i * y - y * b i) := by rw [← Finset.mul_sum]
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hsum_lt hM_pos
    _ = ε := mul_div_cancel₀ ε (ne_of_gt hM_pos)
