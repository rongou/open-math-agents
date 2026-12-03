import OMAStatements.S_mo_300154
import Mathlib

namespace OMA.P_mo_300154

open OMA.S_mo_300154 Matrix
open scoped ComplexOrder

noncomputable def Ad : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ := fun k => Matrix.single k k 1

noncomputable def ad : Fin 4 → ℝ := ![1, 1, 1, 0]

lemma Ad_herm (k : Fin 4) : (Ad k).IsHermitian := by
  ext i j
  simp only [Ad, conjTranspose_apply, single_apply]
  by_cases h1 : k = i <;> by_cases h2 : k = j <;> simp [h1, h2]

lemma trace_Ad (k : Fin 4) (X : Matrix (Fin 4) (Fin 4) ℂ) : (Ad k * X).trace = X k k := by
  simp only [Ad, Matrix.trace, Matrix.diag, Matrix.mul_apply, single_apply]
  fin_cases k <;> simp [Fin.sum_univ_four]

lemma obj (s : ℝ) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    (Cmat 4 1 0 s * X).trace = X 0 0 + (-Complex.I * (s / 2)) * X 2 1
      + (Complex.I * (s / 2)) * X 1 2 + ((s ^ 2 : ℝ) : ℂ) * X 3 3 := by
  simp [Cmat, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four]

noncomputable def sg (s : ℝ) : ℝ := if 0 ≤ s then 1 else -1

noncomputable def vv (s : ℝ) : Fin 4 → ℂ := ![1, 1, -Complex.I * (sg s : ℂ), 0]

noncomputable def XX (s : ℝ) : Matrix (Fin 4) (Fin 4) ℂ := vecMulVec (vv s) (star (vv s))

lemma sg_sq (s : ℝ) : sg s * sg s = 1 := by
  unfold sg; split_ifs <;> norm_num

lemma XX_feas (s : ℝ) : Feasible Ad ad (XX s) := by
  refine ⟨posSemidef_vecMulVec_self_star _, fun k => ?_⟩
  rw [trace_Ad]
  have h := sg_sq s
  fin_cases k <;> simp [XX, vv, ad, vecMulVec_apply, Complex.ext_iff, h]

lemma XX_obj (s : ℝ) : (Cmat 4 1 0 s * XX s).trace.re = 1 - |s| := by
  rw [obj]
  simp [XX, vv, vecMulVec_apply]
  unfold sg
  split_ifs with h
  · rw [abs_of_nonneg h]; ring
  · rw [abs_of_neg (lt_of_not_ge h)]; ring

lemma lower (s : ℝ) (X : Matrix (Fin 4) (Fin 4) ℂ) (hX : Feasible Ad ad X) :
    1 - |s| ≤ (Cmat 4 1 0 s * X).trace.re := by
  obtain ⟨hP, hc⟩ := hX
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  have h3 := hc 3
  simp only [trace_Ad, ad] at h0 h1 h2 h3
  have hH : X 1 2 = star (X 2 1) := by
    have := congrFun (congrFun hP.1 1) 2
    simpa [conjTranspose_apply] using this.symm
  have q1 := hP.dotProduct_mulVec_nonneg ![0, 1, Complex.I, 0]
  have q2 := hP.dotProduct_mulVec_nonneg ![0, 1, -Complex.I, 0]
  simp [dotProduct, mulVec, Fin.sum_univ_four] at q1 q2
  rw [obj]
  simp at h0 h1 h2 h3
  rw [h1, h2, hH] at q1 q2
  rw [h0, h3, hH]
  rw [Complex.le_def] at q1 q2
  obtain ⟨q1, -⟩ := q1
  obtain ⟨q2, -⟩ := q2
  simp at q1 q2
  simp
  rcases le_or_gt 0 s with hs | hs
  · rw [abs_of_nonneg hs]; nlinarith
  · rw [abs_of_neg hs]; nlinarith

end OMA.P_mo_300154

open OMA.P_mo_300154 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_300154.main) := by
  intro h
  have hc := h 1 4 4 le_rfl le_rfl 0 Ad ad Ad_herm (fun s => 1 - |s|) (fun s => by
    refine ⟨⟨XX s, XX_feas s, XX_obj s⟩, ?_⟩
    rintro r ⟨X, hX, rfl⟩
    exact lower s X hX)
  have half : (0:ℝ) ≤ 1/2 := by norm_num
  have := hc.2 (Set.mem_univ (1 : ℝ)) (Set.mem_univ (-1 : ℝ))
    half half (by norm_num)
  norm_num at this
