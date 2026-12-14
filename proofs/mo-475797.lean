import OMAStatements.S_mo_475797
import Mathlib

-- Credit: @pankajarm

open OMA.S_mo_475797

namespace X171w4A

theorem part1 (α β γ δ B C : ℂ) (hα : α ≠ 0) :
    ((β ^ 2 + δ * γ = B ^ 2 ∧ (α + β) ^ 2 + δ * γ = C ^ 2) ↔
      (β = (C ^ 2 - B ^ 2 - α ^ 2) / (2 * α) ∧
       δ * γ = -((α + B + C) * (α + B - C) * (α - B + C) * (α - B - C)) / (4 * α ^ 2))) := by
  have h2 : (2 * α) ≠ 0 := mul_ne_zero two_ne_zero hα
  have h4 : (4 * α ^ 2) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hα)
  constructor
  · rintro ⟨h1, h2'⟩
    have hb : β * (2 * α) = C ^ 2 - B ^ 2 - α ^ 2 := by linear_combination h2' - h1
    refine ⟨(eq_div_iff h2).2 hb, (eq_div_iff h4).2 ?_⟩
    linear_combination 4 * α ^ 2 * h1 - (β * (2 * α) + (C ^ 2 - B ^ 2 - α ^ 2)) * hb
  · rintro ⟨hb, hd⟩
    rw [eq_div_iff h2] at hb
    rw [eq_div_iff h4] at hd
    have k1 : (β ^ 2 + δ * γ - B ^ 2) * (4 * α ^ 2) = 0 := by
      linear_combination hd + (β * (2 * α) + (C ^ 2 - B ^ 2 - α ^ 2)) * hb
    have k1' : β ^ 2 + δ * γ - B ^ 2 = 0 := by
      rcases mul_eq_zero.1 k1 with h | h
      · exact h
      · exact absurd h h4
    refine ⟨by linear_combination k1', by linear_combination k1' + hb⟩

theorem laur (a b c : ℂ) (h : ∀ l : ℂ, l ≠ 0 → a * l⁻¹ + b + c * l = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have e1 := h 1 one_ne_zero
  have e2 := h (-1) (by norm_num)
  have e3 := h 2 two_ne_zero
  norm_num at e1 e2 e3
  refine ⟨?_, ?_, ?_⟩
  · linear_combination e1 - (1 / 3 : ℂ) * e2 - (2 / 3 : ℂ) * e3
  · linear_combination (1 / 2 : ℂ) * e1 + (1 / 2 : ℂ) * e2
  · linear_combination (2 / 3 : ℂ) * e3 - (1 / 2 : ℂ) * e1 - (1 / 6 : ℂ) * e2

open ComplexConjugate

theorem part2 (α β γ δ u : ℂ) (hu : u ≠ 0) :
    diagGauge u * diagSl2 α * diagGauge u⁻¹ = diagSl2 α ∧
    diagGauge u * sl2Matrix β γ δ * diagGauge u⁻¹ =
      sl2Matrix β (u ^ 2 * γ) (u⁻¹ ^ 2 * δ) ∧
    (u⁻¹ ^ 2 * δ) * (u ^ 2 * γ) = δ * γ := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagGauge, diagSl2, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagGauge, sl2Matrix, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp
  · field_simp

theorem antiInv (l : ℂ) : antipodal (antipodal l) = l := by
  simp [antipodal]

theorem scalarReal (f : SimpleLaurent) :
    (∀ lam : ℂ, lam ≠ 0 → f.eval lam = conj (f.eval (antipodal lam))) ↔
      (f.c1 = -conj f.cNeg1 ∧ conj f.c0 = f.c0) := by
  constructor
  · intro H
    have r := laur (f.cNeg1 + conj f.c1) (f.c0 - conj f.c0) (f.c1 + conj f.cNeg1) (fun l hl => by
      have := H l hl
      simp [SimpleLaurent.eval, antipodal] at this
      linear_combination this)
    exact ⟨by linear_combination r.2.2, by linear_combination -r.2.1⟩
  · rintro ⟨h1, h0⟩ l hl
    have h1' : conj f.c1 = -f.cNeg1 := by rw [h1]; simp
    simp [SimpleLaurent.eval, antipodal]
    linear_combination l * h1 - h0 + l⁻¹ * h1'

theorem entry (A : Sl2Laurent) (l : ℂ) :
    JMat * conjMatrix (A.eval (antipodal l)) * JMatInv =
      !![-(l * conj (A.X 1 1)) + conj (A.Y 1 1) - l⁻¹ * conj (A.Z 1 1),
         l * conj (A.X 1 0) - conj (A.Y 1 0) + l⁻¹ * conj (A.Z 1 0);
         l * conj (A.X 0 1) - conj (A.Y 0 1) + l⁻¹ * conj (A.Z 0 1),
         -(l * conj (A.X 0 0)) + conj (A.Y 0 0) - l⁻¹ * conj (A.Z 0 0)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [JMat, JMatInv, conjMatrix, Sl2Laurent.eval, antipodal, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.vecMul, dotProduct, Matrix.map_apply, Matrix.add_apply,
      Matrix.smul_apply] <;> ring

theorem evalEntry (A : Sl2Laurent) (l : ℂ) (i j : Fin 2) :
    A.eval l i j = l⁻¹ * A.X i j + A.Y i j + l * A.Z i j := by
  simp [Sl2Laurent.eval]

theorem matReal (A : Sl2Laurent) (hX : A.X 0 0 + A.X 1 1 = 0) (hY : A.Y 0 0 + A.Y 1 1 = 0) :
    ((∀ lam : ℂ, lam ≠ 0 →
        JMat * conjMatrix (A.eval (antipodal lam)) * JMatInv = A.eval lam) ↔
      (A.Z = A.X.conjTranspose ∧ A.Y = -A.Y.conjTranspose)) := by
  have hXc : conj (A.X 0 0) + conj (A.X 1 1) = 0 := by rw [← map_add, hX, map_zero]
  have hYc : conj (A.Y 0 0) + conj (A.Y 1 1) = 0 := by rw [← map_add, hY, map_zero]
  have E : ∀ l : ℂ, ∀ i j : Fin 2, (JMat * conjMatrix (A.eval (antipodal l)) * JMatInv = A.eval l) →
      (JMat * conjMatrix (A.eval (antipodal l)) * JMatInv) i j = A.eval l i j :=
    fun l i j h => by rw [h]
  constructor
  · intro H
    have r00 := laur (A.X 0 0 + conj (A.Z 1 1)) (A.Y 0 0 - conj (A.Y 1 1))
      (A.Z 0 0 + conj (A.X 1 1)) (fun l hl => by
        have := E l 0 0 (H l hl)
        rw [entry, evalEntry] at this
        simp at this
        linear_combination -this)
    have r01 := laur (A.X 0 1 - conj (A.Z 1 0)) (A.Y 0 1 + conj (A.Y 1 0))
      (A.Z 0 1 - conj (A.X 1 0)) (fun l hl => by
        have := E l 0 1 (H l hl)
        rw [entry, evalEntry] at this
        simp at this
        linear_combination -this)
    have r10 := laur (A.X 1 0 - conj (A.Z 0 1)) (A.Y 1 0 + conj (A.Y 0 1))
      (A.Z 1 0 - conj (A.X 0 1)) (fun l hl => by
        have := E l 1 0 (H l hl)
        rw [entry, evalEntry] at this
        simp at this
        linear_combination -this)
    have r11 := laur (A.X 1 1 + conj (A.Z 0 0)) (A.Y 1 1 - conj (A.Y 0 0))
      (A.Z 1 1 + conj (A.X 0 0)) (fun l hl => by
        have := E l 1 1 (H l hl)
        rw [entry, evalEntry] at this
        simp at this
        linear_combination -this)
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
      · linear_combination r00.2.2 - hXc
      · linear_combination r01.2.2
      · linear_combination r10.2.2
      · linear_combination r11.2.2 - hXc
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
      · linear_combination r00.2.1 + hYc
      · linear_combination r01.2.1
      · linear_combination r10.2.1
      · linear_combination r11.2.1 + hYc
  · rintro ⟨hZ, hY'⟩ l hl
    have zz : ∀ i j : Fin 2, A.Z i j = conj (A.X j i) := fun i j => by
      rw [hZ]; simp [Matrix.conjTranspose_apply]
    have zc : ∀ i j : Fin 2, conj (A.Z i j) = A.X j i := fun i j => by
      rw [zz, Complex.conj_conj]
    have yy : ∀ i j : Fin 2, A.Y i j = -conj (A.Y j i) := fun i j => by
      have := congrFun (congrFun hY' i) j
      rw [this]; simp [Matrix.conjTranspose_apply]
    rw [entry]
    ext i j
    rw [evalEntry]
    fin_cases i <;> fin_cases j <;> simp
    · linear_combination -l * zz 0 0 - l * hXc + hYc - yy 0 0 - l⁻¹ * zc 1 1 - l⁻¹ * hX
    · linear_combination -l * zz 0 1 - yy 0 1 + l⁻¹ * zc 1 0
    · linear_combination -l * zz 1 0 - yy 1 0 + l⁻¹ * zc 0 1
    · linear_combination -l * zz 1 1 - l * hXc + hYc - yy 1 1 - l⁻¹ * zc 0 0 - l⁻¹ * hX


theorem part4 (α β γ δ B C : SimpleLaurent) (hα : α.cNeg1 ≠ 0)
    (H : ∀ lam : ℂ, lam ≠ 0 →
      (β.eval lam) ^ 2 + δ.eval lam * γ.eval lam = (B.eval lam) ^ 2 ∧
      (α.eval lam + β.eval lam) ^ 2 + δ.eval lam * γ.eval lam = (C.eval lam) ^ 2) :
    β.cNeg1 = (C.cNeg1 ^ 2 - B.cNeg1 ^ 2 - α.cNeg1 ^ 2) / (2 * α.cNeg1) ∧
    δ.cNeg1 * γ.cNeg1 = B.cNeg1 ^ 2 - β.cNeg1 ^ 2 := by
  have h1 := H 1 one_ne_zero
  have h2 := H (-1) (by norm_num)
  have h3 := H 2 two_ne_zero
  have h4 := H (-2) (by norm_num)
  have h5 := H 3 (by norm_num)
  simp only [SimpleLaurent.eval] at h1 h2 h3 h4 h5
  have k1 : β.cNeg1 ^ 2 + δ.cNeg1 * γ.cNeg1 = B.cNeg1 ^ 2 := by
    linear_combination h1.1 + (1 / 2 : ℂ) * h2.1 - 2 * h3.1 - (2 / 5 : ℂ) * h4.1 + (9 / 10 : ℂ) * h5.1
  have k2 : (α.cNeg1 + β.cNeg1) ^ 2 + δ.cNeg1 * γ.cNeg1 = C.cNeg1 ^ 2 := by
    linear_combination h1.2 + (1 / 2 : ℂ) * h2.2 - 2 * h3.2 - (2 / 5 : ℂ) * h4.2 + (9 / 10 : ℂ) * h5.2
  exact ⟨((part1 _ _ _ _ _ _ hα).1 ⟨k1, k2⟩).1, by linear_combination k1⟩

end X171w4A

theorem OMA.solution : type_of% @OMA.S_mo_475797.main := by
  refine ⟨fun α β γ δ B C => ⟨⟨?_, ?_, ?_⟩, X171w4A.part1 α β γ δ B C⟩,
    fun α β γ δ u hu => X171w4A.part2 α β γ δ u hu,
    ⟨fun l _ => X171w4A.antiInv l, X171w4A.scalarReal,
      fun A hX hY _ => X171w4A.matReal A hX hY⟩,
    fun α β γ δ B C hα H => X171w4A.part4 α β γ δ B C hα H⟩
  · simp [diagSl2, Matrix.det_fin_two]; ring
  · simp [sl2Matrix, Matrix.det_fin_two]; ring
  · simp [diagSl2, sl2Matrix, Matrix.det_fin_two]; ring
