import OMAStatements.S_mo_432340
import Mathlib

namespace W262B
open OMA.S_mo_432340 MvPolynomial

noncomputable def fF : MvPolynomial (Fin 2) ℂ := ∑ i : Fin 2, X i

noncomputable def UU (l : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(l + starRingEnd ℂ l) / 2, (l - starRingEnd ℂ l) / 2; (l - starRingEnd ℂ l) / 2, (l + starRingEnd ℂ l) / 2]

lemma UU_mem (l : ℂ) (hl : l * starRingEnd ℂ l = 1) : UU l ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [UU, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, map_ofNat] <;>
      first | linear_combination hl | ring
  · simp [UU, Matrix.det_fin_two]
    linear_combination hl

lemma colsum (l : ℂ) (j : Fin 2) : ∑ i, UU l i j = l := by
  fin_cases j <;> simp [UU, Fin.sum_univ_two] <;> ring

lemma subst_UU (l z : ℂ) : subst (UU l) (C z * fF) = C (l * z) * fF := by
  simp only [subst, fF, map_mul, bind₁_C_right, map_sum, bind₁_X_right]
  rw [Finset.sum_comm]
  have : ∀ j : Fin 2, ∑ i, C (UU l i j) * (X j : MvPolynomial (Fin 2) ℂ) = C l * X j := by
    intro j
    rw [← Finset.sum_mul, ← map_sum, colsum]
  simp only [this, ← Finset.mul_sum]
  ring

noncomputable def poly (P : MvPolynomial (Fin 2 →₀ ℕ) ℂ) : Polynomial ℂ :=
  aeval (fun d => Polynomial.C (coeff d fF) * Polynomial.X) P

lemma poly_eval (P : MvPolynomial (Fin 2 →₀ ℕ) ℂ) (z : ℂ) :
    (poly P).eval z = evalCoeffs P (C z * fF) := by
  unfold poly evalCoeffs
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p d hp =>
    simp [hp, coeff_C_mul]
    left; ring

lemma circle_infinite : {l : ℂ | l * starRingEnd ℂ l = 1}.Infinite := by
  apply Set.Infinite.of_image Complex.re
  apply Set.Infinite.mono _ (Set.Icc_infinite (show (-1 : ℝ) < 1 by norm_num))
  intro x hx
  refine ⟨⟨x, Real.sqrt (1 - x ^ 2)⟩, ?_, rfl⟩
  have h1 : 0 ≤ 1 - x ^ 2 := by
    obtain ⟨a, b⟩ := hx
    nlinarith
  show _ = _
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;>
    nlinarith [Real.mul_self_sqrt h1, Real.sq_sqrt h1]

lemma hom_fF (z : ℂ) : (C z * fF).IsHomogeneous 1 := by
  have := (isHomogeneous_C (Fin 2) z).mul
    (IsHomogeneous.sum Finset.univ (fun i : Fin 2 => (X i : MvPolynomial (Fin 2) ℂ)) 1
      (fun i _ => isHomogeneous_X ℂ i))
  simpa [fF] using this

lemma inv_eq (P : MvPolynomial (Fin 2 →₀ ℕ) ℂ) (hP : IsInvariant 2 1 P) :
    evalCoeffs P fF = evalCoeffs P 0 := by
  have key : ∀ l : ℂ, l * starRingEnd ℂ l = 1 → ∀ z, (poly P).eval (l * z) = (poly P).eval z := by
    intro l hl z
    rw [poly_eval, poly_eval, ← subst_UU]
    exact hP _ (UU_mem l hl) _ (hom_fF z)
  have h0 : poly P - Polynomial.C ((poly P).eval 1) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.Infinite.mono _ circle_infinite
    intro l hl
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C]
    have := key l hl 1
    rw [mul_one] at this
    rw [this, sub_self]
  have h1 : (poly P).eval 0 = (poly P).eval 1 := by
    have := congrArg (Polynomial.eval 0) h0
    simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_zero] at this
    exact sub_eq_zero.mp this
  have e1 := poly_eval P 1
  have e0 := poly_eval P 0
  rw [map_one, one_mul] at e1
  rw [map_zero, zero_mul] at e0
  rw [← e1, ← e0, h1]

theorem disproof : ¬ (∀ (m n : ℕ) (f g : MvPolynomial (Fin m) ℂ),
    f.IsHomogeneous n → g.IsHomogeneous n → f.IsSymmetric → g.IsSymmetric →
    (∀ P, IsInvariant m n P → evalCoeffs P f = evalCoeffs P g) →
    ∃ U ∈ Matrix.specialUnitaryGroup (Fin m) ℂ, f = subst U g) := by
  intro H
  have hf : fF.IsHomogeneous 1 := by simpa using hom_fF 1
  have hs : fF.IsSymmetric := by
    intro e
    simp only [fF, map_sum, rename_X]
    exact Equiv.sum_comp e (fun i => (X i : MvPolynomial (Fin 2) ℂ))
  obtain ⟨U, -, hU⟩ := H 2 1 fF 0 hf (isHomogeneous_zero _ _ _) hs (IsSymmetric.zero)
    (fun P hP => inv_eq P hP)
  have h0 : subst U (0 : MvPolynomial (Fin 2) ℂ) = 0 := by simp [subst]
  rw [h0] at hU
  have := congrArg (eval (fun _ => (1 : ℂ))) hU
  simp [fF] at this

end W262B

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_432340.main) := W262B.disproof
