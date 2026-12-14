import OMAStatements.S_arxiv_2401_04869

open OMA.S_arxiv_2401_04869 in
open scoped ComplexConjugate in
open Polynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_2401_04869.main := by
  intro P hinf
  -- Normal form: P = (1 - X0 X1) Q + A(X0) + B(X1).
  have hdec : ∀ P : MvPolynomial (Fin 2) ℂ, ∃ (Q : MvPolynomial (Fin 2) ℂ) (A B : Polynomial ℂ),
      P = (1 - MvPolynomial.X 0 * MvPolynomial.X 1) * Q
        + eval₂ MvPolynomial.C (MvPolynomial.X 0) A
        + eval₂ MvPolynomial.C (MvPolynomial.X 1) B := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => exact ⟨0, C a, 0, by simp⟩
    | add p q hp hq =>
      obtain ⟨Q1, A1, B1, h1⟩ := hp
      obtain ⟨Q2, A2, B2, h2⟩ := hq
      refine ⟨Q1 + Q2, A1 + A2, B1 + B2, ?_⟩
      rw [h1, h2, eval₂_add, eval₂_add]
      ring
    | mul_X p i hp =>
      obtain ⟨Q, A, B, h⟩ := hp
      fin_cases i
      · refine ⟨Q * MvPolynomial.X 0
          - eval₂ MvPolynomial.C (MvPolynomial.X 1) B.divX,
          A * X + C (B.coeff 0) * X, B.divX, ?_⟩
        have hB := divX_mul_X_add B
        have hB' : eval₂ MvPolynomial.C (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) B
            = eval₂ MvPolynomial.C (MvPolynomial.X 1) B.divX * MvPolynomial.X 1
              + MvPolynomial.C (B.coeff 0) := by
          conv_lhs => rw [← hB]
          simp
        rw [h, hB']
        simp only [eval₂_add, eval₂_mul, eval₂_X,
          eval₂_C, Fin.zero_eta]
        ring
      · refine ⟨Q * MvPolynomial.X 1
          - eval₂ MvPolynomial.C (MvPolynomial.X 0) A.divX,
          A.divX, B * X + C (A.coeff 0) * X, ?_⟩
        have hA := divX_mul_X_add A
        have hA' : eval₂ MvPolynomial.C (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) A
            = eval₂ MvPolynomial.C (MvPolynomial.X 0) A.divX * MvPolynomial.X 0
              + MvPolynomial.C (A.coeff 0) := by
          conv_lhs => rw [← hA]
          simp
        rw [h, hA']
        simp only [eval₂_add, eval₂_mul, eval₂_X,
          eval₂_C, Fin.mk_one]
        ring
  obtain ⟨Q, A, B, hP⟩ := hdec P
  have hcomp : ∀ v : Fin 2 → ℂ, (MvPolynomial.eval v).comp MvPolynomial.C = RingHom.id ℂ := by
    intro v
    ext x; simp
  have hev : ∀ (v : Fin 2 → ℂ) (i : Fin 2) (A : Polynomial ℂ),
      MvPolynomial.eval v (eval₂ MvPolynomial.C (MvPolynomial.X i) A)
        = eval (v i) A := by
    intro v i A
    rw [hom_eval₂, hcomp, MvPolynomial.eval_X, eval₂_id]
  have hfun : ∀ z : ℂ, polyFun P z = (1 - z * conj z) * polyFun Q z
      + eval z A + eval (conj z) B := by
    intro z
    unfold polyFun
    rw [hP]
    simp only [map_add, map_mul, map_sub, map_one, hev, MvPolynomial.eval_X]
    simp
  -- The polynomial X^n A + reverse B has infinitely many roots.
  have hR : X ^ B.natDegree * A + B.reverse = 0 := by
    apply eq_zero_of_infinite_isRoot
    refine hinf.mono ?_
    rintro ξ ⟨hξ, h0⟩
    have h1 : ξ * conj ξ = 1 := by
      rw [Complex.mul_conj']
      simp [hξ]
    have h2 : conj ξ * ξ = 1 := by rw [mul_comm]; exact h1
    rw [hfun ξ, h1] at h0
    let _inst : Invertible (conj ξ) := ⟨ξ, by rw [mul_comm]; exact h2, h2⟩
    have hrev := eval₂_reverse_mul_pow (RingHom.id ℂ) (conj ξ) B
    have hinv : ⅟(conj ξ) = ξ := invOf_eq_right_inv h2
    rw [hinv, eval₂_id, eval₂_id] at hrev
    have hpow : ξ ^ B.natDegree * (conj ξ) ^ B.natDegree = 1 := by
      rw [← mul_pow, h1, one_pow]
    simp only [Set.mem_ofPred_eq, IsRoot, eval_add, eval_mul,
      eval_pow, eval_X]
    have : eval ξ B.reverse
        = ξ ^ B.natDegree * eval (conj ξ) B := by
      rw [← hrev]
      calc eval ξ B.reverse
          = eval ξ B.reverse * (ξ ^ B.natDegree * (conj ξ) ^ B.natDegree) := by
            rw [hpow, mul_one]
        _ = _ := by ring
    rw [this]
    linear_combination ξ ^ B.natDegree * h0
  -- Hence A(X0) + B(X1) = 0.
  have hAB : ∃ b : ℂ, A = C (-b) ∧ B = C b := by
    by_cases hB : B = 0
    · refine ⟨0, ?_, by simpa using hB⟩
      rw [hB] at hR
      simpa using hR
    · have hn : B.natDegree = 0 := by
        by_contra hn
        have hc := congrArg (fun p => coeff p 0) hR
        simp only [coeff_add, coeff_zero_reverse, mul_coeff_zero,
          coeff_X_pow, coeff_zero] at hc
        rw [if_neg (Ne.symm hn)] at hc
        simp at hc
        exact hB hc
      have hBc := eq_C_of_natDegree_eq_zero hn
      refine ⟨B.coeff 0, ?_, hBc⟩
      rw [hn, hBc] at hR
      simp only [pow_zero, one_mul, reverse_C] at hR
      rw [eq_neg_of_add_eq_zero_left hR]
      simp
  obtain ⟨b, hA, hB⟩ := hAB
  have hmain : ∀ z : ℂ, polyFun P z = (1 - (‖z‖ : ℂ) ^ 2) * polyFun Q z := by
    intro z
    rw [hfun z, hA, hB, Complex.mul_conj']
    simp
  refine ⟨⟨Q, hmain⟩, ?_⟩
  intro ξ hξ
  rw [hmain ξ, hξ]
  simp
