import OMAStatements.S_mo_284800
import Mathlib
open OMA.S_mo_284800 MvPolynomial
noncomputable section
private def enc (e : Fin 2 →₀ ℕ) : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![9*e 0,e 0,14*e 1,e 1]
private def D (i : Fin 2) := enc (Finsupp.single i 1)
private def gen (i : Fin 2) : P := monomial (D i) 1
private lemma act (e : Fin 2 →₀ ℕ) (c : ℂ) : aeval gen (monomial e c) = monomial (enc e) c := by
  have h : e 0 • D 0 + e 1 • D 1 = enc e := by
    ext i
    fin_cases i <;> simp [D, enc, Finsupp.single_apply, Nat.mul_comm]
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp [gen, monomial_pow, monomial_mul, C_mul_monomial, h]
private lemma inj : Function.Injective enc := by
  intro a b h
  ext i
  fin_cases i
  · exact DFunLike.congr_fun h 1
  · exact DFunLike.congr_fun h 3
private lemma coef (q : MvPolynomial (Fin 2) ℂ) (d : Fin 4 →₀ ℕ) : coeff d (aeval gen q) = ∑ e ∈ q.support, (if enc e = d then coeff e q else 0) := by
  classical
  conv_lhs => rw [q.as_sum, map_sum]
  simp only [coeff_sum, act, coeff_monomial]
private lemma bal (p : P) (h : fixed p) (d : Fin 4 →₀ ℕ) (hd : coeff d p ≠ 0) : d 0 = 9*d 1 ∧ d 2 = 14*d 3 := by
  let two : ℂˣ := Units.mk0 2 (by norm_num)
  have A := mul_right_cancel₀ hd (h two 1 d)
  have B := mul_right_cancel₀ hd (h 1 two d)
  simp [two] at A B
  have f : Function.Injective (fun n : ℕ => (2:ℝ)^n) := (pow_right_strictMono₀ (by norm_num : (1:ℝ)<2)).injective
  constructor
  · apply f
    change (2:ℝ) ^ d 0 = 2 ^ (9*d 1)
    exact_mod_cast A
  · apply f
    change (2:ℝ) ^ d 2 = 2 ^ (14*d 3)
    exact_mod_cast B
theorem OMA.solution : type_of% @OMA.S_mo_284800.main := by
  classical
  have deg (i : Fin 2) : (D i).degree = ![10,15] i := by
    rw [Finsupp.degree_eq_sum]
    fin_cases i <;> norm_num [D, enc, Finsupp.single_apply, Fin.sum_univ_four] <;> rfl
  refine ⟨gen 0, gen 1, ?_, ?_, ?_, ?_, ?_⟩
  · apply isHomogeneous_monomial; exact deg 0
  · apply isHomogeneous_monomial; exact deg 1
  · rw [gen, totalDegree_monomial _ one_ne_zero]
    exact deg 0
  · rw [gen, totalDegree_monomial _ one_ne_zero]
    exact deg 1
  have H : ![gen 0,gen 1] = gen := by funext i; fin_cases i <;> rfl
  rw [H]
  have left (q : MvPolynomial (Fin 2) ℂ) (e) : coeff (enc e) (aeval gen q) = coeff e q := by
    rw [coef]
    by_cases hz : coeff e q = 0
    · simp [inj.eq_iff, hz]
    · simp [hz, inj.eq_iff]
  intro p
  constructor
  · intro h
    let dec (d : Fin 4 →₀ ℕ) : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![d 1,d 3]
    let q := ∑ d ∈ p.support, monomial (dec d) (coeff d p)
    have E : aeval gen q = p := by
      rw [p.as_sum]
      unfold q
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro d hd
      rw [act]
      obtain ⟨a,b⟩ := bal p h d (mem_support_iff.mp hd)
      have hh : enc (dec d) = d := by
        ext i; fin_cases i <;> simp [enc,dec,a,b]
      rw [hh]
    refine ⟨q,E,?_⟩
    intro r hr
    ext e
    rw [← left r, ← left q, hr,E]
  · rintro ⟨q,rfl,-⟩ a b d
    by_cases h : ∃ e, enc e = d
    · obtain ⟨e,rfl⟩ := h
      rfl
    · have hc : coeff d (aeval gen q) = 0 := by
        rw [coef]
        simp [show ∀ e, enc e ≠ d by simpa using h]
      rw [hc]
      simp
