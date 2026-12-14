import OMAStatements.S_mo_368239
import Mathlib

-- Problem: mo-368239
-- Upstream: https://mathoverflow.net/questions/368239
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux368239

open Polynomial OMA.S_mo_368239

theorem mult_ge {K : Type*} [Field K] (R : K[X]) (x : K) (p : ℕ) (hR : R ≠ 0) (hroot : R.IsRoot x)
    (hdvd : p ∣ R.rootMultiplicity x) : p ≤ R.rootMultiplicity x :=
  Nat.le_of_dvd ((rootMultiplicity_pos hR).mpr hroot) hdvd

variable {K : Type*} [Field K] [CharZero K]

theorem Q_ne (p : ℕ) : (1 + C (p : K) * X : K[X]) ≠ 0 := by
  intro h
  have := congrArg (fun f => coeff f 0) h
  simp at this

theorem coprime (p : ℕ) (hp : 3 ≤ p) :
    IsCoprime (X ^ p + C (p : K) * X : K[X]) (1 + C (p : K) * X) := by
  have hpK : (p : K) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hdeg : degree (1 + C (p : K) * X : K[X]) = 1 := by
    rw [add_comm]; exact degree_linear hpK
  have hirr := irreducible_of_degree_eq_one hdeg
  apply IsCoprime.symm
  rw [hirr.coprime_iff_not_dvd]
  rintro ⟨c, hc⟩
  have h := congrArg (eval (-(p : K)⁻¹)) hc
  simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C, eval_one] at h
  have h1 : (1 + (p : K) * -(p : K)⁻¹) = 0 := by field_simp; ring
  rw [h1, zero_mul] at h
  have h2 : (-(p : K)⁻¹) ^ p = 1 := by
    have : (p : K) * -(p : K)⁻¹ = -1 := by field_simp
    rw [this] at h; linear_combination h
  have h3 : ((p : K)) ^ (2 * p) = 1 := by
    have h4 : ((-(p : K)⁻¹) ^ p) ^ 2 = 1 := by rw [h2]; ring
    rw [← pow_mul, mul_comm p 2, pow_mul, neg_sq, inv_pow, inv_pow, inv_eq_one, ← pow_mul] at h4
    exact h4
  have h5 : p ^ (2 * p) = 1 := by exact_mod_cast h3
  rcases Nat.pow_eq_one.mp h5 with h | h <;> omega

theorem wronskian (p : ℕ) (hp : 3 ≤ p) :
    derivative (X ^ p + C (p : K) * X : K[X]) * (1 + C (p : K) * X)
      - (X ^ p + C (p : K) * X) * derivative (1 + C (p : K) * X : K[X]) ≠ 0 := by
  have hpK : (p : K) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hp1 : p - 1 ≠ 0 := by omega
  have hp0 : p ≠ 0 := by omega
  intro h
  have h' := congrArg (eval 0) h
  simp [hp1, hp0, derivative_X_pow] at h'

theorem tame (p : ℕ) (hp : 3 ≤ p) (x : K) :
    ¬ p ∣ ramIdx (X ^ p + C (p : K) * X : K[X]) (1 + C (p : K) * X) x := by
  have hpK : (p : K) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hp1K : ((p - 1 : ℕ) : K) ≠ 0 := by exact_mod_cast (by omega : p - 1 ≠ 0)
  intro hdvd
  by_cases hQ : (1 + C (p : K) * X : K[X]).eval x ≠ 0
  · rw [ramIdx, if_pos hQ] at hdvd
    set a := (1 + C (p : K) * X : K[X]).eval x with ha
    set b := (X ^ p + C (p : K) * X : K[X]).eval x with hb
    set R : K[X] := C a * (X ^ p + C (p : K) * X) - C b * (1 + C (p : K) * X) with hR
    have hcoeff : R.coeff p = a := by
      have e1 : p ≠ 1 := by omega
      have e0 : p ≠ 0 := by omega
      simp [hR, coeff_X, coeff_one, e0, e1.symm]
    have hR0 : R ≠ 0 := by
      intro h; rw [h] at hcoeff; simp at hcoeff; exact hQ hcoeff.symm
    have hroot : R.IsRoot x := by
      simp only [IsRoot.def, hR, eval_sub, eval_mul, eval_C, ← ha, ← hb]; ring
    have hge := mult_ge R x p hR0 hroot hdvd
    have h1 : (derivative^[1] R).IsRoot x :=
      isRoot_iterate_derivative_of_lt_rootMultiplicity (by omega)
    have h2 : (derivative^[2] R).IsRoot x :=
      isRoot_iterate_derivative_of_lt_rootMultiplicity (by omega)
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, id, IsRoot.def] at h1 h2
    have e2 : eval x (derivative (derivative R)) = a * ((p : K) * (((p - 1 : ℕ) : K) * x ^ (p - 2))) := by
      simp [hR, derivative_X_pow, Nat.sub_sub]
    rw [e2] at h2
    have hx : x = 0 := by
      have : x ^ (p - 2) = 0 := by
        rcases mul_eq_zero.mp h2 with h | h
        · exact absurd h hQ
        · rcases mul_eq_zero.mp h with h | h
          · exact absurd h hpK
          · rcases mul_eq_zero.mp h with h | h
            · exact absurd h hp1K
            · exact h
      exact pow_eq_zero_iff (by omega) |>.mp this
    have e1 : eval x (derivative R) = (p : K) := by
      have hp1 : p - 1 ≠ 0 := by omega
      have hp0 : p ≠ 0 := by omega
      simp [hR, ha, hb, hx, hp1, hp0, derivative_X_pow]
    rw [e1] at h1
    exact hpK h1
  · rw [ramIdx, if_neg hQ] at hdvd
    rw [not_not] at hQ
    have hge := mult_ge _ x p (Q_ne p) hQ hdvd
    have h1 : (derivative^[1] (1 + C (p : K) * X : K[X])).IsRoot x :=
      isRoot_iterate_derivative_of_lt_rootMultiplicity (by omega)
    simp [IsRoot.def] at h1
    omega

theorem natDeg (p : ℕ) (hp : 3 ≤ p) :
    max (X ^ p + C (p : K) * X : K[X]).natDegree (1 + C (p : K) * X : K[X]).natDegree = p := by
  have hpK : (p : K) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have h1 : (X ^ p + C (p : K) * X : K[X]).natDegree = p := by
    compute_degree!
    all_goals omega
  have h2 : (1 + C (p : K) * X : K[X]).natDegree ≤ 1 := by
    compute_degree
  rw [h1]; omega

theorem tameInf (p : ℕ) (hp : 3 ≤ p) :
    ¬ p ∣ ramIdx (reflect p (X ^ p + C (p : K) * X : K[X]))
      (reflect p (1 + C (p : K) * X : K[X])) 0 := by
  have hpK : (p : K) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  set Q' : K[X] := reflect p (1 + C (p : K) * X : K[X]) with hQ'
  have hc : Q'.coeff (p - 1) = (p : K) := by
    rw [hQ', coeff_reflect, revAt_le (by omega)]
    have : p - (p - 1) = 1 := by omega
    rw [this]; simp [coeff_one]
  have h0 : Q'.eval 0 = 0 := by
    rw [← coeff_zero_eq_eval_zero, hQ', coeff_reflect, revAt_le (by omega)]
    have e1 : p ≠ 1 := by omega
    have e0 : p ≠ 0 := by omega
    simp [coeff_one, coeff_X, e0, e1.symm]
  have hne : Q' ≠ 0 := by
    intro h; rw [h] at hc; simp at hc; exact hpK hc.symm
  intro hdvd
  rw [ramIdx, if_neg (by simpa using h0)] at hdvd
  have hge := mult_ge Q' 0 p hne h0 hdvd
  rw [le_rootMultiplicity_iff hne] at hge
  simp only [C_0, sub_zero] at hge
  rw [X_pow_dvd_iff] at hge
  exact hpK ((hge (p - 1) (by omega)) ▸ hc.symm)

end OMA.Aux368239

open Polynomial OMA.S_mo_368239 OMA.Aux368239 in
theorem OMA.solution : type_of% @OMA.S_mo_368239.main := by
  intro p hp hp2
  have hp3 : 3 ≤ p := by
    have := hp.out.two_le
    omega
  refine ⟨X ^ p + C (p : ℤ_[p]) * X, 1 + C (p : ℤ_[p]) * X, ?_⟩
  have eP : toKbar p (X ^ p + C (p : ℤ_[p]) * X)
      = (X ^ p + C (p : AlgebraicClosure ℚ_[p]) * X) := by
    simp [toKbar]
  have eQ : toKbar p (1 + C (p : ℤ_[p]) * X)
      = (1 + C (p : AlgebraicClosure ℚ_[p]) * X) := by
    simp [toKbar]
  have rP : (X ^ p + C (p : ℤ_[p]) * X : ℤ_[p][X]).map PadicInt.toZMod = X ^ p := by
    simp
  have rQ : (1 + C (p : ℤ_[p]) * X : ℤ_[p][X]).map PadicInt.toZMod = 1 := by
    simp
  rw [eP, eQ, rP, rQ, natDeg p hp3]
  refine ⟨isCoprime_one_right, ?_, coprime p hp3, wronskian p hp3, tame p hp3, tameInf p hp3, ?_⟩
  · simp; omega
  · simp [derivative_X_pow]
