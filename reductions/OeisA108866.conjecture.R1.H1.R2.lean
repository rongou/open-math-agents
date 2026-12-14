import OMAReductions.R_OeisA108866_conjecture_R1
import Mathlib

-- Reduction OeisA108866.conjecture.R1.H1.R2 of step OeisA108866.conjecture.R1.H1
-- Credit: @pRizz

/-! The cubic recurrence propagates a valuation at most two from the square or cube.
Only exceptional square and cube valuations can leave a higher power to test. -/

open Finset Polynomial

namespace A108866Granville

private noncomputable def logarithm (p w : ℕ) : (ZMod p)[X] :=
  ∑ k ∈ range (p - 1), C (((k + 1 : ℕ) : ZMod p) ^ w)⁻¹ * X ^ (k + 1)

variable {p : ℕ} [Fact p.Prime]

private lemma p_prime : p.Prime := Fact.out

private lemma cast_ne {k : ℕ} (hk : k < p - 1) : ((k + 1 : ℕ) : ZMod p) ≠ 0 := by
  intro h
  exact (not_le_of_gt (show k + 1 < p by omega))
    (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp h))

private lemma at_zero (w : ℕ) : (logarithm p w).eval 0 = 0 := by
  simp [logarithm, eval_finsetSum]

private lemma degree_le (w : ℕ) : (logarithm p w).natDegree ≤ p - 1 := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  refine natDegree_mul_le.trans ?_
  simp only [natDegree_C, natDegree_X_pow, zero_add]
  exact mem_range.mp hi

private lemma deriv_one : (logarithm p 1).derivative =
    ∑ k ∈ range (p - 1), (X : (ZMod p)[X]) ^ k := by
  rw [logarithm, derivative_sum]
  apply sum_congr rfl
  intro k hk
  simp only [derivative_mul, derivative_C, zero_mul, zero_add, derivative_X_pow,
    Nat.add_sub_cancel, pow_one, ← mul_assoc, ← C_mul, inv_mul_cancel₀ (cast_ne (mem_range.mp hk)),
    map_one, one_mul]

private lemma deriv_two : (X : (ZMod p)[X]) * (logarithm p 2).derivative = logarithm p 1 := by
  unfold logarithm
  rw [derivative_sum, mul_sum]
  apply sum_congr rfl
  intro k hk
  have hn : ((k + 1 : ℕ) : ZMod p) ≠ 0 := cast_ne (mem_range.mp hk)
  have he : ((((k + 1 : ℕ) : ZMod p) ^ 2)⁻¹) * (k + 1 : ℕ) =
      ((k + 1 : ℕ) : ZMod p)⁻¹ := by
    rw [← inv_pow, pow_two, mul_assoc, inv_mul_cancel₀ hn, mul_one]
  rw [derivative_mul, derivative_C, zero_mul, zero_add, derivative_X_pow,
    Nat.add_sub_cancel, pow_one, pow_succ]
  calc
    _ = (C ((((k + 1 : ℕ) : ZMod p) ^ 2)⁻¹) * C ((k + 1 : ℕ) : ZMod p)) *
        (X ^ k * X) := by ring
    _ = _ := by rw [← C_mul, he, ← pow_succ]

private lemma deriv_one_form : (logarithm p 1).derivative =
    (1 - X : (ZMod p)[X]) ^ (p - 1) - X ^ (p - 1) := by
  rw [deriv_one]
  have hp : 0 < p := (p_prime (p := p)).pos
  have ht : p - 1 + 1 = p := by omega
  have hgeom := geom_sum_mul (X : (ZMod p)[X]) (p - 1)
  have hpow : (1 - X : (ZMod p)[X]) ^ p = 1 - X ^ p := by
    simpa only [one_pow] using (sub_pow_char (1 : (ZMod p)[X]) X (p := p))
  have hX : (X : (ZMod p)[X]) - 1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ by
    have hc := congrArg (fun Q : (ZMod p)[X] ↦ Q.coeff 1) h
    norm_num [coeff_one] at hc)
  apply mul_right_cancel₀ hX
  rw [hgeom, sub_mul, show (X : (ZMod p)[X]) - 1 = -(1 - X) by ring,
    mul_neg, ← pow_succ, ht, hpow]
  rw [show -(1 - (X : (ZMod p)[X])) = X - 1 by ring, mul_sub, ← pow_succ, ht]
  ring

private lemma deriv_zero_coeff {P : (ZMod p)[X]} (hd : P.derivative = 0) (n : ℕ)
    (hn : ¬p ∣ n) : P.coeff n = 0 := by
  have npos : 0 < n := Nat.pos_of_ne_zero fun h ↦ hn (h ▸ dvd_zero p)
  cases n with
  | zero => omega
  | succ n =>
    have hc := congrArg (fun Q : (ZMod p)[X] ↦ Q.coeff n) hd
    rw [coeff_derivative, coeff_zero] at hc
    exact (mul_eq_zero.mp hc).resolve_right fun h ↦ hn ((ZMod.natCast_eq_zero_iff (n + 1) p).mp (by simpa only [Nat.cast_succ] using h))

private lemma polynomial_zero {P : (ZMod p)[X]} (hd : P.derivative = 0)
    (hdeg : P.natDegree < 2 * p) (h0 : P.eval 0 = 0) (h1 : P.eval 1 = 0) : P = 0 := by
  have hzero : P.coeff 0 = 0 := (coeff_zero_eq_eval_zero P).trans h0
  have hpp : 0 < p := (p_prime (p := p)).pos
  have he : P = monomial p (P.coeff p) := by
    ext n
    by_cases hn : n = p
    · subst n
      simp
    rw [coeff_monomial, if_neg (Ne.symm hn)]
    by_cases hz : n = 0
    · simpa [hz] using hzero
    by_cases hbound : 2 * p ≤ n
    · exact coeff_eq_zero_of_natDegree_lt (hdeg.trans_le hbound)
    apply deriv_zero_coeff hd
    rintro ⟨j, rfl⟩
    have hj : j < 2 := by
      rw [mul_comm 2 p] at hbound
      exact Nat.lt_of_mul_lt_mul_left (lt_of_not_ge hbound)
    interval_cases j <;> simp_all
  have hcoef : P.coeff p = 0 := by
    rw [he, eval_monomial, one_pow, mul_one] at h1
    exact h1
  rw [he, hcoef, map_zero]

private lemma reflection (hp : 3 < p) : (logarithm p 1).comp (1 - X) = logarithm p 1 := by
  let G := logarithm p 1
  have hsym : G.derivative.comp (1 - X) = -G.derivative := by
    dsimp [G]
    rw [deriv_one_form]
    simp only [sub_comp, one_comp, X_comp, pow_comp]
    ring
  have hd : (G.comp (1 - X) - G).derivative = 0 := by
    rw [derivative_sub, derivative_comp_one_sub_X, hsym, neg_neg, sub_self]
  have hx : (1 - X : (ZMod p)[X]).natDegree ≤ 1 := by
    simpa using natDegree_sub_le (1 : (ZMod p)[X]) X
  have hcomp : (G.comp (1 - X)).natDegree ≤ p - 1 := by
    exact natDegree_comp_le.trans ((Nat.mul_le_mul (degree_le 1) hx).trans_eq (Nat.mul_one _))
  have hdeg : (G.comp (1 - X) - G).natDegree < p := by
    exact (natDegree_sub_le _ _).trans_lt ((max_le hcomp (degree_le 1)).trans_lt
      (Nat.sub_lt (p_prime (p := p)).pos (by decide)))
  have he : G.comp (1 - X) - G = C ((G.comp (1 - X) - G).coeff 0) := by
    ext n
    cases n with
    | zero => simp
    | succ n =>
      rw [coeff_C, if_neg (Nat.succ_ne_zero _)]
      by_cases hn : n + 1 < p
      · exact deriv_zero_coeff hd _ fun h ↦ (not_le_of_gt hn) (Nat.le_of_dvd (by omega) h)
      · exact coeff_eq_zero_of_natDegree_lt (hdeg.trans_le (le_of_not_gt hn))
  have he' : G.comp (1 - X) - G = C (G.eval 1) := by
    rw [he]
    congr 1
    simp [coeff_zero_eq_eval_zero, eval_comp, G, at_zero]
  have h1 := congrArg (fun P : (ZMod p)[X] ↦ P.eval 1) he'
  simp only [eval_sub, eval_comp, eval_X, eval_one, sub_self, eval_C] at h1
  have h0 : G.eval 0 = 0 := at_zero 1
  rw [h0, zero_sub] at h1
  have htwo : (2 : ZMod p) ≠ 0 := by
    exact cast_ne (p := p) (k := 1) (by omega)
  have hG : G.eval 1 = 0 := by
    have ht : (2 : ZMod p) * G.eval 1 = 0 := by linear_combination -h1
    exact (mul_eq_zero.mp ht).resolve_left htwo
  rw [hG, map_zero, sub_eq_zero] at he'
  exact he'


private lemma two_at_one (hp : 3 < p) : (logarithm p 2).eval 1 = 0 := by
  let : NeZero p := ⟨(p_prime (p := p)).ne_zero⟩
  have hc (i : Fin p) : ZMod.finEquiv p i = (i.val : ZMod p) := by
    have hv : (ZMod.finEquiv p i).val = i.val := by
      cases p with
      | zero => exact Fin.elim0 i
      | succ n => rfl
    rw [← hv, ZMod.natCast_zmod_val]
  have hs : (∑ a : ZMod p, (a ^ 2)⁻¹) = 0 := by
    simp_rw [← inv_pow]
    rw [show (∑ a : ZMod p, a⁻¹ ^ 2) = ∑ a : ZMod p, a ^ 2 from
      Equiv.sum_comp (Equiv.inv (ZMod p)) (· ^ (2 : ℕ))]
    apply FiniteField.sum_pow_lt_card_sub_one
    rw [ZMod.card]
    omega
  rw [← (ZMod.finEquiv p).toEquiv.sum_comp (fun a : ZMod p ↦ (a ^ 2)⁻¹)] at hs
  have hs' : (∑ i : Fin p, ((i.val : ZMod p) ^ 2)⁻¹) = 0 := by
    calc
      _ = ∑ i : Fin p, ((ZMod.finEquiv p i) ^ 2)⁻¹ := sum_congr rfl (fun i _ ↦ by rw [hc])
      _ = 0 := hs
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ((k : ZMod p) ^ 2)⁻¹)] at hs'
  have hsplit := sum_range_succ' (fun k : ℕ ↦ ((k : ZMod p) ^ 2)⁻¹) (p - 1)
  rw [Nat.sub_add_cancel (show 1 ≤ p by omega)] at hsplit
  simp only [logarithm, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
  rw [hsplit] at hs'
  simpa using hs'

private lemma one_at_one (hp : 3 < p) : (logarithm p 1).eval 1 = 0 := by
  have he := congrArg (fun P : (ZMod p)[X] ↦ P.eval 0) (reflection hp)
  simpa [eval_comp, at_zero] using he

private lemma two_at_neg_one (hp : 3 < p) : (logarithm p 2).eval (-1) = 0 := by
  let f (k : ℕ) : ZMod p := (((k + 1 : ℕ) : ZMod p) ^ 2)⁻¹ * (-1) ^ (k + 1)
  have hsum := sum_range_reflect f (p - 1)
  have hpodd := (p_prime (p := p)).odd_of_ne_two (by omega)
  have hneg (k : ℕ) (hk : k ∈ range (p - 1)) : f (p - 1 - 1 - k) = -f k := by
    have hk' := mem_range.mp hk
    have hindex : p - 1 - 1 - k + 1 = p - (k + 1) := by omega
    have hmod : ((p - (k + 1) : ℕ) : ZMod p) = -((k + 1 : ℕ) : ZMod p) := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
    have hpow : (-1 : ZMod p) ^ (p - (k + 1)) = -((-1 : ZMod p) ^ (k + 1)) := by
      apply mul_right_cancel₀ (pow_ne_zero (k + 1) (neg_ne_zero.mpr one_ne_zero))
      rw [← pow_add, Nat.sub_add_cancel (by omega), hpodd.neg_one_pow, neg_mul, ← pow_add]
      rw [show k + 1 + (k + 1) = 2 * (k + 1) by omega, pow_mul]
      norm_num
    simp only [f, hindex, hmod, neg_sq, hpow, mul_neg]
  have hsum' : (∑ k ∈ range (p - 1), f (p - 1 - 1 - k)) =
      -(∑ k ∈ range (p - 1), f k) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl hneg
  rw [hsum'] at hsum
  have htwo : (2 : ZMod p) ≠ 0 := cast_ne (p := p) (k := 1) (by omega)
  have hz : (2 : ZMod p) * (∑ k ∈ range (p - 1), f k) = 0 := by linear_combination -hsum
  simpa only [logarithm, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X] using
    (mul_eq_zero.mp hz).resolve_left htwo

private lemma identity (hp : 3 < p) :
    logarithm p 1 ^ 2 + 2 * X ^ p * logarithm p 2 +
      2 * (1 - X ^ p) * (logarithm p 2).comp (1 - X) = 0 := by
  let G := logarithm p 1
  let J := logarithm p 2
  change G ^ 2 + 2 * X ^ p * J + 2 * (1 - X ^ p) * J.comp (1 - X) = 0
  apply polynomial_zero
  · have hchar : (p : (ZMod p)[X]) = 0 := CharP.cast_eq_zero _ _
    have hDp : (X ^ p : (ZMod p)[X]).derivative = 0 := by
      rw [derivative_X_pow, C_eq_natCast, hchar, zero_mul]
    have ht : p - 1 + 1 = p := by omega
    have hpow : (1 - X : (ZMod p)[X]) ^ p = 1 - X ^ p := by
      simpa only [one_pow] using (sub_pow_char (1 : (ZMod p)[X]) X (p := p))
    have hG : G.derivative = (1 - X) ^ (p - 1) - X ^ (p - 1) := deriv_one_form
    have hJ : X * J.derivative = G := deriv_two
    have hJc := congrArg (fun P : (ZMod p)[X] ↦ P.comp (1 - X)) hJ
    simp only [mul_comp, X_comp] at hJc
    rw [show G.comp (1 - X) = G from reflection hp] at hJc
    have hleft : X ^ p * J.derivative = X ^ (p - 1) * G := by
      rw [show (X : (ZMod p)[X]) ^ p = X ^ (p - 1) * X by rw [← pow_succ, ht], mul_assoc, hJ]
    have hright : (1 - X ^ p) * J.derivative.comp (1 - X) = (1 - X) ^ (p - 1) * G := by
      rw [← hpow, show (1 - X : (ZMod p)[X]) ^ p = (1 - X) ^ (p - 1) * (1 - X) by
        rw [← pow_succ, ht], mul_assoc, hJc]
    simp only [derivative_add, derivative_mul, derivative_ofNat, derivative_pow_succ,
      derivative_sub, derivative_comp_one_sub_X, hDp, derivative_one, sub_self,
      zero_mul, mul_zero, zero_add, hG]
    rw [show (2 : (ZMod p)[X]) * X ^ p * J.derivative = 2 * (X ^ p * J.derivative) by ring,
      hleft,
      show (2 : (ZMod p)[X]) * (1 - X ^ p) * (-J.derivative.comp (1 - X)) =
        -(2 * ((1 - X ^ p) * J.derivative.comp (1 - X))) by ring,
      hright]
    simp only [Nat.cast_one, pow_one, one_add_one_eq_two]
    rw [show C (2 : ZMod p) = (2 : (ZMod p)[X]) from C_eq_natCast 2]
    ring
  · have hX : (X ^ p : (ZMod p)[X]).natDegree = p := natDegree_X_pow _
    have h2 : (2 : (ZMod p)[X]).natDegree = 0 := by norm_num
    have hXc : (1 - X : (ZMod p)[X]).natDegree ≤ 1 := by
      simpa using natDegree_sub_le (1 : (ZMod p)[X]) X
    have hXpc : (1 - X ^ p : (ZMod p)[X]).natDegree ≤ p := by
      simpa [hX] using natDegree_sub_le (1 : (ZMod p)[X]) (X ^ p)
    have hdG : (G ^ 2).natDegree ≤ 2 * (p - 1) :=
      natDegree_pow_le.trans (Nat.mul_le_mul_left _ (degree_le 1))
    have hdJ : (2 * X ^ p * J).natDegree ≤ p + (p - 1) :=
      natDegree_mul_le.trans (Nat.add_le_add
        (natDegree_mul_le.trans_eq (by rw [h2, hX, zero_add])) (degree_le 2))
    have hdJc : (2 * (1 - X ^ p) * J.comp (1 - X)).natDegree ≤ p + (p - 1) := by
      exact natDegree_mul_le.trans (Nat.add_le_add
        (natDegree_mul_le.trans (by simpa only [h2, zero_add] using hXpc))
        (natDegree_comp_le.trans ((Nat.mul_le_mul (degree_le 2) hXc).trans_eq (Nat.mul_one _))))
    exact (natDegree_add_le _ _).trans_lt
      (max_lt ((natDegree_add_le _ _).trans_lt (max_lt (hdG.trans_lt (by omega)) (hdJ.trans_lt (by omega))))
        (hdJc.trans_lt (by omega)))
  · have hp0 : p ≠ 0 := by omega
    simp [G, J, eval_comp, at_zero, two_at_one hp, zero_pow hp0]
  · simp [G, J, eval_comp, one_at_one hp, two_at_one hp]

/-- The weighted inverse-square congruence in terms of the first weighted harmonic sum. -/
theorem weighted_square (hp : 3 < p) :
    ((∑ k ∈ range (p - 1), (2 : ZMod p) ^ (k + 1) / (k + 1 : ℕ)) / 2) ^ 2 =
      -(∑ k ∈ range (p - 1), (2 : ZMod p) ^ (k + 1) / ((k + 1 : ℕ) : ZMod p) ^ 2) := by
  have h := congrArg (fun P : (ZMod p)[X] ↦ P.eval 2) (identity hp)
  simp only [eval_add, eval_mul, eval_pow, eval_ofNat, eval_X, eval_sub, eval_one,
    eval_comp, eval_zero] at h
  rw [show (1 : ZMod p) - 2 = -1 by ring, two_at_neg_one hp,
    mul_zero, add_zero, ZMod.pow_card] at h
  have htwo : (2 : ZMod p) ≠ 0 := cast_ne (p := p) (k := 1) (by omega)
  have he : ((logarithm p 1).eval 2 / 2) ^ 2 = -(logarithm p 2).eval 2 := by
    field_simp
    linear_combination h
  simpa only [logarithm, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
    pow_one, div_eq_mul_inv, mul_comm] using he


private lemma alternating_choose (k : ℕ) (hk : k ≤ p - 1) :
    ((p - 1).choose k : ZMod p) = (-1 : ZMod p) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt : k < p - 1 := by omega
    have hcast : ((p - 1 - k : ℕ) : ZMod p) = -((k + 1 : ℕ) : ZMod p) := by
      rw [show p - 1 - k = p - (k + 1) by omega, Nat.cast_sub (by omega),
        ZMod.natCast_self, zero_sub]
    have h := congrArg (fun n : ℕ ↦ (n : ZMod p)) (Nat.choose_succ_right_eq (p - 1) k)
    simp only [Nat.cast_mul] at h
    rw [hcast, ih hlt.le] at h
    apply mul_right_cancel₀ (cast_ne hlt)
    rw [h, pow_succ]
    ring

private lemma choose_divisor (k : ℕ) (hk : k < p - 1) :
    ((p.choose (k + 1) / p : ℕ) : ZMod p) = (-1 : ZMod p) ^ k / (k + 1 : ℕ) := by
  have hp := p_prime (p := p)
  have ht : p - 1 + 1 = p := by omega
  have hd : p ∣ p.choose (k + 1) := hp.dvd_choose_self (by omega) (by omega)
  have hprod : p * (p.choose (k + 1) / p) = p.choose (k + 1) :=
    Nat.mul_div_cancel' hd
  have h := Nat.add_one_mul_choose_eq (p - 1) k
  rw [ht, ← hprod, mul_assoc] at h
  have hcancel := Nat.mul_left_cancel hp.pos h
  have hcast := congrArg (fun n : ℕ ↦ (n : ZMod p)) hcancel
  simp only [Nat.cast_mul] at hcast
  apply (eq_div_iff (cast_ne hk)).mpr
  rw [← hcast, alternating_choose k hk.le]

private lemma first_weighted (hp : 3 < p) :
    (logarithm p 1).eval 2 = -2 * (((2 ^ (p - 1) - 1) / p : ℕ) : ZMod p) := by
  have hp' := p_prime (p := p)
  have ht : p - 1 + 1 = p := by omega
  have hhead := sum_range_succ' (fun k ↦ p.choose k) (p - 1)
  rw [ht, Nat.choose_zero_right] at hhead
  have htally := Nat.sum_range_choose p
  rw [sum_range_succ, hhead, Nat.choose_self] at htally
  have hpower : (2 : ℕ) ^ p = 2 * 2 ^ (p - 1) := by
    calc
      _ = 2 ^ (p - 1 + 1) := by rw [ht]
      _ = _ := by rw [pow_succ, mul_comm]
  have hsum : p * (∑ k ∈ range (p - 1), p.choose (k + 1) / p) =
      2 * (2 ^ (p - 1) - 1) := by
    rw [mul_sum]
    have he : (∑ k ∈ range (p - 1), p * (p.choose (k + 1) / p)) =
        ∑ k ∈ range (p - 1), p.choose (k + 1) := by
      exact sum_congr rfl (fun k hk ↦ Nat.mul_div_cancel'
        (hp'.dvd_choose_self (by omega) (by have := mem_range.mp hk; omega)))
    rw [he, Nat.mul_sub_left_distrib, mul_one]
    omega
  have hdiv : p ∣ 2 ^ (p - 1) - 1 := by
    have hprod : p ∣ 2 * (2 ^ (p - 1) - 1) := ⟨_, hsum.symm⟩
    exact (hp'.dvd_mul.mp hprod).resolve_left (fun h ↦
      (not_le_of_gt (show 2 < p by omega)) (Nat.le_of_dvd (by decide) h))
  have hnat : (∑ k ∈ range (p - 1), p.choose (k + 1) / p) =
      2 * ((2 ^ (p - 1) - 1) / p) := by
    apply Nat.mul_left_cancel hp'.pos
    rw [hsum, ← mul_left_comm, Nat.mul_div_cancel' hdiv]
  have hcast := congrArg (fun n : ℕ ↦ (n : ZMod p)) hnat
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat] at hcast
  have he : (logarithm p 1).eval (-1) =
      -(∑ k ∈ range (p - 1), ((p.choose (k + 1) / p : ℕ) : ZMod p)) := by
    simp only [logarithm, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, ← sum_neg_distrib]
    apply sum_congr rfl
    intro k hk
    simp only [pow_one]
    rw [choose_divisor k (mem_range.mp hk), pow_succ, div_eq_mul_inv]
    ring
  have hreflect := congrArg (fun P : (ZMod p)[X] ↦ P.eval 2) (reflection hp)
  simp only [eval_comp, eval_sub, eval_one, eval_X] at hreflect
  rw [show (1 : ZMod p) - 2 = -1 by ring, he, hcast] at hreflect
  linear_combination -hreflect

/-- Skula's congruence, proved by Granville, for the square of the base-two Fermat quotient. -/
theorem skula_granville (hp : 3 < p) :
    ((((2 ^ (p - 1) - 1) / p : ℕ) : ZMod p)) ^ 2 =
      -(∑ k ∈ range (p - 1), (2 : ZMod p) ^ (k + 1) / ((k + 1 : ℕ) : ZMod p) ^ 2) := by
  have htw : (2 : ZMod p) ≠ 0 := cast_ne (p := p) (k := 1) (by omega)
  have h := weighted_square hp
  have hfirst : (∑ k ∈ range (p - 1), (2 : ZMod p) ^ (k + 1) / (k + 1 : ℕ)) =
      -2 * (((2 ^ (p - 1) - 1) / p : ℕ) : ZMod p) := by
    simpa only [logarithm, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
      pow_one, div_eq_mul_inv, mul_comm] using first_weighted hp
  rw [hfirst, neg_mul, neg_div, mul_comm (2 : ZMod p), mul_div_cancel_right₀ _ htw, neg_sq] at h
  exact h

end A108866Granville


namespace A108866Cubic

open Finset

private def High (p : ℕ) (k : ℤ) (q : ℚ) : Prop := q = 0 ∨ k ≤ padicValRat p q

theorem highZero (p : ℕ) (k : ℤ) : High p k 0 := Or.inl rfl

theorem highMono {p : ℕ} {a b : ℤ} {x : ℚ} (h : High p b x) (hab : a ≤ b) : High p a x :=
  h.imp id (fun hx => hab.trans hx)

theorem highNat (p n : ℕ) : High p 0 (n : ℚ) := Or.inr (zero_le_padicValRat_of_nat n)

theorem highPrime {p : ℕ} [Fact p.Prime] : High p 1 (p : ℚ) := by
  right
  rw [padicValRat.self (Fact.out : p.Prime).one_lt]

theorem highInv {p n : ℕ} [Fact p.Prime] (h : ¬ p ∣ n) : High p 0 (n : ℚ)⁻¹ := by
  right
  rw [padicValRat.inv, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd h]
  norm_num

theorem highNeg {p : ℕ} {k : ℤ} {x : ℚ} (h : High p k x) : High p k (-x) := by
  rcases h with h | h
  · exact Or.inl (by simp [h])
  · exact Or.inr (by simpa only [padicValRat.neg] using h)

theorem highAdd {p : ℕ} [Fact p.Prime] {k : ℤ} {x y : ℚ}
    (hx : High p k x) (hy : High p k y) : High p k (x + y) := by
  rcases hx with rfl | hx
  · simpa using hy
  rcases hy with rfl | hy
  · rw [add_zero]
    exact Or.inr hx
  by_cases h : x+y = 0
  · exact Or.inl h
  exact Or.inr ((le_min hx hy).trans (padicValRat.min_le_padicValRat_add h))

theorem highSub {p : ℕ} [Fact p.Prime] {k : ℤ} {x y : ℚ}
    (hx : High p k x) (hy : High p k y) : High p k (x-y) := by
  rw [sub_eq_add_neg]
  exact highAdd hx (highNeg hy)

theorem highMul {p : ℕ} [Fact p.Prime] {a b : ℤ} {x y : ℚ}
    (hx : High p a x) (hy : High p b y) : High p (a+b) (x*y) := by
  by_cases hn : x*y=0
  · exact Or.inl hn
  have hx0 := left_ne_zero_of_mul hn
  have hy0 := right_ne_zero_of_mul hn
  rw [High, or_iff_right hx0] at hx
  rw [High, or_iff_right hy0] at hy
  exact Or.inr (by rw [padicValRat.mul hx0 hy0]; omega)

theorem highMulLeft {p : ℕ} [Fact p.Prime] {b : ℤ} {x y : ℚ}
    (hx : High p 0 x) (hy : High p b y) : High p b (x*y) := by
  simpa only [zero_add] using highMul hx hy

theorem highMulRight {p : ℕ} [Fact p.Prime] {b : ℤ} {x y : ℚ}
    (hx : High p b x) (hy : High p 0 y) : High p b (x*y) := by
  simpa only [add_zero] using highMul hx hy

theorem highPow {p : ℕ} [Fact p.Prime] {x : ℚ} (hx : High p 1 x) (n : ℕ) :
    High p n (x^n) := by
  induction n with
  | zero => simpa using highNat p 1
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    exact highMul ih hx

theorem highSum {p : ℕ} [Fact p.Prime] {k : ℤ} {ι : Type*} (s : Finset ι)
    (f : ι → ℚ) (hf : ∀ i ∈ s, High p k (f i)) : High p k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using highZero p k
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact highAdd (hf a (mem_insert_self a s)) (ih (fun i hi => hf i (mem_insert_of_mem hi)))

theorem val_eq_of_small_error {p : ℕ} [Fact p.Prime] {x y : ℚ} {b : ℤ}
    (hx : x ≠ 0) (hv : padicValRat p x < b) (hy : High p b (y-x)) :
    y ≠ 0 ∧ padicValRat p y = padicValRat p x := by
  by_cases hdiff : y-x=0
  · have hyx : y = x := sub_eq_zero.mp hdiff
    exact ⟨by simpa only [hyx] using hx, by rw [hyx]⟩
  have hy := hy.resolve_left hdiff
  have ltval : padicValRat p x < padicValRat p (y-x) := hv.trans_le hy
  have hny : y ≠ 0 := by
    intro h0
    subst y
    simp at ltval
  have hh : x + (y-x) ≠ 0 := by simpa using hny
  exact ⟨hny, by simpa using padicValRat.add_eq_of_lt hh hx hdiff ltval⟩

private theorem valNat_lt_index {p k : ℕ} [hp : Fact p.Prime] (hp4 : 4 < p) (hk : 3 ≤ k) :
    padicValNat p k + 3 ≤ k := by
  by_cases h : p < k
  · have hh := padicValNat_add_le_self h
    omega
  by_cases e : k = p
  · subst k
    rw [padicValNat_self]
    omega
  · have hh : ¬ p ∣ k := fun hd => (Nat.le_of_dvd (by omega) hd).not_gt (by omega)
    rwa [padicValNat.eq_zero_of_not_dvd hh, zero_add]

private theorem divided_coeff {n i : ℕ} (hn : 0 < n) :
    ((n.choose (i+1) : ℕ) : ℚ) / (n : ℚ) =
      (((n-1).choose i : ℕ) : ℚ) / ((i+1 : ℕ) : ℚ) := by
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  have ht := Nat.add_one_mul_choose_eq (n-1) i
  rw [Nat.sub_add_cancel hn] at ht
  exact_mod_cast ht.symm.trans (Nat.mul_comm _ _)

private theorem divided_expand (t : ℚ) {n : ℕ} (hn : 0 < n) :
    ((1+t)^n - 1) / (n : ℚ) =
      ∑ i ∈ range n, t^(i+1) * (((n-1).choose i : ℕ) : ℚ) / ((i+1 : ℕ) : ℚ) := by
  rw [add_comm 1 t, add_pow]
  simp only [one_pow, mul_one]
  rw [sum_range_succ', pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, add_sub_cancel_right,
    sum_div]
  apply sum_congr rfl
  intro i _
  rw [mul_div_assoc, divided_coeff hn, mul_div_assoc]

/-- Quadratic approximation modulo p³, with division by the exponent already accounted for. -/
theorem divided_binomial_cubic {p n : ℕ} [Fact p.Prime] (hp4 : 4 < p)
    (hn : 0 < n) {t : ℚ} (ht : High p 1 t) :
    High p 3 ((((1+t)^n - 1) / (n : ℚ)) - (t + ((n : ℚ)-1)*t^2/2)) := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => simp [High]
    | succ n =>
      rw [divided_expand t (by omega), sum_range_succ', sum_range_succ']
      let rest := ∑ i ∈ range n, t ^ (i + 1 + 1 + 1) *
        (↑((n + 1).choose (i + 1 + 1)) : ℚ) / ((i : ℚ) + 1 + 1 + 1)
      have hrest : High p 3 rest := by
        apply highSum
        intro i hi
        have hindex : 3 ≤ i+1+1+1 := by omega
        have hval := valNat_lt_index (p := p) hp4 hindex
        have hpow := highPow ht (i+1+1+1)
        have hcoeff := highNat p ((n+1).choose (i+1+1))
        have hdiv : High p (-(padicValNat p (i+1+1+1) : ℤ))
            (((i+1+1+1 : ℕ) : ℚ)⁻¹) := by
          right
          rw [padicValRat.inv, padicValRat.of_nat]
        have term := highMono (highMul (highMulRight hpow hcoeff) hdiv) (show (3 : ℤ) ≤ _ by omega)
        simpa only [div_eq_mul_inv, Nat.cast_add, Nat.cast_one] using term
      convert hrest using 1
      simp only [rest, zero_add, pow_one, Nat.choose_zero_right, Nat.choose_one_right,
        Nat.cast_succ, Nat.succ_sub_one, Nat.cast_zero, div_one, mul_one]
      ring

end A108866Cubic

namespace A108866Cubic

open Finset OeisA108866
open scoped Padic
noncomputable section

private def fermatQuotient (p : ℕ) : ℕ := (2 ^ (p-1) - 1) / p

private abbrev weighted (k : ℕ) : ℚ := (2 : ℚ)^k / (k : ℚ)

private def weightedSquares (p : ℕ) : ℚ :=
  ∑ b ∈ range (p-1), (2 : ℚ)^(b+1) / ((b+1 : ℕ) : ℚ)^2

private theorem dvd_fermat {p : ℕ} [hp : Fact p.Prime] (h : 2 < p) :
    p ∣ (2 ^ (p-1) - 1 : ℕ) := by
  have hn : ¬ p ∣ 2 := fun hh => (Nat.le_of_dvd (by decide) hh).not_gt h
  have hc : IsCoprime (2 : ℤ) (p : ℤ) := by
    change IsCoprime ((2 : ℕ) : ℤ) (p : ℤ)
    exact Nat.isCoprime_iff_coprime.mpr (hp.out.coprime_iff_not_dvd.mpr hn).symm
  apply Int.natCast_dvd_natCast.mp
  have hpow : 0 < (2 : ℕ)^(p-1) := by positivity
  rw [Nat.cast_sub hpow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  exact Int.prime_dvd_pow_sub_one hp.out hc

theorem fermat_split {p : ℕ} [hp : Fact p.Prime] (h : 2 < p) :
    (2 : ℚ)^p = 2 * (1+(p : ℚ)*(fermatQuotient p : ℚ)) := by
  have hNat : p * fermatQuotient p = 2^(p-1)-1 := Nat.mul_div_cancel' (dvd_fermat h)
  have hQ : (p : ℚ)*(fermatQuotient p : ℚ) = (2 : ℚ)^(p-1)-1 := by
    have hpow : 0 < (2 : ℕ)^(p-1) := by positivity
    simpa only [Nat.cast_mul, Nat.cast_sub hpow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      using congrArg (fun n : ℕ => (n : ℚ)) hNat
  rw [hQ]
  conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ p by omega), pow_add]
  rw [pow_one]
  ring

private theorem high_of_num_dvd {p k : ℕ} [hp : Fact p.Prime] {q : ℚ}
    (hk : 0 < k) (h : (p : ℤ)^k ∣ q.num) : High p k q := by
  rcases (padicValInt_dvd_iff (p := p) k _).mp h with h0 | hv
  · exact Or.inl (Rat.num_eq_zero.mp h0)
  have hd : p ∣ q.num.natAbs := by
    apply Int.natCast_dvd_natCast.mp
    exact Int.dvd_natAbs.mpr ((dvd_pow_self _ hk.ne').trans h)
  have hup := padicValNat.eq_zero_of_not_dvd (p := p)
    (fun h' => hp.out.not_dvd_one (q.reduced ▸ Nat.dvd_gcd hd h'))
  right
  rw [padicValRat_def, hup, Nat.cast_zero, sub_zero]
  exact_mod_cast hv

private theorem base_high_two {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    High p 2 (ratExpression p) :=
  high_of_num_dvd (by norm_num) (Int.modEq_zero_iff_dvd.mp
    (OMA.R_OeisA108866_conjecture_R1.prime_congruence hp))

private theorem high_of_integral_reduction_zero {p : ℕ} [hp : Fact p.Prime] {x : ℚ}
    {a : ℤ_[p]} (ha : (a : ℚ_[p]) = (x : ℚ_[p])) (h : PadicInt.toZMod a = 0) :
    High p 1 x := by
  have hmem : a ∈ Ideal.span {(p : ℤ_[p])} := by
    rw [← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker]
    exact h
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
  have hc' := congrArg (fun u : ℤ_[p] => (u : ℚ_[p])) hc
  simp only [PadicInt.coe_mul, PadicInt.coe_natCast] at hc'
  have he : (x : ℚ_[p]) = (p : ℚ_[p]) * (c : ℚ_[p]) := ha.symm.trans hc'
  by_cases hx : x = 0
  · exact Or.inl hx
  have hcp : (c : ℚ_[p]) ≠ 0 := by
    intro e
    rw [e, mul_zero, Rat.cast_eq_zero] at he
    exact hx he
  have hpp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  right
  rw [← Padic.valuation_ratCast, he, Padic.valuation_mul hpp hcp, Padic.valuation_p]
  have hcn := PadicInt.valuation_coe_nonneg (x := c)
  omega

private def liftQuotient {p : ℕ} [hp : Fact p.Prime]
    (a b : ℕ) (hb : ¬ p ∣ b) : ℤ_[p] :=
  ⟨(a : ℚ_[p]) / (b : ℚ_[p]), by
    rw [norm_div, Padic.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr hb), div_one]
    simpa only [Rat.cast_natCast] using
      Padic.norm_rat_le_one (p := p) (q := (a : ℚ)) (by simp [hp.out.not_dvd_one])⟩

private theorem lift_reduction {p : ℕ} [hp : Fact p.Prime] (a b : ℕ) (hb : ¬ p ∣ b) :
    PadicInt.toZMod (liftQuotient a b hb) = (a : ZMod p) / (b : ZMod p) := by
  have hprod : liftQuotient a b hb * (b : ℤ_[p]) = (a : ℤ_[p]) := by
    apply Subtype.ext
    change (a : ℚ_[p]) / (b : ℚ_[p]) * (b : ℚ_[p]) = a
    exact div_mul_cancel₀ _ (by exact_mod_cast (show b ≠ 0 from fun h => hb (by simp [h])))
  have he := congrArg (PadicInt.toZMod (p:=p)) hprod
  rw [map_mul, map_natCast, map_natCast] at he
  exact (eq_div_iff (fun h => hb ((ZMod.natCast_eq_zero_iff b p).mp h))).mpr he

private theorem quadratic_coefficient_high {p : ℕ} [hp : Fact p.Prime] (h : 3 < p) :
    High p 1 (((fermatQuotient p : ℕ) : ℚ)^2 + weightedSquares p) := by
  classical
  let s := range (p-1)
  have hden (i : ℕ) (hi : i ∈ s) : ¬ p ∣ (i+1)^2 := by
    intro e
    exact (Nat.le_of_dvd (by omega) (hp.out.dvd_of_dvd_pow e)).not_gt
      (by have := mem_range.mp hi; omega)
  let W (i : ℕ) : ℤ_[p] :=
    if hi : i ∈ s then liftQuotient (2^(i+1)) ((i+1)^2) (hden i hi) else 0
  have hw (i : ℕ) (hi : i ∈ s) :
      PadicInt.toZMod (W i) = (2 : ZMod p)^(i+1) / ((i+1 : ℕ) : ZMod p)^2 := by
    simp only [W, dif_pos hi, lift_reduction, Nat.cast_pow, Nat.cast_ofNat]
  let z : ℤ_[p] := (fermatQuotient p : ℤ_[p])^2 + ∑ i ∈ s, W i
  apply high_of_integral_reduction_zero (a := z)
  · simp only [z, weightedSquares, PadicInt.coe_add, PadicInt.coe_pow, PadicInt.coe_natCast,
      PadicInt.coe_sum, Rat.cast_add, Rat.cast_pow, Rat.cast_natCast, Rat.cast_sum]
    congr 1
    apply sum_congr rfl
    intro i hi
    dsimp only [W]
    rw [dif_pos hi]
    simp only [liftQuotient, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast,
      Rat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]
  · simp only [z, map_add, map_pow, map_natCast, map_sum]
    rw [sum_congr rfl hw]
    exact add_eq_zero_iff_eq_neg.mpr (A108866Granville.skula_granville h)

private theorem linear_binomial {p : ℕ} [Fact p.Prime] {t : ℚ} (ht : High p 1 t)
    (n : ℕ) : High p 2 ((1+t)^n-1-(n : ℚ)*t) := by
  induction n with
  | zero => simp [High]
  | succ n ih =>
    have he : (1+t)^(n+1)-1-((n+1 : ℕ) : ℚ)*t =
        ((1+t)^n-1-(n : ℚ)*t)*(1+t)+(n : ℚ)*t^2 := by
      rw [pow_succ, Nat.cast_succ]
      ring
    rw [he]
    have hunit : High p 0 (1+t) := highAdd (highNat p 1) (highMono ht (by norm_num))
    exact highAdd (highMulRight ih hunit) (highMulLeft (highNat p n) (highPow ht 2))

private theorem unit_block_approx {p j b : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p)
    (hb : 0 < b) (hbp : b < p) :
    High p 2 (weighted (p*j+b) - (2 : ℚ)^j *
      (weighted b * (1+(p : ℚ)*(j : ℚ)*((fermatQuotient p : ℚ)-(b : ℚ)⁻¹)))) := by
  let Q : ℚ := fermatQuotient p
  let u : ℚ := (p : ℚ)*Q
  let B : ℚ := b
  let D : ℚ := (p*j+b : ℕ)
  have hd : ¬p ∣ b := fun e => (Nat.le_of_dvd hb e).not_gt hbp
  have hd' : ¬p ∣ p*j+b := by
    intro e
    exact hd ((Nat.dvd_add_iff_right (dvd_mul_right p j)).mpr e)
  have hBp : B ≠ 0 := by dsimp [B]; positivity
  have hDp : D ≠ 0 := by dsimp [D]; positivity
  have hT : High p 1 u := by
    exact highMulRight (highPrime (p:=p)) (highNat p (fermatQuotient p))
  have hp1 : (2 : ℚ)^p = 2*(1+u) := fermat_split hp2
  have he :
      weighted (p*j+b) - (2 : ℚ)^j *
        (weighted b * (1+(p : ℚ)*(j : ℚ)*(Q-B⁻¹))) =
      (2 : ℚ)^(j+b) * (D⁻¹ *
        (((1+u)^j-1-(j : ℚ)*u) +
          ((p : ℚ)^2 * ((j : ℚ)^2 * (B⁻¹ ^ 2 - Q*B⁻¹))))) := by
    have hD : D = (p : ℚ)*(j : ℚ)+B := by simp [D, B]
    have hlocal : (1+u)^j / D - (1/B)*(1+(p : ℚ)*(j : ℚ)*(Q-B⁻¹)) =
        D⁻¹ * (((1+u)^j-1-(j : ℚ)*u) +
          ((p : ℚ)^2 * ((j : ℚ)^2 * (B⁻¹ ^ 2 - Q*B⁻¹)))) := by
      rw [hD] at hDp ⊢
      dsimp only [u]
      field_simp [hBp, hDp]
      ring
    rw [← hlocal]
    unfold weighted
    rw [pow_add (2 : ℚ) (p*j) b, pow_mul, hp1, mul_pow, pow_add (2 : ℚ) j b]
    change (2 : ℚ)^j * (1+u)^j * (2 : ℚ)^b / D -
      (2 : ℚ)^j * ((2 : ℚ)^b / B * (1+(p : ℚ)*(j : ℚ)*(Q-B⁻¹))) = _
    ring
  rw [he]
  have hB : High p 0 B⁻¹ := highInv hd
  have hD : High p 0 D⁻¹ := highInv hd'
  have hJ : High p 0 ((j : ℚ)^2 * (B⁻¹ ^ 2 - Q*B⁻¹)) := by
    rw [pow_two (j : ℚ), pow_two B⁻¹]
    exact highMulLeft (highMulLeft (highNat p j) (highNat p j))
      (highSub (highMulLeft hB hB) (highMulLeft (highNat p _) hB))
  have hsum : High p 2 (((1+u)^j-1-(j : ℚ)*u) +
          ((p : ℚ)^2 * ((j : ℚ)^2 * (B⁻¹ ^ 2 - Q*B⁻¹)))) :=
    highAdd (linear_binomial hT j) (highMulRight (highPow (highPrime (p:=p)) 2) hJ)
  have h2 : High p 0 ((2 : ℚ)^(j+b)) := by simpa using highNat p (2^(j+b))
  exact highMulLeft h2 (highMulLeft hD hsum)

private theorem multiple_block_approx {p j : ℕ} [hp : Fact p.Prime] (hp4 : 4 < p) :
    let Q : ℚ := fermatQuotient p
    High p 3 (
      ((2 : ℚ)^(p*(j+1)) - (2 : ℚ)^(j+1))/((j+1 : ℕ) : ℚ) -
        (2 : ℚ)^(j+1)*((p : ℚ)*Q + (j : ℚ)*((p : ℚ)*Q)^2/2)) := by
  intro Q
  let t := (p : ℚ)*Q
  have ht : High p 1 t := highMulRight (highPrime (p:=p)) (highNat p _)
  have hp1 : (2 : ℚ)^p = 2*(1+t) := fermat_split (by omega)
  have he :
      ((2 : ℚ)^(p*(j+1)) - (2 : ℚ)^(j+1))/((j+1 : ℕ) : ℚ) -
        (2 : ℚ)^(j+1)*(t + (j : ℚ)*t^2/2) =
      (2 : ℚ)^(j+1)*((((1+t)^(j+1)-1)/((j+1 : ℕ) : ℚ)) -
        (t + (((j+1 : ℕ) : ℚ)-1)*t^2/2)) := by
    rw [pow_mul, hp1, mul_pow, Nat.cast_succ]
    ring
  rw [he]
  exact highMulLeft (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using highNat p (2^(j+1)))
    (divided_binomial_cubic hp4 (by omega) ht)

private def firstWeighted (p : ℕ) : ℚ :=
  ∑ b ∈ range (p-1), weighted (b+1)

private theorem unit_sum_approx {p j : ℕ} [Fact p.Prime] (hp2 : 2 < p) :
    let Q : ℚ := fermatQuotient p
    High p 2 ((∑ b ∈ range (p-1), weighted (p*j+(b+1))) -
      (2 : ℚ)^j * (firstWeighted p + (p : ℚ)*(j : ℚ)*(Q * firstWeighted p - weightedSquares p))) := by
  intro Q
  let f (b : ℕ) := weighted (p*j+(b+1))
  let a (b : ℕ) : ℚ := (2 : ℚ)^j * (weighted (b+1) *
    (1+(p : ℚ)*(j : ℚ)*(Q-((b+1 : ℕ) : ℚ)⁻¹)))
  have hs := highSum (range (p-1)) (fun b => f b-a b) (fun b hb =>
    unit_block_approx hp2 (by omega) (by have := mem_range.mp hb; omega))
  rw [sum_sub_distrib] at hs
  change High p 2 ((∑ b ∈ range (p-1), f b) - _)
  have he : (∑ b ∈ range (p-1), a b) =
      (2 : ℚ)^j * (firstWeighted p + (p : ℚ)*(j : ℚ)*(Q * firstWeighted p - weightedSquares p)) := by
    calc
      _ = ∑ b ∈ range (p-1), (2 : ℚ)^j * (weighted (b+1) +
          (p : ℚ)*(j : ℚ)*(Q * weighted (b+1) -
            (2 : ℚ)^(b+1) / ((b+1 : ℕ) : ℚ)^2)) := by
        apply sum_congr rfl
        intro b _
        unfold a weighted
        simp only [div_eq_mul_inv]
        ring
      _ = _ := by
        rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_sub_distrib, ← mul_sum]
        rfl
  rwa [he] at hs

private theorem base_identity {p : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p) :
    ratExpression p = firstWeighted p + 2 * (fermatQuotient p : ℚ) := by
  have h := sum_range_succ (fun i => weighted (i+1)) (p-1)
  rw [Nat.sub_add_cancel (show 1 ≤ p by omega)] at h
  unfold ratExpression
  rw [if_pos hp.out.pos]
  simp only [← Nat.cast_one (R := ℚ), ← Nat.cast_add]
  change (-2 : ℚ) / (p : ℚ) + ∑ i ∈ range p, weighted (i+1) = _
  rw [h]
  unfold firstWeighted
  simp only [weighted] at *
  rw [fermat_split hp2]
  have hpq : (p : ℚ) ≠ 0 := by positivity
  field_simp
  ring

private theorem one_block_high {p j : ℕ} [Fact p.Prime] (hp4 : 4 < p) :
    High p 3 ((p : ℚ)*(∑ b ∈ range (p-1), weighted (p*j+(b+1))) +
      ((2 : ℚ)^(p*(j+1)) - (2 : ℚ)^(j+1)) / ((j+1 : ℕ) : ℚ)) := by
  let Q : ℚ := fermatQuotient p
  let t := (p : ℚ)*Q
  let T := (p : ℚ)*(j : ℚ)
  let S := ∑ b ∈ range (p-1), weighted (p*j+(b+1))
  let M := ((2 : ℚ)^(p*(j+1)) - (2 : ℚ)^(j+1))/((j+1 : ℕ) : ℚ)
  have hp1 := highPrime (p:=p)
  have hA : High p 3 ((p : ℚ)*(S - (2 : ℚ)^j *
      (firstWeighted p + T*(Q*firstWeighted p - weightedSquares p)))) := by
    exact highMul hp1 (unit_sum_approx (by omega : 2 < p))
  have hB : High p 3 (M - (2 : ℚ)^(j+1)*(t + (j : ℚ)*t^2/2)) := multiple_block_approx hp4
  have hF : High p 2 (ratExpression p) := base_high_two (by omega)
  have hC : High p 1 (Q*ratExpression p - (Q^2 + weightedSquares p)) :=
    highSub (highMono (highMulLeft (highNat p _) hF) (by norm_num))
      (quadratic_coefficient_high (by omega))
  have hj : High p 0 ((2 : ℚ)^j) := by simpa using highNat p (2^j)
  have hX : High p 3 ((2 : ℚ)^j * (p : ℚ)*ratExpression p) :=
    highMul (highMulLeft hj hp1) hF
  have hY : High p 3 ((2 : ℚ)^j * (p : ℚ)^2 * (j : ℚ) *
      (Q*ratExpression p - (Q^2 + weightedSquares p))) :=
    highMul (highMulRight (highMulLeft hj (highPow hp1 2)) (highNat p j)) hC
  have h := highAdd (highAdd hA hB) (highAdd hX hY)
  convert h using 1
  change (p : ℚ)*S + M = _
  rw [pow_succ, base_identity (by omega : 2 < p)]
  dsimp only [t, T, Q]
  ring

private theorem split_ranges (f : ℕ → ℚ) (p m : ℕ) :
    (∑ i ∈ range (p*m), f (i+1)) =
      ∑ j ∈ range m, ∑ b ∈ range p, f (p*j+(b+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_add, sum_range_succ, ih]
    congr 1

/-- Cubic precision for the prime-scaling recurrence. -/
theorem prime_scale_cubic {p m : ℕ} [hp : Fact p.Prime] (hp4 : 4 < p) (hm : 0 < m) :
    High p 3 ((p : ℚ)*ratExpression (p*m)-ratExpression m) := by
  have hsplit (j : ℕ) : (∑ b ∈ range p, weighted (p*j+(b+1))) =
      (∑ b ∈ range (p-1), weighted (p*j+(b+1))) + weighted (p*(j+1)) := by
    have h := sum_range_succ (fun b => weighted (p*j+(b+1))) (p-1)
    rw [Nat.sub_add_cancel (show 1 ≤ p by omega)] at h
    simpa only [Nat.mul_succ] using h
  have hoff : (p : ℚ)*(-2/((p*m : ℕ) : ℚ)) = -2/(m : ℚ) := by
    have hpn : (p : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp
  unfold ratExpression
  rw [if_pos (Nat.mul_pos hp.out.pos hm), if_pos hm]
  simp only [← Nat.cast_one (R := ℚ), ← Nat.cast_add]
  change High p 3 ((p : ℚ)*(-2/((p*m : ℕ) : ℚ) + ∑ i ∈ range (p*m), weighted (i+1)) -
    (-2/(m : ℚ) + ∑ i ∈ range m, weighted (i+1)))
  rw [mul_add, hoff, add_sub_add_left_eq_sub, split_ranges, mul_sum, ← sum_sub_distrib]
  apply highSum
  intro j hj
  rw [hsplit, mul_add]
  have he : (p : ℚ)*weighted (p*(j+1)) - weighted (j+1) =
      ((2 : ℚ)^(p*(j+1)) - (2 : ℚ)^(j+1))/((j+1 : ℕ) : ℚ) := by
    have pp : (p : ℚ) ≠ 0 := by positivity
    unfold weighted
    rw [Nat.cast_mul]
    field_simp
  rw [add_sub_assoc, he]
  exact one_block_high hp4

end
end A108866Cubic

namespace A108866Cubic

open OeisA108866 Finset

private theorem expression_pos {n : ℕ} (hn : 1 < n) : 0 < ratExpression n := by
  rw [ratExpression, if_pos (show 0 < n by omega)]
  have hterm : (-2 : ℚ) / (n : ℚ) + 2 > 0 := by
    have hnr : (1 : ℚ) < n := by exact_mod_cast hn
    have hn0 : (0 : ℚ) < n := by positivity
    have h : (2 : ℚ) / (n : ℚ) < 2 := (div_lt_iff₀ hn0).2 (by linarith)
    rw [neg_div]
    linarith
  let f (i : ℕ) : ℚ := (2 : ℚ)^(i+1) / ((i : ℚ)+1)
  have h := sum_range_succ' f (n-1)
  rw [Nat.sub_add_cancel (show 1 ≤ n by omega)] at h
  change 0 < (-2 : ℚ) / (n : ℚ) + ∑ i ∈ range n, f i
  rw [h, show f 0 = 2 by norm_num [f]]
  have hs : 0 ≤ ∑ i ∈ range (n-1), f (i+1) :=
    sum_nonneg (fun i _ => by unfold f; positivity)
  linarith

theorem step_val_eq {p m : ℕ} [hp : Fact p.Prime] (hp4 : 4 < p)
    (hm : 0 < m) (hx : ratExpression m ≠ 0) (hv : padicValRat p (ratExpression m) ≤ 2) :
    ratExpression (p*m) ≠ 0 ∧
      padicValRat p (ratExpression (p*m)) = padicValRat p (ratExpression m) - 1 := by
  obtain ⟨hno, he⟩ := val_eq_of_small_error hx (show padicValRat p (ratExpression m) < 3 by omega)
    (prime_scale_cubic hp4 hm)
  have hc := right_ne_zero_of_mul hno
  have hpr : (p : ℚ) ≠ 0 := by positivity
  rw [padicValRat.mul hpr hc, padicValRat.self hp.out.one_lt] at he
  exact ⟨hc, by omega⟩

/-- Divisibility of the reduced numerator by p^k gives valuation at least k unless
the rational is zero. -/
private theorem high_if_num_dvd {p k : ℕ} [hp : Fact p.Prime] {q : ℚ}
    (hk : 0 < k) (h : (p : ℤ)^k ∣ q.num) : High p k q := by
  rcases (padicValInt_dvd_iff (p := p) k _).mp h with h0 | hv
  · exact Or.inl (Rat.num_eq_zero.mp h0)
  have hd : p ∣ q.num.natAbs := by
    apply Int.natCast_dvd_natCast.mp
    exact Int.dvd_natAbs.mpr ((dvd_pow_self _ hk.ne').trans h)
  have hup := padicValNat.eq_zero_of_not_dvd (p := p)
    (fun h' => hp.out.not_dvd_one (q.reduced ▸ Nat.dvd_gcd hd h'))
  right
  rw [padicValRat_def, hup, Nat.cast_zero, sub_zero]
  exact_mod_cast hv

theorem fails_from_small_valuation {p e : ℕ} [hp : Fact p.Prime] (he : 2 ≤ e)
    (hv : padicValRat p (ratExpression (p^e)) ≤ 2) :
    ¬ (ratExpression (p^e)).num ≡ 0 [ZMOD ((p^e)^2 : ℤ)] := by
  intro h
  have hn : 1 < p^e := one_lt_pow₀ hp.out.one_lt (by omega)
  have hne := (expression_pos hn).ne'
  have hd : (p : ℤ)^(e*2) ∣ (ratExpression (p^e)).num := by
    rw [pow_mul]
    exact Int.modEq_zero_iff_dvd.mp h
  have ha : High p (e*2 : ℕ) (ratExpression (p^e)) := high_if_num_dvd (by omega) hd
  have hv' := ha.resolve_left hne
  push_cast at hv'
  omega

/-- A seed exponent of valuation at most two determines all later valuations exactly. -/
theorem tail_valuation_eq {p E : ℕ} [hp : Fact p.Prime] (hp4 : 4 < p) (hE : 2 ≤ E)
    (hval : padicValRat p (ratExpression (p^E)) ≤ 2) (j : ℕ) :
    padicValRat p (ratExpression (p^(E+j))) =
      padicValRat p (ratExpression (p^E)) - (j : ℤ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hpow : 1 < p^(E+j) := one_lt_pow₀ hp.out.one_lt (by omega)
    have hpown : 0 < p^(E+j) := Nat.zero_lt_of_lt hpow
    have hx := (expression_pos hpow).ne'
    have hv : padicValRat p (ratExpression (p^(E+j))) ≤ 2 := by
      rw [ih]
      omega
    rw [Nat.add_succ, pow_succ', (step_val_eq hp4 hpown hx hv).2, ih, Nat.cast_succ]
    ring

theorem no_pass_after_seed {p E e : ℕ} [Fact p.Prime]
    (hp4 : 4 < p) (hE : 2 ≤ E) (hee : E ≤ e)
    (hv : padicValRat p (ratExpression (p^E)) ≤ 2) :
    ¬ (ratExpression (p^e)).num ≡ 0 [ZMOD ((p^e)^2 : ℤ)] := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hee
  apply fails_from_small_valuation (by omega : 2 ≤ E+j)
  rw [tail_valuation_eq hp4 hE hv]
  omega

end A108866Cubic

namespace OMA.R_OeisA108866_conjecture_R1_H1_R2

open OeisA108866 A108866Cubic

/-- Only squares with valuation at least three require an exclusion. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 17 < p → 3 ≤ padicValRat p (ratExpression (p^2)) →
    ¬ (ratExpression (p^2)).num ≡ 0 [ZMOD ((p^2)^2 : ℤ)]

/-- Only bases with valuation at least three at both the square and the cube
can have a surviving exponent at least three. -/
def H2 : Prop :=
  ∀ p e : ℕ, p.Prime → 17 < p → 3 ≤ e →
    3 ≤ padicValRat p (ratExpression (p^2)) →
    3 ≤ padicValRat p (ratExpression (p^3)) →
    ¬ (ratExpression (p^e)).num ≡ 0 [ZMOD ((p^e)^2 : ℤ)]

theorem main : H1 → H2 → OMA.R_OeisA108866_conjecture_R1.H1 := by
  intro hs htail p e hp h17 he
  have : Fact p.Prime := ⟨hp⟩
  have hp4 : 4 < p := by omega
  change ¬ (ratExpression (p^e)).num ≡ 0 [ZMOD ((p^e)^2 : ℤ)]
  by_cases h2 : 3 ≤ padicValRat p (ratExpression (p^2))
  · by_cases he2 : e = 2
    · subst e
      exact hs p hp h17 h2
    · have he3 : 3 ≤ e := by omega
      by_cases h3 : 3 ≤ padicValRat p (ratExpression (p^3))
      · exact htail p e hp h17 he3 h2 h3
      · exact no_pass_after_seed hp4 (by decide : 2 ≤ 3) he3 (by omega)
  · exact no_pass_after_seed hp4 (by decide : 2 ≤ 2) he (by omega)

end OMA.R_OeisA108866_conjecture_R1_H1_R2
