import OMAStatements.S_arxiv_2603_24256

namespace OMA.S_arxiv_2603_24256

open Complex
open scoped BigOperators Real

lemma gamma_pair_neg (z : ℂ) (hz : z ≠ 0) :
    Gamma z * Gamma (-z) = -(π : ℂ) / (z * sin (π * z)) := by
  have h := Gamma_mul_Gamma_one_sub z
  rw [sub_eq_neg_add, Gamma_add_one _ (neg_ne_zero.mpr hz)] at h
  calc
    Gamma z * Gamma (-z) = (Gamma z * (-z * Gamma (-z))) / (-z) := by
      apply (eq_div_iff (neg_ne_zero.mpr hz)).2
      ring
    _ = -(π : ℂ) / (z * sin (π * z)) := by
      rw [h]
      simp only [div_div, div_neg]
      rw [mul_comm (sin (π * z)), neg_div]

lemma gamma_pair_add_one (z : ℂ) (hz : z ≠ 0) :
    Gamma (z + 1) * Gamma (-z + 1) = z * π / sin (π * z) := by
  rw [Gamma_add_one z hz, mul_assoc, ← sub_eq_neg_add, Gamma_mul_Gamma_one_sub, mul_div_assoc]

lemma sine_nonzero_argument {z : ℂ} (h : sin (π * z) ≠ 0) : z ≠ 0 := by
  rintro rfl
  exact h (by simp)

lemma sine_at_signed_argument (z : ℂ) (p : ℤ) :
    sin ((-1 : ℂ) ^ p * z) = (-1 : ℂ) ^ p * sin z := by
  by_cases hp : Even p <;> simp [neg_one_zpow_eq_ite, hp, sin_neg]

lemma sine_add_integer_pi (z : ℂ) (k : ℤ) :
    sin (z + (k : ℂ) * π) = (-1 : ℂ) ^ k * sin z := by
  have hcos : cos ((k : ℂ) * π) = (-1 : ℂ) ^ k := by
    simpa only [ofReal_cos, ofReal_mul, ofReal_intCast, ofReal_zpow, ofReal_neg, ofReal_one]
      using congrArg Complex.ofReal (Real.cos_int_mul_pi k)
  rw [sin_add, sin_int_mul_pi, hcos, mul_zero, add_zero, mul_comm]

lemma sine_shifted_weight (m : ℕ) {e a c : ℂ} {p f : ℤ} (he : e ≠ 0)
    (ha : a = (-1 : ℂ) ^ p * c + (f : ℂ) * e) :
    sin (π * ((m : ℂ) / e * a)) =
      (-1 : ℂ) ^ (p + f * (m : ℤ)) * sin (π * ((m : ℂ) / e * c)) := by
  have harg : (π : ℂ) * ((m : ℂ) / e * a) =
      (-1 : ℂ) ^ p * (π * ((m : ℂ) / e * c)) + ((f * (m : ℤ) : ℤ) : ℂ) * π := by
    rw [ha, Int.cast_mul, Int.cast_natCast]
    field_simp [he]
  rw [harg, sine_add_integer_pi, sine_at_signed_argument, zpow_add₀ (neg_ne_zero.mpr one_ne_zero)]
  ring

lemma gamma_ratio_of_sine_product {t a b c d s : ℂ} (ht : t ≠ 0)
    (ha : sin (π * (t * a)) ≠ 0) (hb : sin (π * (t * b)) ≠ 0)
    (hc : sin (π * (t * c)) ≠ 0) (hd : sin (π * (t * d)) ≠ 0)
    (hs : sin (π * (t * a)) * sin (π * (t * b)) =
      s * (sin (π * (t * c)) * sin (π * (t * d)))) :
    t ^ 4 * ((Gamma (t * c) * Gamma (-(t * c))) * (Gamma (t * d) * Gamma (-(t * d)))) /
      ((Gamma (t * a + 1) * Gamma (-(t * a) + 1)) *
       (Gamma (t * b + 1) * Gamma (-(t * b) + 1))) = s / (a * b * c * d) := by
  have hta := sine_nonzero_argument ha
  have htb := sine_nonzero_argument hb
  have htc := sine_nonzero_argument hc
  have htd := sine_nonzero_argument hd
  have ha₀ := (mul_ne_zero_iff.mp hta).2
  have hb₀ := (mul_ne_zero_iff.mp htb).2
  have hc₀ := (mul_ne_zero_iff.mp htc).2
  have hd₀ := (mul_ne_zero_iff.mp htd).2
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [gamma_pair_neg _ htc, gamma_pair_neg _ htd,
    gamma_pair_add_one _ hta, gamma_pair_add_one _ htb]
  calc
    _ = (sin (π * (t * a)) * sin (π * (t * b))) /
        ((a * b * c * d) * (sin (π * (t * c)) * sin (π * (t * d)))) := by
      field_simp [ht, ha₀, hb₀, hc₀, hd₀, hpi, ha, hb, hc, hd]
    _ = s / (a * b * c * d) := by
      rw [hs, mul_div_mul_right _ _ (mul_ne_zero hc hd)]

lemma prod_sign_powers {ι : Type*} (s : Finset ι) (k : ι → ℤ) :
    (∏ i ∈ s, (-1 : ℂ) ^ k i) = (-1 : ℂ) ^ (∑ i ∈ s, k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih,
      zpow_add₀ (neg_ne_zero.mpr one_ne_zero)]

end OMA.S_arxiv_2603_24256

open OMA.S_arxiv_2603_24256 Complex
open scoped BigOperators Real

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_24256.main := by
  intro n parts e a b c d p q f g hparts he hweights hsine
  let exponent (i : Fin n) : ℤ := (p + q) + (f + g) * (parts i : ℤ)
  have hprod :
      (∏ i, let t := (parts i : ℂ) / e
        t ^ 4 * ((Gamma (t * c) * Gamma (-(t * c))) * (Gamma (t * d) * Gamma (-(t * d)))) /
          ((Gamma (t * a + 1) * Gamma (-(t * a) + 1)) *
           (Gamma (t * b + 1) * Gamma (-(t * b) + 1)))) =
      ∏ i, (-1 : ℂ) ^ exponent i / (a * b * c * d) := by
    apply Finset.prod_congr rfl
    intro i _
    have ht : (parts i : ℂ) / e ≠ 0 :=
      div_ne_zero (Nat.cast_ne_zero.mpr (hparts i).ne') he
    refine gamma_ratio_of_sine_product ht (hsine i a (by simp)) (hsine i b (by simp))
      (hsine i c (by simp)) (hsine i d (by simp)) ?_
    have hsign :
        (-1 : ℂ) ^ (p + f * (parts i : ℤ)) * (-1 : ℂ) ^ (q + g * (parts i : ℤ)) =
          (-1 : ℂ) ^ exponent i := by
      rw [← zpow_add₀ (neg_ne_zero.mpr one_ne_zero)]
      congr 1
      dsimp [exponent]
      ring
    rcases hweights with ⟨ha, hb⟩ | ⟨ha, hb⟩
    <;> rw [sine_shifted_weight (parts i) he ha, sine_shifted_weight (parts i) he hb, ← hsign]
    <;> ring
  have hexponent :
      (∑ i, exponent i) = (p + q) * (n : ℤ) + (f + g) * (∑ i, (parts i : ℤ)) := by
    simp only [exponent, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
    ring
  rw [edgeFactor, hprod, Finset.prod_div_distrib, prod_sign_powers,
    hexponent, Fin.prod_const, zpow_neg, zpow_natCast]
  simp only [div_eq_mul_inv]
  ac_rfl
