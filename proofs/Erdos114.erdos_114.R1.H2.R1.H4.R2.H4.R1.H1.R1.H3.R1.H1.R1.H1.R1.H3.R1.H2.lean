import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
import Mathlib

/-! Verified finite angular grid witness with the rational strip tables. -/

namespace EHP
open Polynomial Complex
noncomputable section
def IsCentered (p : ℂ[X]) : Prop := p.coeff (p.natDegree - 1) = 0
def imaginaryPart (p : ℂ[X]) : ℝ[X] :=
  Polynomial.ofFinsupp ⟨p.toFinsupp.coeff.mapRange Complex.im (by simp)⟩

@[simp] theorem imaginaryPart_coeff (p : ℂ[X]) (j : ℕ) :
    (imaginaryPart p).coeff j = (p.coeff j).im := rfl

theorem imaginaryPart_natDegree_le (p : ℂ[X]) :
    (imaginaryPart p).natDegree ≤ p.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  simp [coeff_eq_zero_of_natDegree_lt hj]

theorem imaginaryPart_eval (p : ℂ[X]) (x : ℝ) :
    (imaginaryPart p).eval x = (p.eval (x : ℂ)).im := by
  rw [eval_eq_sum_range' ((imaginaryPart_natDegree_le p).trans_lt (Nat.lt_succ_self _)),
    eval_eq_sum_range]
  simp only [imaginaryPart_coeff, Complex.im_sum, ← Complex.ofReal_pow,
    Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add]

/-- Restriction to the source line `u * (ℝ + i h)`. Taking its
imaginary part detects the inverse image of the target real axis. -/
def realSlice (p : ℂ[X]) (u : ℂ) (h : ℝ) : ℝ[X] :=
  imaginaryPart (p.comp (C u * X + C (u * (h : ℂ) * Complex.I)))

theorem realSlice_eval (p : ℂ[X]) (u : ℂ) (h x : ℝ) :
    (realSlice p u h).eval x = (p.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I))).im := by
  rw [realSlice, imaginaryPart_eval, eval_comp]
  congr 2
  simp only [eval_add, eval_mul, eval_C, eval_X]
  ring

theorem realSlice_natDegree_le (p : ℂ[X]) (u : ℂ) (h : ℝ) :
    (realSlice p u h).natDegree ≤ p.natDegree := by
  refine (imaginaryPart_natDegree_le _).trans (natDegree_comp_le.trans ?_)
  have hl : (C u * X + C (u * (h : ℂ) * Complex.I)).natDegree ≤ 1 :=
    natDegree_linear_le
  simpa using Nat.mul_le_mul_left p.natDegree hl

theorem imaginaryPart_derivative (p : ℂ[X]) :
    (imaginaryPart p).derivative = imaginaryPart p.derivative := by
  ext j
  simp [coeff_derivative, Complex.mul_im]

theorem imaginaryPart_C_ofReal_mul (L : ℝ) (p : ℂ[X]) :
    imaginaryPart (C (L : ℂ) * p) = C L * imaginaryPart p := by
  ext j
  simp [coeff_C_mul, Complex.mul_im]


def normalizedSliceDerivative (p : ℂ[X]) (u : ℂ) (h : ℝ) : ℝ[X] :=
  C (p.natDegree : ℝ)⁻¹ * (realSlice p u h).derivative
end
end EHP









noncomputable section

open Polynomial Finset

namespace EHP

private theorem normalized_product_moment {ι : Type*} (s : Finset ι) (r : ι → ℝ) :
    let P : ℝ[X] := ∏ i ∈ s, (1 - C (r i) * X)
    P.coeff 0 = 1 ∧ P.coeff 1 ^ 2 - 2 * P.coeff 2 = ∑ i ∈ s, r i ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeff_one]
  | @insert i s hi ih =>
    dsimp only at ih ⊢
    rw [prod_insert hi, sum_insert hi]
    let P : ℝ[X] := ∏ j ∈ s, (1 - C (r j) * X)
    change P.coeff 0 = 1 ∧ P.coeff 1 ^ 2 - 2 * P.coeff 2 = _ at ih
    change ((1 - C (r i) * X) * P).coeff 0 = 1 ∧
      ((1 - C (r i) * X) * P).coeff 1 ^ 2 - 2 * ((1 - C (r i) * X) * P).coeff 2 = _
    simp only [sub_mul, one_mul, mul_assoc, coeff_sub, coeff_C_mul, coeff_X_mul_zero,
      coeff_X_mul, ih.1, mul_zero, sub_zero, mul_one, true_and]
    linarith only [ih.2]

private theorem scaled_product_moment {ι : Type*} (s : Finset ι) (r : ι → ℝ)
    (q : ℝ[X]) (a : ℝ) (he : q = C a * ∏ i ∈ s, (1 - C (r i) * X)) :
    q.coeff 1 ^ 2 - 2 * a * q.coeff 2 = a ^ 2 * ∑ i ∈ s, r i ^ 2 := by
  have h := (normalized_product_moment s r).2
  rw [he, coeff_C_mul, coeff_C_mul, ← h]
  ring

private theorem reverse_linear_product {ι : Type*} (s : Finset ι) (r : ι → ℝ) :
    (∏ i ∈ s, (X - C (r i))).reverse = ∏ i ∈ s, (1 - C (r i) * X) := by
  classical
  have h1 : (1 : ℝ[X]).reverse = 1 := by simpa only [C_1] using reverse_C (1 : ℝ)
  have hX : (X : ℝ[X]).reverse = 1 := by
    simpa only [one_mul] using ((reverse_mul_X (1 : ℝ[X])).trans h1)
  induction s using Finset.induction_on with
  | empty => simpa only [prod_empty] using h1
  | @insert i s hi ih =>
    simp only [prod_insert hi, reverse_mul_of_domain, ih]
    congr 1
    rw [sub_eq_add_neg, ← map_neg, reverse_add_C, hX, natDegree_X, pow_one, map_neg, neg_mul]
    rfl

private theorem enumerate_split_real_roots (q : ℝ[X]) (hs : q.Splits) :
    ∃ r : Fin q.natDegree → ℝ, (List.ofFn r : Multiset ℝ) = q.roots := by
  classical
  let L := q.roots.toList
  have hl : L.length = q.natDegree := by simp only [L, Multiset.length_toList, hs.natDegree_eq_card_roots]
  let r (i : Fin q.natDegree) := L.get (Fin.cast hl.symm i)
  have hlist : List.ofFn r = L := by
    apply List.ext_getElem
    · simp [hl]
    · intro i hi hj
      simp [r, List.get_eq_getElem]
  have hr : (List.ofFn r : Multiset ℝ) = q.roots := by rw [hlist]; exact Multiset.coe_toList _
  exact ⟨r,hr⟩

private theorem split_real_root_factorization (q : ℝ[X]) (hs : q.Splits) (r : Fin q.natDegree → ℝ)
    (hr : (List.ofFn r : Multiset ℝ) = q.roots) :
    q = C q.leadingCoeff * ∏ i, (X - C (r i)) := by
  have hfac := hs.eq_prod_roots
  rw [← hr] at hfac
  simp only [Multiset.map_coe, List.map_ofFn, Multiset.prod_coe, List.prod_ofFn,
    Function.comp_apply] at hfac
  exact hfac

private theorem split_forward_sum_numerator (q : ℝ[X]) (hs : q.Splits) (hm : 2 ≤ q.natDegree)
    (r : Fin q.natDegree → ℝ) (hr : (List.ofFn r : Multiset ℝ) = q.roots) :
    q.coeff (q.natDegree-1)^2 - 2*q.leadingCoeff*q.coeff (q.natDegree-2) =
      q.leadingCoeff^2 * ∑ i, r i^2 := by
  have hfac := split_real_root_factorization q hs r hr
  have hrq : q.reverse = C q.leadingCoeff * ∏ i, (1 - C (r i) * X) := by
    calc q.reverse = _ := congrArg Polynomial.reverse hfac
         _ = _ := by rw [reverse_mul_of_domain, reverse_C, reverse_linear_product]
  have h := scaled_product_moment univ r q.reverse q.leadingCoeff hrq
  rw [coeff_reverse, revAt_le (by omega : 1 ≤ q.natDegree),
    coeff_reverse, revAt_le hm] at h
  exact h

/-- Cauchy's inequality for the roots of a real-rooted polynomial. This
form also covers a zero constant coefficient and roots of any multiplicity. -/
theorem split_real_centered_sum_nonneg (q : ℝ[X]) (hs : q.Splits) (hm : 2 ≤ q.natDegree) :
    q.coeff (q.natDegree-1)^2 ≤ (q.natDegree:ℝ)*
      (q.coeff (q.natDegree-1)^2-2*q.leadingCoeff*q.coeff (q.natDegree-2)) := by
  classical
  obtain ⟨r,hr⟩ := enumerate_split_real_roots q hs
  have h₁ := hs.nextCoeff_eq_neg_sum_roots_mul_leadingCoeff
  rw [nextCoeff_of_natDegree_pos (by omega),←hr] at h₁
  simp only [Multiset.sum_coe,List.sum_ofFn] at h₁
  rw [split_forward_sum_numerator q hs hm r hr,h₁]
  have hsum := Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin q.natDegree => (1:ℝ)) r
  simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hsum
  calc
    _ = q.leadingCoeff^2 * (∑ i, r i)^2 := by ring
    _ ≤ q.leadingCoeff^2 * ((q.natDegree:ℝ) * ∑ i, r i^2) :=
      mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = _ := by ring

/-- The two Newton identities at the two ends of a real-rooted polynomial.
The tuple lists roots with multiplicity, even when the polynomial has repeated zeros. -/
theorem split_real_root_moments (q : ℝ[X]) (hs : q.Splits) (hm : 2 ≤ q.natDegree)
    (hzero : q.coeff 0 ≠ 0) :
    ∃ r : Fin q.natDegree → ℝ, (List.ofFn r : Multiset ℝ) = q.roots ∧
      (∀ i, r i ≠ 0) ∧ q.coeff 0 = q.leadingCoeff * ∏ i, -r i ∧
      (∑ i, r i ^ 2) =
        (q.coeff (q.natDegree - 1) / q.leadingCoeff) ^ 2 -
          2 * q.coeff (q.natDegree - 2) / q.leadingCoeff ∧
      (∑ i, (r i)⁻¹ ^ 2) = (q.coeff 1 / q.coeff 0) ^ 2 - 2 * q.coeff 2 / q.coeff 0 := by
  classical
  obtain ⟨r,hr⟩ := enumerate_split_real_roots q hs
  have hnz (i) : r i ≠ 0 := by
    intro h
    apply hzero
    have hmroot : r i ∈ q.roots := by
      rw [← hr]
      exact List.mem_ofFn.mpr ⟨i, rfl⟩
    simpa only [IsRoot, coeff_zero_eq_eval_zero, h] using isRoot_of_mem_roots hmroot
  have hfac := split_real_root_factorization q hs r hr
  have hconst := hs.eval_eq_prod_roots 0
  rw [← hr, ← coeff_zero_eq_eval_zero] at hconst
  simp only [Multiset.map_coe, List.map_ofFn, Multiset.prod_coe, List.prod_ofFn,
    Function.comp_apply, zero_sub] at hconst
  refine ⟨r, hr, hnz, hconst, ?_, ?_⟩
  · have h := split_forward_sum_numerator q hs hm r hr
    have hlc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (fun hq => hzero (by simp [hq]))
    field_simp [hlc]
    linarith only [h]
  · have factor (i) : (X - C (r i) : ℝ[X]) = C (-r i) * (1 - C (r i)⁻¹ * X) := by
      rw [mul_sub, mul_one, ← mul_assoc, ← C_mul, neg_mul, mul_inv_cancel₀ (hnz i)]
      simp [sub_eq_add_neg, add_comm]
    have hq : q = C (q.coeff 0) * ∏ i, (1 - C (r i)⁻¹ * X) := by
      calc q = _ := hfac
           _ = _ := by simp_rw [factor]; rw [prod_mul_distrib, ← map_prod, hconst, map_mul, mul_assoc]
    have h := scaled_product_moment univ (fun i => (r i)⁻¹) q (q.coeff 0) hq
    calc
      _ = (q.coeff 1^2 - 2*q.coeff 0*q.coeff 2) / q.coeff 0^2 :=
        (eq_div_iff (pow_ne_zero _ hzero)).mpr (by linarith only [h])
      _ = _ := by field_simp [hzero]

/-- The reciprocal-moment obstruction used for a degree-eight derivative slice. -/
theorem split_real_reciprocal_moment_bound (q : ℝ[X]) (hs : q.Splits)
    (hm : 2 ≤ q.natDegree) (hzero : q.coeff 0 ≠ 0) :
    (q.natDegree : ℝ) ^ 2 ≤
      ((q.coeff (q.natDegree - 1) / q.leadingCoeff) ^ 2 -
        2 * q.coeff (q.natDegree - 2) / q.leadingCoeff) *
      ((q.coeff 1 / q.coeff 0) ^ 2 - 2 * q.coeff 2 / q.coeff 0) := by
  obtain ⟨r, _, hnz, _, h₂, hneg⟩ := split_real_root_moments q hs hm hzero
  rw [← h₂, ← hneg]
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ r (fun i => (r i)⁻¹)
  simpa only [mul_inv_cancel₀ (hnz _), sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] using h

/-- A polynomial with more than degree minus two distinct real roots splits. -/
theorem real_root_count_add_two_le_of_not_splits (q : ℝ[X]) (hs : ¬q.Splits) :
    q.roots.toFinset.card + 2 ≤ q.natDegree := by
  classical
  obtain ⟨g, he, hd, _⟩ := q.exists_prod_multiset_X_sub_C_mul
  have hg : 2 ≤ g.natDegree := by
    by_contra! hh
    apply hs
    rw [← he]
    apply Splits.mul _ (Splits.of_natDegree_le_one (by omega))
    apply Splits.multisetProd
    intro f hf
    obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hf
    exact Splits.X_sub_C _
  have := Multiset.toFinset_card_le q.roots
  omega

end EHP




noncomputable section

open Polynomial Finset

namespace EHP

private theorem inverse_moment_upper (q : ℝ[X]) {D A B : ℝ} (hD : 0 < D)
    (hd : D ≤ |q.coeff 0|) (ha : |q.coeff 1| ≤ A) (hb : 2 * |q.coeff 2| ≤ B) :
    (q.coeff 1 / q.coeff 0)^2 - 2 * q.coeff 2 / q.coeff 0 ≤ (A/D)^2 + B/D := by
  have hzero := hD.trans_le hd
  have h1 : |q.coeff 1 / q.coeff 0| ≤ A/D := by
    rw [abs_div]
    exact div_le_div₀ ((abs_nonneg _).trans ha) ha hD hd
  have h2 : -(2 * q.coeff 2 / q.coeff 0) ≤ B/D := by
    apply (neg_le_abs _).trans
    rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact div_le_div₀ ((mul_nonneg (by norm_num) (abs_nonneg _)).trans hb) hb hD hd
  have hp := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs] at hp
  linarith only [hp, h2]

/-- A coefficient test for the presence of a nonreal conjugate pair. D bounds
the absolute constant term from below, and T bounds the direct second moment. -/
theorem not_splits_of_reciprocal_moment_test (q : ℝ[X]) (hm : 2 ≤ q.natDegree)
    (D A B T : ℝ) (hD : 0 < D) (hd : D ≤ |q.coeff 0|)
    (ha : |q.coeff 1| ≤ A) (hb : 2 * |q.coeff 2| ≤ B) (hT : 0 ≤ T)
    (htop : (q.coeff (q.natDegree-1) / q.leadingCoeff)^2 -
      2 * q.coeff (q.natDegree-2) / q.leadingCoeff ≤ T)
    (htest : T * (A^2 + D*B) < (q.natDegree : ℝ)^2 * D^2) : ¬q.Splits := by
  intro hs
  have hzero := abs_pos.mp (hD.trans_le hd)
  obtain ⟨r, _, _, _, _, he⟩ := split_real_root_moments q hs hm hzero
  have hnn : 0 ≤ (q.coeff 1 / q.coeff 0)^2 - 2 * q.coeff 2 / q.coeff 0 := by
    rw [← he]
    positivity
  have h := (split_real_reciprocal_moment_bound q hs hm hzero).trans
    (mul_le_mul htop (inverse_moment_upper q hD hd ha hb) hnn hT)
  have heq : T * ((A/D)^2 + B/D) = T * (A^2 + D*B) / D^2 := by
    field_simp
  rw [heq] at h
  exact (not_lt_of_ge ((le_div_iff₀ (sq_pos_of_pos hD)).mp h)) htest

/-- The product of the squared reciprocal roots equals the square of the
ratio of the leading and constant coefficients. Their arithmetic mean gives
a second obstruction, independent of the two highest subleading coefficients. -/
theorem split_real_reciprocal_product_bound (q : ℝ[X]) (hs : q.Splits)
    (hm : 2 ≤ q.natDegree) (hzero : q.coeff 0 ≠ 0) :
    (q.natDegree : ℝ)^q.natDegree * (q.leadingCoeff / q.coeff 0)^2 ≤
      ((q.coeff 1 / q.coeff 0)^2 - 2*q.coeff 2 / q.coeff 0)^q.natDegree := by
  classical
  obtain ⟨r, _, hnz, hconst, _, hsecond⟩ := split_real_root_moments q hs hm hzero
  have hdeg : 0 < q.natDegree := by omega
  have hdeg' : (0:ℝ) < q.natDegree := by exact_mod_cast hdeg
  have hp : ∏ i, (r i)⁻¹ ^ 2 = (q.leadingCoeff / q.coeff 0)^2 := by
    rw [div_pow]
    apply (eq_div_iff (pow_ne_zero _ hzero)).mpr
    calc (∏ i, (r i)⁻¹ ^ 2) * q.coeff 0^2 =
        q.leadingCoeff^2 * ((∏ i, (r i)⁻¹ ^ 2) * ∏ i, (-r i)^2) := by
          simp only [hconst, mul_pow, prod_pow]
          ring
      _ = _ := by
        rw [← prod_mul_distrib]
        simp only [neg_sq, ←mul_pow, inv_mul_cancel₀ (hnz _), one_pow, prod_const_one, mul_one]
  have h := Real.geom_mean_le_arith_mean univ (fun _ : Fin q.natDegree => (1:ℝ))
    (fun i => (r i)⁻¹ ^ 2) (fun _ _ => zero_le_one) (by simpa using hdeg')
    (fun _ _ => sq_nonneg _)
  simp only [Real.rpow_one,one_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
  have hpow := pow_le_pow_left₀
    (Real.rpow_nonneg (prod_nonneg (fun _ _ => sq_nonneg _)) _) h q.natDegree
  rw [Real.rpow_inv_natCast_pow (prod_nonneg (fun _ _ => sq_nonneg _)) hdeg.ne',
    div_pow] at hpow
  rw [← hp, ← hsecond, mul_comm]
  exact (le_div_iff₀ (pow_pos hdeg' _)).mp hpow

end EHP




noncomputable section

open Polynomial

namespace EHP

/-- An interval version of the reciprocal-root product test. After multiplying
by the absolute constant term to the power of the degree, the left-hand
side increases and the upper bound on the right decreases with that term. -/
theorem not_splits_of_reciprocal_product_test (q : ℝ[X]) (hm : 2 ≤ q.natDegree)
    {X D A B : ℝ} (hX : 0 ≤ X) (hl : X ≤ |q.leadingCoeff|) (hD : 0 < D)
    (hd : D ≤ |q.coeff 0|) (ha : |q.coeff 1| ≤ A) (hb : 2*|q.coeff 2| ≤ B)
    (htest : (A^2/D+B)^q.natDegree <
      (q.natDegree : ℝ)^q.natDegree * X^2 * D^(q.natDegree-2)) :
    ¬ q.Splits := by
  intro hs
  let s := |q.coeff 0|
  let v := (q.coeff 1/q.coeff 0)^2 - 2*q.coeff 2/q.coeff 0
  have hpos : 0 < s := hD.trans_le hd
  have hz := abs_pos.mp hpos
  have hprod := split_real_reciprocal_product_bound q hs hm hz
  change _ ≤ v^q.natDegree at hprod
  obtain ⟨r, _, _, _, _, hv⟩ := split_real_root_moments q hs hm hz
  have hnn : 0 ≤ v := by dsimp [v]; rw [←hv]; positivity
  have hsquare : (q.coeff 0)^2 = s^2 := (sq_abs _).symm
  have hratio : (q.leadingCoeff/q.coeff 0)^2 * s^2 = |q.leadingCoeff|^2 := by
    rw [div_pow, ←hsquare, sq_abs, div_mul_cancel₀ _ (pow_ne_zero _ hz)]
  have hmain : (q.natDegree:ℝ)^q.natDegree * |q.leadingCoeff|^2 * s^(q.natDegree-2)
        ≤ (s*v)^q.natDegree := by
    calc
      _ = ((q.natDegree:ℝ)^q.natDegree * (q.leadingCoeff/q.coeff 0)^2) *
          (s^(q.natDegree-2)*s^2) := by rw [←hratio]; ring
      _ = ((q.natDegree:ℝ)^q.natDegree * (q.leadingCoeff/q.coeff 0)^2) * s^q.natDegree := by
        rw [←pow_add, Nat.sub_add_cancel hm]
      _ ≤ _ := by rw [mul_pow, mul_comm (s^q.natDegree)]; gcongr
  have h1 : s*(q.coeff 1/q.coeff 0)^2 = |q.coeff 1|^2/s := by
    rw [div_pow, hsquare, sq_abs]
    field_simp [hpos.ne'] <;> simp only [s, sq_abs] <;> ring
  have h2 : s* (-(2*q.coeff 2/q.coeff 0)) ≤ 2*|q.coeff 2| := by
    calc
      _ ≤ s*|2*q.coeff 2/q.coeff 0| := mul_le_mul_of_nonneg_left (neg_le_abs _) hpos.le
      _ = _ := by rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
                  change s * (2*|q.coeff 2|/s) = _; field_simp
  have hbound : s*v ≤ A^2/D+B := by
    dsimp only [v]
    rw [sub_eq_add_neg, mul_add, h1]
    exact add_le_add (div_le_div₀ (sq_nonneg A)
      (pow_le_pow_left₀ (abs_nonneg _) ha 2) hD hd) (h2.trans hb)
  have hex := pow_le_pow_left₀ (mul_nonneg hpos.le hnn) hbound q.natDegree
  have hlower : (q.natDegree:ℝ)^q.natDegree * X^2 * D^(q.natDegree-2) ≤
      (q.natDegree:ℝ)^q.natDegree * |q.leadingCoeff|^2 * s^(q.natDegree-2) := by
    gcongr
  exact (not_lt_of_ge (hlower.trans (hmain.trans hex))) htest

end EHP






noncomputable section

open Polynomial Complex Finset

namespace EHP

/-- Before shifting the height, rotate the source and differentiate. -/
def rotatedFirstDerivative (p : ℂ[X]) (u : ℂ) : ℂ[X] :=
  C (((p.natDegree : ℝ)⁻¹ : ℝ) : ℂ) * (p.comp (C u * X)).derivative

theorem rotatedFirstDerivative_coeff (p : ℂ[X]) (u : ℂ) (j : ℕ) :
    (rotatedFirstDerivative p u).coeff j =
      ((j+1:ℕ):ℂ) / (p.natDegree:ℂ) * p.coeff (j+1) * u^(j+1) := by
  simp only [rotatedFirstDerivative, coeff_C_mul, coeff_derivative, comp_C_mul_X_coeff,
    Complex.ofReal_inv, Complex.ofReal_natCast, Nat.cast_add, Nat.cast_one]
  ring

theorem rotatedFirstDerivative_natDegree_le (p : ℂ[X]) (u : ℂ) :
    (rotatedFirstDerivative p u).natDegree ≤ p.natDegree-1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [rotatedFirstDerivative_coeff, coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < j+1)]
  ring

theorem normalizedSliceDerivative_coeff_hasse (p : ℂ[X]) (u : ℂ) (h : ℝ) (j : ℕ) :
    (normalizedSliceDerivative p u h).coeff j =
      ((hasseDeriv j (rotatedFirstDerivative p u)).eval ((h:ℂ)*I)).im := by
  let v := (h:ℂ)*I
  have hS : realSlice p u h = imaginaryPart ((p.comp (C u*X)).comp (X+C v)) := by
    rw [realSlice, comp_assoc, mul_comp, C_comp, X_comp, mul_add, ← C_mul]
    simp [v, mul_assoc]
  rw [←taylor_coeff, taylor_apply, rotatedFirstDerivative, mul_comp, C_comp,
    ←imaginaryPart_coeff, imaginaryPart_C_ofReal_mul, normalizedSliceDerivative, hS,
    imaginaryPart_derivative, derivative_comp]
  simp [v]

theorem normalizedSliceDerivative_coeff_sum (p : ℂ[X]) (u : ℂ) (h : ℝ) (j M : ℕ)
    (hM : p.natDegree ≤ j+M+1) :
    (normalizedSliceDerivative p u h).coeff j =
      (∑ l ∈ range (M+1), (((l+j).choose j : ℂ) *
        (rotatedFirstDerivative p u).coeff (l+j)) * ((h:ℂ)*I)^l).im := by
  have hdeg := natDegree_hasseDeriv_le (rotatedFirstDerivative p u) j
  have hrot := rotatedFirstDerivative_natDegree_le p u
  rw [normalizedSliceDerivative_coeff_hasse, Polynomial.eval_eq_sum_range' (by omega :
    (hasseDeriv j (rotatedFirstDerivative p u)).natDegree < M+1)]
  simp only [hasseDeriv_coeff]

/-- Uniform error in a Taylor coefficient of the normalized derivative slice
over the full interval of heights, with arbitrary complex source coefficients. -/
theorem hasse_eval_tail_bound (P : ℂ[X]) (k j : ℕ) (hp : P.natDegree<k) (hj : j<k)
    (H : ℝ) (w : ℂ) (hw : ‖w‖≤H) (B : ℕ → ℝ)
    (hB : ∀ t, j<t → t<k → ‖P.coeff t‖≤B t) :
    ‖(hasseDeriv j P).eval w-P.coeff j‖ ≤
      ∑ l∈range (k-1-j), ((l+1+j).choose j:ℝ)*B (l+1+j)*H^(l+1) := by
  let b := k-1-j
  have hn : (hasseDeriv j P).natDegree < b+1 :=
    (natDegree_hasseDeriv_le P j).trans_lt (by dsimp [b]; omega)
  rw [Polynomial.eval_eq_sum_range' hn w,sum_range_succ']
  simp only [hasseDeriv_coeff,zero_add,Nat.choose_self,Nat.cast_one,one_mul,pow_zero,
    mul_one,add_sub_cancel_right]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro l hl
  have ht := hB (l+1+j) (by omega) (by have := mem_range.mp hl; dsimp [b] at this; omega)
  simp only [norm_mul,norm_pow,Complex.norm_natCast]
  have hpos := (norm_nonneg _).trans ht
  exact mul_le_mul (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))
    (pow_le_pow_left₀ (norm_nonneg _) hw _) (pow_nonneg (norm_nonneg _) _) (by positivity)


 theorem normalizedSliceDerivative_coeff_error (p : ℂ[X]) (u : ℂ) (h H : ℝ)
    (hh : |h| ≤ H) (j : ℕ) (hj : j < p.natDegree) (B : ℕ → ℝ)
    (hB : ∀ t, j < t → t < p.natDegree → ‖(rotatedFirstDerivative p u).coeff t‖ ≤ B t) :
    |(normalizedSliceDerivative p u h).coeff j - ((rotatedFirstDerivative p u).coeff j).im| ≤
      ∑ l ∈ range (p.natDegree-1-j), ((l+1+j).choose j : ℝ) * B (l+1+j) * H^(l+1) := by
  have hrot := rotatedFirstDerivative_natDegree_le p u
  have harg : ‖(h:ℂ)*I‖ ≤ H := by simpa only [norm_mul, norm_I, mul_one, norm_real,
    Real.norm_eq_abs] using hh
  rw [normalizedSliceDerivative_coeff_hasse, ←Complex.sub_im]
  exact (abs_im_le_norm _).trans
    (hasse_eval_tail_bound _ p.natDegree j (by omega) hj H _ harg B hB)

end EHP





noncomputable section

open Polynomial Complex Finset

namespace EHP

/-- Three exact coefficients at the upper end of the normalized nonic slice. -/
theorem nonic_derivative_slice_top (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = 9)
    (hc : IsCentered p) (u : ℂ) (h : ℝ) :
    let q := normalizedSliceDerivative p u h
    q.coeff 8 = (u^9).im ∧ q.coeff 7 = 8*h*(u^9).re ∧
      q.coeff 6 = -28*h^2*(u^9).im + (7/9:ℝ)*(p.coeff 7*u^7).im := by
  have hc₈ : p.coeff 8 = 0 := by simpa [IsCentered, hd] using hc
  have hc₉ : p.coeff 9 = 1 := hd ▸ hp.coeff_natDegree
  let G := rotatedFirstDerivative p u
  have h₆ : G.coeff 6 = (7/9:ℂ)*(p.coeff 7*u^7) := by
    dsimp only [G]; rw [rotatedFirstDerivative_coeff, hd]; norm_num <;> ring
  have h₇ : G.coeff 7 = 0 := by
    dsimp only [G]; rw [rotatedFirstDerivative_coeff, hd]; norm_num [hc₈]
  have h₈ : G.coeff 8 = u^9 := by
    dsimp only [G]; rw [rotatedFirstDerivative_coeff, hd]; norm_num [hc₉]
  have ht := normalizedSliceDerivative_coeff_sum p u h 8 0 (by omega)
  have hs := normalizedSliceDerivative_coeff_sum p u h 7 1 (by omega)
  have hf := normalizedSliceDerivative_coeff_sum p u h 6 2 (by omega)
  change (normalizedSliceDerivative p u h).coeff _ =
    (∑ l ∈ range _, (((l+_).choose _ : ℂ)*G.coeff (l+_))*((h:ℂ)*I)^l).im at ht hs hf
  norm_num [sum_range_succ, Nat.choose, h₆, h₇, h₈, Complex.mul_im, Complex.mul_re,
    Complex.I_sq, mul_pow, Complex.add_im] at ht hs hf
  refine ⟨ht, by rw [hs]; ring, ?_⟩
  rw [hf, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im]
  ring

/-- Bound for the direct second Newton sum. The two height-squared terms
combine before replacing the two trigonometric factors by their bounds. -/
theorem nonic_slice_direct_moment (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = 9)
    (hc : IsCentered p) (u : ℂ) (hu : ‖u‖ = 1) (h H X M : ℝ)
    (hh : |h| ≤ H) (hx : 0 < X) (hX : X ≤ |(u^9).im|) (hM : ‖p.coeff 7‖ ≤ M) :
    let q := normalizedSliceDerivative p u h
    q.natDegree = 8 ∧
    (q.coeff 7 / q.leadingCoeff)^2 - 2*q.coeff 6 / q.leadingCoeff ≤
      8*H^2*(8/X^2-1) + 2*(7/9:ℝ)*M/X := by
  let q := normalizedSliceDerivative p u h
  obtain ⟨h8,h7,h6⟩ := nonic_derivative_slice_top p hp hd hc u h
  change q.coeff 8 = _ at h8
  change q.coeff 7 = _ at h7
  change q.coeff 6 = _ at h6
  have hsin := hx.trans_le hX
  have hi : (u^9).im ≠ 0 := abs_pos.mp hsin
  have hder := Polynomial.natDegree_iterate_derivative (realSlice p u h) 1
  rw [Function.iterate_one] at hder
  have hdeg := realSlice_natDegree_le p u h
  have hdegq : q.natDegree = 8 := le_antisymm
    ((natDegree_C_mul_le _ _).trans (by omega))
    (le_natDegree_of_ne_zero (h8 ▸ hi))
  have hlc : q.leadingCoeff = (u^9).im := by rwa [leadingCoeff, hdegq]
  refine ⟨hdegq, ?_⟩
  have hnorm : (u^9).re^2 + (u^9).im^2 = 1 := by
    have he := Complex.sq_norm_sub_sq_im (u ^ 9)
    rw [norm_pow, hu, one_pow, one_pow] at he
    linarith only [he]
  have hX₁ : X ≤ 1 := hX.trans ((abs_im_le_norm _).trans (by rw [norm_pow, hu, one_pow]))
  have ht : 0 ≤ 8/X^2-1 := by
    have := pow_le_pow_left₀ hx.le hX₁ 2
    apply sub_nonneg.mpr
    apply (le_div_iff₀ (sq_pos_of_pos hx)).mpr
    linarith
  have hrs : 8 / (u^9).im^2-1 ≤ 8/X^2-1 := by
    apply sub_le_sub_right
    apply div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hx)
    simpa only [sq_abs] using pow_le_pow_left₀ hx.le hX 2
  have hheight : h^2 ≤ H^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hh 2
  have hheightbound :
      8*h^2*(8/(u^9).im^2-1) ≤ 8*H^2*(8/X^2-1) :=
    (mul_le_mul_of_nonneg_left hrs (by positivity)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hheight]) ht)
  have hcim : |(p.coeff 7*u^7).im| ≤ M :=
    (abs_im_le_norm _).trans (by simpa only [norm_mul, norm_pow, hu, one_pow, mul_one] using hM)
  have hlin : -((p.coeff 7*u^7).im/(u^9).im) ≤ M/X := by
    apply (neg_le_abs _).trans
    rw [abs_div]
    exact div_le_div₀ ((abs_nonneg _).trans hcim) hcim hx hX
  change (q.coeff 7 / q.leadingCoeff)^2 - 2*q.coeff 6 / q.leadingCoeff ≤ _
  rw [hlc, h7, h6]
  calc
    _ = 8*h^2*(8/(u^9).im^2-1) + (2*(7/9:ℝ))*(-((p.coeff 7*u^7).im/(u^9).im)) := by
      have hre : (u^9).re^2 = 1-(u^9).im^2 := by linarith only [hnorm]
      rw [div_pow, mul_pow, hre]
      field_simp [hi] <;> ring
    _ ≤ _ := by
      rw [mul_div_assoc]
      exact add_le_add hheightbound (mul_le_mul_of_nonneg_left hlin (by norm_num))

end EHP






open Finset
namespace EHP

/-- Error from translating a polynomial of degree at most m by a height of
absolute value at most H, when B bounds the unshifted coefficients. -/
def sliceHeightTail {K : Type*} [Semiring K] (m j : ℕ) (B : ℕ → K) (H : K) : K :=
  ∑ l ∈ range (m-j), ((l+1+j).choose j : K)*B (l+1+j)*H^(l+1)

/-- Bounds for the coefficients of the rotated first derivative divided by the degree. -/
def derivativeSliceCaps {K : Type*} [Field K] (m : ℕ) (caps : ℕ → K) (j : ℕ) : K :=
  ((j+1 : ℕ) : K) / ((m+1 : ℕ) : K) * caps (j+1)

/-- The reciprocal-root product test on the full height interval of radius H.
The degree of the derivative is m. X and S bound the two imaginary parts below. -/
def sliceProductTest {K : Type*} [Field K] [LinearOrder K] (m : ℕ)
    (caps : ℕ → K) (H X S : K) : Prop :=
  let B := derivativeSliceCaps m caps
  let D := S/((m+1 : ℕ) : K) - sliceHeightTail m 0 B H
  let A := B 1 + sliceHeightTail m 1 B H
  let Z := 2*(B 2 + sliceHeightTail m 2 B H)
  0 < X ∧ 0 < D ∧ (A^2/D+Z)^m < (m:K)^m*X^2*D^(m-2)

end EHP






noncomputable section
open Polynomial Complex Finset
namespace EHP



theorem derivative_slice_coefficient_bounds (p : ℂ[X]) (hp : p.Monic) (m : ℕ) (hm : 2 ≤ m)
    (hd : p.natDegree = m+1) (u : ℂ) (hu : ‖u‖ = 1) (h H X S : ℝ) (hh : |h| ≤ H)
    (caps : ℕ → ℝ) (hcap : ∀ j, 2 ≤ j → j ≤ m+1 → ‖p.coeff j‖ ≤ caps j)
    (hX : X ≤ |(u^(m+1)).im|) (hS : S ≤ |(p.coeff 1*u).im|)
    (hXpos : 0 < X) :
    let B := derivativeSliceCaps m caps
    let q := normalizedSliceDerivative p u h
    q.natDegree=m ∧ X≤|q.leadingCoeff| ∧
    S/((m+1:ℕ):ℝ)-sliceHeightTail m 0 B H≤|q.coeff 0| ∧
    |q.coeff 1|≤B 1+sliceHeightTail m 1 B H ∧
    2*|q.coeff 2|≤2*(B 2+sliceHeightTail m 2 B H) ∧
    ∀ j, 0<j → j ≤ m → ‖(rotatedFirstDerivative p u).coeff j‖≤B j := by
  let B := derivativeSliceCaps m caps
  let G := rotatedFirstDerivative p u
  let q := normalizedSliceDerivative p u h
  let D := S/((m+1 : ℕ):ℝ)-sliceHeightTail m 0 B H
  have hden : (0:ℝ) < ((m+1:ℕ):ℝ) := by positivity
  have hmon : p.coeff (m+1) = 1 := hd ▸ hp.coeff_natDegree
  have hGm : G.coeff m = u^(m+1) := by
    dsimp only [G]
    rw [rotatedFirstDerivative_coeff,hd,hmon,div_self (by exact_mod_cast Nat.succ_ne_zero m)]
    simp
  have htop : q.coeff m = (u^(m+1)).im := by
    have he := normalizedSliceDerivative_coeff_sum p u h m 0 (by omega)
    change q.coeff m = (∑ l ∈ range (0+1), (((l+m).choose m:ℂ) * G.coeff (l+m))*((h:ℂ)*I)^l).im at he
    simpa only [zero_add,sum_range_one,Nat.choose_self,Nat.cast_one,one_mul,pow_zero,mul_one,hGm] using he
  have hdeg : q.natDegree = m := by
    have he := Polynomial.natDegree_iterate_derivative (realSlice p u h) 1
    rw [Function.iterate_one] at he
    have hr := realSlice_natDegree_le p u h
    exact le_antisymm ((natDegree_C_mul_le _ _).trans (by omega))
      (le_natDegree_of_ne_zero (htop ▸ abs_pos.mp (hXpos.trans_le hX)))
  have hl : X ≤ |q.leadingCoeff| := by rwa [leadingCoeff,hdeg,htop]
  have hB (j : ℕ) (hj : 0 < j) (hj' : j ≤ m) : ‖G.coeff j‖ ≤ B j := by
    dsimp only [G,B,derivativeSliceCaps]
    rw [rotatedFirstDerivative_coeff,hd,norm_mul,norm_mul,norm_pow,hu,one_pow,mul_one,
      norm_div,Complex.norm_natCast,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (hcap _ (by omega) (by omega)) (by positivity)
  have err (j : ℕ) (hj : j ≤ m) :
      |q.coeff j - (G.coeff j).im| ≤ sliceHeightTail m j B H := by
    simpa only [hd,Nat.add_one_sub_one,sliceHeightTail] using
      normalizedSliceDerivative_coeff_error p u h H hh j (by omega) B
        (fun t h₁ h₂ => hB t (by omega) (by omega))
  have hupp (j : ℕ) (hj : 0 < j) (hj' : j ≤ m) :
      |q.coeff j| ≤ B j + sliceHeightTail m j B H := by
    calc
      _ = |(G.coeff j).im + (q.coeff j-(G.coeff j).im)| := by rw [add_sub_cancel]
      _ ≤ _ := (abs_add_le ..).trans (add_le_add ((abs_im_le_norm _).trans (hB j hj hj')) (err j hj'))
  have hG₀ : (G.coeff 0).im = (p.coeff 1*u).im/((m+1 : ℕ):ℝ) := by
    dsimp only [G]
    rw [rotatedFirstDerivative_coeff,hd]
    push_cast
    simp only [one_div,pow_one]
    rw [mul_assoc, ← Complex.ofReal_one, ← Complex.ofReal_natCast m, ← Complex.ofReal_add,
      ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hd₀ : D ≤ |q.coeff 0| := by
    have h := (abs_sub_abs_le_abs_sub (G.coeff 0).im (q.coeff 0)).trans
      (by simpa only [abs_sub_comm (G.coeff 0).im (q.coeff 0)] using err 0 (Nat.zero_le _))
    rw [hG₀,abs_div,abs_of_pos hden] at h
    dsimp only [D]
    linarith only [h, div_le_div_of_nonneg_right hS hden.le]
  exact ⟨hdeg,hl,hd₀,hupp 1 (by decide) (by omega),
    mul_le_mul_of_nonneg_left (hupp 2 (by decide) hm) (by norm_num),hB⟩

theorem nonsplit_of_sliceProductTest (p : ℂ[X]) (hp : p.Monic) (m : ℕ) (hm : 2 ≤ m)
    (hd : p.natDegree = m+1) (u : ℂ) (hu : ‖u‖ = 1) (h H X S : ℝ) (hh : |h| ≤ H)
    (caps : ℕ → ℝ) (hcap : ∀ j, 2 ≤ j → j ≤ m+1 → ‖p.coeff j‖ ≤ caps j)
    (hX : X ≤ |(u^(m+1)).im|) (hS : S ≤ |(p.coeff 1*u).im|)
    (ht : sliceProductTest m caps H X S) : ¬(normalizedSliceDerivative p u h).Splits := by
  obtain ⟨hXpos,hD,htest⟩ := ht
  obtain ⟨hdeg,hl,hd₀,ha,hz,_⟩ := derivative_slice_coefficient_bounds p hp m hm hd
    u hu h H X S hh caps hcap hX hS hXpos
  apply not_splits_of_reciprocal_product_test _ (by omega) hXpos.le hl hD hd₀ ha hz
  simpa only [hdeg] using htest

theorem sliceProductTest_cast (m : ℕ) (caps : ℕ → ℚ) (H X S : ℚ)
    (ht : sliceProductTest m caps H X S) :
    sliceProductTest m (fun j => (caps j:ℝ)) (H:ℝ) (X:ℝ) (S:ℝ) := by
  have hc : (fun j => ((derivativeSliceCaps m caps j : ℚ) : ℝ)) =
      derivativeSliceCaps m (fun j => (caps j:ℝ)) := by
    funext j
    simp [derivativeSliceCaps]
  have hf (B : ℕ → ℚ) (j : ℕ) :
      ((sliceHeightTail m j B H:ℚ):ℝ) = sliceHeightTail m j (fun k => (B k:ℝ)) (H:ℝ) := by
    simp [sliceHeightTail,Rat.cast_sum]
  unfold sliceProductTest at ht ⊢
  dsimp only at ht ⊢
  rw [←hc]
  simp only [←hf]
  obtain ⟨hx,hd,he⟩ := ht
  refine ⟨by exact_mod_cast hx, by exact_mod_cast hd, ?_⟩
  have h := (Rat.cast_lt (K:=ℝ)).mpr he
  push_cast at h ⊢
  exact h

end EHP






noncomputable section

open Polynomial Complex Finset

namespace EHP



def nonicDerivativeCaps {K : Type*} [Field K] (caps : ℕ → K) (j : ℕ) : K :=
  (((j+1:ℕ):K)/9)*caps (j+1)

/-- X bounds |Im(u^9)| below, and S bounds |Im(c₁u)| below. Each alternative
is a sufficient test on the whole closed strip of heights. -/
def nonicStripTest {K : Type*} [Field K] [LinearOrder K]
    (caps : ℕ → K) (H X S : K) : Prop :=
  let B := nonicDerivativeCaps caps
  let D := S/9-sliceHeightTail 8 0 B H
  let A := B 1 + sliceHeightTail 8 1 B H
  let Z := 2*(B 2 + sliceHeightTail 8 2 B H)
  let T := 8*H^2*(8/X^2-1)+2*(7/9:K)*caps 7/X
  0 < X ∧ 0 < D ∧
    (T*(A^2+D*Z) < 64*D^2 ∨ (A^2/D+Z)^8 < (8:K)^8*X^2*D^6)

theorem nonic_derivative_slice_not_splits
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=9) (hc : IsCentered p)
    (u : ℂ) (hu : ‖u‖=1) (h H X S : ℝ) (hh : |h| ≤ H)
    (caps : ℕ → ℝ) (hcap : ∀ j, 2 ≤ j → j ≤ 9 → ‖p.coeff j‖ ≤ caps j)
    (hX : X ≤ |(u^9).im|) (hS : S ≤ |(p.coeff 1*u).im|)
    (hcheck : nonicStripTest caps H X S) :
    ¬(normalizedSliceDerivative p u h).Splits := by
  let B := nonicDerivativeCaps caps
  let D := S/9-sliceHeightTail 8 0 B H
  let A := B 1+sliceHeightTail 8 1 B H
  let Z := 2*(B 2+sliceHeightTail 8 2 B H)
  let T := 8*H^2*(8/X^2-1)+2*(7/9:ℝ)*caps 7/X
  let G := rotatedFirstDerivative p u
  let q := normalizedSliceDerivative p u h
  obtain ⟨hXpos, hD, htest⟩ := hcheck
  change 0 < D at hD
  change T*(A^2+D*Z) < 64*D^2 ∨ (A^2/D+Z)^8 < (8:ℝ)^8*X^2*D^6 at htest
  have hB (j : ℕ) (hj : 0 < j) (hjm : j < 9) : ‖G.coeff j‖ ≤ B j := by
    dsimp only [G, B, nonicDerivativeCaps]
    rw [rotatedFirstDerivative_coeff, hd, norm_mul, norm_mul, norm_pow, hu,
      one_pow, mul_one, norm_div]
    norm_num only [Complex.norm_natCast, Complex.norm_ofNat, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (hcap (j+1) (by omega) (by omega)) (by positivity)
  have err (j : ℕ) (hj : j < 9) :
      |q.coeff j-(G.coeff j).im| ≤ sliceHeightTail 8 j B H := by
    simpa only [hd, sliceHeightTail] using
      normalizedSliceDerivative_coeff_error p u h H hh j (by omega) B
        (fun t ht htn => hB t (by omega) (by omega))
  have hupp (j : ℕ) (hj : 0 < j) (hj9 : j < 9) :
      |q.coeff j| ≤ B j+sliceHeightTail 8 j B H := by
    calc
      _ = |(G.coeff j).im + (q.coeff j-(G.coeff j).im)| := by rw [add_sub_cancel]
      _ ≤ _ := (abs_add_le ..).trans (add_le_add ((abs_im_le_norm _).trans (hB j hj hj9)) (err j hj9))
  have hG₀ : (G.coeff 0).im = (p.coeff 1*u).im/9 := by
    dsimp only [G]; rw [rotatedFirstDerivative_coeff, hd]
    norm_num [Complex.mul_im, Complex.mul_re]; ring
  have hlower : D ≤ |q.coeff 0| := by
    have hg : |(G.coeff 0).im| ≤ |q.coeff 0| + sliceHeightTail 8 0 B H := by
      calc
        _ = |q.coeff 0 + ((G.coeff 0).im-q.coeff 0)| := by rw [add_sub_cancel]
        _ ≤ |q.coeff 0| + |(G.coeff 0).im-q.coeff 0| := abs_add_le ..
        _ ≤ _ := by
          rw [abs_sub_comm (G.coeff 0).im (q.coeff 0)]
          exact add_le_add le_rfl (err 0 (by decide))
    rw [hG₀, abs_div, abs_of_pos (by norm_num : (0:ℝ)<9)] at hg
    dsimp [D]
    linarith only [hS, hg]
  have ha : |q.coeff 1| ≤ A := hupp 1 (by decide) (by decide)
  have hz : 2*|q.coeff 2| ≤ Z := mul_le_mul_of_nonneg_left (hupp 2 (by decide) (by decide)) (by norm_num)
  have hM := hcap 7 (by decide) (by decide)
  obtain ⟨hq, htop⟩ := nonic_slice_direct_moment p hp hd hc u hu h H X (caps 7)
    hh hXpos hX hM
  change q.natDegree=8 at hq
  change (q.coeff 7/q.leadingCoeff)^2-2*q.coeff 6/q.leadingCoeff ≤ T at htop
  rcases htest with ht|ht
  · have hX₁ := hX.trans ((abs_im_le_norm _).trans (by rw [norm_pow, hu, one_pow]))
    have hposT : 0 ≤ T := by
      have he : X^2 ≤ (1:ℝ)^2 := pow_le_pow_left₀ hXpos.le hX₁ 2
      have hp₁ : 0 ≤ 8/X^2-1 := by
        apply sub_nonneg.mpr; apply (le_div_iff₀ (sq_pos_of_pos hXpos)).mpr; linarith only [he]
      have hM₀ := (norm_nonneg _).trans hM
      dsimp only [T]; positivity
    apply not_splits_of_reciprocal_moment_test q (by omega) D A Z T hD hlower ha hz hposT
    · simpa only [hq] using htop
    · norm_num [hq] <;> exact ht
  · have lead := (nonic_derivative_slice_top p hp hd hc u h).1
    have hl : X ≤ |q.leadingCoeff| := by
      change q.coeff 8 = _ at lead
      rwa [leadingCoeff, hq, lead]
    apply not_splits_of_reciprocal_product_test q (by omega) hXpos.le hl hD hlower ha hz
    simpa only [hq, Nat.cast_ofNat] using ht

end EHP




namespace EHP.Certificates

/-- Distance, in mesh units, of a closed cell to the nearest multiple
of N. Cells crossing a multiple automatically have margin zero. -/
def stripAngleMargin (N start width : ℕ) : ℕ :=
  min (start % N) (N - start % N - width)

/-- Rational lower bound on the absolute sine at distance at least d/N,
measured in multiples of pi, from the integers. -/
def stripSineLower (N d : ℕ) : ℚ :=
  let t := (d:ℚ)/N
  max (2*t) (3*t-(3*t)^3/6)

end EHP.Certificates







namespace EHP.Certificates



theorem stripSineLower_nonneg (N d : ℕ) : 0 ≤ stripSineLower N d :=
  (by positivity : 0 ≤ 2*((d:ℚ)/N)).trans (le_max_left ..)

private theorem sine_margin {x t : ℝ} (ht : 0 ≤ t)
    (hlo : Real.pi*t ≤ x) (hhi : x ≤ Real.pi-Real.pi*t) :
    max (2*t) (3*t-(3*t)^3/6) ≤ |Real.sin x| := by
  let y := min x (Real.pi-x)
  have hmin : Real.pi*t ≤ y := le_min hlo (by linarith)
  have hy0 : 0 ≤ y := (mul_nonneg Real.pi_pos.le ht).trans hmin
  have hyπ : y ≤ Real.pi/2 := by
    rcases le_total x (Real.pi/2) with h|h
    · exact (min_le_left ..).trans h
    · exact (min_le_right ..).trans (by linarith)
  have hsin : Real.sin y = Real.sin x := by
    rcases le_total x (Real.pi-x) with h|h
    · simp only [y,min_eq_left h]
    · simp only [y,min_eq_right h,Real.sin_pi_sub]
  rw [←hsin, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hy0 (by linarith only [hyπ,Real.pi_pos]))]
  refine max_le ?_ ?_
  · apply le_trans _ (Real.mul_le_sin hy0 hyπ)
    have := mul_le_mul_of_nonneg_left hmin (by positivity : 0 ≤ 2/Real.pi)
    convert this using 1 <;> field_simp <;> ring
  · have h3 : 3*t ≤ y := (mul_le_mul_of_nonneg_right Real.pi_gt_three.le ht).trans hmin
    exact (Real.sin_ge_sub_cube (mul_nonneg (by norm_num) ht)).trans
      (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [ht,Real.pi_pos]) hyπ h3)

/-- Uniform on the entire closed cell, including intervals containing a
multiple of pi. Both inequalities use the same angular origin. -/
theorem stripSineLower_le {N start width d : ℕ} (hN : 0 < N)
    (hd : d ≤ stripAngleMargin N start width) (θ : ℝ)
    (hlo : start*(Real.pi/(N:ℝ)) ≤ θ)
    (hhi : θ ≤ (start+width:ℕ)*(Real.pi/(N:ℝ))) :
    (stripSineLower N d : ℝ) ≤ |Real.sin θ| := by
  by_cases hd0 : d=0
  · simp [hd0,stripSineLower, abs_nonneg]
  have hNat := Nat.mod_add_div start N
  have hr := Nat.mod_lt start hN
  have h₁ := hd.trans (min_le_left (start%N) (N-start%N-width))
  have h₂ := hd.trans (min_le_right (start%N) (N-start%N-width))
  have hsum : d + start%N + width ≤ N := by omega
  have hlowNat : N*(start/N)+d ≤ start := by omega
  have hhighNat : start+width+d ≤ N*(start/N)+N := by omega
  let a := Real.pi/(N:ℝ)
  let k := start/N
  have ha : 0 < a := div_pos Real.pi_pos (by exact_mod_cast hN)
  have hNa : (N:ℝ)*a = Real.pi := by dsimp only [a]; field_simp
  have hk : (N*k:ℕ)*a = (k:ℝ)*Real.pi := by push_cast; rw [←hNa]; ring
  have h₃ := mul_le_mul_of_nonneg_right (show ((N*k+d:ℕ):ℝ) ≤ start by exact_mod_cast hlowNat) ha.le
  have h₄ := mul_le_mul_of_nonneg_right (show ((start+width+d:ℕ):ℝ) ≤ (N*k+N:ℕ) by exact_mod_cast hhighNat) ha.le
  simp only [Nat.cast_add, add_mul, hk, hNa] at h₃ h₄
  change (start:ℝ)*a ≤ θ at hlo
  change θ ≤ (start+width:ℕ)*a at hhi
  push_cast at hhi
  have he : Real.pi*((d:ℝ)/N) = d*a := by dsimp only [a]; ring
  have h := sine_margin (x := θ-(k:ℝ)*Real.pi) (t := (d:ℝ)/N) (by positivity)
    (by rw [he]; linarith only [h₃,hlo]) (by rw [he]; linarith only [h₄,hhi])
  have hperiod : |Real.sin θ| = |Real.sin (θ-(k:ℝ)*Real.pi)| := by
    have hx := Real.sin_add_nat_mul_pi (θ-(k:ℝ)*Real.pi) k
    rw [sub_add_cancel] at hx
    rw [hx,abs_mul,abs_pow]; norm_num
  rw [hperiod]
  simpa only [stripSineLower,Rat.cast_max,Rat.cast_mul,Rat.cast_div,Rat.cast_sub,Rat.cast_pow,
    Rat.cast_ofNat,Rat.cast_natCast] using h

end EHP.Certificates





namespace EHP.Certificates

def octicStripCaps : ℕ → ℚ
  | 1 => 271/500
  | 2 => 189772/1000000 | 3 => 67368/1000000 | 4 => 321133/1000000
  | 5 => 507656/1000000 | 6 => 778323/1000000
  | 8 => 1 | _ => 0

def octicGridX (i : ℕ) : ℕ := stripAngleMargin 32 i 1

def octicGridY (k i : ℕ) : ℕ := stripAngleMargin 256 (i+4*k) 5 / 2

theorem octicGridX_lt (i : ℕ) : octicGridX i < 16 := by
  have h := Nat.mod_lt i (by decide : 0 < 32)
  dsimp [octicGridX,stripAngleMargin]
  omega

theorem octicGridY_lt (k i : ℕ) : octicGridY k i < 65 := by
  have h := Nat.mod_lt (i+4*k) (by decide : 0 < 256)
  dsimp [octicGridY,stripAngleMargin]
  omega

/-- A positive numerator certifies the complete symmetric interval
of heights of radius b/512 on this angular cell. -/
def OcticGridHeight (x y b : ℕ) : Prop :=
  0 < b → sliceProductTest 7 octicStripCaps ((b:ℚ)/512)
    (stripSineLower 32 x) ((271/500)*stripSineLower 256 (2*y))

instance (x y b : ℕ) : Decidable (OcticGridHeight x y b) := by
  unfold OcticGridHeight sliceProductTest
  infer_instance

end EHP.Certificates






namespace EHP.Certificates

/-- The upper bounds apply to coefficients 2 through 7 of the original
nonic. The last two entries express centering and monicity. -/
def nonicStripCaps : ℕ → ℚ
  | 2 => 115/1000 | 3 => 20/1000 | 4 => 96/1000
  | 5 => 352/1000 | 6 => 600/1000 | 7 => 830/1000
  | 9 => 1 | _ => 0

def NonicGridHeight (caps : ℕ → ℚ) (linear : ℚ) (den x y b : ℕ) : Prop :=
  0 < b → nonicStripTest caps ((b:ℚ)/den)
    (stripSineLower 16 x) (linear*stripSineLower 144 (2*y))

instance (caps : ℕ → ℚ) (linear : ℚ) (den x y b : ℕ) :
    Decidable (NonicGridHeight caps linear den x y b) := by
  unfold NonicGridHeight nonicStripTest
  infer_instance

abbrev CheckedStripHeight := NonicGridHeight nonicStripCaps (1/3) 256

/-- Real coefficients of the Taylor error are the images of the exact
rational certificate coefficients. -/
private theorem cast_sliceHeightTail (B : ℕ → ℚ) (m j : ℕ) (H : ℚ) :
    ((sliceHeightTail m j B H : ℚ):ℝ) =
      sliceHeightTail m j (fun k => (B k : ℝ)) (H:ℝ) := by
  simp [sliceHeightTail, Rat.cast_sum]

theorem nonicStripTest_cast (caps : ℕ → ℚ) (H X S : ℚ) (ht : nonicStripTest caps H X S) :
    nonicStripTest (fun j => (caps j : ℝ)) (H:ℝ) (X:ℝ) (S:ℝ) := by
  have hc : (fun j => ((nonicDerivativeCaps caps j : ℚ):ℝ)) =
      nonicDerivativeCaps (fun j => (caps j : ℝ)) := by
    funext j
    simp [nonicDerivativeCaps]
  unfold nonicStripTest at ht ⊢
  dsimp only at ht ⊢
  rw [←hc]
  simp only [←cast_sliceHeightTail]
  obtain ⟨hx, hd, h₁ | h₂⟩ := ht
  · refine ⟨by exact_mod_cast hx, by exact_mod_cast hd, Or.inl ?_⟩
    have h := (Rat.cast_lt (K:=ℝ)).mpr h₁
    push_cast at h
    exact h
  · refine ⟨by exact_mod_cast hx, by exact_mod_cast hd, Or.inr ?_⟩
    have h := (Rat.cast_lt (K:=ℝ)).mpr h₂
    push_cast at h
    exact h

def stripGridX (i : ℕ) : ℕ := stripAngleMargin 16 i 1

def stripGridY (phase i : ℕ) : ℕ := stripAngleMargin 144 (i+4*phase) 5 / 2

theorem stripGridX_lt (i : ℕ) : stripGridX i < 8 := by
  have he := Nat.mod_lt i (by decide : 0 < 16)
  dsimp [stripGridX,stripAngleMargin]
  omega

theorem stripGridY_lt (k i : ℕ) : stripGridY k i < 37 := by
  have he := Nat.mod_lt (i+4*k) (by decide : 0 < 144)
  dsimp [stripGridY,stripAngleMargin]
  omega

end EHP.Certificates






noncomputable section

open Polynomial Complex Finset MeasureTheory
open scoped ENNReal

namespace EHP

theorem exists_absolute_sine_phase (z : ℂ) :
    ∃ γ ∈ Set.Icc (0:ℝ) Real.pi, ∀ θ : ℝ,
      |(z*Complex.exp ((θ:ℂ)*I)).im| = ‖z‖*|Real.sin (θ+γ)| := by
  have eqn (θ : ℝ) : |(z*Complex.exp ((θ:ℂ)*I)).im| = ‖z‖*|Real.sin (θ+z.arg)| := by
    have he : z*Complex.exp ((θ:ℂ)*I) =
        (‖z‖:ℂ)*Complex.exp (((θ+z.arg:ℝ):ℂ)*I) := by
      conv_lhs => lhs; rw [←Complex.norm_mul_exp_arg_mul_I z]
      rw [Complex.ofReal_add,add_mul,Complex.exp_add]
      ring
    rw [he,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
      Complex.exp_ofReal_mul_I_im,abs_mul,abs_of_nonneg (norm_nonneg _)]
  by_cases hs : 0 ≤ z.arg
  · exact ⟨z.arg, ⟨hs,Complex.arg_le_pi z⟩, eqn⟩
  · refine ⟨z.arg+Real.pi, ⟨by linarith only [Complex.neg_pi_lt_arg z], by linarith⟩, ?_⟩
    intro θ
    rw [eqn, ←add_assoc θ, Real.sin_add_pi, abs_neg]

theorem exists_closed_strip_cell (N : ℕ) (hN : 0 < N) (a x : ℝ) (hx : 0 ≤ x)
    (ht : x ≤ (N:ℝ)*a) :
    ∃ i < N, (i:ℝ)*a ≤ x ∧ x ≤ (i+1:ℕ)*a := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases hn : (n:ℝ)*a ≤ x
    · exact ⟨n, Nat.lt_succ_self _, hn, ht⟩
    · have hn0 : 0 < n := by
        apply Nat.pos_of_ne_zero
        intro hz
        exact hn (by simpa only [hz,Nat.cast_zero,zero_mul] using hx)
      obtain ⟨i,hi,hh⟩ := ih hn0 (le_of_not_ge hn)
      exact ⟨i, Nat.lt_succ_of_lt hi, hh⟩


end EHP

namespace EHP.Certificates
def nonicDescentCaps : ℕ → ℚ
  | 1 => 4/13
  | 2 => 1185/10000 | 3 => 192/10000 | 4 => 834/10000
  | 5 => 3258/10000 | 6 => 6070/10000 | 7 => 8196/10000
  | 9 => 1 | _ => 0

abbrev NonicDescentHeight := NonicGridHeight nonicDescentCaps (4/13) 512

end EHP.Certificates




namespace EHP.Certificates.OcticProductStrips

def row0 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem checked0 : ∀ y : Fin 65, OcticGridHeight 0 y (row0.getD y 0) := by
  decide +kernel

end EHP.Certificates.OcticProductStrips




namespace EHP.Certificates.OcticProductStrips

def row1 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 9, 14, 19, 23, 27, 30, 33, 36, 39, 42, 44, 47, 49, 51, 53, 55, 56, 58, 60, 61, 62, 64, 65, 66, 67, 68, 70, 70, 71, 72, 73, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 79, 80, 80, 80, 80, 80, 80, 81, 82, 83, 83]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem checked1 : ∀ y : Fin 65, OcticGridHeight 1 y (row1.getD y 0) := by
  decide +kernel

end EHP.Certificates.OcticProductStrips




namespace EHP.Certificates.OcticProductStrips

def row2 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 12, 18, 23, 27, 32, 35, 39, 42, 45, 48, 51, 53, 56, 58, 60, 62, 64, 65, 67, 69, 70, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 83, 84, 85, 85, 86, 87, 87, 88, 88, 88, 89, 89, 89, 89, 90, 90, 90, 90, 90, 91, 92, 93]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem checked2 : ∀ y : Fin 65, OcticGridHeight 2 y (row2.getD y 0) := by
  decide +kernel

end EHP.Certificates.OcticProductStrips




namespace EHP.Certificates.OcticProductStrips

def row3 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 11, 17, 23, 28, 32, 37, 40, 44, 47, 50, 53, 56, 58, 61, 63, 65, 67, 69, 71, 72, 74, 75, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 89, 90, 91, 91, 92, 93, 93, 93, 94, 94, 94, 95, 95, 95, 95, 95, 95, 96, 97, 98, 99]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem checked3 : ∀ y : Fin 65, OcticGridHeight 3 y (row3.getD y 0) := by
  decide +kernel

end EHP.Certificates.OcticProductStrips




namespace EHP.Certificates.OcticProductStrips

def row4 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 15, 21, 26, 31, 36, 40, 44, 47, 51, 54, 57, 59, 62, 64, 66, 68, 70, 72, 74, 76, 78, 79, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 92, 93, 94, 95, 95, 96, 96, 97, 97, 98, 98, 98, 99, 99, 99, 99, 99, 99, 100, 101, 102, 103]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem checked4 : ∀ y : Fin 65, OcticGridHeight 4 y (row4.getD y 0) := by
  decide +kernel

end EHP.Certificates.OcticProductStrips




namespace EHP.Certificates.OcticProductStrips

def row5 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 3, 10, 17, 23, 29, 34, 38, 42, 46, 50, 53, 56, 59, 62, 64, 67, 69, 71, 73, 75, 77, 79, 80, 82, 83, 85, 86, 87, 88, 90, 91, 92, 93, 94, 94, 95, 96, 97, 97, 98, 99, 99, 100, 100, 100, 101, 101, 101, 102, 102, 102, 102, 102, 103, 104, 104, 105]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem checked5 : ∀ y : Fin 65, OcticGridHeight 5 y (row5.getD y 0) := by
  decide +kernel

end EHP.Certificates.OcticProductStrips




namespace EHP.Certificates.OcticProductStrips

def row6 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 5, 12, 19, 25, 31, 36, 40, 44, 48, 52, 55, 58, 61, 64, 66, 69, 71, 73, 75, 77, 79, 81, 82, 84, 85, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 97, 98, 99, 100, 100, 101, 101, 102, 102, 103, 103, 103, 104, 104, 104, 104, 104, 104, 105, 106, 107, 108]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem checked6 : ∀ y : Fin 65, OcticGridHeight 6 y (row6.getD y 0) := by
  decide +kernel

end EHP.Certificates.OcticProductStrips




namespace EHP.Certificates.OcticProductStrips

def row7 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 6, 14, 21, 27, 32, 37, 42, 46, 50, 53, 57, 60, 63, 65, 68, 70, 73, 75, 77, 79, 81, 82, 84, 86, 87, 89, 90, 91, 92, 94, 95, 96, 97, 98, 98, 99, 100, 101, 101, 102, 103, 103, 104, 104, 104, 105, 105, 105, 106, 106, 106, 106, 106, 107, 108, 109, 109]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem checked7 : ∀ y : Fin 65, OcticGridHeight 7 y (row7.getD y 0) := by
  decide +kernel

end EHP.Certificates.OcticProductStrips




namespace EHP.Certificates.OcticProductStrips

def row8 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 8, 15, 22, 28, 34, 39, 43, 47, 51, 55, 58, 61, 64, 67, 69, 72, 74, 76, 78, 80, 82, 84, 85, 87, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 101, 102, 103, 103, 104, 105, 105, 106, 106, 106, 107, 107, 107, 107, 107, 108, 108, 108, 109, 110, 111]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem checked8 : ∀ y : Fin 65, OcticGridHeight 8 y (row8.getD y 0) := by
  decide +kernel

end EHP.Certificates.OcticProductStrips




namespace EHP.Certificates.OcticProductStrips

def row9 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 9, 16, 23, 29, 35, 40, 44, 48, 52, 56, 59, 62, 65, 68, 70, 73, 75, 77, 79, 81, 83, 85, 87, 88, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 103, 104, 105, 105, 106, 106, 107, 107, 108, 108, 108, 108, 109, 109, 109, 109, 109, 110, 111, 112]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem checked9 : ∀ y : Fin 65, OcticGridHeight 9 y (row9.getD y 0) := by
  decide +kernel

end EHP.Certificates.OcticProductStrips




namespace EHP.Certificates.OcticProductStrips

def row10 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 1, 10, 17, 24, 30, 36, 40, 45, 49, 53, 57, 60, 63, 66, 69, 71, 74, 76, 78, 80, 82, 84, 86, 87, 89, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 104, 105, 106, 106, 107, 107, 108, 108, 108, 109, 109, 109, 109, 110, 110, 110, 110, 111, 112, 113]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem checked10 : ∀ y : Fin 65, OcticGridHeight 10 y (row10.getD y 0) := by
  decide +kernel

end EHP.Certificates.OcticProductStrips




namespace EHP.Certificates.OcticProductStrips

def row11 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 2, 10, 18, 25, 31, 36, 41, 46, 50, 54, 57, 61, 64, 67, 69, 72, 74, 77, 79, 81, 83, 85, 87, 88, 90, 91, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 104, 105, 106, 106, 107, 108, 108, 108, 109, 109, 110, 110, 110, 110, 110, 110, 111, 111, 112, 113, 114]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem checked11 : ∀ y : Fin 65, OcticGridHeight 11 y (row11.getD y 0) := by
  decide +kernel

end EHP.Certificates.OcticProductStrips




namespace EHP.Certificates.OcticProductStrips

def row12 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 2, 11, 18, 25, 31, 37, 42, 46, 50, 54, 58, 61, 64, 67, 70, 73, 75, 77, 80, 82, 84, 85, 87, 89, 90, 92, 93, 95, 96, 97, 98, 99, 101, 102, 102, 103, 104, 105, 106, 106, 107, 108, 108, 109, 109, 109, 110, 110, 110, 111, 111, 111, 111, 111, 112, 113, 114, 115]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem checked12 : ∀ y : Fin 65, OcticGridHeight 12 y (row12.getD y 0) := by
  decide +kernel

end EHP.Certificates.OcticProductStrips




namespace EHP.Certificates.OcticProductStrips

def row13 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 3, 11, 19, 26, 32, 37, 42, 47, 51, 55, 58, 62, 65, 68, 70, 73, 75, 78, 80, 82, 84, 86, 88, 89, 91, 92, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 105, 106, 107, 107, 108, 109, 109, 110, 110, 110, 111, 111, 111, 111, 111, 112, 112, 112, 113, 114, 115]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem checked13 : ∀ y : Fin 65, OcticGridHeight 13 y (row13.getD y 0) := by
  decide +kernel

end EHP.Certificates.OcticProductStrips




namespace EHP.Certificates.OcticProductStrips

def row14 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 3, 11, 19, 26, 32, 37, 42, 47, 51, 55, 59, 62, 65, 68, 71, 73, 76, 78, 80, 82, 84, 86, 88, 89, 91, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 106, 107, 108, 108, 109, 109, 110, 110, 111, 111, 111, 111, 112, 112, 112, 112, 112, 113, 114, 115]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem checked14 : ∀ y : Fin 65, OcticGridHeight 14 y (row14.getD y 0) := by
  decide +kernel

end EHP.Certificates.OcticProductStrips




namespace EHP.Certificates.OcticProductStrips

def row15 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 3, 12, 19, 26, 32, 37, 42, 47, 51, 55, 59, 62, 65, 68, 71, 73, 76, 78, 80, 82, 84, 86, 88, 90, 91, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 106, 107, 108, 108, 109, 109, 110, 110, 111, 111, 111, 111, 112, 112, 112, 112, 113, 114, 114, 115]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem checked15 : ∀ y : Fin 65, OcticGridHeight 15 y (row15.getD y 0) := by
  decide +kernel

end EHP.Certificates.OcticProductStrips




















open Finset
namespace EHP.Certificates.OcticProductStrips

def height (x y : ℕ) : ℕ :=
  match x with
  | 0 => row0.getD y 0
  | 1 => row1.getD y 0
  | 2 => row2.getD y 0
  | 3 => row3.getD y 0
  | 4 => row4.getD y 0
  | 5 => row5.getD y 0
  | 6 => row6.getD y 0
  | 7 => row7.getD y 0
  | 8 => row8.getD y 0
  | 9 => row9.getD y 0
  | 10 => row10.getD y 0
  | 11 => row11.getD y 0
  | 12 => row12.getD y 0
  | 13 => row13.getD y 0
  | 14 => row14.getD y 0
  | 15 => row15.getD y 0
  | _ => 0

theorem height_checked (x y : ℕ) (hx : x < 16) (hy : y < 65) :
    OcticGridHeight x y (height x y) := by
  interval_cases x
  · exact checked0 ⟨y,hy⟩
  · exact checked1 ⟨y,hy⟩
  · exact checked2 ⟨y,hy⟩
  · exact checked3 ⟨y,hy⟩
  · exact checked4 ⟨y,hy⟩
  · exact checked5 ⟨y,hy⟩
  · exact checked6 ⟨y,hy⟩
  · exact checked7 ⟨y,hy⟩
  · exact checked8 ⟨y,hy⟩
  · exact checked9 ⟨y,hy⟩
  · exact checked10 ⟨y,hy⟩
  · exact checked11 ⟨y,hy⟩
  · exact checked12 ⟨y,hy⟩
  · exact checked13 ⟨y,hy⟩
  · exact checked14 ⟨y,hy⟩
  · exact checked15 ⟨y,hy⟩

def cellHeight (k i : ℕ) : ℕ := height (octicGridX i) (octicGridY k i)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
theorem area_checked : ∀ k : Fin 64, 16250 ≤ ∑ i ∈ range 256, cellHeight k i := by
  decide +kernel

end EHP.Certificates.OcticProductStrips




namespace EHP.Certificates.NonicDescentStrips

def row0 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem checked0 : ∀ y : Fin 37, NonicDescentHeight 0 y (row0.getD y 0) := by
  decide +kernel

end EHP.Certificates.NonicDescentStrips




namespace EHP.Certificates.NonicDescentStrips

def row1 : Array ℕ := #[0, 0, 0, 0, 0, 7, 23, 35, 44, 52, 59, 64, 69, 73, 77, 80, 83, 86, 88, 91, 92, 94, 96, 97, 99, 100, 101, 102, 103, 103, 104, 104, 104, 105, 105, 106, 108]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem checked1 : ∀ y : Fin 37, NonicDescentHeight 1 y (row1.getD y 0) := by
  decide +kernel

end EHP.Certificates.NonicDescentStrips




namespace EHP.Certificates.NonicDescentStrips

def row2 : Array ℕ := #[0, 0, 0, 0, 0, 16, 30, 42, 51, 59, 65, 71, 75, 80, 83, 87, 90, 92, 95, 97, 99, 101, 102, 104, 105, 106, 107, 108, 109, 110, 110, 111, 111, 111, 111, 113, 114]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem checked2 : ∀ y : Fin 37, NonicDescentHeight 2 y (row2.getD y 0) := by
  decide +kernel

end EHP.Certificates.NonicDescentStrips




namespace EHP.Certificates.NonicDescentStrips

def row3 : Array ℕ := #[0, 0, 0, 0, 4, 20, 34, 45, 55, 62, 69, 74, 79, 83, 87, 90, 93, 96, 98, 100, 102, 104, 106, 107, 109, 110, 111, 112, 113, 113, 114, 114, 115, 115, 115, 116, 118]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem checked3 : ∀ y : Fin 37, NonicDescentHeight 3 y (row3.getD y 0) := by
  decide +kernel

end EHP.Certificates.NonicDescentStrips




namespace EHP.Certificates.NonicDescentStrips

def row4 : Array ℕ := #[0, 0, 0, 0, 13, 26, 37, 48, 57, 64, 71, 76, 81, 85, 89, 92, 95, 98, 100, 103, 105, 106, 108, 110, 111, 112, 113, 114, 115, 116, 116, 117, 117, 117, 117, 119, 120]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem checked4 : ∀ y : Fin 37, NonicDescentHeight 4 y (row4.getD y 0) := by
  decide +kernel

end EHP.Certificates.NonicDescentStrips




namespace EHP.Certificates.NonicDescentStrips

def row5 : Array ℕ := #[0, 0, 0, 0, 18, 31, 41, 49, 58, 66, 72, 78, 82, 87, 90, 94, 97, 99, 102, 104, 106, 108, 110, 111, 112, 114, 115, 116, 117, 117, 118, 118, 118, 119, 119, 120, 122]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem checked5 : ∀ y : Fin 37, NonicDescentHeight 5 y (row5.getD y 0) := by
  decide +kernel

end EHP.Certificates.NonicDescentStrips




namespace EHP.Certificates.NonicDescentStrips

def row6 : Array ℕ := #[0, 0, 0, 2, 21, 34, 44, 53, 60, 67, 73, 79, 83, 88, 91, 95, 98, 100, 103, 105, 107, 109, 111, 112, 113, 115, 116, 117, 117, 118, 119, 119, 119, 120, 120, 121, 123]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem checked6 : ∀ y : Fin 37, NonicDescentHeight 6 y (row6.getD y 0) := by
  decide +kernel

end EHP.Certificates.NonicDescentStrips




namespace EHP.Certificates.NonicDescentStrips

def row7 : Array ℕ := #[0, 0, 0, 4, 22, 36, 46, 54, 61, 67, 74, 79, 84, 88, 92, 95, 98, 101, 103, 106, 108, 109, 111, 113, 114, 115, 116, 117, 118, 119, 119, 120, 120, 120, 120, 122, 123]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem checked7 : ∀ y : Fin 37, NonicDescentHeight 7 y (row7.getD y 0) := by
  decide +kernel

end EHP.Certificates.NonicDescentStrips











open Finset
namespace EHP.Certificates.NonicDescentStrips

def height (x y : ℕ) : ℕ :=
  match x with
  | 0 => (row0.getD y 0)
  | 1 => (row1.getD y 0)
  | 2 => (row2.getD y 0)
  | 3 => (row3.getD y 0)
  | 4 => (row4.getD y 0)
  | 5 => (row5.getD y 0)
  | 6 => (row6.getD y 0)
  | 7 => (row7.getD y 0)
  | _ => 0

theorem height_checked (x y : ℕ) (hx : x < 8) (hy : y < 37) :
    NonicDescentHeight x y (height x y) := by
  interval_cases x
  · exact checked0 ⟨y,hy⟩
  · exact checked1 ⟨y,hy⟩
  · exact checked2 ⟨y,hy⟩
  · exact checked3 ⟨y,hy⟩
  · exact checked4 ⟨y,hy⟩
  · exact checked5 ⟨y,hy⟩
  · exact checked6 ⟨y,hy⟩
  · exact checked7 ⟨y,hy⟩

def cellHeight (k i : ℕ) : ℕ := height (stripGridX i) (stripGridY k i)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
theorem area_checked : ∀ k : Fin 36, 9661 ≤ ∑ i ∈ range 144, cellHeight k i := by
  decide +kernel

end EHP.Certificates.NonicDescentStrips

namespace EHP
noncomputable section
open Polynomial Complex Finset Metric Set
open EHP.Certificates
theorem octic_grid_witness (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=8) (hc : IsCentered p) (hU : 271/500 ≤ ‖p.coeff 1‖)
    (hfull : ∀ j, 2 ≤ j → j ≤ 8 → ‖p.coeff j‖ ≤ (octicStripCaps j:ℝ)) :
    ∃ H : ℕ → ℝ, (∀ i < 256, 0 ≤ H i) ∧
    (∀ i < 256, 0 < H i → ∀ θ ∈ Set.Icc ((i:ℝ)*(Real.pi/256)) ((i+1:ℕ)*(Real.pi/256)),
      ∀ h : ℝ, |h| ≤ H i → ¬ (normalizedSliceDerivative p (Complex.exp ((θ:ℂ)*I)) h).Splits) ∧
    (77/100:ℝ) < (2*(Real.pi/256))*∑ i∈Finset.range 256,H i := by
  obtain ⟨γ,hγ,hphase⟩ := exists_absolute_sine_phase (p.coeff 1)
  obtain ⟨k,hk,hklo,hkhi⟩ := exists_closed_strip_cell 64 (by decide) (Real.pi/64) γ hγ.1
    (by nlinarith only [hγ.2])
  let H (i : ℕ) : ℝ := (OcticProductStrips.cellHeight k i : ℝ)/512
  have hbad (i : ℕ) (hi : i<256) (hH : 0 < H i)
      (θ : ℝ) (hθ : θ ∈ Set.Icc ((i:ℝ)*(Real.pi/256)) ((i+1:ℕ)*(Real.pi/256)))
      (h : ℝ) (hh : |h| ≤ H i) :
      ¬(normalizedSliceDerivative p (Complex.exp ((θ:ℂ)*I)) h).Splits := by
    let u := Complex.exp ((θ:ℂ)*I)
    have hu : ‖u‖=1 := Complex.norm_exp_ofReal_mul_I θ
    have hpow : (u^8).im = Real.sin (8*θ) := by
      have he : u^8 = Complex.exp (((8*θ:ℝ):ℂ)*I) := by
        dsimp only [u]
        rw [←Complex.exp_nat_mul]; congr 1; push_cast; ring
      rw [he,Complex.exp_ofReal_mul_I_im]
    have hξ : (stripSineLower 32 (octicGridX i) : ℝ) ≤ |(u^8).im| := by
      rw [hpow]
      apply stripSineLower_le (start:=i) (width:=1) (by decide) le_rfl
      · have hl := hθ.1
        norm_num at hl ⊢
        linarith only [hl]
      · have hr := hθ.2
        push_cast at hr ⊢
        linarith only [hr]
    have hy : (stripSineLower 256 (2*octicGridY k i) : ℝ) ≤ |Real.sin (θ+γ)| := by
      apply stripSineLower_le (start:=i+4*k) (width:=5) (by decide)
        (by dsimp [octicGridY]; omega)
      · have hl := hθ.1
        push_cast
        linarith only [hl,hklo]
      · have hr := hθ.2
        push_cast at hr hkhi ⊢
        linarith only [hr,hkhi]
    have hs : (271/500:ℝ)*(stripSineLower 256 (2*octicGridY k i) : ℝ) ≤ |(p.coeff 1*u).im| := by
      rw [hphase]
      exact mul_le_mul hU hy (by exact_mod_cast stripSineLower_nonneg 256 (2*octicGridY k i))
        (norm_nonneg _)
    have hb : 0 < OcticProductStrips.cellHeight k i := by
      change 0 < (OcticProductStrips.cellHeight k i : ℝ)/512 at hH
      by_contra! hzero
      simp [Nat.eq_zero_of_le_zero hzero] at hH
    have ht := sliceProductTest_cast 7 octicStripCaps _ _ _
      (OcticProductStrips.height_checked _ _ (octicGridX_lt i) (octicGridY_lt k i) hb)
    push_cast at ht
    exact nonsplit_of_sliceProductTest p hp 7 (by decide) hd u hu h (H i) _ _
      hh _ hfull hξ hs ht
  refine ⟨H, (fun i _ => by dsimp [H]; positivity),hbad,?_⟩
  have hr : (16250:ℝ) ≤ ∑ i ∈ Finset.range 256, (OcticProductStrips.cellHeight k i : ℝ) := by
    exact_mod_cast OcticProductStrips.area_checked ⟨k,hk⟩
  dsimp only [H]
  rw [← Finset.sum_div]
  have hle : 2*(Real.pi/256)*(16250/512) ≤ 2*(Real.pi/256)*((∑ i ∈ Finset.range 256, (OcticProductStrips.cellHeight k i : ℝ))/512) := by gcongr
  exact lt_of_lt_of_le (by linarith only [Real.pi_gt_d2]) hle
theorem nonic_grid_witness (caps : ℕ → ℚ) (linear : ℚ)
    (den : ℕ) (hden : 0 < den) (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree = 9) (hc : IsCentered p) (hU : (linear:ℝ) ≤ ‖p.coeff 1‖)
    (hfull : ∀ j, 2 ≤ j → j ≤ 9 → ‖p.coeff j‖ ≤ (caps j:ℝ))
    (height : ℕ → ℕ → ℕ) (m : ℕ)
    (hcheck : ∀ k < 36, ∀ i < 144,
      NonicGridHeight caps linear den (stripGridX i) (stripGridY k i) (height k i))
    (hsum : ∀ k < 36, m ≤ ∑ i ∈ range 144, height k i) :
    ∃ H : ℕ → ℝ, (∀ i < 144, 0 ≤ H i) ∧
    (∀ i < 144, 0 < H i → ∀ θ ∈ Set.Icc ((i:ℝ)*(Real.pi/144)) ((i+1:ℕ)*(Real.pi/144)),
      ∀ h : ℝ, |h| ≤ H i → ¬ (normalizedSliceDerivative p (Complex.exp ((θ:ℂ)*I)) h).Splits) ∧
    2 * (Real.pi/144) * ((m:ℝ)/den) ≤ (2*(Real.pi/144))*∑ i∈Finset.range 144,H i := by
  obtain ⟨γ,hγ,hphase⟩ := exists_absolute_sine_phase (p.coeff 1)
  obtain ⟨k,hk,hklo,hkhi⟩ := exists_closed_strip_cell 36 (by decide) (Real.pi/36) γ hγ.1
    (by nlinarith only [hγ.2])
  let H (i : ℕ) : ℝ := (height k i : ℝ)/den
  have hbad (i : ℕ) (hi : i<144) (hH : 0 < H i)
      (θ : ℝ) (hθ : θ ∈ Set.Icc ((i:ℝ)*(Real.pi/144)) ((i+1:ℕ)*(Real.pi/144)))
      (h : ℝ) (hh : |h| ≤ H i) :
      ¬(normalizedSliceDerivative p (Complex.exp ((θ:ℂ)*I)) h).Splits := by
    let u := Complex.exp ((θ:ℂ)*I)
    have hu : ‖u‖=1 := Complex.norm_exp_ofReal_mul_I θ
    have hpow : (u^9).im = Real.sin (9*θ) := by
      have he : u^9 = Complex.exp (((9*θ:ℝ):ℂ)*I) := by
        dsimp only [u]
        rw [←Complex.exp_nat_mul]; congr 1; push_cast; ring
      rw [he,Complex.exp_ofReal_mul_I_im]
    have hξ : (stripSineLower 16 (stripGridX i) : ℝ) ≤ |(u^9).im| := by
      rw [hpow]
      apply stripSineLower_le (start:=i) (width:=1) (by decide) le_rfl
      · have hl := hθ.1
        norm_num at hl ⊢
        linarith only [hl]
      · have hr := hθ.2
        push_cast at hr ⊢
        linarith only [hr]
    have hy : (stripSineLower 144 (2*stripGridY k i) : ℝ) ≤ |Real.sin (θ+γ)| := by
      apply stripSineLower_le (start:=i+4*k) (width:=5) (by decide)
        (by dsimp [stripGridY]; omega)
      · have hl := hθ.1
        push_cast
        linarith only [hl,hklo]
      · have hr := hθ.2
        push_cast at hr hkhi ⊢
        linarith only [hr,hkhi]
    have hs : (linear:ℝ)*(stripSineLower 144 (2*stripGridY k i) : ℝ) ≤ |(p.coeff 1*u).im| := by
      rw [hphase]
      exact mul_le_mul hU hy (by exact_mod_cast stripSineLower_nonneg 144 (2*stripGridY k i))
        (norm_nonneg _)
    have hb : 0 < height k i := by
      change 0 < (height k i : ℝ)/den at hH
      by_contra! hzero
      simp [Nat.eq_zero_of_le_zero hzero] at hH
    have ht := nonicStripTest_cast _ _ _ _ (hcheck k hk i hi hb)
    push_cast at ht
    exact nonic_derivative_slice_not_splits p hp hd hc u hu h (H i) _ _ hh _ hfull hξ hs ht
  refine ⟨H,(fun i _ => by dsimp [H]; positivity),hbad,?_⟩
  have hr : (m:ℝ) ≤ ∑ i ∈ range 144, (height k i : ℝ) := by exact_mod_cast hsum k hk
  dsimp only [H]
  rw [← Finset.sum_div]
  gcongr

end
end EHP

open Polynomial Complex Finset Metric Set EHP EHP.Certificates
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro n hn hh F hF hd hc hcap hlin
  have hcen : EHP.IsCentered F := by change F.coeff (F.natDegree-1)=0; rwa [hd]
  interval_cases n
  · have hfull (j : ℕ) (hj : 2 ≤ j) (hjn : j ≤ 8) : ‖F.coeff j‖ ≤ (octicStripCaps j:ℝ) := by
      have h := hcap j hj hjn
      interval_cases j <;> norm_num [octicStripCaps] at h ⊢ <;> exact h
    obtain ⟨H,hH,hbad,hgap⟩ := octic_grid_witness F hF hd hcen (by simpa using hlin) hfull
    refine ⟨256,by decide,H,hH,?_,?_⟩
    · simpa [normalizedSliceDerivative,realSlice,EHP.imaginaryPart,hd] using hbad
    · simpa using hgap
  · have hfull (j : ℕ) (hj : 2 ≤ j) (hjn : j ≤ 9) : ‖F.coeff j‖ ≤ (nonicDescentCaps j:ℝ) := by
      have h := hcap j hj hjn
      interval_cases j <;> norm_num [nonicDescentCaps] at h ⊢ <;> exact h
    have hl : ((4/13:ℚ):ℝ) ≤ ‖F.coeff 1‖ := by simpa using hlin
    obtain ⟨H,hH,hbad,hgap⟩ := nonic_grid_witness nonicDescentCaps (4/13) 512 (by decide) F hF hd hcen hl hfull NonicDescentStrips.cellHeight 9661
      (fun k _ i _ => NonicDescentStrips.height_checked _ _ (stripGridX_lt i) (stripGridY_lt k i))
      (fun k hk => NonicDescentStrips.area_checked ⟨k,hk⟩)
    refine ⟨144,by decide,H,hH,?_,?_⟩
    · simpa [normalizedSliceDerivative,realSlice,EHP.imaginaryPart,hd] using hbad
    · exact lt_of_lt_of_le (by norm_num; linarith only [Real.pi_gt_d2]) hgap
