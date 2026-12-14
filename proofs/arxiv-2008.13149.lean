import OMAStatements.S_arxiv_2008_13149
import Mathlib

open scoped BigOperators
open Finset

private noncomputable def T (m : ℕ) (q z : ℂ) : ℂ :=
  ∑ k ∈ range (2*m),
    (1 + z^(2*m)) / ((1-q^(2*k+1)*z) * (1-(q^(2*k+1))⁻¹*z))

def pow2 (r : ℕ) : ℕ := 2^r

private noncomputable def trSum (m : ℕ) (q z : ℂ) : ℂ :=
  ∑ k ∈ range m, (1+z^(2*m))/((1-q^(2*k+1)*z)*(1-(q^(2*k+1))⁻¹*z))

private lemma denOK (m : ℕ) (q z : ℂ) (hq : q^(2*m) = -1)
    (hz : z^(2*m) ≠ -1) (k : ℕ) :
    (1-q^(2*k+1)*z)*(1-(q^(2*k+1))⁻¹*z) ≠ 0 := by
  have ha : (q^(2*k+1))^(2*m) = -1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hq]
    exact (show Odd (2*k+1) from ⟨k, by omega⟩).neg_one_pow
  intro h
  apply hz
  rcases mul_eq_zero.mp h with h | h
  · have he := congrArg (fun x : ℂ => x^(2*m)) (eq_of_sub_eq_zero h)
    simp only [one_pow, mul_pow, ha] at he
    linear_combination he
  · have he := congrArg (fun x : ℂ => x^(2*m)) (eq_of_sub_eq_zero h)
    simp only [one_pow, mul_pow, inv_pow, ha, inv_neg, inv_one] at he
    linear_combination he

private lemma interleave (m : ℕ) (x : ℂ) :
    (1+x) * ∑ j ∈ range m, x^(2*j) = ∑ j ∈ range (2*m), x^j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1) = (2*m+1)+1 by omega, sum_range_succ, sum_range_succ (fun j => x^j), sum_range_succ (fun j => x^j), mul_add, ih, pow_succ]
    ring

private lemma pairterm (a z c : ℂ) (ha : a ≠ 0)
    (h : (1-a^2*z^2)*(1-(a^2)⁻¹*z^2) ≠ 0) :
    c / ((1-a*z)*(1-a⁻¹*z)) + c / ((1-(-a⁻¹)*z)*(1-(-a⁻¹)⁻¹*z)) =
      2*(1+z^2)*(c / ((1-a^2*z^2)*(1-(a^2)⁻¹*z^2))) := by
  have e : (1-a^2*z^2)*(1-(a^2)⁻¹*z^2) = ((1-a*z)*(1-a⁻¹*z))*((1+a*z)*(1+a⁻¹*z)) := by rw [← inv_pow]; ring
  rw [e] at h ⊢
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp h
  simp only [inv_neg, inv_inv, neg_mul, sub_neg_eq_add, mul_comm (1+a⁻¹*z) (1+a*z)]
  rw [div_add_div _ _ h₁ h₂, ← mul_div_assoc]
  congr 1
  field_simp [ha] <;> ring

private lemma halving (m : ℕ) (q z : ℂ) (hq : q^(2*(m+m)) = -1)
    (hz : z^(2*(m+m)) ≠ -1) :
    trSum (m+m) q z = 2*(1+z^2)*trSum m (q^2) (z^2) := by
  have ep (v : ℂ) : (v^2)^(2*m) = v^(2*(m+m)) := by rw [← pow_mul]; congr 1 <;> omega
  have q0 : q ≠ 0 := by
    intro e
    subst q
    cases m <;> norm_num at hq
  unfold trSum
  rw [sum_range_add, ← sum_range_reflect (fun k => (1+z^(2*(m+m)))/((1-q^(2*(m+k)+1)*z)*(1-(q^(2*(m+k)+1))⁻¹*z))) m, ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro k hk
  have hk' := mem_range.mp hk
  have e : q^(2*(m+(m-1-k))+1) = -(q^(2*k+1))⁻¹ := by
    rw [← neg_one_mul ((q^(2*k+1))⁻¹), eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ q0), ← pow_add]
    convert hq using 2 <;> omega
  have eqp : (q^2)^(2*k+1) = (q^(2*k+1))^2 := by rw [← pow_mul, Nat.mul_comm, pow_mul]
  have hd := denOK m (q^2) (z^2) (by rwa [ep]) (by rwa [ep]) k
  rw [eqp] at hd
  rw [e, ep, eqp]
  exact pairterm _ _ _ (pow_ne_zero _ q0) hd

private lemma trPow (r : ℕ) (q z : ℂ) (hq : q^(2*2^r) = -1) (hz : z^(2*2^r) ≠ -1) :
    trSum (2^r) q z = (2^r : ℂ)* ∑ j ∈ range (2^r), z^(2*j) := by
  induction r generalizing q z with
  | zero =>
    norm_num [trSum] at hq hz ⊢
    have hqi : q⁻¹ = -q := by
      have hq0 : q ≠ 0 := by intro e; simp [e] at hq
      apply (mul_left_cancel₀ hq0)
      rw [mul_inv_cancel₀ hq0, mul_neg, ← sq, hq, neg_neg]
    rw [hqi]
    have hd : (1-q*z)*(1- -q*z) = 1+z^2 := by linear_combination -z^2*hq
    rw [hd, div_self]
    intro h
    apply hz
    linear_combination h
  | succ r ih =>
    have hm : 2^(r+1) = 2^r + 2^r := by rw [pow_succ]; omega
    have ep (v : ℂ) : (v^2)^(2*2^r) = v^(2*2^(r+1)) := by rw [← pow_mul, hm]; congr 1 <;> omega
    rw [hm] at hq hz
    rw [hm, halving _ _ _ hq hz, ih (q^2) (z^2) (by rwa [ep, hm]) (by rwa [ep, hm])]
    have hi := interleave (2^r) (z^2)
    simp only [← pow_mul] at hi ⊢
    rw [show 2^r+2^r = 2*2^r by omega, ← hi]
    rw [pow_succ]
    ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_13149.main := by
  intro n hn z hz
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [Nat.add_one_sub_one]
  have hm : 2*2^r = 2^(r+1) := by rw [pow_succ, Nat.mul_comm]
  have hq : (Complex.exp (Real.pi * Complex.I / 2^(r+1)))^(2*2^r) = -1 := by
    rw [hm, ← Complex.exp_nat_mul, Nat.cast_pow, Nat.cast_ofNat]
    convert Complex.exp_pi_mul_I using 2
    field_simp
  have ht := trPow r _ z hq (by rwa [hm])
  unfold trSum at ht
  rw [hm] at ht
  constructor
  · rw [ht, ← mul_assoc, one_div, inv_mul_cancel₀ (pow_ne_zero r (by norm_num : (2:ℂ) ≠ 0)), one_mul]
  · intro h
    apply (div_eq_iff (sub_ne_zero.mpr h.symm)).2
    rw [← hm]
    simp only [pow_mul]
    linear_combination geom_sum_mul (z^2) (2^r)
