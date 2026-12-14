import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R3.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R3.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1
-- Credit: @ryanchard

open Real Set
open scoped BigOperators Pointwise Finset Classical

namespace OMA.TickE142F


noncomputable abbrev chi (N : ℕ) [NeZero N] : AddChar (ZMod N) ℂ := ZMod.stdAddChar

variable {N : ℕ} [NeZero N]

lemma chi_star (a : ZMod N) : star (chi N a) = chi N (-a) := by
  rw [Complex.star_def]
  simp only [chi, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv]
  rw [← Circle.coe_inv, Circle.coe_inv_eq_conj]

lemma orth (b : ZMod N) : ∑ r : ZMod N, chi N (r * b) = if b = 0 then (N : ℂ) else 0 := by
  rw [AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar N)]
  simp [ZMod.card]

lemma parseval (u v : ZMod N → ℂ) :
    ∑ r : ZMod N, (∑ x, u x * chi N (r * x)) * star (∑ z, v z * chi N (r * z)) =
      (N : ℂ) * ∑ x, u x * star (v x) := by
  have key : ∀ r x z : ZMod N, u x * chi N (r * x) * star (v z * chi N (r * z)) =
      u x * star (v z) * chi N (r * (x - z)) := by
    intro r x z
    rw [star_mul', chi_star, mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]
    ring
  calc ∑ r : ZMod N, (∑ x, u x * chi N (r * x)) * star (∑ z, v z * chi N (r * z))
      = ∑ r : ZMod N, ∑ x, ∑ z, u x * star (v z) * chi N (r * (x - z)) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [star_sum, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => key r x z
    _ = ∑ x, ∑ z, u x * star (v z) * ∑ r : ZMod N, chi N (r * (x - z)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ x, u x * star (v x) * N := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp_rw [orth, sub_eq_zero]
        simp
    _ = (N : ℂ) * ∑ x, u x * star (v x) := by
        rw [← Finset.sum_mul, mul_comm]

lemma mul_star_eq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma parseval_norm (u : ZMod N → ℂ) :
    ∑ r : ZMod N, ‖∑ x, u x * chi N (r * x)‖ ^ 2 = (N : ℝ) * ∑ x, ‖u x‖ ^ 2 := by
  have h := parseval u u
  simp_rw [mul_star_eq] at h
  exact_mod_cast h

lemma shift_sum (G : ZMod N → ℂ) (h r : ZMod N) :
    star (∑ z, G (z + h) * chi N (r * z)) = chi N (r * h) * star (∑ y, G y * chi N (r * y)) := by
  have e : ∑ z, G (z + h) * chi N (r * z) = ∑ y, G y * chi N (r * (y - h)) := by
    exact Fintype.sum_equiv (Equiv.addRight h) _ _ (fun z => by simp)
  rw [e]
  have e2 : ∑ y, G y * chi N (r * (y - h)) = chi N (-(r * h)) * ∑ y, G y * chi N (r * y) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]
    ring
  rw [e2, star_mul', chi_star, neg_neg]

lemma corr_eq (F G : ZMod N → ℂ) (h : ZMod N) :
    (N : ℂ) * ∑ x, F x * star (G (x + h)) =
      ∑ r : ZMod N, ((∑ x, F x * chi N (r * x)) * star (∑ y, G y * chi N (r * y))) * chi N (h * r) := by
  rw [← parseval F (fun x => G (x + h))]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [shift_sum, mul_comm h r]
  ring

lemma norm_fourier_le (F : ZMod N → ℂ) (hF : ∀ x, ‖F x‖ ≤ 1) (r : ZMod N) :
    ‖∑ x, F x * chi N (r * x)‖ ≤ N := by
  calc ‖∑ x, F x * chi N (r * x)‖ ≤ ∑ x : ZMod N, ‖F x * chi N (r * x)‖ := norm_sum_le _ _
    _ ≤ ∑ x : ZMod N, (1 : ℝ) := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [norm_mul]
        have : ‖chi N (r * x)‖ = 1 := by
          rw [chi, ZMod.stdAddChar_apply, Circle.norm_coe]
        rw [this, mul_one]; exact hF x
    _ = N := by simp [ZMod.card]

theorem mainN (N : ℕ) [NeZero N] (y : ℝ) (F G : ZMod N → ℂ) (S : Finset (ZMod N)) (hF : ∀ x, ‖F x‖ ≤ 1) (hG : ∀ x, ‖G x‖ ≤ 1)
 (hS : exp (-y)*N ≤ #S) (hcorr : ∀ h ∈ S, exp (-y) ≤ ‖𝔼 x, F x*star (G (x+h))‖) :
 ∃ θ : ℝ, exp (-(3*y)) ≤ ‖𝔼 x : ZMod N, F x*Complex.exp ((2*π*θ*x.val : ℝ)*Complex.I)‖ := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hcard : (Finset.univ : Finset (ZMod N)).card = N := by simp [ZMod.card]
  set a : ZMod N → ℂ := fun r => ∑ x, F x * chi N (r * x) with ha
  set b : ZMod N → ℂ := fun r => ∑ x, G x * chi N (r * x) with hb
  obtain ⟨r0, -, hr0⟩ := Finset.exists_max_image Finset.univ (fun r => ‖a r‖) Finset.univ_nonempty
  set M := ‖a r0‖ with hM
  -- expectation formula
  have hexp : ∀ f : ZMod N → ℂ, ‖𝔼 x, f x‖ = ‖∑ x, f x‖ / N := by
    intro f
    rw [Finset.expect_eq_sum_div_card, hcard, norm_div, Complex.norm_natCast]
  -- correlation lower bound
  have hC : ∀ h ∈ S, (N : ℝ) * exp (-y) ≤ ‖∑ x, F x * star (G (x + h))‖ := by
    intro h hh
    have := hcorr h hh
    rw [hexp, le_div_iff₀ hN0] at this
    linarith
  -- identity
  have hid : ∑ h : ZMod N, ‖(N : ℂ) * ∑ x, F x * star (G (x + h))‖ ^ 2 =
      (N : ℝ) * ∑ r : ZMod N, (‖a r‖ * ‖b r‖) ^ 2 := by
    simp_rw [corr_eq F G]
    rw [parseval_norm (fun r => a r * star (b r))]
    simp
  have hb2 : ∑ r : ZMod N, ‖b r‖ ^ 2 ≤ (N : ℝ) * N := by
    rw [parseval_norm G]
    have : ∑ x : ZMod N, ‖G x‖ ^ 2 ≤ ∑ x : ZMod N, (1 : ℝ) := by
      refine Finset.sum_le_sum fun x _ => ?_
      have := hG x
      have := norm_nonneg (G x)
      nlinarith
    have h1 : ∑ x : ZMod N, (1 : ℝ) = N := by simp [ZMod.card]
    rw [h1] at this
    exact mul_le_mul_of_nonneg_left this hN0.le
  have hupper : ∑ r : ZMod N, (‖a r‖ * ‖b r‖) ^ 2 ≤ M ^ 2 * (N * N) := by
    calc ∑ r : ZMod N, (‖a r‖ * ‖b r‖) ^ 2 ≤ ∑ r : ZMod N, M ^ 2 * ‖b r‖ ^ 2 := by
          refine Finset.sum_le_sum fun r _ => ?_
          rw [mul_pow]
          have h1 := hr0 r (Finset.mem_univ r)
          have h2 : ‖a r‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          exact mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = M ^ 2 * ∑ r : ZMod N, ‖b r‖ ^ 2 := by rw [Finset.mul_sum]
      _ ≤ M ^ 2 * (N * N) := mul_le_mul_of_nonneg_left hb2 (by positivity)
  have hlower : (N : ℝ) ^ 2 * (#S * ((N : ℝ) * exp (-y)) ^ 2) ≤
      ∑ h : ZMod N, ‖(N : ℂ) * ∑ x, F x * star (G (x + h))‖ ^ 2 := by
    simp_rw [norm_mul, Complex.norm_natCast, mul_pow]
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc (#S : ℝ) * ((N : ℝ) ^ 2 * exp (-y) ^ 2) = ∑ h ∈ S, ((N : ℝ) ^ 2 * exp (-y) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ h ∈ S, ‖∑ x, F x * star (G (x + h))‖ ^ 2 := by
          refine Finset.sum_le_sum fun h hh => ?_
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by positivity) (hC h hh) 2
      _ ≤ ∑ h : ZMod N, ‖∑ x, F x * star (G (x + h))‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ => by positivity)
  have hMle : M ≤ N := norm_fourier_le F hF r0
  have hM0 : 0 ≤ M := norm_nonneg _
  have hey : 0 < exp (-y) := exp_pos _
  -- combine
  have hkey : (N : ℝ) ^ 2 * exp (-(3 * y)) ≤ M ^ 2 := by
    have h3 : exp (-(3 * y)) = exp (-y) * exp (-y) ^ 2 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
    have hS' : exp (-y) * N * ((N : ℝ) * exp (-y)) ^ 2 ≤ #S * ((N : ℝ) * exp (-y)) ^ 2 :=
      mul_le_mul_of_nonneg_right hS (by positivity)
    have := hlower.trans (hid.le.trans (mul_le_mul_of_nonneg_left hupper hN0.le))
    rw [h3]
    have hN2 : (0 : ℝ) < N ^ 3 := by positivity
    have : (N : ℝ) ^ 3 * ((N : ℝ) ^ 2 * (exp (-y) * exp (-y) ^ 2)) ≤ (N : ℝ) ^ 3 * M ^ 2 := by
      nlinarith
    exact le_of_mul_le_mul_left this hN2
  refine ⟨(r0.val : ℝ) / N, ?_⟩
  have hchar : ∀ x : ZMod N, Complex.exp ((2 * π * ((r0.val : ℝ) / N) * x.val : ℝ) * Complex.I) =
      chi N (r0 * x) := by
    intro x
    have e : r0 * x = ((r0.val * x.val : ℕ) : ZMod N) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [e, chi, ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
    congr 1
    push_cast
    field_simp
  simp_rw [hchar]
  rw [hexp]
  change exp (-(3 * y)) ≤ M / N
  rw [le_div_iff₀ hN0]
  have : (N : ℝ) * (exp (-(3 * y)) * N) ≤ (N : ℝ) * M := by nlinarith
  exact le_of_mul_le_mul_left this hN0

end OMA.TickE142F

open OMA.TickE142F in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n y F G S hF hG hS hcorr
  exact mainN (n : ℕ) y F G S hF hG hS hcorr
