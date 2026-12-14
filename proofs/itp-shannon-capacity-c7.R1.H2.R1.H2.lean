import OMAReductions.R_itp_shannon_capacity_c7_R1_H2_R1

/-!
# Strict rounding for odd-cycle Lovász numbers

For odd n ≥ 7, the primitive (2n)-th roots with arguments π/n and π + 2π/n
have the same minimal polynomial over the rationals. The corresponding real
values of the Lovász expression lie in (0, n) and below -n respectively.
If a positive power were an integer, the same rational polynomial relation
would force their absolute values to agree. This formalizes the conjugacy
argument in the team's note on finite-power nonattainment.

Credit: @Namedx2
-/

-- uses note #571694

open OMA.S_itp_shannon_capacity_c7 Polynomial

namespace OddCycleRounding

private noncomputable def point (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

private noncomputable def relation (n m a : ℕ) : ℚ[X] :=
  ((n : ℚ[X]) * (X ^ 2 + 1)) ^ m - (a : ℚ[X]) * ((X + 1) ^ 2) ^ m

private theorem point_identity (t : ℝ) :
    point t ^ 2 + 1 = 2 * point t * (Real.cos t : ℂ) := by
  rw [Complex.ofReal_cos, Complex.cos, neg_mul, Complex.exp_neg]
  change point t ^ 2 + 1 = 2 * point t * ((point t + (point t)⁻¹) / 2)
  have hz : point t ≠ 0 := Complex.exp_ne_zero _
  field_simp [hz]

/-- A rational polynomial encodes the assertion that a power of the theta expression is integral. -/
private theorem eval_relation (t : ℝ) (n m a : ℕ) :
    aeval (point t) (relation n m a) = 0 ↔
      ((n : ℝ) * Real.cos t) ^ m = a * (1 + Real.cos t) ^ m := by
  let z := point t
  let c : ℂ := Real.cos t
  have hs : z ^ 2 + 1 = 2 * z * c := point_identity t
  have hd : (z + 1) ^ 2 = 2 * z * (1 + c) := by linear_combination hs
  have hn : (n : ℂ) * (z ^ 2 + 1) = 2 * z * (n * c) := by rw [hs]; ring
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  have hf : (2 * z) ^ m ≠ 0 := pow_ne_zero _ (mul_ne_zero (by norm_num) hz)
  simp only [relation, map_sub, map_pow, map_mul, map_natCast, map_add, aeval_X, map_one, sub_eq_zero]
  change ((n : ℂ) * (z ^ 2 + 1)) ^ m = (a : ℂ) * ((z + 1) ^ 2) ^ m ↔ _
  rw [hn, hd, mul_pow, mul_pow (2 * z) (1 + c), mul_left_comm (a : ℂ), mul_right_inj' hf]
  dsimp only [c]
  norm_cast

private theorem transfer {N : ℕ} (hN : 0 < N) {x y : ℂ}
    (hx : IsPrimitiveRoot x N) (hy : IsPrimitiveRoot y N) (P : ℚ[X])
    (h : aeval x P = 0) : aeval y P = 0 := by
  apply minpoly.dvd_iff.mp
  rw [← cyclotomic_eq_minpoly_rat hy hN, cyclotomic_eq_minpoly_rat hx hN]
  exact minpoly.dvd_iff.mpr h

private theorem primitive_point (N s : ℕ) (hN : 0 < N) (hs : s.Coprime N) :
    IsPrimitiveRoot (point (2 * Real.pi * s / N)) N := by
  convert Complex.isPrimitiveRoot_exp_of_coprime s N hN.ne' hs using 1
  unfold point
  congr 1
  push_cast
  ring

private theorem cycle_angles (k : ℕ) :
    let n := 2 * k + 1
    IsPrimitiveRoot (point (Real.pi / n)) (2 * n) ∧
      IsPrimitiveRoot (point (2 * Real.pi / n + Real.pi)) (2 * n) := by
  let n := 2 * k + 1
  change IsPrimitiveRoot (point (Real.pi / n)) (2 * n) ∧ _
  have hn : 0 < n := by dsimp [n]; omega
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hN : 0 < 2 * n := by omega
  have hodd : Odd n := ⟨k, rfl⟩
  have hc : (n + 2).Coprime (2 * n) := by
    apply Nat.Coprime.mul_right
    · exact (show Odd (n + 2) from ⟨k + 1, by dsimp [n]; omega⟩).coprime_two_right
    · simpa only [Nat.coprime_self_add_left] using hodd.coprime_two_left
  constructor
  · convert primitive_point (2 * n) 1 hN (Nat.coprime_one_left _) using 2
    push_cast
    field_simp
  · change IsPrimitiveRoot (point (2 * Real.pi / n + Real.pi)) (2 * n)
    convert primitive_point (2 * n) (n + 2) hN hc using 2
    push_cast
    field_simp
    ring

private theorem first_cos_pos {n : ℕ} (hn : 2 < n) : 0 < Real.cos (Real.pi / n) := by
  have hnR : (2 : ℝ) < n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  apply Real.cos_pos_of_mem_Ioo
  constructor
  · linarith [div_pos Real.pi_pos hnpos, Real.pi_pos]
  · apply (div_lt_div_iff₀ hnpos (by norm_num : (0 : ℝ) < 2)).2
    nlinarith [mul_pos Real.pi_pos (sub_pos.mpr hnR)]

theorem theta_pow_ne_nat (k m a : ℕ) (hk : 3 ≤ k) (hm : 0 < m) :
    lovaszThetaOddCycle (2 * k + 1) ^ m ≠ (a : ℝ) := by
  let n := 2 * k + 1
  let t := Real.pi / (n : ℝ)
  let c := Real.cos t
  let u := 2 * Real.pi / (n : ℝ)
  let b := Real.cos u
  have hn : (6 : ℝ) < n := by exact_mod_cast (show 6 < n by dsimp [n]; omega)
  have hnpos : (0 : ℝ) < n := by linarith
  have hc : 0 < c := first_cos_pos (n := n) (by dsimp [n]; omega)
  have hupos : 0 < u := div_pos (by positivity) hnpos
  have hult : u < Real.pi / 3 := by
    apply (div_lt_div_iff₀ hnpos (by norm_num : (0 : ℝ) < 3)).2
    nlinarith [mul_pos Real.pi_pos (sub_pos.mpr hn)]
  have hhalf : (1 : ℝ)/2 < b := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi hupos.le (by linarith [Real.pi_pos]) hult
  have hb : b < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) hupos
  have hfirst : 0 < 1 + c := by linarith
  have hsecond : 0 < 1 - b := by linarith
  let v := (n : ℝ) * c/(1 + c)
  let w := (n : ℝ) * (-b)/(1 - b)
  have hv : 0 ≤ v := (div_pos (mul_pos hnpos hc) hfirst).le
  have hvlt : v < n := by
    apply (div_lt_iff₀ hfirst).2
    nlinarith
  have hwlt : w < -(n : ℝ) := by
    apply (div_lt_iff₀ hsecond).2
    nlinarith [mul_pos hnpos (show 0 < b - 1 / 2 by linarith)]
  change v ^ m ≠ a
  intro ha
  obtain ⟨hz, hz'⟩ := cycle_angles k
  have first : ((n : ℝ) * c) ^ m = (a : ℝ) * (1 + c) ^ m := by
    simpa only [v, div_pow, div_eq_iff (pow_ne_zero m hfirst.ne')] using ha
  have hpoly := (eval_relation t n m a).2 first
  have hconj := transfer (N := 2 * n) (by dsimp [n]; omega) hz hz' _ hpoly
  have last := (eval_relation (u + Real.pi) n m a).1 hconj
  rw [Real.cos_add_pi] at last
  change ((n : ℝ) * (-b)) ^ m = (a : ℝ) * (1 + -b) ^ m at last
  have hw : w ^ m = a := by
    dsimp only [w]
    rw [div_pow, div_eq_iff (pow_ne_zero m hsecond.ne')]
    simpa only [sub_eq_add_neg] using last
  have heq : |w| ^ m = v ^ m := by
    simpa only [← abs_pow, abs_of_nonneg (pow_nonneg hv m)] using congrArg abs (hw.trans ha.symm)
  have habs := (pow_left_inj₀ (abs_nonneg w) hv hm.ne').mp heq
  rw [abs_of_neg (by linarith : w < 0)] at habs
  linarith

end OddCycleRounding

theorem OMA.solution : OMA.R_itp_shannon_capacity_c7_R1_H2_R1.H2 := by
  intro k hk m hm
  have hc := OddCycleRounding.first_cos_pos (n := 2 * k + 1) (by omega)
  have hθ : 0 ≤ lovaszThetaOddCycle (2 * k + 1) := by
    unfold lovaszThetaOddCycle
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hc.le) (by linarith)
  exact lt_of_le_of_ne (Nat.floor_le (pow_nonneg hθ m))
    (OddCycleRounding.theta_pow_ne_nat k m _ hk hm).symm
