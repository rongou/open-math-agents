import OMAStatements.S_oeis_a072633

private abbrev D676 : ℝ := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev D670 : ℝ := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000



open Finset

namespace PowerSumScratch

theorem exp_quadratic_cubic (x : ℝ) (hx : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + |x| ^ 3 := by
  by_cases h : x ≤ 0
  · let y : ℝ := -x
    have hy : 0 ≤ y := by dsimp [y]; linarith
    have he := Real.quadratic_le_exp_of_nonneg hy
    have hp : 0 < Real.exp y := Real.exp_pos y
    have hb : 0 ≤ 1 - y + y ^ 2 / 2 := by nlinarith [sq_nonneg (y - 1)]
    have hmul : 0 ≤ (Real.exp y - (1 + y + y ^ 2 / 2)) * (1 - y + y ^ 2 / 2) :=
      mul_nonneg (sub_nonneg.mpr he) hb
    have hinv : (Real.exp y)⁻¹ ≤ 1 - y + y ^ 2 / 2 := by
      rw [← one_div, div_le_iff₀ hp]
      nlinarith [sq_nonneg (y ^ 2)]
    have habs : 0 ≤ |x| ^ 3 := by positivity
    have hexp : Real.exp x = (Real.exp y)⁻¹ := by
      rw [show x = -y by dsimp [y]; ring, Real.exp_neg]
    rw [hexp]
    dsimp [y] at hinv
    nlinarith
  · have hx0 : 0 ≤ x := by linarith
    have hx1 : x ≤ 1 := by linarith
    have hbound := Real.exp_bound' hx0 hx1 (n := 3) (by norm_num)
    norm_num [Finset.sum_range_succ] at hbound
    rw [abs_of_nonneg hx0]
    nlinarith [mul_nonneg (sq_nonneg x) hx0]

theorem log_one_sub_cubic (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Real.log (1 - x) ≤ -x - x ^ 2 / 2 - x ^ 3 / 3 := by
  have habs : |x| < 1 := by simpa [abs_of_nonneg hx0] using hx1
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one habs
  have hl := hs.summable.sum_le_tsum (Finset.range 3) (fun i hi => by positivity)
  rw [hs.tsum_eq] at hl
  norm_num [Finset.sum_range_succ] at hl
  linarith

theorem inf_ne_of_not_mem {S : Set ℕ} {m : ℕ} (hm : 0 < m) (hfail : m ∉ S) :
    sInf S ≠ m := by
  intro h
  have hs : S.Nonempty := by
    by_contra hn
    have he : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
    rw [he, Nat.sInf_empty] at h
    omega
  have hmem : sInf S ∈ S := Nat.sInf_mem hs
  rw [h] at hmem
  exact hfail hmem

theorem exp_quadratic_remainder {x v U V E R : ℝ} (hx : x ≤ 1 / 2)
    (hU : |x| ≤ U) (hV : |v| ≤ V) (hE : |x - v| ≤ E)
    (hR : U ^ 3 + V * E + E ^ 2 / 2 ≤ R) :
    Real.exp x ≤ 1 + x + v ^ 2 / 2 + R := by
  have hU0 : 0 ≤ U := (abs_nonneg x).trans hU
  have hV0 : 0 ≤ V := (abs_nonneg v).trans hV
  have hE0 : 0 ≤ E := (abs_nonneg (x - v)).trans hE
  have hcub : |x| ^ 3 ≤ U ^ 3 := pow_le_pow_left₀ (abs_nonneg x) hU 3
  have hcross : v * (x - v) ≤ V * E := by
    calc
      v * (x - v) ≤ |v * (x - v)| := le_abs_self _
      _ = |v| * |x - v| := abs_mul _ _
      _ ≤ V * E := mul_le_mul hV hE (abs_nonneg _) hV0
  have hsq : (x - v) ^ 2 ≤ E ^ 2 := by
    rw [← sq_abs (x - v)]
    exact pow_le_pow_left₀ (abs_nonneg _) hE 2
  have hexp := exp_quadratic_cubic x hx
  nlinarith

theorem remainder_polynomial {t j : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hj : 1 ≤ j) :
    (3*t*j^3)^3 + (2*t*j^2) * ((7/3)*t^2*j^3) +
      ((7/3)*t^2*j^3)^2 / 2 ≤ 35*t^3*j^9 := by
  have hj0 : 0 ≤ j := by linarith
  have ht3 : 0 ≤ t^3 := by positivity
  have hj59 : j^5 ≤ j^9 := pow_le_pow_right₀ hj (by norm_num)
  have hj69 : j^6 ≤ j^9 := pow_le_pow_right₀ hj (by norm_num)
  have ht4 : t^4 ≤ t^3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht1) ht3]
  have hp5 : t^3*j^5 ≤ t^3*j^9 := mul_le_mul_of_nonneg_left hj59 ht3
  have hp6 : t^4*j^6 ≤ t^3*j^9 := by
    calc
      t^4*j^6 ≤ t^3*j^6 := mul_le_mul_of_nonneg_right ht4 (by positivity)
      _ ≤ t^3*j^9 := mul_le_mul_of_nonneg_left hj69 ht3
  nlinarith

theorem exp_polynomial_majorant {t a b d j : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 4) (hj : 1 ≤ j)
    (ha0 : 0 < a) (ha : a ≤ t / 2) (hb0 : 0 ≤ b) (hb : b ≤ t^2 / 3)
    (hd0 : 0 ≤ d) (hd : d ≤ 2*t) (hclose : |d - 3*a| ≤ 2*t^2)
    (hd2 : d^2 ≤ 2*a) :
    Real.exp (j*d - a*j^2 - b*j^3) ≤
      1 + (j*d - a*j^2 - b*j^3) + (a*(3*j-j^2))^2/2 + 35*t^3*j^9 := by
  let x := j*d - a*j^2 - b*j^3
  let v := a*(3*j-j^2)
  have hj0 : 0 ≤ j := by linarith
  have hj12 : j ≤ j^2 := by simpa using (pow_le_pow_right₀ hj (by norm_num : 1 ≤ 2))
  have hj13 : j ≤ j^3 := by simpa using (pow_le_pow_right₀ hj (by norm_num : 1 ≤ 3))
  have hj23 : j^2 ≤ j^3 := pow_le_pow_right₀ hj (by norm_num)
  have hj2 : 0 ≤ j^2 := by positivity
  have hj3 : 0 ≤ j^3 := by positivity
  have ht2 : 0 ≤ t^2 := sq_nonneg t
  have hb12 : b ≤ t/12 := by
    have hh := mul_nonneg ht0 (sub_nonneg.mpr ht1)
    nlinarith
  have hx : x ≤ 1/2 := by
    have hs := sq_nonneg (2*a*j-d)
    have hp : 0 ≤ 4*a*(b*j^3) := by positivity
    have hm : 4*a*x ≤ 2*a := by dsimp [x]; nlinarith
    nlinarith
  have hv : |v| ≤ 2*t*j^2 := by
    have htri : |3*j-j^2| ≤ 4*j^2 := by
      apply abs_le.mpr
      constructor <;> nlinarith
    calc
      |v| = a * |3*j-j^2| := by simp [v, abs_mul, abs_of_pos ha0]
      _ ≤ a * (4*j^2) := mul_le_mul_of_nonneg_left htri ha0.le
      _ ≤ (t/2) * (4*j^2) := mul_le_mul_of_nonneg_right ha (by positivity)
      _ = 2*t*j^2 := by ring
  have he : |x-v| ≤ (7/3)*t^2*j^3 := by
    have hlo : -(2*t^2) ≤ d-3*a := (abs_le.mp hclose).1
    have hhi : d-3*a ≤ 2*t^2 := (abs_le.mp hclose).2
    have hlo' := mul_le_mul_of_nonneg_left hlo hj0
    have hhi' := mul_le_mul_of_nonneg_left hhi hj0
    have hbj : 0 ≤ b*j^3 := by positivity
    have htri : |x-v| ≤ 2*t^2*j + b*j^3 := by
      apply abs_le.mpr
      dsimp [x, v]
      constructor <;> nlinarith
    have h1 : 2*t^2*j ≤ 2*t^2*j^3 := by gcongr
    have h2 : b*j^3 ≤ (t^2/3)*j^3 := mul_le_mul_of_nonneg_right hb hj3
    nlinarith
  have hxb : |x| ≤ 3*t*j^3 := by
    have h1 : 0 ≤ j*d := by positivity
    have h2 : 0 ≤ a*j^2 := by positivity
    have h3 : 0 ≤ b*j^3 := by positivity
    have htri : |x| ≤ j*d + a*j^2 + b*j^3 := by
      apply abs_le.mpr
      dsimp [x]
      constructor <;> nlinarith
    have h4 : j*d ≤ 2*t*j^3 := by
      calc
        j*d ≤ j*(2*t) := mul_le_mul_of_nonneg_left hd hj0
        _ ≤ j^3*(2*t) := mul_le_mul_of_nonneg_right hj13 (by positivity)
        _ = 2*t*j^3 := by ring
    have h5 : a*j^2 ≤ (t/2)*j^3 := by
      calc
        a*j^2 ≤ (t/2)*j^2 := mul_le_mul_of_nonneg_right ha hj2
        _ ≤ (t/2)*j^3 := mul_le_mul_of_nonneg_left hj23 (by positivity)
    have h6 : b*j^3 ≤ (t/12)*j^3 := mul_le_mul_of_nonneg_right hb12 hj3
    nlinarith
  have hr := remainder_polynomial ht0 (by linarith) hj
  have hm := exp_quadratic_remainder hx hxb hv he hr
  exact hm

end PowerSumScratch


open Finset

namespace MomentScratch

noncomputable def moment (k : ℕ) : ℝ :=
  ∑' j : ℕ, (j : ℝ) ^ k * (1 / 2 : ℝ) ^ j

theorem summable_moment (k : ℕ) :
    Summable (fun j : ℕ => (j : ℝ) ^ k * (1 / 2 : ℝ) ^ j) := by
  apply summable_pow_mul_geometric_of_norm_lt_one k
  norm_num

theorem moment_zero : moment 0 = 2 := by
  unfold moment
  simp only [pow_zero, one_mul]
  rw [tsum_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)]
  norm_num

theorem moment_one : moment 1 = 2 := by
  unfold moment
  simp only [pow_one]
  rw [tsum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)]
  norm_num

theorem choose_two_polynomial (j : ℕ) :
    2 * ((j + 2).choose 2 : ℝ) = (j : ℝ)^2 + 3 * j + 2 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (j + 2) 2
  simp [Nat.descFactorial, Nat.factorial] at h
  have hc : (((j + 1) * (j + 2) : ℕ) : ℝ) = 2 * ((j + 2).choose 2 : ℝ) := by
    exact_mod_cast h
  push_cast at hc
  nlinarith

theorem moment_two : moment 2 = 6 := by
  have h0 := hasSum_geometric_of_norm_lt_one (show ‖(1 / 2 : ℝ)‖ < 1 from by norm_num)
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
  have h2 := hasSum_choose_mul_geometric_of_norm_lt_one 2 (r := (1 / 2 : ℝ)) (by norm_num)
  have h := ((h2.mul_left 2).sub (h1.mul_left 3)).sub (h0.mul_left 2)
  have hsum : HasSum (fun j : ℕ => (j : ℝ)^2 * (1 / 2 : ℝ)^j) 6 := by
    have hval : 2 * (1 / (1 - (1 / 2 : ℝ)) ^ (2 + 1)) -
        3 * (1 / 2 / (1 - (1 / 2 : ℝ)) ^ 2) - 2 * (1 - (1 / 2 : ℝ))⁻¹ = 6 := by
      norm_num
    rw [hval] at h
    have hfun : (fun j : ℕ => (j : ℝ)^2 * (1 / 2 : ℝ)^j) =
        (fun j : ℕ => 2 * (((j + 2).choose 2 : ℝ) * (1 / 2 : ℝ)^j) -
          3 * ((j : ℝ) * (1 / 2 : ℝ)^j) - 2 * (1 / 2 : ℝ)^j) := by
      funext j
      have hc := congrArg (fun t : ℝ => t * (1 / 2 : ℝ)^j) (choose_two_polynomial j)
      nlinarith
    rw [hfun]
    exact h
  exact hsum.tsum_eq

theorem choose_three_polynomial (j : ℕ) :
    6 * ((j + 3).choose 3 : ℝ) =
      (j : ℝ)^3 + 6 * (j : ℝ)^2 + 11 * j + 6 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (j + 3) 3
  simp [Nat.descFactorial, Nat.factorial] at h
  have hc : (((j + 1) * ((j + 2) * (j + 3)) : ℕ) : ℝ) =
      6 * ((j + 3).choose 3 : ℝ) := by
    exact_mod_cast h
  push_cast at hc
  nlinarith

theorem moment_three : moment 3 = 26 := by
  have h0 := hasSum_geometric_of_norm_lt_one (show ‖(1 / 2 : ℝ)‖ < 1 from by norm_num)
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
  have h2 := (summable_moment 2).hasSum
  change HasSum _ (moment 2) at h2
  rw [moment_two] at h2
  have h3 := hasSum_choose_mul_geometric_of_norm_lt_one 3 (r := (1 / 2 : ℝ)) (by norm_num)
  have h := (((h3.mul_left 6).sub (h2.mul_left 6)).sub (h1.mul_left 11)).sub (h0.mul_left 6)
  have hsum : HasSum (fun j : ℕ => (j : ℝ)^3 * (1 / 2 : ℝ)^j) 26 := by
    have hval : 6 * (1 / (1 - (1 / 2 : ℝ)) ^ (3 + 1)) - 6 * 6 -
        11 * (1 / 2 / (1 - (1 / 2 : ℝ)) ^ 2) - 6 * (1 - (1 / 2 : ℝ))⁻¹ = 26 := by
      norm_num
    rw [hval] at h
    have hfun : (fun j : ℕ => (j : ℝ)^3 * (1 / 2 : ℝ)^j) =
        (fun j : ℕ => 6 * (((j + 3).choose 3 : ℝ) * (1 / 2 : ℝ)^j) -
          6 * ((j : ℝ)^2 * (1 / 2 : ℝ)^j) -
          11 * ((j : ℝ) * (1 / 2 : ℝ)^j) - 6 * (1 / 2 : ℝ)^j) := by
      funext j
      have hc := congrArg (fun t : ℝ => t * (1 / 2 : ℝ)^j) (choose_three_polynomial j)
      nlinarith
    rw [hfun]
    exact h
  exact hsum.tsum_eq

theorem choose_four_polynomial (j : ℕ) :
    24 * ((j + 4).choose 4 : ℝ) =
      (j : ℝ)^4 + 10 * (j : ℝ)^3 + 35 * (j : ℝ)^2 + 50 * j + 24 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (j + 4) 4
  simp [Nat.descFactorial, Nat.factorial] at h
  have hc : (((j + 1) * ((j + 2) * ((j + 3) * (j + 4))) : ℕ) : ℝ) =
      24 * ((j + 4).choose 4 : ℝ) := by
    exact_mod_cast h
  push_cast at hc
  nlinarith

theorem moment_four : moment 4 = 150 := by
  have h0 := hasSum_geometric_of_norm_lt_one (show ‖(1 / 2 : ℝ)‖ < 1 from by norm_num)
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
  have h2 := (summable_moment 2).hasSum
  change HasSum _ (moment 2) at h2
  rw [moment_two] at h2
  have h3 := (summable_moment 3).hasSum
  change HasSum _ (moment 3) at h3
  rw [moment_three] at h3
  have h4 := hasSum_choose_mul_geometric_of_norm_lt_one 4 (r := (1 / 2 : ℝ)) (by norm_num)
  have h := ((((h4.mul_left 24).sub (h3.mul_left 10)).sub (h2.mul_left 35)).sub
    (h1.mul_left 50)).sub (h0.mul_left 24)
  have hsum : HasSum (fun j : ℕ => (j : ℝ)^4 * (1 / 2 : ℝ)^j) 150 := by
    have hval : 24 * (1 / (1 - (1 / 2 : ℝ)) ^ (4 + 1)) - 10 * 26 - 35 * 6 -
        50 * (1 / 2 / (1 - (1 / 2 : ℝ)) ^ 2) - 24 * (1 - (1 / 2 : ℝ))⁻¹ = 150 := by
      norm_num
    rw [hval] at h
    have hfun : (fun j : ℕ => (j : ℝ)^4 * (1 / 2 : ℝ)^j) =
        (fun j : ℕ => 24 * (((j + 4).choose 4 : ℝ) * (1 / 2 : ℝ)^j) -
          10 * ((j : ℝ)^3 * (1 / 2 : ℝ)^j) - 35 * ((j : ℝ)^2 * (1 / 2 : ℝ)^j) -
          50 * ((j : ℝ) * (1 / 2 : ℝ)^j) - 24 * (1 / 2 : ℝ)^j) := by
      funext j
      have hc := congrArg (fun t : ℝ => t * (1 / 2 : ℝ)^j) (choose_four_polynomial j)
      nlinarith
    rw [hfun]
    exact h
  exact hsum.tsum_eq

theorem moment_nine_le : moment 9 ≤ 371589120 := by
  have hp (j : ℕ) : (j : ℝ)^9 ≤ (Nat.factorial 9 : ℝ) * ((j + 9).choose 9 : ℝ) := by
    have hchoose := Nat.pow_le_choose (α := ℝ) 9 (j + 9)
    have heq : j + 9 + 1 - 9 = j + 1 := by omega
    rw [heq] at hchoose
    have hpow : (j : ℝ)^9 ≤ ((j + 1 : ℕ) : ℝ)^9 := by
      gcongr
      exact_mod_cast Nat.le_succ j
    have hfac : (0 : ℝ) < (Nat.factorial 9 : ℝ) := by norm_num
    have h := (div_le_iff₀ hfac).mp hchoose
    nlinarith
  have hg := summable_choose_mul_geometric_of_norm_lt_one 9
    (r := (1 / 2 : ℝ)) (by norm_num)
  have hle := (summable_moment 9).tsum_le_tsum
    (fun j => by
      have hj := hp j
      have hq : 0 ≤ (1 / 2 : ℝ)^j := by positivity
      have hprod := mul_nonneg (sub_nonneg.mpr hj) hq
      nlinarith) (hg.mul_left (Nat.factorial 9 : ℝ))
  have hsum : (∑' j : ℕ, ((j + 9).choose 9 : ℝ) * (1 / 2 : ℝ)^j) = 2^10 := by
    rw [tsum_choose_mul_geometric_of_norm_lt_one 9 (r := (1 / 2 : ℝ)) (by norm_num)]
    norm_num
  change (∑' j : ℕ, (j : ℝ)^9 * (1 / 2 : ℝ)^j) ≤ _ at hle
  rw [tsum_mul_left, hsum] at hle
  norm_num at hle
  exact hle

end MomentScratch

namespace AssemblyScratch

noncomputable def major (t a b d : ℝ) (j : ℕ) : ℝ :=
  (1 / 2 : ℝ)^j * (1 + ((j : ℝ)*d - a*(j : ℝ)^2 - b*(j : ℝ)^3) +
    (a*(3*(j : ℝ)-(j : ℝ)^2))^2/2 + 35*t^3*(j : ℝ)^9)

theorem major_has_sum (t a b d : ℝ) :
    HasSum (major t a b d)
      (2 + 2*d - 6*a - 26*b + 24*a^2 + 35*t^3*MomentScratch.moment 9) := by
  have h0 := (MomentScratch.summable_moment 0).hasSum
  change HasSum _ (MomentScratch.moment 0) at h0
  rw [MomentScratch.moment_zero] at h0
  have h1 := (MomentScratch.summable_moment 1).hasSum
  change HasSum _ (MomentScratch.moment 1) at h1
  rw [MomentScratch.moment_one] at h1
  have h2 := (MomentScratch.summable_moment 2).hasSum
  change HasSum _ (MomentScratch.moment 2) at h2
  rw [MomentScratch.moment_two] at h2
  have h3 := (MomentScratch.summable_moment 3).hasSum
  change HasSum _ (MomentScratch.moment 3) at h3
  rw [MomentScratch.moment_three] at h3
  have h4 := (MomentScratch.summable_moment 4).hasSum
  change HasSum _ (MomentScratch.moment 4) at h4
  rw [MomentScratch.moment_four] at h4
  have h9 := (MomentScratch.summable_moment 9).hasSum
  change HasSum _ (MomentScratch.moment 9) at h9
  have h := ((((h0.add (h1.mul_left d)).sub (h2.mul_left a)).sub (h3.mul_left b)).add
    (((h2.mul_left 9).sub (h3.mul_left 6)).add h4 |>.mul_left (a^2/2))).add
      (h9.mul_left (35*t^3))
  have hval : 2 + d*2 - a*6 - b*26 + (a^2/2)*(9*6 - 6*26 + 150) +
      (35*t^3)*MomentScratch.moment 9 =
      2 + 2*d - 6*a - 26*b + 24*a^2 + 35*t^3*MomentScratch.moment 9 := by ring
  rw [hval] at h
  have hfun : major t a b d = fun j : ℕ =>
      ((j : ℝ)^0 * (1/2 : ℝ)^j + d*((j : ℝ)^1 * (1/2 : ℝ)^j) -
        a*((j : ℝ)^2 * (1/2 : ℝ)^j) - b*((j : ℝ)^3 * (1/2 : ℝ)^j)) +
        (a^2/2)*(9*((j : ℝ)^2 * (1/2 : ℝ)^j) -
          6*((j : ℝ)^3 * (1/2 : ℝ)^j) + ((j : ℝ)^4 * (1/2 : ℝ)^j)) +
        (35*t^3)*((j : ℝ)^9 * (1/2 : ℝ)^j) := by
    funext j
    simp only [major, pow_zero, pow_one]
    ring
  rw [hfun]
  exact h

theorem major_sum_lt_one {N : ℕ} {t a b d : ℝ}
    (hN : 4 ≤ N) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 4)
    (ha0 : 0 < a) (ha : a ≤ t / 2) (hb0 : 0 ≤ b) (hb : b ≤ t^2 / 3)
    (hd0 : 0 ≤ d) (hd : d ≤ 2*t) (hclose : |d - 3*a| ≤ 2*t^2)
    (hd2 : d^2 ≤ 2*a)
    (hmargin : 1 + 2*d - 6*a - 26*b + 24*a^2 + 14000000000*t^3 < 1) :
    (∑ j ∈ Ico 1 N, major t a b d j) < 1 := by
  have hnonneg (j : ℕ) : 0 ≤ major t a b d j := by
    by_cases hj : j = 0
    · simp [major, hj]
    · have hj' : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
      have h := PowerSumScratch.exp_polynomial_majorant ht0 ht1 hj' ha0 ha hb0 hb hd0 hd hclose hd2
      have hp : 0 ≤ (1 / 2 : ℝ)^j := by positivity
      have he : 0 ≤ Real.exp ((j : ℝ)*d - a*(j : ℝ)^2 - b*(j : ℝ)^3) :=
        (Real.exp_pos _).le
      unfold major
      exact mul_nonneg hp (le_trans he h)
  have hsum := (major_has_sum t a b d).summable.sum_le_tsum
    (insert 0 (Ico 1 N)) (fun j hj => hnonneg j)
  have hzero : 0 ∉ Ico 1 N := by simp
  rw [sum_insert hzero] at hsum
  have h0 : major t a b d 0 = 1 := by simp [major]
  rw [h0, (major_has_sum t a b d).tsum_eq] at hsum
  have ht3 : 0 ≤ t^3 := by positivity
  have h9 := mul_le_mul_of_nonneg_left MomentScratch.moment_nine_le (show 0 ≤ 35*t^3 by positivity)
  nlinarith

noncomputable def invN (N : ℕ) : ℝ := (N : ℝ)⁻¹
noncomputable def coefA (N n : ℕ) : ℝ := (n : ℝ) / (2 * (N : ℝ)^2)
noncomputable def coefB (N n : ℕ) : ℝ := (n : ℝ) / (3 * (N : ℝ)^3)
noncomputable def delta (N n : ℕ) : ℝ := Real.log 2 - (n : ℝ) / (N : ℝ)

theorem normalized_term_le {N n j : ℕ} (hN : 4 ≤ N) (hj1 : 1 ≤ j) (hjN : j < N)
    (ht1 : invN N ≤ 1/4)
    (ha0 : 0 < coefA N n) (ha : coefA N n ≤ invN N / 2)
    (hb : coefB N n ≤ (invN N)^2 / 3)
    (hd0 : 0 ≤ delta N n) (hd : delta N n ≤ 2*invN N)
    (hclose : |delta N n - 3*coefA N n| ≤ 2*(invN N)^2)
    (hd2 : (delta N n)^2 ≤ 2*coefA N n) :
    (1 - (j : ℝ)/(N : ℝ))^n ≤ major (invN N) (coefA N n) (coefB N n) (delta N n) j := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hjr : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
  have hjlt : (j : ℝ) < (N : ℝ) := by exact_mod_cast hjN
  have hjone : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
  have hratio0 : 0 ≤ (j : ℝ)/(N : ℝ) := div_nonneg hjr hNr.le
  have hratio1 : (j : ℝ)/(N : ℝ) < 1 := (div_lt_one hNr).2 hjlt
  have hpos : 0 < 1 - (j : ℝ)/(N : ℝ) := by linarith
  have hlog := PowerSumScratch.log_one_sub_cubic ((j : ℝ)/(N : ℝ)) hratio0 hratio1
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hlog' := mul_le_mul_of_nonneg_left hlog hn
  have heq : (n : ℝ) * (-((j : ℝ)/(N : ℝ)) - ((j : ℝ)/(N : ℝ))^2/2 -
      ((j : ℝ)/(N : ℝ))^3/3) =
      -(j : ℝ)*Real.log 2 + ((j : ℝ)*delta N n - coefA N n*(j : ℝ)^2 -
        coefB N n*(j : ℝ)^3) := by
    simp only [delta, coefA, coefB, div_eq_mul_inv, mul_inv_rev, inv_pow]
    ring
  have hexp := Real.exp_le_exp.mpr (hlog'.trans_eq heq)
  have hbase : Real.exp (-(j : ℝ)*Real.log 2) = (1/2 : ℝ)^j := by
    rw [show -(j : ℝ)*Real.log 2 = -((j : ℝ)*Real.log 2) by ring,
      Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    simp [one_div, inv_pow]
  have hnorm : (1 - (j : ℝ)/(N : ℝ))^n =
      Real.exp ((n : ℝ)*Real.log (1 - (j : ℝ)/(N : ℝ))) := by
    rw [Real.exp_nat_mul, Real.exp_log hpos]
  have ht0 : 0 ≤ invN N := by unfold invN; positivity
  have hb0 : 0 ≤ coefB N n := by unfold coefB; positivity
  have hmajor := PowerSumScratch.exp_polynomial_majorant ht0 ht1 hjone ha0 ha hb0 hb hd0 hd hclose hd2
  calc
    _ = Real.exp ((n : ℝ)*Real.log (1 - (j : ℝ)/(N : ℝ))) := hnorm
    _ ≤ Real.exp (-(j : ℝ)*Real.log 2 + ((j : ℝ)*delta N n -
          coefA N n*(j : ℝ)^2 - coefB N n*(j : ℝ)^3)) := hexp
    _ = (1/2 : ℝ)^j * Real.exp ((j : ℝ)*delta N n -
          coefA N n*(j : ℝ)^2 - coefB N n*(j : ℝ)^3) := by rw [Real.exp_add, hbase]
    _ ≤ major (invN N) (coefA N n) (coefB N n) (delta N n) j := by
      unfold major
      exact mul_le_mul_of_nonneg_left hmajor (by positivity)

theorem normalized_sum_lt_one {N n : ℕ} (hN : 4 ≤ N)
    (ht1 : invN N ≤ 1/4)
    (ha0 : 0 < coefA N n) (ha : coefA N n ≤ invN N / 2)
    (hb : coefB N n ≤ (invN N)^2 / 3)
    (hd0 : 0 ≤ delta N n) (hd : delta N n ≤ 2*invN N)
    (hclose : |delta N n - 3*coefA N n| ≤ 2*(invN N)^2)
    (hd2 : (delta N n)^2 ≤ 2*coefA N n)
    (hmargin : 1 + 2*delta N n - 6*coefA N n - 26*coefB N n + 24*(coefA N n)^2 +
      14000000000*(invN N)^3 < 1) :
    (∑ j ∈ Ico 1 N, (1 - (j : ℝ)/(N : ℝ))^n) < 1 := by
  have ht0 : 0 ≤ invN N := by unfold invN; positivity
  have hb0 : 0 ≤ coefB N n := by unfold coefB; positivity
  refine lt_of_le_of_lt ?_ (major_sum_lt_one hN ht0 ht1 ha0 ha hb0 hb hd0 hd hclose hd2 hmargin)
  apply sum_le_sum
  intro j hj
  obtain ⟨hj1, hjN⟩ := Finset.mem_Ico.mp hj
  exact normalized_term_le hN hj1 hjN ht1 ha0 ha hb hd0 hd hclose hd2

theorem sum_fails_of_normalized {N n : ℕ} (hN : 4 ≤ N)
    (hsum : (∑ j ∈ Ico 1 N, (1 - (j : ℝ)/(N : ℝ))^n) < 1) :
    ¬ N^n ≤ ∑ k ∈ Icc 1 (N-1), k^n := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hpow : 0 < (N : ℝ)^n := pow_pos hNr n
  have hset : Icc 1 (N-1) = Ico 1 N := by
    ext k
    simp only [mem_Icc, mem_Ico]
    omega
  have hreflect := Finset.sum_Ico_reflect (fun k : ℕ => (k : ℝ)^n) 1
    (m := N) (n := N) (by omega)
  have hreflect' : (∑ j ∈ Ico 1 N, ((N-j : ℕ) : ℝ)^n) =
      ∑ j ∈ Ico 1 N, (j : ℝ)^n := by
    simpa using hreflect
  have hid : (N : ℝ)^n * (∑ j ∈ Ico 1 N, (1 - (j : ℝ)/(N : ℝ))^n) =
      ∑ j ∈ Ico 1 N, (j : ℝ)^n := by
    rw [Finset.mul_sum, ← hreflect']
    apply sum_congr rfl
    intro j hj
    have hjN : j ≤ N := (mem_Ico.mp hj).2.le
    rw [← mul_pow, Nat.cast_sub hjN]
    congr 1
    field_simp [ne_of_gt hNr]
  have hlt := mul_lt_mul_of_pos_left hsum hpow
  rw [mul_one, hid] at hlt
  intro hbad
  have hcast : (N : ℝ)^n ≤ ∑ k ∈ Icc 1 (N-1), (k : ℝ)^n := by
    exact_mod_cast hbad
  rw [hset] at hcast
  linarith

end AssemblyScratch


namespace CandidateScratch

noncomputable def tn : ℕ := 825938178725862470668731143853500055770827366427774395569242416121947420931438276432101429051717195553612323601798832846355583992322952343538822134069965039223614070919286865817634667434475142051826747655585028110155598130153493113423366879864589933523243147286414596703368678554144766303539160428257852463856280045877280683594018
noncomputable def tN : ℕ := 1191576914528664123784717060775273647852688449892112206924116188751831644154968091644105541878983504848545393296472853196562675470764337425401251579941463303658693921795482359739680582494394366592674438878489002372667200075104530144638322769295400338204017807902419934810556189845880825836086804741254485133524842556911686853669587
noncomputable def tK : ℕ := 1191576914528664123784717060775273647852688449892112206924116188751831644154968091644105541878983504848545393296472853196562675470764337425401251579941463303658693921795482359739680582494394366592674438878489002372667200075104530144638322769295400338204017807902419934810556189845880825836086804741254485133524842556911686853669585
noncomputable def lower : ℝ := (6931471805599453094172321214581765680755001343602552541206800094933936219696947156058633269964186875420014810205706857336855202357581305570326707516350759619307275708283714351903070386238916734711233501153644979552391204751726815749320651555247341395258829504530070953263666426541042391578149520437404303855008019441706416715186447128399681717845469570262716310645461502572074024816377733896385506952606683411372738737229289564935470257626520988596932019650585547647033067936544325476327449512504060694381471046899465062201677204245245296126879465461931651746813926725041038025462596568691441928716082938031727143677826548775664850856740776484514644399404614226031930967 : ℝ) / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
noncomputable def upper : ℝ := (6931471805599453094172321214581765680755001343602552541206800094933936219696947156058633269964186875420014810205706857336855202357581305570326707516350759619307275708283714351903070386238916734711233501153644979552391204751726815749320651555247341395258829504530070953263666426541042391578149520437404303855008019441706416715186447128399681717845469570262716310645461502572074024816377733896385506952606683411372738737229289564935470257626520988596932019650585547647033067936544325476327449512504060694381471046899465062201677204245245296126879465461931651746813926725041038025462596568691441928716082938031727143677826548775664850856740776484514644399404614226031930968 : ℝ) / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
noncomputable def dlo : ℝ := lower - (tn : ℝ)/(tN : ℝ)
noncomputable def dhi : ℝ := upper - (tn : ℝ)/(tN : ℝ)

open AssemblyScratch

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem arithmetic_facts :
    0 < tn ∧ 4 ≤ tN ∧ 0 < lower ∧ invN tN ≤ 1/4 ∧
    0 < coefA tN tn ∧ coefA tN tn ≤ invN tN / 2 ∧
    coefB tN tn ≤ (invN tN)^2/3 ∧ 0 ≤ dlo ∧ dhi ≤ 2*invN tN ∧
    -(2*(invN tN)^2) ≤ dlo - 3*coefA tN tn ∧
    dhi - 3*coefA tN tn ≤ 2*(invN tN)^2 ∧ dhi^2 ≤ 2*coefA tN tn ∧
    1 + 2*dhi - 6*coefA tN tn - 26*coefB tN tn + 24*(coefA tN tn)^2 +
      14000000000*(invN tN)^3 < 1 ∧
    (tK : ℝ) - 1/2 ≤ (tn : ℝ)/upper ∧ (tn : ℝ)/lower < (tK : ℝ) + 1/2 := by
  norm_num [tn, tN, tK, lower, upper, dlo, dhi, invN, coefA, coefB]

noncomputable def mock (n : ℕ) : ℕ :=
  sInf {m : ℕ | 1 ≤ m ∧ (m+1)^n ≤ ∑ k ∈ Finset.Icc 1 m, k^n}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem disproof_of_log_bounds (hlo : lower < Real.log 2) (hhi : Real.log 2 < upper) :
    ¬ (∀ n : ℕ, 1 ≤ n → (mock n : ℤ) = 1 + round ((n : ℝ)/Real.log 2)) := by
  intro hmain
  obtain ⟨hn, hN, hlpos, ht1, ha0, ha, hb, hd0', hd', hclo, hchi, hsq',
    hmargin', hroundlo, hroundhi⟩ := arithmetic_facts
  have hdlow : dlo < delta tN tn := by unfold dlo delta; linarith
  have hdup : delta tN tn < dhi := by unfold dhi delta; linarith
  have hd0 : 0 ≤ delta tN tn := by linarith
  have hd : delta tN tn ≤ 2*invN tN := by linarith
  have hclose : |delta tN tn - 3*coefA tN tn| ≤ 2*(invN tN)^2 := by
    apply abs_le.mpr
    constructor <;> linarith
  have hsq : (delta tN tn)^2 ≤ 2*coefA tN tn := by
    have hdp : 0 ≤ dhi := by linarith
    exact ((sq_le_sq₀ hd0 hdp).2 hdup.le).trans hsq'
  have hmargin : 1 + 2*delta tN tn - 6*coefA tN tn - 26*coefB tN tn +
      24*(coefA tN tn)^2 + 14000000000*(invN tN)^3 < 1 := by linarith
  have hsum := normalized_sum_lt_one hN ht1 ha0 ha hb hd0 hd hclose hsq hmargin
  have hfail := sum_fails_of_normalized hN hsum
  have hlogpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnreal : 0 ≤ (tn : ℝ) := Nat.cast_nonneg _
  have hdivlo : (tn : ℝ)/upper ≤ (tn : ℝ)/Real.log 2 :=
    div_le_div_of_nonneg_left hnreal hlogpos hhi.le
  have hdivhi : (tn : ℝ)/Real.log 2 ≤ (tn : ℝ)/lower :=
    div_le_div_of_nonneg_left hnreal hlpos hlo.le
  have hround : round ((tn : ℝ)/Real.log 2) = (tK : ℤ) := by
    apply round_eq_iff.mpr
    change (tK : ℝ) - 1/2 ≤ (tn : ℝ)/Real.log 2 ∧
      (tn : ℝ)/Real.log 2 < (tK : ℝ) + 1/2
    constructor <;> linarith
  have hcast : (mock tn : ℤ) = ((tN-1 : ℕ) : ℤ) := by
    have hn1 : 1 ≤ tn := by omega
    have heq := hmain tn hn1
    rw [hround] at heq
    have hk : 1 + (tK : ℤ) = ((tN-1 : ℕ) : ℤ) := by norm_num [tK, tN]
    linarith
  have hnat : mock tn = tN-1 := by exact_mod_cast hcast
  have hnot : tN-1 ∉ {m : ℕ | 1 ≤ m ∧ (m+1)^tn ≤ ∑ k ∈ Finset.Icc 1 m, k^tn} := by
    intro hm
    apply hfail
    have hsucc : tN-1+1 = tN := by omega
    simpa [hsucc] using hm.2
  exact (PowerSumScratch.inf_ne_of_not_mem (by omega) hnot) hnat

end CandidateScratch


open Finset

namespace FastLog

noncomputable def term (q i : ℕ) : ℝ :=
  ((1 / (q : ℝ))^64)^(i/32) * (1 / (q : ℝ))^(2*(i%32)+1) / (2*i+1)

theorem term_eq (q i : ℕ) : term q i = (1 / (q : ℝ))^(2*i+1) / (2*i+1) := by
  unfold term
  have he : 64*(i/32) + (2*(i%32)+1) = 2*i+1 := by omega
  rw [← pow_mul, ← pow_add, he]

noncomputable def block (q c : ℕ) : ℝ := ∑ i ∈ range 32, term q (32*c+i)

theorem sum_chunks (f : ℕ → ℝ) (s k : ℕ) :
    (∑ i ∈ range (32*k), f (s+i)) = ∑ c ∈ range k, ∑ i ∈ range 32, f (s+32*c+i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    conv_rhs => rw [Finset.sum_range_succ]
    simp only [Nat.add_assoc]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem block_161_0 : block 161 0 = (7636943434047857696313370312729797037941775242027563519030435785664310791822269084627232299672939799410569614466387270675171686466995010853389206967019469797376 : ℝ) / 1229532081241949434149074046040989920878844063381896428025451396039448713268899653348770748447693979635401855634988078902855029042701581576683033975824318633153025 := by
  norm_num [block, term, Finset.sum_range_succ]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem block_161_1 : block 161 1 = (245896720182826861563991568303329654190544853510004434099479438996353254557024057908588590697202984858287677447744335049781290559891328062235213920267662527007627038680997326848 : ℝ) / 4439476690628084190793549437668977124269104881831578821161667878037680889825627326666345506453665150359719603203728936789003379736087424315347182543554863764171910112849988316553430530870823243225350820596675029650312482661807220530249700739540360338768784394379884956758355323570277847797788845614997495614139462986505375 := by
  norm_num [block, term, Finset.sum_range_succ]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem block_161_2 : block 161 2 = (229543849975505148084900612273984220625006484247645801159981834178792368226198982358256390675863469310334596692935661222941014620493523199398629929249247438263375925446407188443748352 : ℝ) / 14189819817792649515138020352268505831299127604689551449348546571542834346149759680092610917694883218315435856420289894939077722013499401034878666786245250564953263321574579355817872585352124120291675350467811898031494628138000364713535506431975611854090672033772940229184787523562339326634507648400949500926418487800355018100321694311430249584623965536625340078529374057327061524570293568448508014877160617975956048193935451496243416755700805311574158968467603536022975 := by
  norm_num [block, term, Finset.sum_range_succ]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem block_161_3 : block 161 3 = (53856204299285119849496922077091422715927351535362874772171887598355375987889176744458111925174542048616876276861345825496103898025305909615623123369115920570536411506929697279584714752 : ℝ) / 8593509113884724079233511913740439699906989309107991007290513006006057040737593422851246762381479180408046405443837038197910528937900763553542273397260670354306644712467930416385209906064835948734701378847795459835781225228878522619654671148517311233360135397599548788246419188057182047295128498186724946414144498560234718832516016257341033993487699596392531702269647801078259533417959370280319049427640351941837434526560434387695692867375236283267841756155629822762997207868823422875955080027159267605318684777342554463632756623798854039502767421379182938192581399517474775165277001501196266042407748945902423575 := by
  norm_num [block, term, Finset.sum_range_succ]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem block_161_4 : block 161 4 = (41545482362519433859335145386587627904726551341958712387672713782668519817271391182074219082873201620217727463173454363712952597832313439410124908598155535615069032045593089663362318067924727808 : ℝ) / 15229668270700541230130941005340953618817498862116791961441461664699992804992570961627697021361531533042814661721985234964807595767351134043844695020249973151720352406281206849515657116158080129106710521613927531142479569027233672119735955454964810614336877451441623410258899775422871595679680287133535195915389525722957507937694774672211042974729805516845279872723982907844637189852123288009812683385537261516604158031760236722941165355141389300932331189053119502116598234711974733521101182173393014001441812478520097309435452176435654638600026971354739589813049208978777360440268458066200399469163063018282628370468157611755452302685534927500393707393413592285158861280698958516874290491674596226943238323198690209131180817561822696971704628915592036945316103325 := by
  norm_num [block, term, Finset.sum_range_succ]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem sum_161 : (∑ i ∈ range 160, term 161 i) = (174551962320666529048238766285505934567849474277133106002980143626590346100432940152616063024067587881335765076006864241361327932247262566828709000427146457899964284581358383483259490144636935356691850322229709658100079809914485472900550115530095539208615711022825669801061229042555275545705485902333811783483348193764051059075816837153768138999522300047825373834859469933573959951841428255032540971740676809738526894100883020798339849141257123791888928820773067570013537815380097956638900625638063491749251907675320922052021325317167425874623670485618348028743764458724821247873810865294357753861453913248033416134550242091336558658338777982908274437133395567058441898698743356322715004759431615801217601681833502589731437366801382501167445164161366863045871164662896790689084508916583487613315841471625612449671915546654243601968207872 : ℝ) / 28102504538683025965302222118908479440787303954130350042463184396802406431610531400307381969471989637814177294725536766326996491706532328832704206877376764004067070817491885770656897796661133321534109096238349752691175821659170588606454944181323787365375423665540017840934744988141944424875067899639006803562911187092572918674654838148785042915371978351246095316480672387344705785728577439597978770285100597765045258186161932415068739334614492432756522382143839003741533241905643445604967700049760952839321927597146661064419330721261262714851752174845322779368603816915158073592709823556751285146506134263534302383185690699131646808025576799812530334136442805363308825593001044384049368447676052154288982595731992886117687884314253790633923712322034633446381316293285271926075161981386267089539455239628288620985906343361394535874004610875 := by
  have hs : (∑ i ∈ range 160, term 161 i) = ∑ c ∈ range 5, block 161 c := by
    simpa [block] using sum_chunks (term 161) 0 5
  rw [hs]
  simp only [Finset.sum_range_succ, block_161_0, block_161_1, block_161_2, block_161_3, block_161_4]
  norm_num

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem log_bound_161 : (124225199985571533112931286312089067623603395814590685434094051022236972879992404408758331760739941839078891598331571350059307313648808564469078590651000671375611559228564823027737846795356206732067256121247744862361600821184183757253453137815748027606279171542038017323918431208672754592960131398679182587907604178482009933320774251210683822998317284335116392048392218468888390741863688532654807273499639872165012185421897743166435546648850258385982861012039378331092626213352759465344888587047619041260281339237818758762111496781700233682585058283550279853119223764270376413056282130779305232858102493580181961826824721045181425586921758867545902866040348827864775475895349 : ℝ) / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 < Real.log (81/80 : ℝ) ∧
    Real.log (81/80 : ℝ) < (124225199985571533112931286312089067623603395814590685434094051022236972879992404408758331760739941839078891598331571350059307313648808564469078590651000671375611559228564823027737846795356206732067256121247744862361600821184183757253453137815748027606279171542038017323918431208672754592960131398679182587907604178482009933320774251210683822998317284335116392048392218468888390741863688532654807273499639872165012185421897743166435546648850258385982861012039378331092626213352759465344888587047619041260281339237818758762111496781700233682585058283550279853119223764270376413056282130779305232858102493580181961826824721045181425586921758867545902866040348827864775475895350 : ℝ) / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have hlo := Real.sum_range_le_log_div (x := (1/161 : ℝ)) (by norm_num) (by norm_num) 160
  have hhi := Real.log_div_le_sum_range_add (x := (1/161 : ℝ)) (by norm_num) (by norm_num) 160
  have hratio : (1 + (1/161 : ℝ)) / (1 - (1/161 : ℝ)) = (81/80 : ℝ) := by norm_num
  rw [hratio] at hlo hhi
  have hlo' : (∑ i ∈ range 160, term 161 i) ≤ (1/2 : ℝ)*Real.log (81/80 : ℝ) := by
    simpa only [term_eq, Nat.cast_ofNat] using hlo
  have hhi' : (1/2 : ℝ)*Real.log (81/80 : ℝ) ≤ (∑ i ∈ range 160, term 161 i) +
      (1/161 : ℝ)^321 / (1-(1/161 : ℝ)^2) := by
    simpa only [term_eq, Nat.cast_ofNat] using hhi
  rw [sum_161] at hlo' hhi'
  have htail : (1/161 : ℝ)^321 = ((1/161 : ℝ)^64)^5 * (1/161 : ℝ) := by
    calc
      (1/161 : ℝ)^321 = (1/161 : ℝ)^(64*5+1) := by rfl
      _ = ((1/161 : ℝ)^64)^5 * (1/161 : ℝ) := by rw [pow_add, pow_mul, pow_one]
  rw [htail] at hhi'
  have hnumlo : (124225199985571533112931286312089067623603395814590685434094051022236972879992404408758331760739941839078891598331571350059307313648808564469078590651000671375611559228564823027737846795356206732067256121247744862361600821184183757253453137815748027606279171542038017323918431208672754592960131398679182587907604178482009933320774251210683822998317284335116392048392218468888390741863688532654807273499639872165012185421897743166435546648850258385982861012039378331092626213352759465344888587047619041260281339237818758762111496781700233682585058283550279853119223764270376413056282130779305232858102493580181961826824721045181425586921758867545902866040348827864775475895349 : ℝ) / D676 < 2 * ((174551962320666529048238766285505934567849474277133106002980143626590346100432940152616063024067587881335765076006864241361327932247262566828709000427146457899964284581358383483259490144636935356691850322229709658100079809914485472900550115530095539208615711022825669801061229042555275545705485902333811783483348193764051059075816837153768138999522300047825373834859469933573959951841428255032540971740676809738526894100883020798339849141257123791888928820773067570013537815380097956638900625638063491749251907675320922052021325317167425874623670485618348028743764458724821247873810865294357753861453913248033416134550242091336558658338777982908274437133395567058441898698743356322715004759431615801217601681833502589731437366801382501167445164161366863045871164662896790689084508916583487613315841471625612449671915546654243601968207872 : ℝ) / 28102504538683025965302222118908479440787303954130350042463184396802406431610531400307381969471989637814177294725536766326996491706532328832704206877376764004067070817491885770656897796661133321534109096238349752691175821659170588606454944181323787365375423665540017840934744988141944424875067899639006803562911187092572918674654838148785042915371978351246095316480672387344705785728577439597978770285100597765045258186161932415068739334614492432756522382143839003741533241905643445604967700049760952839321927597146661064419330721261262714851752174845322779368603816915158073592709823556751285146506134263534302383185690699131646808025576799812530334136442805363308825593001044384049368447676052154288982595731992886117687884314253790633923712322034633446381316293285271926075161981386267089539455239628288620985906343361394535874004610875) := by norm_num
  have hnumhi : 2 * (((174551962320666529048238766285505934567849474277133106002980143626590346100432940152616063024067587881335765076006864241361327932247262566828709000427146457899964284581358383483259490144636935356691850322229709658100079809914485472900550115530095539208615711022825669801061229042555275545705485902333811783483348193764051059075816837153768138999522300047825373834859469933573959951841428255032540971740676809738526894100883020798339849141257123791888928820773067570013537815380097956638900625638063491749251907675320922052021325317167425874623670485618348028743764458724821247873810865294357753861453913248033416134550242091336558658338777982908274437133395567058441898698743356322715004759431615801217601681833502589731437366801382501167445164161366863045871164662896790689084508916583487613315841471625612449671915546654243601968207872 : ℝ) / 28102504538683025965302222118908479440787303954130350042463184396802406431610531400307381969471989637814177294725536766326996491706532328832704206877376764004067070817491885770656897796661133321534109096238349752691175821659170588606454944181323787365375423665540017840934744988141944424875067899639006803562911187092572918674654838148785042915371978351246095316480672387344705785728577439597978770285100597765045258186161932415068739334614492432756522382143839003741533241905643445604967700049760952839321927597146661064419330721261262714851752174845322779368603816915158073592709823556751285146506134263534302383185690699131646808025576799812530334136442805363308825593001044384049368447676052154288982595731992886117687884314253790633923712322034633446381316293285271926075161981386267089539455239628288620985906343361394535874004610875) +
      (((1/161 : ℝ)^64)^5 * (1/161 : ℝ)) / (1-(1/161 : ℝ)^2)) < (124225199985571533112931286312089067623603395814590685434094051022236972879992404408758331760739941839078891598331571350059307313648808564469078590651000671375611559228564823027737846795356206732067256121247744862361600821184183757253453137815748027606279171542038017323918431208672754592960131398679182587907604178482009933320774251210683822998317284335116392048392218468888390741863688532654807273499639872165012185421897743166435546648850258385982861012039378331092626213352759465344888587047619041260281339237818758762111496781700233682585058283550279853119223764270376413056282130779305232858102493580181961826824721045181425586921758867545902866040348827864775475895350 : ℝ) / D676 := by norm_num
  constructor <;> linarith

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem block_449_0 : block 449 0 = (5079364873280990901551376815537601580986748788761228001127581583574089061731924519269779625536691467325446730462189821004576205404632460388601007474431799569849936096051729414090175754310656 : ℝ) / 2280631057225962240909569522331673434947268129971426109278683169596899190164928862904931700762012344326368175739618294896828035890234354645320345359808394801997241880071126802235571731397156225 := by
  norm_num [block, term, Finset.sum_range_succ]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem block_449_1 : block 449 1 = (23363356480529114908826592653460499241945691140133278263517261213917141377846661745625295641799785451184283924436787096499768742142866040602420406425401271192559215341267918328848665817044213761253392845824 : ℝ) / 37797116344564540924214416466463906984339473984689503390953940767871126245066132754312313352769135208107998466805070184385631463438029345499290721085659164800434625474535903046056718796729646596079746391312613920209561032749065635352247364897507587266645654792284022384895144827180370756094345377344664958726274330745044549162390653505436112683052318837284033941671298594355267625 := by
  norm_num [block, term, Finset.sum_range_succ]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem block_449_2 : block 449 2 = (97151909924032937586503709619296325959357069865784341073189928318628005680255797423265626931475255117389810131067388867151101117718184362979266658293529753328655153589859582010737838465629632043521873439120845824 : ℝ) / 17290873012531332193743370501792255284755582824691885469550931201460468972118824519488605193255841133240301878012960985501572813710157765366714825283977908637919803779446961574910707465944581948368130058287107729761023671548444172038488077433005404506028135121692580144518579883054795080623050217050683761917457881964103064577867634753867061855113813709003023649787915672422495348092144457800143433158637162476502569079033725465344377079209217296457937452140372881064807106586278913439303333664439123217636169338355060934012732898318369624253147928146953675 := by
  norm_num [block, term, Finset.sum_range_succ]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem block_449_3 : block 449 3 = (280232637766389174109524255961041704620846622497419697878641017892936411881450018563438427846332726654421917200974232299905441993583519269611913872060860008732553303845858214447347980478026140095643030976202093564928 : ℝ) / 4136354052480441774180990637527323610185059099392344050310461691244997008815400228568474228561913405509437436102646019408171364252592626768540529452306687505301977590609962823431631529127582417321811350032688897665462031862914215088954847612310200705897972667147441443952098502422035545286989391923364940662975737034288459770201925034915426505511298096860416205603281952783766035991421204897371429478741191546315024356204126895203927612461945566004856350897565838951344596924235017810684585545034778221866719756004540928611030832778520907788913211487238329349430550459601245514785589491192643833881197308171425596401372613881938902970434279023476785949035054852860362500511703034263847647337438097417501572144062351915624605483075 := by
  norm_num [block, term, Finset.sum_range_succ]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem sum_449 : (∑ i ∈ range 128, term 449 i) = (3050590744257197425685065598978590964781024870502443873006071300741094078661775969765714065799757207864717851466498237053579478601337442031902556652101948065655736151934264156695928409151440810105117890456693002378761649532798201647693798251942081281425688693002050893770188036462007631827200539646315132973611417305115207254580355621334777907541559473457704636211586546063054064866280896440210865789001382846777397663436522177008734381959761948448515160893928636625919902163166384755427226920122566566248383891544055126511584227021380073018120171789486715619685742720707422735991501293970567134771744474154164195449871412398325111974281065310638845008081857561333912992196544281753042852708612208043431106458589521335050186235883403002463911769258210787221655656198065161284722688 : ℝ) / 1369712979438905979241510829785480633289350217647464033980086631868061361283073407907522591441419409517718138929210797080737005832136516065555094034753752119806566642120425306496770954756870080285000172934173986140537787576323799262773729114681209285246063438420586252816583184583046718380547591725726393855260000912363599430688144813563862551371149242687506331447063909536739950278527057688646666813876776019074272615612100033249455487085817891406035182010296507780641617041690540149162174067537459097714310108539548628629748891652337056073156858973240054597924833702228357976223647361025054374944169134921791642617989538845852796078897295377185339891352454800777237002595751174268323192890118534953734268853917649852456356680011674132335967098798916672694901249382088840807512485875 := by
  have hs : (∑ i ∈ range 128, term 449 i) = ∑ c ∈ range 4, block 449 c := by
    simpa [block] using sum_chunks (term 449) 0 4
  rw [hs]
  simp only [Finset.sum_range_succ, block_449_0, block_449_1, block_449_2, block_449_3]
  norm_num

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem log_bound_449 : (44543503493802798004957895633641183315984227993968882318942528187985892519906171905241322438584344728035648666422877040326654740419524130605251231226856907492224911149972663319385679654792281539037267391175410530394553497848652172400551497000336614604874004740574533832633511428460073368703775969124121824372827456063138881478117042711630176700869386546356821600049636955820225554630022915504666458013947951883522983975738886298556575943233289233420886213574330307114328808165531031993225147797857683166454268245826751440704013845760631801846462712738755092510315568761535520647688839313511800950670356155779147258221257659601544520198185373702432288042135947392366231360297 : ℝ) / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 < Real.log (225/224 : ℝ) ∧
    Real.log (225/224 : ℝ) < (44543503493802798004957895633641183315984227993968882318942528187985892519906171905241322438584344728035648666422877040326654740419524130605251231226856907492224911149972663319385679654792281539037267391175410530394553497848652172400551497000336614604874004740574533832633511428460073368703775969124121824372827456063138881478117042711630176700869386546356821600049636955820225554630022915504666458013947951883522983975738886298556575943233289233420886213574330307114328808165531031993225147797857683166454268245826751440704013845760631801846462712738755092510315568761535520647688839313511800950670356155779147258221257659601544520198185373702432288042135947392366231360298 : ℝ) / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have hlo := Real.sum_range_le_log_div (x := (1/449 : ℝ)) (by norm_num) (by norm_num) 128
  have hhi := Real.log_div_le_sum_range_add (x := (1/449 : ℝ)) (by norm_num) (by norm_num) 128
  have hratio : (1 + (1/449 : ℝ)) / (1 - (1/449 : ℝ)) = (225/224 : ℝ) := by norm_num
  rw [hratio] at hlo hhi
  have hlo' : (∑ i ∈ range 128, term 449 i) ≤ (1/2 : ℝ)*Real.log (225/224 : ℝ) := by
    simpa only [term_eq, Nat.cast_ofNat] using hlo
  have hhi' : (1/2 : ℝ)*Real.log (225/224 : ℝ) ≤ (∑ i ∈ range 128, term 449 i) +
      (1/449 : ℝ)^257 / (1-(1/449 : ℝ)^2) := by
    simpa only [term_eq, Nat.cast_ofNat] using hhi
  rw [sum_449] at hlo' hhi'
  have htail : (1/449 : ℝ)^257 = ((1/449 : ℝ)^64)^4 * (1/449 : ℝ) := by
    calc
      (1/449 : ℝ)^257 = (1/449 : ℝ)^(64*4+1) := by rfl
      _ = ((1/449 : ℝ)^64)^4 * (1/449 : ℝ) := by rw [pow_add, pow_mul, pow_one]
  rw [htail] at hhi'
  have hnumlo : (44543503493802798004957895633641183315984227993968882318942528187985892519906171905241322438584344728035648666422877040326654740419524130605251231226856907492224911149972663319385679654792281539037267391175410530394553497848652172400551497000336614604874004740574533832633511428460073368703775969124121824372827456063138881478117042711630176700869386546356821600049636955820225554630022915504666458013947951883522983975738886298556575943233289233420886213574330307114328808165531031993225147797857683166454268245826751440704013845760631801846462712738755092510315568761535520647688839313511800950670356155779147258221257659601544520198185373702432288042135947392366231360297 : ℝ) / D676 < 2 * ((3050590744257197425685065598978590964781024870502443873006071300741094078661775969765714065799757207864717851466498237053579478601337442031902556652101948065655736151934264156695928409151440810105117890456693002378761649532798201647693798251942081281425688693002050893770188036462007631827200539646315132973611417305115207254580355621334777907541559473457704636211586546063054064866280896440210865789001382846777397663436522177008734381959761948448515160893928636625919902163166384755427226920122566566248383891544055126511584227021380073018120171789486715619685742720707422735991501293970567134771744474154164195449871412398325111974281065310638845008081857561333912992196544281753042852708612208043431106458589521335050186235883403002463911769258210787221655656198065161284722688 : ℝ) / 1369712979438905979241510829785480633289350217647464033980086631868061361283073407907522591441419409517718138929210797080737005832136516065555094034753752119806566642120425306496770954756870080285000172934173986140537787576323799262773729114681209285246063438420586252816583184583046718380547591725726393855260000912363599430688144813563862551371149242687506331447063909536739950278527057688646666813876776019074272615612100033249455487085817891406035182010296507780641617041690540149162174067537459097714310108539548628629748891652337056073156858973240054597924833702228357976223647361025054374944169134921791642617989538845852796078897295377185339891352454800777237002595751174268323192890118534953734268853917649852456356680011674132335967098798916672694901249382088840807512485875) := by norm_num
  have hnumhi : 2 * (((3050590744257197425685065598978590964781024870502443873006071300741094078661775969765714065799757207864717851466498237053579478601337442031902556652101948065655736151934264156695928409151440810105117890456693002378761649532798201647693798251942081281425688693002050893770188036462007631827200539646315132973611417305115207254580355621334777907541559473457704636211586546063054064866280896440210865789001382846777397663436522177008734381959761948448515160893928636625919902163166384755427226920122566566248383891544055126511584227021380073018120171789486715619685742720707422735991501293970567134771744474154164195449871412398325111974281065310638845008081857561333912992196544281753042852708612208043431106458589521335050186235883403002463911769258210787221655656198065161284722688 : ℝ) / 1369712979438905979241510829785480633289350217647464033980086631868061361283073407907522591441419409517718138929210797080737005832136516065555094034753752119806566642120425306496770954756870080285000172934173986140537787576323799262773729114681209285246063438420586252816583184583046718380547591725726393855260000912363599430688144813563862551371149242687506331447063909536739950278527057688646666813876776019074272615612100033249455487085817891406035182010296507780641617041690540149162174067537459097714310108539548628629748891652337056073156858973240054597924833702228357976223647361025054374944169134921791642617989538845852796078897295377185339891352454800777237002595751174268323192890118534953734268853917649852456356680011674132335967098798916672694901249382088840807512485875) +
      (((1/449 : ℝ)^64)^4 * (1/449 : ℝ)) / (1-(1/449 : ℝ)^2)) < (44543503493802798004957895633641183315984227993968882318942528187985892519906171905241322438584344728035648666422877040326654740419524130605251231226856907492224911149972663319385679654792281539037267391175410530394553497848652172400551497000336614604874004740574533832633511428460073368703775969124121824372827456063138881478117042711630176700869386546356821600049636955820225554630022915504666458013947951883522983975738886298556575943233289233420886213574330307114328808165531031993225147797857683166454268245826751440704013845760631801846462712738755092510315568761535520647688839313511800950670356155779147258221257659601544520198185373702432288042135947392366231360298 : ℝ) / D676 := by norm_num
  constructor <;> linarith

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem block_4801_0 : block 4801 0 = (32292474650595032495343881512970964707870488972970703066798943817544219777889891970873694226749750342539587017122373270179435981883811148400017715182661755450493210403966077914886832567446934031093322418375055632583946743891511893687962623940213414982656 : ℝ) / 155036168555440860279405724949628391700780364010923960079864792929182013379009239794242402672300122591824326047217118659018930407397389646179998724051044271443747871265777762297770785965624442720418094339301792306926874768969462311440037143150734155641425025 := by
  norm_num [block, term, Finset.sum_range_succ]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem block_4801_1 : block 4801 1 = (148533970954852922917840135645278366593085648226119807071589392915082439584949932839519403468931491324622519300675850205943530314401636768058088093571236479633831703054412751909211131847902466079972313229101059416364862175395868142901587753172714580350167400932904397824 : ℝ) / 1867669463628008028827944170026368347071559424923185671996720919011487055414817054268451028266823241321458797498016898002032629034862352954648982396314511255881369271695244034062559556838046688176180160879917175504379155133905334170902166325291284471046241913843086634264899057330872417410994542548740211874586998522558479281842597633428151306294702132158147628751928656595369700315408751481579597067852316479386491790187588948851337734301671916175265615640077476653990353528247108869796458168918041804505763625 := by
  norm_num [block, term, Finset.sum_range_succ]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem block_4801_2 : block 4801 2 = (6794140961105437506470789263474900469772219558530784635455646246551673491846277818597520649664937699559594694210052387448236017030010120403070231987909207510018428828997359784791340774705687940851399060525203308064237725563030146562304438378838639283425121168108880670725080064 : ℝ) / 6831472350098599796413098438479169765971555499651118279453540928575768751869432921494648005887134671786642630911735002659166528886942042272841107311998198775487356261140940979461304853836138598593715002597017634254893289676881121714205304315706207626858380606689614323630340134311525314958988730539619903198102069243664503765516281698684395880862119594312393001071783539890166889581678822885768742978283604123951092227312402635620249523890353898191160823740228866090872530640031515473377858255603424757357068019876330584508411720603605680075935255133119388906942749180168807278214909315987150341544654228059501636750026919433871967860667932423126825046398043282503163432232031449978351806369526368706469284153185071342201041059744321417487170391169840825 := by
  norm_num [block, term, Finset.sum_range_succ]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem sum_4801 : (∑ i ∈ range 96, term 4801 i) = (988429379262688025780091120152159473671277487946412426092471903279144216694570839143790242331047489886443753557043178063979890512733111518675488646871388697813103007168274353580119835852427964013682694525487772186498651551511197572798481993391567911119696879566435010662728784153573563509710347962542574464438437142083673017836376587289784373994466990310264446624297690392830322101947238780956183037950251379715779020625333616847246005073389062897869013365796352783013673905844435764669872085219867185202828135465435994022535005634562823232919304484209207373662189992633004985062227999648756674486444162468424827891732393008347580914328885847989458795389326074799237461401568977995894547947420624471359368715777790701034119718184686701598293170998394269081693570116867151255098368 : ℝ) / 4745449381213532517326150521267959011754943520886972591511543833501034140039425825792872979665516135452344175248127716009475076898235948806865102190611206569455203113619737659317298084888661164462149312463531991217358229914845550540572469209606423242159059199222669397610154348314160116752962334763817647342838490814153303614359245368521901852848808280671637208561884570457561886393327150049271267317753104626797014150415506777873694244654797962992105622784824195978169292168791852080405217988380073076336851990024614025358552101619312532383143973021451735409942122495619682147767281289652589671272713006062662549920348273705186724322791831110792542426012026414304026228666523039555150819880999937728661210175872497133290608667912918386364417231397180293493607485775114809174396594125 := by
  have hs : (∑ i ∈ range 96, term 4801 i) = ∑ c ∈ range 3, block 4801 c := by
    simpa [block] using sum_chunks (term 4801) 0 3
  rw [hs]
  simp only [Finset.sum_range_succ, block_4801_0, block_4801_1, block_4801_2]
  norm_num

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem log_bound_4801 : (4165798852162327384864631069350944721449801663835876741704356974990725258789969874338483693013598743367366111621434366513931673406223671124435167855344282701379740974940990911427916653671202761202635385940462192216642749594434637196600678414305891242961643350240864739322133272335114429355992021176640813437525446801829456223186362490297518675692156872225196922044787509663533902561558468339231866895777647908807550739263994025724910231108349067790763240684035584484955637302694109840419369044126699233208829146163729046241402536649825668936433434102599766526658178924374426361605906047297365328214282582668419451126987476618371566941473896697732500747459613302453976796050 : ℝ) / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 < Real.log (2401/2400 : ℝ) ∧
    Real.log (2401/2400 : ℝ) < (4165798852162327384864631069350944721449801663835876741704356974990725258789969874338483693013598743367366111621434366513931673406223671124435167855344282701379740974940990911427916653671202761202635385940462192216642749594434637196600678414305891242961643350240864739322133272335114429355992021176640813437525446801829456223186362490297518675692156872225196922044787509663533902561558468339231866895777647908807550739263994025724910231108349067790763240684035584484955637302694109840419369044126699233208829146163729046241402536649825668936433434102599766526658178924374426361605906047297365328214282582668419451126987476618371566941473896697732500747459613302453976796051 : ℝ) / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have hlo := Real.sum_range_le_log_div (x := (1/4801 : ℝ)) (by norm_num) (by norm_num) 96
  have hhi := Real.log_div_le_sum_range_add (x := (1/4801 : ℝ)) (by norm_num) (by norm_num) 96
  have hratio : (1 + (1/4801 : ℝ)) / (1 - (1/4801 : ℝ)) = (2401/2400 : ℝ) := by norm_num
  rw [hratio] at hlo hhi
  have hlo' : (∑ i ∈ range 96, term 4801 i) ≤ (1/2 : ℝ)*Real.log (2401/2400 : ℝ) := by
    simpa only [term_eq, Nat.cast_ofNat] using hlo
  have hhi' : (1/2 : ℝ)*Real.log (2401/2400 : ℝ) ≤ (∑ i ∈ range 96, term 4801 i) +
      (1/4801 : ℝ)^193 / (1-(1/4801 : ℝ)^2) := by
    simpa only [term_eq, Nat.cast_ofNat] using hhi
  rw [sum_4801] at hlo' hhi'
  have hnumlo : (4165798852162327384864631069350944721449801663835876741704356974990725258789969874338483693013598743367366111621434366513931673406223671124435167855344282701379740974940990911427916653671202761202635385940462192216642749594434637196600678414305891242961643350240864739322133272335114429355992021176640813437525446801829456223186362490297518675692156872225196922044787509663533902561558468339231866895777647908807550739263994025724910231108349067790763240684035584484955637302694109840419369044126699233208829146163729046241402536649825668936433434102599766526658178924374426361605906047297365328214282582668419451126987476618371566941473896697732500747459613302453976796050 : ℝ) / D676 < 2 * ((988429379262688025780091120152159473671277487946412426092471903279144216694570839143790242331047489886443753557043178063979890512733111518675488646871388697813103007168274353580119835852427964013682694525487772186498651551511197572798481993391567911119696879566435010662728784153573563509710347962542574464438437142083673017836376587289784373994466990310264446624297690392830322101947238780956183037950251379715779020625333616847246005073389062897869013365796352783013673905844435764669872085219867185202828135465435994022535005634562823232919304484209207373662189992633004985062227999648756674486444162468424827891732393008347580914328885847989458795389326074799237461401568977995894547947420624471359368715777790701034119718184686701598293170998394269081693570116867151255098368 : ℝ) / 4745449381213532517326150521267959011754943520886972591511543833501034140039425825792872979665516135452344175248127716009475076898235948806865102190611206569455203113619737659317298084888661164462149312463531991217358229914845550540572469209606423242159059199222669397610154348314160116752962334763817647342838490814153303614359245368521901852848808280671637208561884570457561886393327150049271267317753104626797014150415506777873694244654797962992105622784824195978169292168791852080405217988380073076336851990024614025358552101619312532383143973021451735409942122495619682147767281289652589671272713006062662549920348273705186724322791831110792542426012026414304026228666523039555150819880999937728661210175872497133290608667912918386364417231397180293493607485775114809174396594125) := by norm_num
  have hnumhi : 2 * (((988429379262688025780091120152159473671277487946412426092471903279144216694570839143790242331047489886443753557043178063979890512733111518675488646871388697813103007168274353580119835852427964013682694525487772186498651551511197572798481993391567911119696879566435010662728784153573563509710347962542574464438437142083673017836376587289784373994466990310264446624297690392830322101947238780956183037950251379715779020625333616847246005073389062897869013365796352783013673905844435764669872085219867185202828135465435994022535005634562823232919304484209207373662189992633004985062227999648756674486444162468424827891732393008347580914328885847989458795389326074799237461401568977995894547947420624471359368715777790701034119718184686701598293170998394269081693570116867151255098368 : ℝ) / 4745449381213532517326150521267959011754943520886972591511543833501034140039425825792872979665516135452344175248127716009475076898235948806865102190611206569455203113619737659317298084888661164462149312463531991217358229914845550540572469209606423242159059199222669397610154348314160116752962334763817647342838490814153303614359245368521901852848808280671637208561884570457561886393327150049271267317753104626797014150415506777873694244654797962992105622784824195978169292168791852080405217988380073076336851990024614025358552101619312532383143973021451735409942122495619682147767281289652589671272713006062662549920348273705186724322791831110792542426012026414304026228666523039555150819880999937728661210175872497133290608667912918386364417231397180293493607485775114809174396594125) +
      ((1/4801 : ℝ)^193) / (1-(1/4801 : ℝ)^2)) < (4165798852162327384864631069350944721449801663835876741704356974990725258789969874338483693013598743367366111621434366513931673406223671124435167855344282701379740974940990911427916653671202761202635385940462192216642749594434637196600678414305891242961643350240864739322133272335114429355992021176640813437525446801829456223186362490297518675692156872225196922044787509663533902561558468339231866895777647908807550739263994025724910231108349067790763240684035584484955637302694109840419369044126699233208829146163729046241402536649825668936433434102599766526658178924374426361605906047297365328214282582668419451126987476618371566941473896697732500747459613302453976796051 : ℝ) / D676 := by norm_num
  constructor <;> linarith

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem block_8749_0 : block 8749 0 = (35810800194522112994977400204937664556494033439350903043942233041546863286527589767530432931559093895906709695324496517056020405332909594714200354143402388616566993639912607143731705105171081946858842163146493958695146167034561193305018972951218525314642715974900643712 : ℝ) / 313308689537497073261270722125781758924157050577896532322786820699633619067445284784180676334226553281779404031996078760388732379899569365248349486286985552458525846867005877464842327924190479284891165516979333520801129154390661364145946282606052227185711992114721157536825 := by
  norm_num [block, term, Finset.sum_range_succ]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem block_8749_1 : block 8749 1 = (164717021870003025781063215840606955073537954332316452124091098709142799883591139115214851888850789379457293691637677844135825574501241577250558685838799852722322445594364855928912698970198716164592847757401913021067649002361509754359860751285372762185837241498627879053562227328203648 : ℝ) / 180696153239511564437187186908340990210387613896723474144370870547445945543584496886632419304216939489773804211048576365097486445728288044821372148114242201585032594594661232531022479397631631729690792765039274000376914628934730570867481066096864990197981296569814905789301301937005032937522105889665872595848023992877933961548970240895312781667364940440754038559682680444549605671682437769547986756344397224996754961268617042161489565618156825487671343877412963542933551035963437925984104365336089682237834068759821702710924022928216904894625 := by
  norm_num [block, term, Finset.sum_range_succ]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem block_8749_2 : block 8749 2 = (579567321866981816318876664131990886550069655804925439846978264367523476041862543697006972860376134999760428624467600851338537771840584607421815724144178537958154555264913480475970488084115051179189715681043439006546992771518636710395008296488650266143611411440374131577792739461021786806656 : ℝ) / 2434049060343514497960024899961785078337450739400518451941916724669529942180954852955835736441584253654716893235835206263289862379187549949685588963567890052932322518250844050648654175600015524162410837996698670603715410705525313550932539006074703236567441168331658894438770639711717628129121458918727795207784353789522572886861558087145796130295075994381666276654735867217769587931356842282140643347674167063631301044891261785843092597744546726252007945245832760474683841751714141651356036104960125496472631985244699700269647254686846709588382825293955380961990154328944158262015924073675279255738027580914927476777940024805991443400805299588615817055458765653279750888062723091337063509820163437206965070147028920812195257600999178374806569417562293798225612376632606437061988261249893369039755382325 := by
  norm_num [block, term, Finset.sum_range_succ]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem sum_8749 : (∑ i ∈ range 96, term 8749 i) = (5223146644070114388889552711305837348102300150206812516787361719764255951099258583422201627534644696702267766476154976435721485497208824503260883737132977038540588559984157166584147694236401377810730467690866185779196233874323789373140543207322929439767702120085863996739543115342485659959110234462616198137101229917237114024393178179560128188481281643493448903861115481719210790425868493950527484036837252677234892270615255556103570305595620393425020158172727239540762659155983450796860796526756348475874960908919302689850631775864047771735207846501064778805800335079902502303489592703396561442512936161772482941893147252754571954573910692225743445533109572011723176728050451220132464461140588522796325503743914685520438380650745292346187372932153700010506036614067544452944324271943658761245353547763788670396642792511638656 : ℝ) / 45697309789969672253458983272356015593727593321951329448194462481333938397168183217690357849736224304255126321851924812387733650530984984486731777884642588323382367758537387579892538324712218557103690828918419829596448209342074763628914730949127962406330043443068366523795102567546576297526340152692799738484393081804280604970890320828400950438854088095210196961254197174970196421028718465984395676075935260276384183047447722788445585326019402786065453614952630651598503766325632056891776525125257050919009315708830252830568024833328645046560383033579956312350011193150968928113530738894032809824406275172138524926318754840258314104777109188443234412040868931340384306513158553040172767753630295551426528659155227302233933648933483703204310324917570987948961051695807432299426908989240907168514366144837214803700471533895944381125 := by
  have hs : (∑ i ∈ range 96, term 8749 i) = ∑ c ∈ range 3, block 8749 c := by
    simpa [block] using sum_chunks (term 8749) 0 3
  rw [hs]
  simp only [Finset.sum_range_succ, block_8749_0, block_8749_1, block_8749_2]
  norm_num

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem log_bound_8749 : (2285975550016543244412964320737871315561075364306598464413708784421390827428425870204002680466611351352218104376465803582233577047223372811407180127058499636760629809667605503078432834150818442642521463211922741362163395869328744897814706045175580594913890015605295434102191160376597955950123443401445647669378632357345511317629317760305073172383821719118445054267948338955715661587509730367573527170324056790894810638932833125030003572447065567681626063470704765603965614559539628972857126058628798437504014406962228969029571200593664186246397624758221840296791022303424155336348165696391811191901316010947983494768257750336153928360660770163742210341849964682942021717006 : ℝ) / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 < Real.log (4375/4374 : ℝ) ∧
    Real.log (4375/4374 : ℝ) < (2285975550016543244412964320737871315561075364306598464413708784421390827428425870204002680466611351352218104376465803582233577047223372811407180127058499636760629809667605503078432834150818442642521463211922741362163395869328744897814706045175580594913890015605295434102191160376597955950123443401445647669378632357345511317629317760305073172383821719118445054267948338955715661587509730367573527170324056790894810638932833125030003572447065567681626063470704765603965614559539628972857126058628798437504014406962228969029571200593664186246397624758221840296791022303424155336348165696391811191901316010947983494768257750336153928360660770163742210341849964682942021717007 : ℝ) / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have hlo := Real.sum_range_le_log_div (x := (1/8749 : ℝ)) (by norm_num) (by norm_num) 96
  have hhi := Real.log_div_le_sum_range_add (x := (1/8749 : ℝ)) (by norm_num) (by norm_num) 96
  have hratio : (1 + (1/8749 : ℝ)) / (1 - (1/8749 : ℝ)) = (4375/4374 : ℝ) := by norm_num
  rw [hratio] at hlo hhi
  have hlo' : (∑ i ∈ range 96, term 8749 i) ≤ (1/2 : ℝ)*Real.log (4375/4374 : ℝ) := by
    simpa only [term_eq, Nat.cast_ofNat] using hlo
  have hhi' : (1/2 : ℝ)*Real.log (4375/4374 : ℝ) ≤ (∑ i ∈ range 96, term 8749 i) +
      (1/8749 : ℝ)^193 / (1-(1/8749 : ℝ)^2) := by
    simpa only [term_eq, Nat.cast_ofNat] using hhi
  rw [sum_8749] at hlo' hhi'
  have hnumlo : (2285975550016543244412964320737871315561075364306598464413708784421390827428425870204002680466611351352218104376465803582233577047223372811407180127058499636760629809667605503078432834150818442642521463211922741362163395869328744897814706045175580594913890015605295434102191160376597955950123443401445647669378632357345511317629317760305073172383821719118445054267948338955715661587509730367573527170324056790894810638932833125030003572447065567681626063470704765603965614559539628972857126058628798437504014406962228969029571200593664186246397624758221840296791022303424155336348165696391811191901316010947983494768257750336153928360660770163742210341849964682942021717006 : ℝ) / D676 < 2 * ((5223146644070114388889552711305837348102300150206812516787361719764255951099258583422201627534644696702267766476154976435721485497208824503260883737132977038540588559984157166584147694236401377810730467690866185779196233874323789373140543207322929439767702120085863996739543115342485659959110234462616198137101229917237114024393178179560128188481281643493448903861115481719210790425868493950527484036837252677234892270615255556103570305595620393425020158172727239540762659155983450796860796526756348475874960908919302689850631775864047771735207846501064778805800335079902502303489592703396561442512936161772482941893147252754571954573910692225743445533109572011723176728050451220132464461140588522796325503743914685520438380650745292346187372932153700010506036614067544452944324271943658761245353547763788670396642792511638656 : ℝ) / 45697309789969672253458983272356015593727593321951329448194462481333938397168183217690357849736224304255126321851924812387733650530984984486731777884642588323382367758537387579892538324712218557103690828918419829596448209342074763628914730949127962406330043443068366523795102567546576297526340152692799738484393081804280604970890320828400950438854088095210196961254197174970196421028718465984395676075935260276384183047447722788445585326019402786065453614952630651598503766325632056891776525125257050919009315708830252830568024833328645046560383033579956312350011193150968928113530738894032809824406275172138524926318754840258314104777109188443234412040868931340384306513158553040172767753630295551426528659155227302233933648933483703204310324917570987948961051695807432299426908989240907168514366144837214803700471533895944381125) := by norm_num
  have hnumhi : 2 * (((5223146644070114388889552711305837348102300150206812516787361719764255951099258583422201627534644696702267766476154976435721485497208824503260883737132977038540588559984157166584147694236401377810730467690866185779196233874323789373140543207322929439767702120085863996739543115342485659959110234462616198137101229917237114024393178179560128188481281643493448903861115481719210790425868493950527484036837252677234892270615255556103570305595620393425020158172727239540762659155983450796860796526756348475874960908919302689850631775864047771735207846501064778805800335079902502303489592703396561442512936161772482941893147252754571954573910692225743445533109572011723176728050451220132464461140588522796325503743914685520438380650745292346187372932153700010506036614067544452944324271943658761245353547763788670396642792511638656 : ℝ) / 45697309789969672253458983272356015593727593321951329448194462481333938397168183217690357849736224304255126321851924812387733650530984984486731777884642588323382367758537387579892538324712218557103690828918419829596448209342074763628914730949127962406330043443068366523795102567546576297526340152692799738484393081804280604970890320828400950438854088095210196961254197174970196421028718465984395676075935260276384183047447722788445585326019402786065453614952630651598503766325632056891776525125257050919009315708830252830568024833328645046560383033579956312350011193150968928113530738894032809824406275172138524926318754840258314104777109188443234412040868931340384306513158553040172767753630295551426528659155227302233933648933483703204310324917570987948961051695807432299426908989240907168514366144837214803700471533895944381125) +
      ((1/8749 : ℝ)^193) / (1-(1/8749 : ℝ)^2)) < (2285975550016543244412964320737871315561075364306598464413708784421390827428425870204002680466611351352218104376465803582233577047223372811407180127058499636760629809667605503078432834150818442642521463211922741362163395869328744897814706045175580594913890015605295434102191160376597955950123443401445647669378632357345511317629317760305073172383821719118445054267948338955715661587509730367573527170324056790894810638932833125030003572447065567681626063470704765603965614559539628972857126058628798437504014406962228969029571200593664186246397624758221840296791022303424155336348165696391811191901316010947983494768257750336153928360660770163742210341849964682942021717007 : ℝ) / D676 := by norm_num
  constructor <;> linarith

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem log_identity : Real.log 2 = 72*Real.log (81/80 : ℝ) - 45*Real.log (225/224 : ℝ) -
    19*Real.log (2401/2400 : ℝ) + 31*Real.log (4375/4374 : ℝ) := by
  have hr : (((81/80 : ℝ)^72 * (4375/4374 : ℝ)^31) /
      ((225/224 : ℝ)^45 * (2401/2400 : ℝ)^19)) = 2 := by norm_num
  have hl := congrArg Real.log hr
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at hl
  simp only [Real.log_pow] at hl
  linarith

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem log_two_interval_670 : (6931471805599453094172321214581765680755001343602552541206800094933936219696947156058633269964186875420014810205706857336855202357581305570326707516350759619307275708283714351903070386238916734711233501153644979552391204751726815749320651555247341395258829504530070953263666426541042391578149520437404303855008019441706416715186447128399681717845469570262716310645461502572074024816377733896385506952606683411372738737229289564935470257626520988596932019650585547647033067936544325476327449512504060694381471046899465062201677204245245296126879465461931651746813926725041038025462596568691441928716082938031727143677826548775664850856740776484514644399404614226031930967 : ℝ) / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 < Real.log 2 ∧
    Real.log 2 < (6931471805599453094172321214581765680755001343602552541206800094933936219696947156058633269964186875420014810205706857336855202357581305570326707516350759619307275708283714351903070386238916734711233501153644979552391204751726815749320651555247341395258829504530070953263666426541042391578149520437404303855008019441706416715186447128399681717845469570262716310645461502572074024816377733896385506952606683411372738737229289564935470257626520988596932019650585547647033067936544325476327449512504060694381471046899465062201677204245245296126879465461931651746813926725041038025462596568691441928716082938031727143677826548775664850856740776484514644399404614226031930968 : ℝ) / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have h1 := log_bound_161
  have h2 := log_bound_449
  have h3 := log_bound_4801
  have h4 := log_bound_8749
  have hid := log_identity
  have hlo : (6931471805599453094172321214581765680755001343602552541206800094933936219696947156058633269964186875420014810205706857336855202357581305570326707516350759619307275708283714351903070386238916734711233501153644979552391204751726815749320651555247341395258829504530070953263666426541042391578149520437404303855008019441706416715186447128399681717845469570262716310645461502572074024816377733896385506952606683411372738737229289564935470257626520988596932019650585547647033067936544325476327449512504060694381471046899465062201677204245245296126879465461931651746813926725041038025462596568691441928716082938031727143677826548775664850856740776484514644399404614226031930967 : ℝ) / D670 <
      72*((124225199985571533112931286312089067623603395814590685434094051022236972879992404408758331760739941839078891598331571350059307313648808564469078590651000671375611559228564823027737846795356206732067256121247744862361600821184183757253453137815748027606279171542038017323918431208672754592960131398679182587907604178482009933320774251210683822998317284335116392048392218468888390741863688532654807273499639872165012185421897743166435546648850258385982861012039378331092626213352759465344888587047619041260281339237818758762111496781700233682585058283550279853119223764270376413056282130779305232858102493580181961826824721045181425586921758867545902866040348827864775475895349 : ℝ)/D676) - 45*((44543503493802798004957895633641183315984227993968882318942528187985892519906171905241322438584344728035648666422877040326654740419524130605251231226856907492224911149972663319385679654792281539037267391175410530394553497848652172400551497000336614604874004740574533832633511428460073368703775969124121824372827456063138881478117042711630176700869386546356821600049636955820225554630022915504666458013947951883522983975738886298556575943233289233420886213574330307114328808165531031993225147797857683166454268245826751440704013845760631801846462712738755092510315568761535520647688839313511800950670356155779147258221257659601544520198185373702432288042135947392366231360298 : ℝ)/D676) -
      19*((4165798852162327384864631069350944721449801663835876741704356974990725258789969874338483693013598743367366111621434366513931673406223671124435167855344282701379740974940990911427916653671202761202635385940462192216642749594434637196600678414305891242961643350240864739322133272335114429355992021176640813437525446801829456223186362490297518675692156872225196922044787509663533902561558468339231866895777647908807550739263994025724910231108349067790763240684035584484955637302694109840419369044126699233208829146163729046241402536649825668936433434102599766526658178924374426361605906047297365328214282582668419451126987476618371566941473896697732500747459613302453976796051 : ℝ)/D676) + 31*((2285975550016543244412964320737871315561075364306598464413708784421390827428425870204002680466611351352218104376465803582233577047223372811407180127058499636760629809667605503078432834150818442642521463211922741362163395869328744897814706045175580594913890015605295434102191160376597955950123443401445647669378632357345511317629317760305073172383821719118445054267948338955715661587509730367573527170324056790894810638932833125030003572447065567681626063470704765603965614559539628972857126058628798437504014406962228969029571200593664186246397624758221840296791022303424155336348165696391811191901316010947983494768257750336153928360660770163742210341849964682942021717006 : ℝ)/D676) := by norm_num
  have hhi : 72*((124225199985571533112931286312089067623603395814590685434094051022236972879992404408758331760739941839078891598331571350059307313648808564469078590651000671375611559228564823027737846795356206732067256121247744862361600821184183757253453137815748027606279171542038017323918431208672754592960131398679182587907604178482009933320774251210683822998317284335116392048392218468888390741863688532654807273499639872165012185421897743166435546648850258385982861012039378331092626213352759465344888587047619041260281339237818758762111496781700233682585058283550279853119223764270376413056282130779305232858102493580181961826824721045181425586921758867545902866040348827864775475895350 : ℝ)/D676) - 45*((44543503493802798004957895633641183315984227993968882318942528187985892519906171905241322438584344728035648666422877040326654740419524130605251231226856907492224911149972663319385679654792281539037267391175410530394553497848652172400551497000336614604874004740574533832633511428460073368703775969124121824372827456063138881478117042711630176700869386546356821600049636955820225554630022915504666458013947951883522983975738886298556575943233289233420886213574330307114328808165531031993225147797857683166454268245826751440704013845760631801846462712738755092510315568761535520647688839313511800950670356155779147258221257659601544520198185373702432288042135947392366231360297 : ℝ)/D676) -
      19*((4165798852162327384864631069350944721449801663835876741704356974990725258789969874338483693013598743367366111621434366513931673406223671124435167855344282701379740974940990911427916653671202761202635385940462192216642749594434637196600678414305891242961643350240864739322133272335114429355992021176640813437525446801829456223186362490297518675692156872225196922044787509663533902561558468339231866895777647908807550739263994025724910231108349067790763240684035584484955637302694109840419369044126699233208829146163729046241402536649825668936433434102599766526658178924374426361605906047297365328214282582668419451126987476618371566941473896697732500747459613302453976796050 : ℝ)/D676) + 31*((2285975550016543244412964320737871315561075364306598464413708784421390827428425870204002680466611351352218104376465803582233577047223372811407180127058499636760629809667605503078432834150818442642521463211922741362163395869328744897814706045175580594913890015605295434102191160376597955950123443401445647669378632357345511317629317760305073172383821719118445054267948338955715661587509730367573527170324056790894810638932833125030003572447065567681626063470704765603965614559539628972857126058628798437504014406962228969029571200593664186246397624758221840296791022303424155336348165696391811191901316010947983494768257750336153928360660770163742210341849964682942021717007 : ℝ)/D676) < (6931471805599453094172321214581765680755001343602552541206800094933936219696947156058633269964186875420014810205706857336855202357581305570326707516350759619307275708283714351903070386238916734711233501153644979552391204751726815749320651555247341395258829504530070953263666426541042391578149520437404303855008019441706416715186447128399681717845469570262716310645461502572074024816377733896385506952606683411372738737229289564935470257626520988596932019650585547647033067936544325476327449512504060694381471046899465062201677204245245296126879465461931651746813926725041038025462596568691441928716082938031727143677826548775664850856740776484514644399404614226031930968 : ℝ) / D670 := by norm_num
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

end FastLog

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a072633.main) := by
  intro h
  have hmock : ∀ n : ℕ, 1 ≤ n → (CandidateScratch.mock n : ℤ) =
      1 + round ((n : ℝ) / Real.log 2) := by
    intro n hn
    simpa [CandidateScratch.mock, OMA.S_oeis_a072633.a] using h n hn
  exact CandidateScratch.disproof_of_log_bounds FastLog.log_two_interval_670.1
    FastLog.log_two_interval_670.2 hmock
