import OMAReductions.R_oeis_a396857_R1

/-!
# Proof of `OMA.R_oeis_a396857_R1.H2`

We verify that each of the sixteen explicit powers `a ^ b` lies strictly inside the separated
consecutive self-power bracket `(k ^ k + 16777212, (k + 1) ^ (k + 1) - 16777212)`.

For `(3, 27, 11)` the inequality is checked directly by arithmetic. For the remaining fifteen
triples (`k ≥ 80`), we reduce the bracket to logarithmic inequalities with margin `1 / 10`,
derive certified `10 ^ (-25)`-accurate rational bounds for `Real.log p` (`p ∈ {2, 3, 5, 7, 11, 13}`)
via a unimodular system of six Størmer smooth ratios evaluated with a 4-term `artanh` Taylor bound,
and approximate each `Real.log k` by a 13-smooth rational ratio plus a 2-term `artanh` correction.
-/

-- Credit: @Typelin

namespace OMA.OEISA396857_R1_H2

/-! ## Section 1: Certified `artanh` bounds for `Real.log` -/

private lemma geom_sum_sq (N : ℕ) (x : ℝ) :
    (1 - x ^ 2) * ∑ j ∈ Finset.range N, x ^ (2 * j) = 1 - x ^ (2 * N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private lemma hasDerivAt_artanh_rem (N : ℕ) {x : ℝ} (hx0 : -1 < x) (hx1 : x < 1) :
    HasDerivAt
      (fun t => Real.log (1 + t) - Real.log (1 - t) -
        2 * ∑ j ∈ Finset.range N, t ^ (2 * j + 1) / (2 * j + 1 : ℝ))
      (2 * x ^ (2 * N) / (1 - x ^ 2)) x := by
  have h1 : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + x)) x := by
    simpa using ((hasDerivAt_id' x).const_add 1).log (by linarith)
  have h2 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1 / (1 - x)) x := by
    simpa using ((hasDerivAt_id' x).const_sub 1).log (by linarith)
  have hterm : ∀ j ∈ Finset.range N,
      HasDerivAt (fun t : ℝ => t ^ (2 * j + 1) / (2 * j + 1 : ℝ)) (x ^ (2 * j)) x := by
    intro j _
    have hp := (hasDerivAt_pow (2 * j + 1) x).div_const (2 * j + 1 : ℝ)
    have hne : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
    have heq : (↑(2 * j + 1) : ℝ) * x ^ (2 * j + 1 - 1) / (2 * (j : ℝ) + 1) = x ^ (2 * j) := by
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      rw [mul_div_cancel_left₀ _ hne]
    rwa [heq] at hp
  have hsum : HasDerivAt
      (fun t : ℝ => 2 * ∑ j ∈ Finset.range N, t ^ (2 * j + 1) / (2 * j + 1 : ℝ))
      (2 * ∑ j ∈ Finset.range N, x ^ (2 * j)) x :=
    (HasDerivAt.fun_sum hterm).const_mul 2
  have hall := (h1.sub h2).sub hsum
  have h1x : 1 + x ≠ 0 := by linarith
  have h2x : 1 - x ≠ 0 := by linarith
  have h3x : 1 - x ^ 2 ≠ 0 := by nlinarith
  have h12 : 1 / (1 + x) - -1 / (1 - x) = 2 / (1 - x ^ 2) := by
    have hfac : 1 - x ^ 2 = (1 + x) * (1 - x) := by ring
    rw [hfac]
    field_simp
    ring
  have heq : 1 / (1 + x) - -1 / (1 - x) - 2 * ∑ j ∈ Finset.range N, x ^ (2 * j) =
      2 * x ^ (2 * N) / (1 - x ^ 2) := by
    rw [h12, eq_div_iff h3x, sub_mul, div_mul_cancel₀ _ h3x, mul_comm (2 * _) (1 - x ^ 2),
        ← mul_assoc, mul_comm (1 - x ^ 2) 2, mul_assoc, geom_sum_sq]
    ring
  rwa [heq] at hall

private lemma artanh_bounds (N : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    2 * ∑ j ∈ Finset.range N, u ^ (2 * j + 1) / (2 * j + 1 : ℝ) ≤
      Real.log ((1 + u) / (1 - u)) ∧
    Real.log ((1 + u) / (1 - u)) ≤
      2 * ∑ j ∈ Finset.range N, u ^ (2 * j + 1) / (2 * j + 1 : ℝ) +
        2 * u ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - u ^ 2)) := by
  let f : ℝ → ℝ := fun t => Real.log (1 + t) - Real.log (1 - t) -
    2 * ∑ j ∈ Finset.range N, t ^ (2 * j + 1) / (2 * j + 1 : ℝ)
  have hf_deriv : ∀ x ∈ Set.Icc 0 u, HasDerivAt f (2 * x ^ (2 * N) / (1 - x ^ 2)) x := by
    intro x hx
    exact hasDerivAt_artanh_rem N (by linarith [hx.1]) (by linarith [hx.2])
  have hf_cont : ContinuousOn f (Set.Icc 0 u) :=
    fun x hx => (hf_deriv x hx).continuousAt.continuousWithinAt
  have hf_diff : DifferentiableOn ℝ f (interior (Set.Icc 0 u)) :=
    fun x hx => (hf_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
  have hf_mono : MonotoneOn f (Set.Icc 0 u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u) hf_cont hf_diff
    intro x hx
    rw [interior_Icc] at hx
    rw [(hf_deriv x ⟨hx.1.le, hx.2.le⟩).deriv]
    have hx0 : 0 ≤ x := hx.1.le
    have h1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    positivity
  have hlow : 0 ≤ f u := by
    have h0 : f 0 = 0 := by simp [f]
    linarith [hf_mono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0]
  let g : ℝ → ℝ := fun t => 2 * t ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - u ^ 2)) - f t
  have hg_deriv : ∀ x ∈ Set.Icc 0 u,
      HasDerivAt g (2 * x ^ (2 * N) / (1 - u ^ 2) - 2 * x ^ (2 * N) / (1 - x ^ 2)) x := by
    intro x hx
    have hp : HasDerivAt
        (fun t : ℝ => 2 * t ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - u ^ 2)))
        (2 * x ^ (2 * N) / (1 - u ^ 2)) x := by
      have h0 := ((hasDerivAt_pow (2 * N + 1) x).const_mul 2).div_const
        ((2 * N + 1 : ℝ) * (1 - u ^ 2))
      have hne1 : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
      have hne2 : 1 - u ^ 2 ≠ 0 := by nlinarith
      have heq : 2 * ((↑(2 * N + 1) : ℝ) * x ^ (2 * N + 1 - 1)) /
          ((2 * (N : ℝ) + 1) * (1 - u ^ 2)) = 2 * x ^ (2 * N) / (1 - u ^ 2) := by
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        rw [div_eq_div_iff (mul_ne_zero hne1 hne2) hne2]
        ring
      rwa [heq] at h0
    exact hp.sub (hf_deriv x hx)
  have hg_cont : ContinuousOn g (Set.Icc 0 u) :=
    fun x hx => (hg_deriv x hx).continuousAt.continuousWithinAt
  have hg_diff : DifferentiableOn ℝ g (interior (Set.Icc 0 u)) :=
    fun x hx => (hg_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
  have hg_mono : MonotoneOn g (Set.Icc 0 u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u) hg_cont hg_diff
    intro x hx
    rw [interior_Icc] at hx
    rw [(hg_deriv x ⟨hx.1.le, hx.2.le⟩).deriv]
    have hx0 : 0 ≤ x := hx.1.le
    have h1 : 0 < 1 - u ^ 2 := by nlinarith
    have h2 : 1 - u ^ 2 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have h3 : 2 * x ^ (2 * N) / (1 - x ^ 2) ≤ 2 * x ^ (2 * N) / (1 - u ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) h1 h2
    linarith
  have hhi : 0 ≤ g u := by
    have h0 : g 0 = 0 := by simp [g, f]
    linarith [hg_mono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0]
  have hlog : Real.log ((1 + u) / (1 - u)) = Real.log (1 + u) - Real.log (1 - u) :=
    Real.log_div (by linarith) (by linarith)
  rw [hlog]
  exact ⟨by linarith [hlow], by linarith [hhi]⟩

private lemma log_div_eq_artanh {p q : ℝ} (hq : 0 < q) (hpq : q ≤ p) :
    let u := (p - q) / (p + q)
    0 ≤ u ∧ u < 1 ∧ (1 + u) / (1 - u) = p / q := by
  have hp : 0 < p := lt_of_lt_of_le hq hpq
  refine ⟨div_nonneg (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith), ?_⟩
  have h1 : p + q ≠ 0 := by linarith
  have hnum : 1 + (p - q) / (p + q) = 2 * p / (p + q) := by rw [one_add_div h1]; ring
  have hden : 1 - (p - q) / (p + q) = 2 * q / (p + q) := by rw [one_sub_div h1]; ring
  rw [hnum, hden, div_div_div_cancel_right₀ h1, mul_div_mul_left _ _ two_ne_zero]

private lemma log_div_bounds_4 {p q lo hi : ℝ} (hq : 0 < q) (hpq : q ≤ p)
    (hlo : lo ≤ 2 * (((p - q) / (p + q)) + ((p - q) / (p + q)) ^ 3 / 3 +
      ((p - q) / (p + q)) ^ 5 / 5 + ((p - q) / (p + q)) ^ 7 / 7))
    (hhi : 2 * (((p - q) / (p + q)) + ((p - q) / (p + q)) ^ 3 / 3 +
      ((p - q) / (p + q)) ^ 5 / 5 + ((p - q) / (p + q)) ^ 7 / 7) +
      2 * ((p - q) / (p + q)) ^ 9 / (9 * (1 - ((p - q) / (p + q)) ^ 2)) ≤ hi) :
    lo ≤ Real.log (p / q) ∧ Real.log (p / q) ≤ hi := by
  obtain ⟨hu0, hu1, heq⟩ := log_div_eq_artanh hq hpq
  have hb := artanh_bounds 4 hu0 hu1
  rw [heq] at hb
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hb
  norm_num at hb
  exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

private lemma log_div_bounds_2 {p q u_hi : ℝ} (hq : 0 < q) (hpq : q ≤ p)
    (hu_hi : (p - q) / (p + q) ≤ u_hi) (hu1' : u_hi < 1) :
    let u := (p - q) / (p + q)
    2 * (u + u ^ 3 / 3) ≤ Real.log (p / q) ∧
    Real.log (p / q) ≤ 2 * (u + u ^ 3 / 3) + 2 * u_hi ^ 5 / (5 * (1 - u_hi ^ 2)) := by
  obtain ⟨hu0, hu1, heq⟩ := log_div_eq_artanh hq hpq
  have hb := artanh_bounds 2 hu0 hu1
  rw [heq] at hb
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hb
  norm_num at hb
  refine ⟨by linarith [hb.1], ?_⟩
  set u := (p - q) / (p + q)
  have hu_hi0 : 0 ≤ u_hi := le_trans hu0 hu_hi
  have hpow : u ^ 5 ≤ u_hi ^ 5 := pow_le_pow_left₀ hu0 hu_hi 5
  have hden : 0 < 5 * (1 - u_hi ^ 2) := by nlinarith
  have hden_le : 5 * (1 - u_hi ^ 2) ≤ 5 * (1 - u ^ 2) := by nlinarith
  have hrem : 2 * u ^ 5 / (5 * (1 - u ^ 2)) ≤ 2 * u_hi ^ 5 / (5 * (1 - u_hi ^ 2)) :=
    (div_le_div_of_nonneg_right (by linarith) (by linarith)).trans
      (div_le_div_of_nonneg_left (by positivity) hden hden_le)
  linarith [hb.2]

private lemma log_div_lower_1 {p q : ℝ} (hq : 0 < q) (hpq : q ≤ p) :
    2 * ((p - q) / (p + q)) ≤ Real.log (p / q) := by
  obtain ⟨hu0, hu1, heq⟩ := log_div_eq_artanh hq hpq
  have hb := (artanh_bounds 1 hu0 hu1).1
  rw [heq] at hb
  simp only [Finset.sum_range_one] at hb
  norm_num at hb
  linarith

/-! ## Section 2: Certified bounds for `Real.log p` (`p ∈ {2, 3, 5, 7, 11, 13}`) -/

private lemma log_pow6 (a2 a3 a5 a7 a11 a13 : ℕ) :
    Real.log ((2 : ℝ) ^ a2 * 3 ^ a3 * 5 ^ a5 * 7 ^ a7 * 11 ^ a11 * 13 ^ a13) =
      a2 * Real.log 2 + a3 * Real.log 3 + a5 * Real.log 5 +
      a7 * Real.log 7 + a11 * Real.log 11 + a13 * Real.log 13 := by
  repeat rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]

private lemma stormer_L0 :
    (13726838119721789609348721 : ℝ) / 10 ^ 28 ≤ -3 * Real.log 2 + 6 * Real.log 3 - Real.log 7 - Real.log 13 ∧ -3 * Real.log 2 + 6 * Real.log 3 - Real.log 7 - Real.log 13 ≤ (13726838119721789609348722 : ℝ) / 10 ^ 28 := by
  have heq : Real.log (729 / 728 : ℝ) = -3 * Real.log 2 + 6 * Real.log 3 - Real.log 7 - Real.log 13 := by
    have hnum : (729 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 6 * 5 ^ 0 * 7 ^ 0 * 11 ^ 0 * 13 ^ 0 := by norm_num
    have hden : (728 : ℝ) = (2 : ℝ) ^ 3 * 3 ^ 0 * 5 ^ 0 * 7 ^ 1 * 11 ^ 0 * 13 ^ 1 := by norm_num
    rw [Real.log_div (by norm_num) (by norm_num), hnum, hden, log_pow6, log_pow6]; ring
  rw [← heq]
  exact log_div_bounds_4 (p := 729) (q := 728) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma stormer_L1 :
    (4165798852162327384864631 : ℝ) / 10 ^ 28 ≤ -5 * Real.log 2 - Real.log 3 - 2 * Real.log 5 + 4 * Real.log 7 ∧ -5 * Real.log 2 - Real.log 3 - 2 * Real.log 5 + 4 * Real.log 7 ≤ (4165798852162327384864632 : ℝ) / 10 ^ 28 := by
  have heq : Real.log (2401 / 2400 : ℝ) = -5 * Real.log 2 - Real.log 3 - 2 * Real.log 5 + 4 * Real.log 7 := by
    have hnum : (2401 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 0 * 5 ^ 0 * 7 ^ 4 * 11 ^ 0 * 13 ^ 0 := by norm_num
    have hden : (2400 : ℝ) = (2 : ℝ) ^ 5 * 3 ^ 1 * 5 ^ 2 * 7 ^ 0 * 11 ^ 0 * 13 ^ 0 := by norm_num
    rw [Real.log_div (by norm_num) (by norm_num), hnum, hden, log_pow6, log_pow6]; ring
  rw [← heq]
  exact log_div_bounds_4 (p := 2401) (q := 2400) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma stormer_L2 :
    (2285975550016543244412964 : ℝ) / 10 ^ 28 ≤ -Real.log 2 - 7 * Real.log 3 + 4 * Real.log 5 + Real.log 7 ∧ -Real.log 2 - 7 * Real.log 3 + 4 * Real.log 5 + Real.log 7 ≤ (2285975550016543244412965 : ℝ) / 10 ^ 28 := by
  have heq : Real.log (4375 / 4374 : ℝ) = -Real.log 2 - 7 * Real.log 3 + 4 * Real.log 5 + Real.log 7 := by
    have hnum : (4375 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 0 * 5 ^ 4 * 7 ^ 1 * 11 ^ 0 * 13 ^ 0 := by norm_num
    have hden : (4374 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 7 * 5 ^ 0 * 7 ^ 0 * 11 ^ 0 * 13 ^ 0 := by norm_num
    rw [Real.log_div (by norm_num) (by norm_num), hnum, hden, log_pow6, log_pow6]; ring
  rw [← heq]
  exact log_div_bounds_4 (p := 4375) (q := 4374) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma stormer_L3 :
    (1502516718325140219864675 : ℝ) / 10 ^ 28 ≤ 9 * Real.log 2 - Real.log 5 - 3 * Real.log 11 + Real.log 13 ∧ 9 * Real.log 2 - Real.log 5 - 3 * Real.log 11 + Real.log 13 ≤ (1502516718325140219864676 : ℝ) / 10 ^ 28 := by
  have heq : Real.log (6656 / 6655 : ℝ) = 9 * Real.log 2 - Real.log 5 - 3 * Real.log 11 + Real.log 13 := by
    have hnum : (6656 : ℝ) = (2 : ℝ) ^ 9 * 3 ^ 0 * 5 ^ 0 * 7 ^ 0 * 11 ^ 0 * 13 ^ 1 := by norm_num
    have hden : (6655 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 0 * 5 ^ 1 * 7 ^ 0 * 11 ^ 3 * 13 ^ 0 := by norm_num
    rw [Real.log_div (by norm_num) (by norm_num), hnum, hden, log_pow6, log_pow6]; ring
  rw [← heq]
  exact log_div_bounds_4 (p := 6656) (q := 6655) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma stormer_L4 :
    (939187603414004347089978 : ℝ) / 10 ^ 28 ≤ 3 * Real.log 2 - 2 * Real.log 3 - Real.log 7 + 3 * Real.log 11 - 2 * Real.log 13 ∧ 3 * Real.log 2 - 2 * Real.log 3 - Real.log 7 + 3 * Real.log 11 - 2 * Real.log 13 ≤ (939187603414004347089979 : ℝ) / 10 ^ 28 := by
  have heq : Real.log (10648 / 10647 : ℝ) = 3 * Real.log 2 - 2 * Real.log 3 - Real.log 7 + 3 * Real.log 11 - 2 * Real.log 13 := by
    have hnum : (10648 : ℝ) = (2 : ℝ) ^ 3 * 3 ^ 0 * 5 ^ 0 * 7 ^ 0 * 11 ^ 3 * 13 ^ 0 := by norm_num
    have hden : (10647 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 2 * 5 ^ 0 * 7 ^ 1 * 11 ^ 0 * 13 ^ 2 := by norm_num
    rw [Real.log_div (by norm_num) (by norm_num), hnum, hden, log_pow6, log_pow6]; ring
  rw [← heq]
  exact log_div_bounds_4 (p := 10648) (q := 10647) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma stormer_L5 :
    (81168501751656062385880 : ℝ) / 10 ^ 28 ≤ -6 * Real.log 2 + 6 * Real.log 3 - 2 * Real.log 5 - Real.log 7 - Real.log 11 + 2 * Real.log 13 ∧ -6 * Real.log 2 + 6 * Real.log 3 - 2 * Real.log 5 - Real.log 7 - Real.log 11 + 2 * Real.log 13 ≤ (81168501751656062385881 : ℝ) / 10 ^ 28 := by
  have heq : Real.log (123201 / 123200 : ℝ) = -6 * Real.log 2 + 6 * Real.log 3 - 2 * Real.log 5 - Real.log 7 - Real.log 11 + 2 * Real.log 13 := by
    have hnum : (123201 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 6 * 5 ^ 0 * 7 ^ 0 * 11 ^ 0 * 13 ^ 2 := by norm_num
    have hden : (123200 : ℝ) = (2 : ℝ) ^ 6 * 3 ^ 0 * 5 ^ 2 * 7 ^ 1 * 11 ^ 1 * 13 ^ 0 := by norm_num
    rw [Real.log_div (by norm_num) (by norm_num), hnum, hden, log_pow6, log_pow6]; ring
  rw [← heq]
  exact log_div_bounds_4 (p := 123201) (q := 123200) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma log2_bounds :
    (6931471805599453094172320 : ℝ) / 10 ^ 25 ≤ Real.log 2 ∧ Real.log 2 ≤ (6931471805599453094172323 : ℝ) / 10 ^ 25 := by
  have h0 := stormer_L0; have h1 := stormer_L1; have h2 := stormer_L2
  have h3 := stormer_L3; have h4 := stormer_L4; have h5 := stormer_L5
  constructor <;> linarith

private lemma log3_bounds :
    (10986122886681096913952450 : ℝ) / 10 ^ 25 ≤ Real.log 3 ∧ Real.log 3 ≤ (10986122886681096913952455 : ℝ) / 10 ^ 25 := by
  have h0 := stormer_L0; have h1 := stormer_L1; have h2 := stormer_L2
  have h3 := stormer_L3; have h4 := stormer_L4; have h5 := stormer_L5
  constructor <;> linarith

private lemma log5_bounds :
    (16094379124341003746007590 : ℝ) / 10 ^ 25 ≤ Real.log 5 ∧ Real.log 5 ≤ (16094379124341003746007597 : ℝ) / 10 ^ 25 := by
  have h0 := stormer_L0; have h1 := stormer_L1; have h2 := stormer_L2
  have h3 := stormer_L3; have h4 := stormer_L4; have h5 := stormer_L5
  constructor <;> linarith

private lemma log7_bounds :
    (19459101490553133051053524 : ℝ) / 10 ^ 25 ≤ Real.log 7 ∧ Real.log 7 ≤ (19459101490553133051053532 : ℝ) / 10 ^ 25 := by
  have h0 := stormer_L0; have h1 := stormer_L1; have h2 := stormer_L2
  have h3 := stormer_L3; have h4 := stormer_L4; have h5 := stormer_L5
  constructor <;> linarith

private lemma log11_bounds :
    (23978952727983705440619431 : ℝ) / 10 ^ 25 ≤ Real.log 11 ∧ Real.log 11 ≤ (23978952727983705440619441 : ℝ) / 10 ^ 25 := by
  have h0 := stormer_L0; have h1 := stormer_L1; have h2 := stormer_L2
  have h3 := stormer_L3; have h4 := stormer_L4; have h5 := stormer_L5
  constructor <;> linarith

private lemma log13_bounds :
    (25649493574615367360534870 : ℝ) / 10 ^ 25 ≤ Real.log 13 ∧ Real.log 13 ≤ (25649493574615367360534880 : ℝ) / 10 ^ 25 := by
  have h0 := stormer_L0; have h1 := stormer_L1; have h2 := stormer_L2
  have h3 := stormer_L3; have h4 := stormer_L4; have h5 := stormer_L5
  constructor <;> linarith

/-! ## Section 3: Reduction from smooth log approximations to self-power brackets -/

private lemma bracket_of_log {a b k : ℕ} (ha : 2 ≤ a) (hk : 80 ≤ k)
    (hL : (k : ℝ) * Real.log k + 1 / 10 < (b : ℝ) * Real.log a)
    (hR : (b : ℝ) * Real.log a + 1 / 10 < ((k + 1 : ℕ) : ℝ) * Real.log (k + 1 : ℕ)) :
    k ^ k + 16777212 < a ^ b ∧ a ^ b + 16777212 < (k + 1) ^ (k + 1) := by
  have hk_pow : 16777212 * 10 < k ^ k := by
    have h1 : 16777212 * 10 < 80 ^ 5 := by decide
    have h2 : 80 ^ 5 ≤ 80 ^ 80 := Nat.pow_le_pow_right (by decide) (by decide)
    have h3 : 80 ^ 80 ≤ k ^ k :=
      (Nat.pow_le_pow_left hk 80).trans (Nat.pow_le_pow_right (by omega) hk)
    omega
  have hk_powR : (16777212 : ℝ) * 10 < (k : ℝ) ^ k := by exact_mod_cast hk_pow
  have hlog11 : Real.log (11 / 10 : ℝ) ≤ 1 / 10 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 11 / 10)
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) ^ k := by positivity
  have ha_pos : (0 : ℝ) < (a : ℝ) ^ b := by positivity
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) ^ (k + 1) := by positivity
  have h1 : (11 / 10 : ℝ) * (k : ℝ) ^ k < (a : ℝ) ^ b := by
    rw [← Real.log_lt_log_iff (by positivity) ha_pos,
      Real.log_mul (by norm_num) (ne_of_gt hk_pos), Real.log_pow, Real.log_pow]
    linarith
  have h2 : (11 / 10 : ℝ) * (a : ℝ) ^ b < ((k + 1 : ℕ) : ℝ) ^ (k + 1) := by
    rw [← Real.log_lt_log_iff (by positivity) hk1_pos,
      Real.log_mul (by norm_num) (ne_of_gt ha_pos), Real.log_pow, Real.log_pow]
    linarith
  have hleft : (k : ℝ) ^ k + 16777212 < (a : ℝ) ^ b := by linarith
  have hright : (a : ℝ) ^ b + 16777212 < ((k + 1 : ℕ) : ℝ) ^ (k + 1) := by linarith
  exact ⟨by exact_mod_cast hleft, by exact_mod_cast hright⟩

private lemma bracket_case {a b k : ℕ} (ha : 2 ≤ a) (hk : 80 ≤ k)
    (e2 e3 e5 e7 e11 e13 a2 a3 a5 a7 a11 a13 b2 b3 b5 b7 b11 b13 P Q : ℕ)
    (u_hi la_lo la_hi lo_s hi_s lo_r hi_r : ℝ)
    (ha_fac : (a : ℝ) = (2 : ℝ) ^ e2 * 3 ^ e3 * 5 ^ e5 * 7 ^ e7 * 11 ^ e11 * 13 ^ e13)
    (hP : (P : ℝ) = (2 : ℝ) ^ a2 * 3 ^ a3 * 5 ^ a5 * 7 ^ a7 * 11 ^ a11 * 13 ^ a13)
    (hQ : (Q : ℝ) = (2 : ℝ) ^ b2 * 3 ^ b3 * 5 ^ b5 * 7 ^ b7 * 11 ^ b11 * 13 ^ b13)
    (hPQ : P ≤ k * Q)
    (hu_hi : (((k * Q : ℝ) - P) / ((k * Q : ℝ) + P)) ≤ u_hi)
    (hu1 : u_hi < 1)
    (h_lo_r : lo_r ≤ 2 * ((((k * Q : ℝ) - P) / ((k * Q : ℝ) + P)) +
        (((k * Q : ℝ) - P) / ((k * Q : ℝ) + P)) ^ 3 / 3))
    (h_hi_r : 2 * ((((k * Q : ℝ) - P) / ((k * Q : ℝ) + P)) +
        (((k * Q : ℝ) - P) / ((k * Q : ℝ) + P)) ^ 3 / 3) +
        2 * u_hi ^ 5 / (5 * (1 - u_hi ^ 2)) ≤ hi_r)
    (h_la_lo : la_lo ≤ e2 * Real.log 2 + e3 * Real.log 3 + e5 * Real.log 5 +
        e7 * Real.log 7 + e11 * Real.log 11 + e13 * Real.log 13)
    (h_la_hi : e2 * Real.log 2 + e3 * Real.log 3 + e5 * Real.log 5 +
        e7 * Real.log 7 + e11 * Real.log 11 + e13 * Real.log 13 ≤ la_hi)
    (h_lo_s : lo_s ≤
        ((a2 : ℝ) - b2) * Real.log 2 + ((a3 : ℝ) - b3) * Real.log 3 +
        ((a5 : ℝ) - b5) * Real.log 5 + ((a7 : ℝ) - b7) * Real.log 7 +
        ((a11 : ℝ) - b11) * Real.log 11 + ((a13 : ℝ) - b13) * Real.log 13)
    (h_hi_s :
        ((a2 : ℝ) - b2) * Real.log 2 + ((a3 : ℝ) - b3) * Real.log 3 +
        ((a5 : ℝ) - b5) * Real.log 5 + ((a7 : ℝ) - b7) * Real.log 7 +
        ((a11 : ℝ) - b11) * Real.log 11 + ((a13 : ℝ) - b13) * Real.log 13 ≤ hi_s)
    (hL : (k : ℝ) * (hi_s + hi_r) + 1 / 10 < (b : ℝ) * la_lo)
    (hR : (b : ℝ) * la_hi + 1 / 10 < ((k + 1 : ℕ) : ℝ) * (lo_s + lo_r + 2 / (2 * (k : ℝ) + 1))) :
    k ^ k + 16777212 < a ^ b ∧ a ^ b + 16777212 < (k + 1) ^ (k + 1) := by
  have hk0 : (0 : ℝ) < k := by positivity
  have hPpos : (0 : ℝ) < P := by rw [hP]; positivity
  have hQpos : (0 : ℝ) < Q := by rw [hQ]; positivity
  have hPQ' : (P : ℝ) ≤ (k : ℝ) * Q := by exact_mod_cast hPQ
  have hb := log_div_bounds_2 hPpos hPQ' hu_hi hu1
  have hloga : Real.log (a : ℝ) =
      e2 * Real.log 2 + e3 * Real.log 3 + e5 * Real.log 5 +
      e7 * Real.log 7 + e11 * Real.log 11 + e13 * Real.log 13 := by
    rw [ha_fac, log_pow6]
  have hlogP : Real.log (P : ℝ) =
      a2 * Real.log 2 + a3 * Real.log 3 + a5 * Real.log 5 +
      a7 * Real.log 7 + a11 * Real.log 11 + a13 * Real.log 13 := by
    rw [hP, log_pow6]
  have hlogQ : Real.log (Q : ℝ) =
      b2 * Real.log 2 + b3 * Real.log 3 + b5 * Real.log 5 +
      b7 * Real.log 7 + b11 * Real.log 11 + b13 * Real.log 13 := by
    rw [hQ, log_pow6]
  have hlogk : Real.log ((k : ℝ) * Q / P) = Real.log k + Real.log Q - Real.log P := by
    rw [Real.log_div (by positivity) (ne_of_gt hPpos), Real.log_mul (ne_of_gt hk0) (ne_of_gt hQpos)]
  rw [hlogP, hlogQ] at hlogk
  have hlk_lo : lo_s + lo_r ≤ Real.log k := by linarith [hb.1]
  have hlk_hi : Real.log k ≤ hi_s + hi_r := by linarith [hb.2]
  have hstep : 2 / (2 * (k : ℝ) + 1) ≤ Real.log (((k + 1 : ℕ) : ℝ) / k) := by
    have h1 := log_div_lower_1 (p := ((k + 1 : ℕ) : ℝ)) (q := (k : ℝ))
      hk0 (by exact_mod_cast Nat.le_succ k)
    have heq : 2 * ((((k + 1 : ℕ) : ℝ) - k) / (((k + 1 : ℕ) : ℝ) + k)) =
        2 / (2 * (k : ℝ) + 1) := by push_cast; ring
    linarith
  have hlog_succ : Real.log ((k + 1 : ℕ) : ℝ) =
      Real.log k + Real.log (((k + 1 : ℕ) : ℝ) / k) := by
    rw [Real.log_div (by positivity) (ne_of_gt hk0)]; ring
  have hk_nonneg : (0 : ℝ) ≤ k := by positivity
  have hb_nonneg : (0 : ℝ) ≤ b := by positivity
  have hk1_nonneg : (0 : ℝ) ≤ (k + 1 : ℕ) := by positivity
  have hla_lo : la_lo ≤ Real.log a := by linarith [hloga, h_la_lo]
  have hla_hi : Real.log a ≤ la_hi := by linarith [hloga, h_la_hi]
  have h1 : (k : ℝ) * Real.log k ≤ (k : ℝ) * (hi_s + hi_r) :=
    mul_le_mul_of_nonneg_left hlk_hi hk_nonneg
  have h2 : (b : ℝ) * la_lo ≤ (b : ℝ) * Real.log a :=
    mul_le_mul_of_nonneg_left hla_lo hb_nonneg
  have h3 : (b : ℝ) * Real.log a ≤ (b : ℝ) * la_hi :=
    mul_le_mul_of_nonneg_left hla_hi hb_nonneg
  have h4 : ((k + 1 : ℕ) : ℝ) * (lo_s + lo_r + 2 / (2 * (k : ℝ) + 1)) ≤
      ((k + 1 : ℕ) : ℝ) * Real.log (k + 1 : ℕ) := by
    rw [hlog_succ]
    exact mul_le_mul_of_nonneg_left (by linarith [hlk_lo, hstep]) hk1_nonneg
  exact bracket_of_log ha hk (by linarith) (by linarith)

/-! ## Section 4: Verification of all sixteen brackets -/

private lemma case_1 :
    5297 ^ 5297 + 16777212 < 2 ^ 65536 ∧ 2 ^ 65536 + 16777212 < (5297 + 1) ^ (5297 + 1) := by
  have h2 := log2_bounds; have h3 := log3_bounds; have h5 := log5_bounds
  have h7 := log7_bounds; have h11 := log11_bounds; have h13 := log13_bounds
  exact bracket_case (by norm_num) (by norm_num)
    1 0 0 0 0 0 16 2 0 0 1 0 0 0 2 2 0 0 6488064 1225 (59 / 1000000)
    (6931471805599453094172320 / 10 ^ 25) (6931471805599453094172323 / 10 ^ 25)
    (85747786161148875181159193 / 10 ^ 25) (85747786161148875181159291 / 10 ^ 25)
    (1172854296391610574292 / 10 ^ 25) (1172854296391610577153 / 10 ^ 25)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)

private lemma case_2 :
    11 ^ 11 + 16777212 < 3 ^ 27 ∧ 3 ^ 27 + 16777212 < (11 + 1) ^ (11 + 1) := by decide

private lemma case_3 :
    316371496058 ^ 316371496058 + 16777212 < 3 ^ 7625597484987 ∧ 3 ^ 7625597484987 + 16777212 < (316371496058 + 1) ^ (316371496058 + 1) := by
  have h2 := log2_bounds; have h3 := log3_bounds; have h5 := log5_bounds
  have h7 := log7_bounds; have h11 := log11_bounds; have h13 := log13_bounds
  exact bracket_case (by norm_num) (by norm_num)
    0 1 0 0 0 0 45 2 0 0 0 0 0 0 0 1 1 1 316659348799488 1001 (23 / 500000)
    (10986122886681096913952450 / 10 ^ 25) (10986122886681096913952455 / 10 ^ 25)
    (264800929232185377213451447 / 10 ^ 25) (264800929232185377213451620 / 10 ^ 25)
    (900572509135493462209 / 10 ^ 25) (900572509135493463034 / 10 ^ 25)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)

private lemma case_4 :
    80 ^ 80 + 16777212 < 4 ^ 256 ∧ 4 ^ 256 + 16777212 < (80 + 1) ^ (80 + 1) := by
  have h2 := log2_bounds; have h3 := log3_bounds; have h5 := log5_bounds
  have h7 := log7_bounds; have h11 := log11_bounds; have h13 := log13_bounds
  exact bracket_case (by norm_num) (by norm_num)
    2 0 0 0 0 0 4 0 1 0 0 0 0 0 0 0 0 0 80 1 0
    (13862943611198906188344640 / 10 ^ 25) (13862943611198906188344646 / 10 ^ 25)
    (43820266346738816122696870 / 10 ^ 25) (43820266346738816122696889 / 10 ^ 25)
    (0 / 10 ^ 25) (0 / 10 ^ 25)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)

private lemma case_5 :
    758 ^ 758 + 16777212 < 5 ^ 3125 ∧ 5 ^ 3125 + 16777212 < (758 + 1) ^ (758 + 1) := by
  have h2 := log2_bounds; have h3 := log3_bounds; have h5 := log5_bounds
  have h7 := log7_bounds; have h11 := log11_bounds; have h13 := log13_bounds
  exact bracket_case (by norm_num) (by norm_num)
    0 0 1 0 0 0 9 0 0 0 0 3 0 3 1 0 1 0 1124864 1485 (341 / 1000000)
    (16094379124341003746007590 / 10 ^ 25) (16094379124341003746007597 / 10 ^ 25)
    (66300026461873180000671087 / 10 ^ 25) (66300026461873180000671176 / 10 ^ 25)
    (6807394550536553400360 / 10 ^ 25) (6807394550536571843377 / 10 ^ 25)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)

private lemma case_6 :
    9163 ^ 9163 + 16777212 < 6 ^ 46656 ∧ 6 ^ 46656 + 16777212 < (9163 + 1) ^ (9163 + 1) := by
  have h2 := log2_bounds; have h3 := log3_bounds; have h5 := log5_bounds
  have h7 := log7_bounds; have h11 := log11_bounds; have h13 := log13_bounds
  exact bracket_case (by norm_num) (by norm_num)
    1 1 0 0 0 0 13 3 0 1 0 0 0 0 0 0 0 2 1548288 169 (21 / 250000)
    (17917594692280550008124770 / 10 ^ 25) (17917594692280550008124778 / 10 ^ 25)
    (91227616474158579296081274 / 10 ^ 25) (91227616474158579296081356 / 10 ^ 25)
    (1672675493553049124158 / 10 ^ 25) (1672675493553049140887 / 10 ^ 25)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)

private lemma case_7 :
    135607 ^ 135607 + 16777212 < 7 ^ 823543 ∧ 7 ^ 823543 + 16777212 < (135607 + 1) ^ (135607 + 1) := by
  have h2 := log2_bounds; have h3 := log3_bounds; have h5 := log5_bounds
  have h7 := log7_bounds; have h11 := log11_bounds; have h13 := log13_bounds
  exact bracket_case (by norm_num) (by norm_num)
    0 0 0 1 0 0 26 0 0 0 0 0 0 2 1 0 1 0 67108864 495 (31 / 250000)
    (19459101490553133051053524 / 10 ^ 25) (19459101490553133051053532 / 10 ^ 25)
    (118172689319898877433948372 / 10 ^ 25) (118172689319898877433948477 / 10 ^ 25)
    (2473435850323480004801 / 10 ^ 25) (2473435850323480122067 / 10 ^ 25)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)

private lemma case_8 :
    2376341 ^ 2376341 + 16777212 < 8 ^ 16777216 ∧ 8 ^ 16777216 + 16777212 < (2376341 + 1) ^ (2376341 + 1) := by
  have h2 := log2_bounds; have h3 := log3_bounds; have h5 := log5_bounds
  have h7 := log7_bounds; have h11 := log11_bounds; have h13 := log13_bounds
  exact bracket_case (by norm_num) (by norm_num)
    3 0 0 0 0 0 22 4 0 0 0 0 0 0 0 0 1 1 339738624 143 (23 / 200000)
    (20794415416798359282516960 / 10 ^ 25) (20794415416798359282516969 / 10 ^ 25)
    (146808424967313282926446519 / 10 ^ 25) (146808424967313282926446625 / 10 ^ 25)
    (2299709540655168367635 / 10 ^ 25) (2299709540655168448090 / 10 ^ 25)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)

private lemma case_9 :
    48122413 ^ 48122413 + 16777212 < 9 ^ 387420489 ∧ 9 ^ 387420489 + 16777212 < (48122413 + 1) ^ (48122413 + 1) := by
  have h2 := log2_bounds; have h3 := log3_bounds; have h5 := log5_bounds
  have h7 := log7_bounds; have h11 := log11_bounds; have h13 := log13_bounds
  exact bracket_case (by norm_num) (by norm_num)
    0 2 0 0 0 0 28 0 0 0 2 0 0 3 2 0 0 0 32480690176 675 (3 / 100000)
    (21972245773362193827904900 / 10 ^ 25) (21972245773362193827904910 / 10 ^ 25)
    (176891989104026799284191263 / 10 ^ 25) (176891989104026799284191396 / 10 ^ 25)
    (596828804894552521930 / 10 ^ 25) (596828804894552522029 / 10 ^ 25)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)

private lemma case_10 :
    1105747502 ^ 1105747502 + 16777212 < 10 ^ 10000000000 ∧ 10 ^ 10000000000 + 16777212 < (1105747502 + 1) ^ (1105747502 + 1) := by
  have h2 := log2_bounds; have h3 := log3_bounds; have h5 := log5_bounds
  have h7 := log7_bounds; have h11 := log11_bounds; have h13 := log13_bounds
  exact bracket_case (by norm_num) (by norm_num)
    1 0 1 0 0 0 29 2 0 0 1 1 0 0 4 0 0 0 690952863744 625 (101 / 1000000)
    (23025850929940456840179910 / 10 ^ 25) (23025850929940456840179920 / 10 ^ 25)
    (208235857940981391376026093 / 10 ^ 25) (208235857940981391376026238 / 10 ^ 25)
    (2016215118610724840198 / 10 ^ 25) (2016215118610724882240 / 10 ^ 25)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)

private lemma case_11 :
    28422708555 ^ 28422708555 + 16777212 < 11 ^ 285311670611 ∧ 11 ^ 285311670611 + 16777212 < (28422708555 + 1) ^ (28422708555 + 1) := by
  have h2 := log2_bounds; have h3 := log3_bounds; have h5 := log5_bounds
  have h7 := log7_bounds; have h11 := log11_bounds; have h13 := log13_bounds
  exact bracket_case (by norm_num) (by norm_num)
    0 0 0 0 1 0 25 0 0 1 2 0 0 0 0 0 0 0 28420603904 1 (19 / 500000)
    (23978952727983705440619431 / 10 ^ 25) (23978952727983705440619441 / 10 ^ 25)
    (240703802086506871286600386 / 10 ^ 25) (240703802086506871286600489 / 10 ^ 25)
    (740509625465542827560 / 10 ^ 25) (740509625465542827878 / 10 ^ 25)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)

private lemma case_12 :
    808072924335 ^ 808072924335 + 16777212 < 12 ^ 8916100448256 ∧ 12 ^ 8916100448256 + 16777212 < (808072924335 + 1) ^ (808072924335 + 1) := by
  have h2 := log2_bounds; have h3 := log3_bounds; have h5 := log5_bounds
  have h7 := log7_bounds; have h11 := log11_bounds; have h13 := log13_bounds
  exact bracket_case (by norm_num) (by norm_num)
    2 1 0 0 0 0 41 0 4 0 0 0 0 5 0 1 0 0 1374389534720000 1701 (13 / 250000)
    (24849066497880003102297090 / 10 ^ 25) (24849066497880003102297101 / 10 ^ 25)
    (274178144602982974224279673 / 10 ^ 25) (274178144602982974224279857 / 10 ^ 25)
    (1036839865135723285973 / 10 ^ 25) (1036839865135723287495 / 10 ^ 25)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)

private lemma case_13 :
    25176178504163 ^ 25176178504163 + 16777212 < 13 ^ 302875106592253 ∧ 13 ^ 302875106592253 + 16777212 < (25176178504163 + 1) ^ (25176178504163 + 1) := by
  have h2 := log2_bounds; have h3 := log3_bounds; have h5 := log5_bounds
  have h7 := log7_bounds; have h11 := log11_bounds; have h13 := log13_bounds
  exact bracket_case (by norm_num) (by norm_num)
    0 0 0 0 0 1 47 0 0 0 0 2 0 3 1 1 0 0 23784635532050432 945 (29 / 200000)
    (25649493574615367360534870 / 10 ^ 25) (25649493574615367360534880 / 10 ^ 25)
    (308566312737467602608250286 / 10 ^ 25) (308566312737467602608250477 / 10 ^ 25)
    (2880921699098688502854 / 10 ^ 25) (2880921699098688759244 / 10 ^ 25)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)

private lemma case_14 :
    852979371086831 ^ 852979371086831 + 16777212 < 14 ^ 11112006825558016 ∧ 14 ^ 11112006825558016 + 16777212 < (852979371086831 + 1) ^ (852979371086831 + 1) := by
  have h2 := log2_bounds; have h3 := log3_bounds; have h5 := log5_bounds
  have h7 := log7_bounds; have h11 := log11_bounds; have h13 := log13_bounds
  exact bracket_case (by norm_num) (by norm_num)
    1 0 0 1 0 0 50 0 2 0 0 0 0 1 0 0 1 0 28147497671065600 33 (3 / 200000)
    (26390573296152586145225844 / 10 ^ 25) (26390573296152586145225855 / 10 ^ 25)
    (343797272913989859846059284 / 10 ^ 25) (343797272913989859846059463 / 10 ^ 25)
    (291877743276601184491 / 10 ^ 25) (291877743276601184495 / 10 ^ 25)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)

private lemma case_15 :
    31222775265851433 ^ 31222775265851433 + 16777212 < 15 ^ 437893890380859375 ∧ 15 ^ 437893890380859375 + 16777212 < (31222775265851433 + 1) ^ (31222775265851433 + 1) := by
  have h2 := log2_bounds; have h3 := log3_bounds; have h5 := log5_bounds
  have h7 := log7_bounds; have h11 := log11_bounds; have h13 := log13_bounds
  exact bracket_case (by norm_num) (by norm_num)
    0 1 1 0 0 0 46 0 0 0 3 0 0 1 0 0 0 0 93660798500470784 3 (41 / 1000000)
    (27080502011022100659960040 / 10 ^ 25) (27080502011022100659960052 / 10 ^ 25)
    (379798438354844861739832558 / 10 ^ 25) (379798438354844861739832731 / 10 ^ 25)
    (803644079987360693169 / 10 ^ 25) (803644079987360693634 / 10 ^ 25)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)

private lemma case_16 :
    1227922129080763866 ^ 1227922129080763866 + 16777212 < 16 ^ 18446744073709551616 ∧ 16 ^ 18446744073709551616 + 16777212 < (1227922129080763866 + 1) ^ (1227922129080763866 + 1) := by
  have h2 := log2_bounds; have h3 := log3_bounds; have h5 := log5_bounds
  have h7 := log7_bounds; have h11 := log11_bounds; have h13 := log13_bounds
  exact bracket_case (by norm_num) (by norm_num)
    4 0 0 0 0 0 59 4 1 1 0 0 0 0 0 0 3 0 1634266232780205588480 1331 (31 / 1000000)
    (27725887222397812376689280 / 10 ^ 25) (27725887222397812376689292 / 10 ^ 25)
    (416517950508035140687179471 / 10 ^ 25) (416517950508035140687179713 / 10 ^ 25)
    (600380029014258006438 / 10 ^ 25) (600380029014258006554 / 10 ^ 25)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)

end OMA.OEISA396857_R1_H2

theorem OMA.solution : OMA.R_oeis_a396857_R1.H2 := by
  rintro ⟨a, b, k⟩ hr
  change k ^ k + 16777212 < a ^ b ∧ a ^ b + 16777212 < (k + 1) ^ (k + 1)
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hr
  rcases hr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact OMA.OEISA396857_R1_H2.case_1
  · exact OMA.OEISA396857_R1_H2.case_2
  · exact OMA.OEISA396857_R1_H2.case_3
  · exact OMA.OEISA396857_R1_H2.case_4
  · exact OMA.OEISA396857_R1_H2.case_5
  · exact OMA.OEISA396857_R1_H2.case_6
  · exact OMA.OEISA396857_R1_H2.case_7
  · exact OMA.OEISA396857_R1_H2.case_8
  · exact OMA.OEISA396857_R1_H2.case_9
  · exact OMA.OEISA396857_R1_H2.case_10
  · exact OMA.OEISA396857_R1_H2.case_11
  · exact OMA.OEISA396857_R1_H2.case_12
  · exact OMA.OEISA396857_R1_H2.case_13
  · exact OMA.OEISA396857_R1_H2.case_14
  · exact OMA.OEISA396857_R1_H2.case_15
  · exact OMA.OEISA396857_R1_H2.case_16
