import OMAReductions.R_oeis_a333512_R1_H1_R1

-- Step oeis-a333512.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a333512.R1.H1.R1
-- Credit: @yuka30240
-- Proof via adjacent-base 0th/1st/2nd-order palindromic carry-chain congruences on the
-- middle bases t = b + 1 and t + 1 = b + 2 (plus 0th-order congruences on b and b + 3),
-- reducing all cases to 9 <= t <= 69, followed by kernel verification.

namespace OMA.P_oeis_a333512_R1_H1_R1_H2

private lemma seven_digit_bounds {B a c e m : ℤ} (hB : 2 ≤ B)
    (ha0 : 0 < a) (ha : a < B) (hc0 : 0 ≤ c) (hc : c < B)
    (he0 : 0 ≤ e) (he : e < B) (hm0 : 0 ≤ m) (hm : m < B) :
    a * B ^ 6 + c * B ^ 5 <
        a * (B ^ 6 + 1) + c * (B ^ 5 + B) + e * (B ^ 4 + B ^ 2) + m * B ^ 3 ∧
      a * (B ^ 6 + 1) + c * (B ^ 5 + B) + e * (B ^ 4 + B ^ 2) + m * B ^ 3 <
        a * B ^ 6 + (c + 1) * B ^ 5 := by
  have hB2 : 0 < B ^ 2 := by positivity
  have hB3 : 0 < B ^ 3 := by positivity
  have hB4 : 0 < B ^ 4 := by positivity
  constructor
  · have h1 : 0 ≤ c * B := mul_nonneg hc0 (by omega)
    have h2 : 0 ≤ e * (B ^ 4 + B ^ 2) := mul_nonneg he0 (by positivity)
    have h3 : 0 ≤ m * B ^ 3 := mul_nonneg hm0 (by positivity)
    linarith
  · have h1 : 0 ≤ (B - 1 - e) * B ^ 4 := mul_nonneg (by omega) hB4.le
    have h2 : 0 ≤ (B - 1 - m) * B ^ 3 := mul_nonneg (by omega) hB3.le
    have h3 : 0 ≤ (B - 1 - e) * B ^ 2 := mul_nonneg (by omega) hB2.le
    have h4 : 0 ≤ (B - 1 - c) * B := mul_nonneg (by omega) (by omega)
    have h5 : 0 < B - a := by omega
    have hexp : (a * B ^ 6 + (c + 1) * B ^ 5) -
        (a * (B ^ 6 + 1) + c * (B ^ 5 + B) + e * (B ^ 4 + B ^ 2) + m * B ^ 3) =
        (B - 1 - e) * B ^ 4 + (B - 1 - m) * B ^ 3 + (B - 1 - e) * B ^ 2 +
        (B - 1 - c) * B + (B - a) := by
      ring
    linarith

private lemma seven_digit_leading_bounds {B a c e m : ℤ} (hB : 2 ≤ B)
    (ha0 : 0 < a) (ha : a < B) (hc0 : 0 ≤ c) (hc : c < B)
    (he0 : 0 ≤ e) (he : e < B) (hm0 : 0 ≤ m) (hm : m < B) :
    a * B ^ 6 < a * (B ^ 6 + 1) + c * (B ^ 5 + B) + e * (B ^ 4 + B ^ 2) + m * B ^ 3 ∧
      a * (B ^ 6 + 1) + c * (B ^ 5 + B) + e * (B ^ 4 + B ^ 2) + m * B ^ 3 < (a + 1) * B ^ 6 := by
  obtain ⟨hlo, hhi⟩ := seven_digit_bounds hB ha0 ha hc0 hc he0 he hm0 hm
  have hB5 : 0 < B ^ 5 := by positivity
  constructor
  · have : 0 ≤ c * B ^ 5 := mul_nonneg hc0 hB5.le
    linarith
  · have : (c + 1) * B ^ 5 ≤ B * B ^ 5 := mul_le_mul_of_nonneg_right (by omega) hB5.le
    have hB6 : B * B ^ 5 = B ^ 6 := by ring
    linarith

private lemma adjacent_upper {B a c e m A C E M : ℤ} (hB : 4 ≤ B)
    (ha0 : 0 < a) (ha : a < B) (hc0 : 0 ≤ c) (hc : c < B)
    (he0 : 0 ≤ e) (he : e < B) (hm0 : 0 ≤ m) (hm : m < B)
    (hA0 : 0 < A) (hA : A < B + 1) (hC0 : 0 ≤ C) (hC : C < B + 1)
    (heq : a * (B ^ 6 + 1) + c * (B ^ 5 + B) + e * (B ^ 4 + B ^ 2) + m * B ^ 3 =
      A * ((B + 1) ^ 6 + 1) + C * ((B + 1) ^ 5 + (B + 1)) +
      E * ((B + 1) ^ 4 + (B + 1) ^ 2) + M * (B + 1) ^ 3) :
    ∃ k r u : ℤ, -3 ≤ k ∧ k ≤ 3 ∧ 0 ≤ r ∧ r ≤ 3 ∧
      2 * a - 2 * c + 2 * e - m - A = k * (B + 1) ∧
      3 * A + C = r * (B + 1) + k ∧
      9 * a - 4 * c + e + 3 * A - E - (r + 3 * k) = u * (B + 1) := by
  set x : ℤ := B + 1
  set k : ℤ := -((a - A) * x ^ 5 + (-6 * a + c - C) * x ^ 4 + (15 * a - 5 * c + e - E) * x ^ 3 +
    (-20 * a + 10 * c - 4 * e + m - M) * x ^ 2 + (15 * a - 10 * c + 7 * e - 3 * m - E) * x +
    (-6 * a + 6 * c - 6 * e + 3 * m - C))
  have hk_eq : 2 * a - 2 * c + 2 * e - m - A = k * x := by
    dsimp [k, x]
    linear_combination heq
  have hk_lo : -3 ≤ k := by
    by_contra! hlt
    have h1 : k * x ≤ -4 * x := mul_le_mul_of_nonneg_right (by omega) (by omega : 0 ≤ x)
    omega
  have hk_hi : k ≤ 3 := by
    by_contra! hgt
    have h1 : 4 * x ≤ k * x := mul_le_mul_of_nonneg_right (by omega) (by omega : 0 ≤ x)
    omega
  set q1 : ℤ := -((a - A) * x ^ 4 + (-6 * a + c - C) * x ^ 3 + (15 * a - 5 * c + e - E) * x ^ 2 +
    (-20 * a + 10 * c - 4 * e + m - M) * x + (15 * a - 10 * c + 7 * e - 3 * m - E))
  have hkq1 : q1 * x - k = -6 * a + 6 * c - 6 * e + 3 * m - C := by
    dsimp [q1, k]
    ring
  set r : ℤ := -q1 - 3 * k
  have hr_eq : 3 * A + C = r * x + k := by
    dsimp [r]
    linear_combination -3 * hk_eq - hkq1
  have hr_lo : 0 ≤ r := by
    by_contra! hlt
    have h1 : r * x ≤ -1 * x := mul_le_mul_of_nonneg_right (by omega) (by omega : 0 ≤ x)
    omega
  have hr_hi : r ≤ 3 := by
    by_contra! hgt
    have h1 : 4 * x ≤ r * x := mul_le_mul_of_nonneg_right (by omega) (by omega : 0 ≤ x)
    omega
  set q2 : ℤ := -((a - A) * x ^ 3 + (-6 * a + c - C) * x ^ 2 + (15 * a - 5 * c + e - E) * x +
    (-20 * a + 10 * c - 4 * e + m - M))
  have hq12 : q2 * x - q1 = 15 * a - 10 * c + 7 * e - 3 * m - E := by
    dsimp [q2, q1]
    ring
  set u : ℤ := q2 - 3 * k
  have hu_eq : 9 * a - 4 * c + e + 3 * A - E - (r + 3 * k) = u * x := by
    dsimp [u, r]
    linear_combination hq12 - 3 * hk_eq
  exact ⟨k, r, u, hk_lo, hk_hi, hr_lo, hr_hi, hk_eq, hr_eq, hu_eq⟩

private lemma adjacent_lower {B a c e m A C E M : ℤ} (hB : 4 ≤ B)
    (ha0 : 0 < a) (ha : a < B) (hc0 : 0 ≤ c) (hc : c < B)
    (hA0 : 0 < A) (hA : A < B + 1) (hC0 : 0 ≤ C) (hC : C < B + 1)
    (hE0 : 0 ≤ E) (hE : E < B + 1) (hM0 : 0 ≤ M) (hM : M < B + 1)
    (heq : a * (B ^ 6 + 1) + c * (B ^ 5 + B) + e * (B ^ 4 + B ^ 2) + m * B ^ 3 =
      A * ((B + 1) ^ 6 + 1) + C * ((B + 1) ^ 5 + (B + 1)) +
      E * ((B + 1) ^ 4 + (B + 1) ^ 2) + M * (B + 1) ^ 3) :
    ∃ l s v : ℤ, 0 ≤ l ∧ l ≤ 6 ∧ 0 ≤ s ∧ s ≤ 3 ∧
      2 * A + 2 * C + 2 * E + M - a = l * B ∧
      3 * a - c = s * B - l ∧
      9 * A + 4 * C + E + 3 * a - e + (s + 3 * l) = v * B := by
  set l : ℤ := -((A - a) * B ^ 5 + (6 * A + C - c) * B ^ 4 + (15 * A + 5 * C + E - e) * B ^ 3 +
    (20 * A + 10 * C + 4 * E + M - m) * B ^ 2 + (15 * A + 10 * C + 7 * E + 3 * M - e) * B +
    (6 * A + 6 * C + 6 * E + 3 * M - c))
  have hl_eq : 2 * A + 2 * C + 2 * E + M - a = l * B := by
    dsimp [l]
    linear_combination -heq
  have hl_lo : 0 ≤ l := by
    by_contra! hlt
    have h1 : l * B ≤ -1 * B := mul_le_mul_of_nonneg_right (by omega) (by omega : 0 ≤ B)
    omega
  have hl_hi : l ≤ 6 := by
    by_contra! hgt
    have h1 : 7 * B ≤ l * B := mul_le_mul_of_nonneg_right (by omega) (by omega : 0 ≤ B)
    omega
  set p1 : ℤ := -((A - a) * B ^ 4 + (6 * A + C - c) * B ^ 3 + (15 * A + 5 * C + E - e) * B ^ 2 +
    (20 * A + 10 * C + 4 * E + M - m) * B + (15 * A + 10 * C + 7 * E + 3 * M - e))
  have hlp1 : p1 * B - l = 6 * A + 6 * C + 6 * E + 3 * M - c := by
    dsimp [p1, l]
    ring
  set s : ℤ := p1 - 3 * l
  have hs_eq : 3 * a - c = s * B - l := by
    dsimp [s]
    linear_combination -3 * hl_eq + hlp1
  have hs_lo : 0 ≤ s := by
    by_contra! hlt
    have h1 : s * B ≤ -1 * B := mul_le_mul_of_nonneg_right (by omega) (by omega : 0 ≤ B)
    omega
  have hs_hi : s ≤ 3 := by
    by_contra! hgt
    have h1 : 4 * B ≤ s * B := mul_le_mul_of_nonneg_right (by omega) (by omega : 0 ≤ B)
    omega
  set p2 : ℤ := -((A - a) * B ^ 3 + (6 * A + C - c) * B ^ 2 + (15 * A + 5 * C + E - e) * B +
    (20 * A + 10 * C + 4 * E + M - m))
  have hp12 : p2 * B - p1 = 15 * A + 10 * C + 7 * E + 3 * M - e := by
    dsimp [p2, p1]
    ring
  set v : ℤ := p2 - 3 * l
  have hv_eq : 9 * A + 4 * C + E + 3 * a - e + (s + 3 * l) = v * B := by
    dsimp [v, s]
    linear_combination hp12 - 3 * hl_eq
  exact ⟨l, s, v, hl_lo, hl_hi, hs_lo, hs_hi, hl_eq, hs_eq, hv_eq⟩

private lemma leading_le_sub_six {t a : ℤ} (ht : 9 ≤ t) (h : a * t ^ 6 < (t - 1) ^ 7) :
    a ≤ t - 6 := by
  by_contra! hgt
  have h1 : (t - 5) * t ^ 6 ≤ a * t ^ 6 :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have h2 : (t - 1) ^ 7 < (t - 5) * t ^ 6 := by
    set u : ℤ := t - 9
    have hu : 0 ≤ u := by omega
    have hexp : (t - 5) * t ^ 6 - (t - 1) ^ 7 =
        2 * u ^ 6 + 87 * u ^ 5 + 1520 * u ^ 4 + 13375 * u ^ 3 +
        59826 * u ^ 2 + 113609 * u + 28612 := by
      dsimp [u]; ring
    have hpos : 0 < 2 * u ^ 6 + 87 * u ^ 5 + 1520 * u ^ 4 + 13375 * u ^ 3 +
        59826 * u ^ 2 + 113609 * u + 28612 := by positivity
    linarith
  linarith

private lemma middle_base_params {B a c k r l s : ℤ} (hB : 9 ≤ B)
    (ha0 : 0 < a) (ha : a ≤ B - 6) (hc0 : 0 ≤ c) (hc : c < B)
    (hklo : -3 ≤ k) (hkhi : k ≤ 3) (_hrlo : 0 ≤ r) (_hrhi : r ≤ 3)
    (hllo : 0 ≤ l) (hlhi : l ≤ 6) (_hslo : 0 ≤ s) (_hshi : s ≤ 3)
    (h1 : 3 * a + c = r * B + k) (h2 : 3 * a - c = s * B - l) :
    6 * a = (r + s) * B + (k - l) ∧ 2 * c = (r - s) * B + (k + l) ∧
      1 ≤ r + s ∧ r + s ≤ 5 ∧ -1 ≤ r - s ∧ r - s ≤ 2 := by
  have ha6 : 6 * a = (r + s) * B + (k - l) := by linarith
  have hc2 : 2 * c = (r - s) * B + (k + l) := by linarith
  have hjlo : 1 ≤ r + s := by
    by_contra! hlt
    have : (r + s) * B ≤ 0 * B := mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega
  have hjhi : r + s ≤ 5 := by
    by_contra! hgt
    have : 6 * B ≤ (r + s) * B := mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega
  have hdlo : -1 ≤ r - s := by
    by_contra! hlt
    have : (r - s) * B ≤ -2 * B := mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega
  have hdhi : r - s ≤ 2 := by
    by_contra! hgt
    have : 3 * B ≤ (r - s) * B := mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega
  exact ⟨ha6, hc2, hjlo, hjhi, hdlo, hdhi⟩

private lemma leading_diff_bounds {t a1 c1 a2 c2 : ℤ} (ht : 40 ≤ t)
    (hc10 : 0 ≤ c1) (hc1 : c1 < t) (ha20 : 0 < a2) (ha2 : a2 ≤ t - 6) (hc20 : 0 ≤ c2) (hc2 : c2 < t + 1)
    (h1 : a2 * (t + 1) ^ 6 + c2 * (t + 1) ^ 5 < a1 * t ^ 6 + (c1 + 1) * t ^ 5)
    (h2 : a1 * t ^ 6 + c1 * t ^ 5 < a2 * (t + 1) ^ 6 + (c2 + 1) * (t + 1) ^ 5) :
    a2 ≤ a1 ∧ a1 - a2 ≤ 6 ∧ 6 * a2 + c2 - c1 ≤ (a1 - a2) * t ∧
      (a1 - a2) * t < 6 * a2 + c2 - c1 + 22 := by
  have ht5 : 0 < t ^ 5 := by positivity
  have hlin1 : (a2 * t + 6 * a2 + c2) * t ^ 5 < (a1 * t + c1 + 1) * t ^ 5 := by
    have hexp : a2 * (t + 1) ^ 6 + c2 * (t + 1) ^ 5 - (a2 * t + 6 * a2 + c2) * t ^ 5 =
        (15 * a2 + 5 * c2) * t ^ 4 + (20 * a2 + 10 * c2) * t ^ 3 + (15 * a2 + 10 * c2) * t ^ 2 +
        (6 * a2 + 5 * c2) * t + (a2 + c2) := by ring
    have hpos : 0 < (15 * a2 + 5 * c2) * t ^ 4 + (20 * a2 + 10 * c2) * t ^ 3 +
        (15 * a2 + 10 * c2) * t ^ 2 + (6 * a2 + 5 * c2) * t + (a2 + c2) := by positivity
    linarith
  have hcancel1 : a2 * t + 6 * a2 + c2 < a1 * t + c1 + 1 := by
    by_contra! hge
    have := mul_le_mul_of_nonneg_right hge ht5.le
    linarith
  have hlin2 : (a1 * t + c1) * t ^ 5 < (a2 * t + 6 * a2 + c2 + 22) * t ^ 5 := by
    have hexp : a2 * (t + 1) ^ 6 + (c2 + 1) * (t + 1) ^ 5 - (a2 * t + 6 * a2 + c2 + 1) * t ^ 5 =
        a2 * (15 * t ^ 4 + 20 * t ^ 3 + 15 * t ^ 2 + 6 * t + 1) +
        (c2 + 1) * (5 * t ^ 4 + 10 * t ^ 3 + 10 * t ^ 2 + 5 * t + 1) := by ring
    have hp1 : 0 ≤ 15 * t ^ 4 + 20 * t ^ 3 + 15 * t ^ 2 + 6 * t + 1 := by positivity
    have hp2 : 0 ≤ 5 * t ^ 4 + 10 * t ^ 3 + 10 * t ^ 2 + 5 * t + 1 := by positivity
    have hm1 : a2 * (15 * t ^ 4 + 20 * t ^ 3 + 15 * t ^ 2 + 6 * t + 1) ≤
        t * (15 * t ^ 4 + 20 * t ^ 3 + 15 * t ^ 2 + 6 * t + 1) :=
      mul_le_mul_of_nonneg_right (by omega) hp1
    have hm2 : (c2 + 1) * (5 * t ^ 4 + 10 * t ^ 3 + 10 * t ^ 2 + 5 * t + 1) ≤
        (t + 1) * (5 * t ^ 4 + 10 * t ^ 3 + 10 * t ^ 2 + 5 * t + 1) :=
      mul_le_mul_of_nonneg_right (by omega) hp2
    have hrem : t * (15 * t ^ 4 + 20 * t ^ 3 + 15 * t ^ 2 + 6 * t + 1) +
        (t + 1) * (5 * t ^ 4 + 10 * t ^ 3 + 10 * t ^ 2 + 5 * t + 1) < 21 * t ^ 5 := by
      set u : ℤ := t - 40
      have hu : 0 ≤ u := by omega
      have hdiff : 21 * t ^ 5 - (t * (15 * t ^ 4 + 20 * t ^ 3 + 15 * t ^ 2 + 6 * t + 1) +
          (t + 1) * (5 * t ^ 4 + 10 * t ^ 3 + 10 * t ^ 2 + 5 * t + 1)) =
          u ^ 5 + 165 * u ^ 4 + 10365 * u ^ 3 + 299779 * u ^ 2 + 3670313 * u + 10526119 := by
        dsimp [u]; ring
      have hpos : 0 < u ^ 5 + 165 * u ^ 4 + 10365 * u ^ 3 + 299779 * u ^ 2 +
          3670313 * u + 10526119 := by positivity
      linarith
    linarith
  have hcancel2 : a1 * t + c1 < a2 * t + 6 * a2 + c2 + 22 := by
    by_contra! hge
    have := mul_le_mul_of_nonneg_right hge ht5.le
    linarith
  have ha2_le : a2 ≤ a1 := by
    by_contra! hlt
    have hbase : t ^ 6 < (t + 1) ^ 6 := pow_lt_pow_left₀ (by omega) (by omega) (by decide)
    have hm1 : a2 * t ^ 6 < a2 * (t + 1) ^ 6 := mul_lt_mul_of_pos_left hbase ha20
    have hm2 : (a1 + 1) * t ^ 6 ≤ a2 * t ^ 6 :=
      mul_le_mul_of_nonneg_right (by omega) (by positivity)
    have hlow : a1 * t ^ 6 + (c1 + 1) * t ^ 5 ≤ (a1 + 1) * t ^ 6 := by
      have : (c1 + 1) * t ^ 5 ≤ t * t ^ 5 := mul_le_mul_of_nonneg_right (by omega) ht5.le
      have : t * t ^ 5 = t ^ 6 := by ring
      linarith
    have h3 : 0 ≤ c2 * (t + 1) ^ 5 := mul_nonneg hc20 (by positivity)
    linarith
  have hdiff6 : a1 - a2 ≤ 6 := by
    by_contra! hgt
    have : 7 * t ≤ (a1 - a2) * t := mul_le_mul_of_nonneg_right (by omega) (by omega)
    have : (a1 - a2) * t = a1 * t - a2 * t := by ring
    linarith only [this, ‹7 * t ≤ (a1 - a2) * t›, hcancel2, ha2, hc10, hc2]
  exact ⟨ha2_le, hdiff6, by linarith, by linarith⟩

private lemma outer_a0_eq {t a0 a1 c1 p q : ℤ} (ht : 40 ≤ t)
    (hplo : 0 ≤ p) (hphi : p ≤ 1) (hqlo : 4 ≤ q) (hqhi : q ≤ 6)
    (ha1 : 6 * a1 = t + p) (hc1 : 2 * c1 = t + q)
    (h1 : a1 * t ^ 6 + c1 * t ^ 5 < (a0 + 1) * (t - 1) ^ 6)
    (h2 : a0 * (t - 1) ^ 6 < a1 * t ^ 6 + (c1 + 1) * t ^ 5) :
    a0 = a1 + 1 := by
  have ht1' : 0 < t - 1 := by omega
  have ht1 : 0 < (t - 1) ^ 6 := by positivity
  have hlo : (a1 + 1) * (t - 1) ^ 6 < a1 * t ^ 6 + c1 * t ^ 5 := by
    have h6 : 6 * ((a1 * t ^ 6 + c1 * t ^ 5) - (a1 + 1) * (t - 1) ^ 6) =
        (t + p) * (t ^ 6 - (t - 1) ^ 6) + 3 * (t + q) * t ^ 5 - 6 * (t - 1) ^ 6 := by
      linear_combination (t ^ 6 - (t - 1) ^ 6) * ha1 + 3 * t ^ 5 * hc1
    set u : ℤ := t - 40
    have hu : 0 ≤ u := by omega
    have hdiff : (t + p) * (t ^ 6 - (t - 1) ^ 6) + 3 * (t + q) * t ^ 5 - 6 * (t - 1) ^ 6 =
        3 * u ^ 6 + (6 * p + 3 * q + 741) * u ^ 5 + (1185 * p + 600 * q + 76130) * u ^ 4 +
        (93620 * p + 48000 * q + 4164905) * u ^ 3 + (3698385 * p + 1920000 * q + 127980516) * u ^ 2 +
        (73054806 * p + 38400000 * q + 2094577315) * u +
        (577256239 * p + 307200000 * q + 14265786994) := by
      dsimp [u]; ring
    have hpos : 0 < 3 * u ^ 6 + (6 * p + 3 * q + 741) * u ^ 5 +
        (1185 * p + 600 * q + 76130) * u ^ 4 + (93620 * p + 48000 * q + 4164905) * u ^ 3 +
        (3698385 * p + 1920000 * q + 127980516) * u ^ 2 +
        (73054806 * p + 38400000 * q + 2094577315) * u +
        (577256239 * p + 307200000 * q + 14265786994) := by
      have : 0 ≤ 6 * p + 3 * q + 741 := by omega
      have : 0 ≤ 1185 * p + 600 * q + 76130 := by omega
      have : 0 ≤ 93620 * p + 48000 * q + 4164905 := by omega
      have : 0 ≤ 3698385 * p + 1920000 * q + 127980516 := by omega
      have : 0 ≤ 73054806 * p + 38400000 * q + 2094577315 := by omega
      have : 0 < 577256239 * p + 307200000 * q + 14265786994 := by omega
      positivity
    linarith
  have hhi : a1 * t ^ 6 + (c1 + 1) * t ^ 5 < (a1 + 2) * (t - 1) ^ 6 := by
    have h6 : 6 * ((a1 + 2) * (t - 1) ^ 6 - (a1 * t ^ 6 + (c1 + 1) * t ^ 5)) =
        12 * (t - 1) ^ 6 - (t + p) * (t ^ 6 - (t - 1) ^ 6) - 3 * (t + q + 2) * t ^ 5 := by
      linear_combination -(t ^ 6 - (t - 1) ^ 6) * ha1 - 3 * t ^ 5 * hc1
    set u : ℤ := t - 40
    have hu : 0 ≤ u := by omega
    have hdiff : 12 * (t - 1) ^ 6 - (t + p) * (t ^ 6 - (t - 1) ^ 6) - 3 * (t + q + 2) * t ^ 5 =
        3 * u ^ 6 + (657 - 6 * p - 3 * q) * u ^ 5 + (59560 - 1185 * p - 600 * q) * u ^ 4 +
        (2857375 - 93620 * p - 48000 * q) * u ^ 3 + (76389174 - 3698385 * p - 1920000 * q) * u ^ 2 +
        (1076693849 - 73054806 * p - 38400000 * q) * u +
        (6232275572 - 577256239 * p - 307200000 * q) := by
      dsimp [u]; ring
    have hpos : 0 < 3 * u ^ 6 + (657 - 6 * p - 3 * q) * u ^ 5 +
        (59560 - 1185 * p - 600 * q) * u ^ 4 + (2857375 - 93620 * p - 48000 * q) * u ^ 3 +
        (76389174 - 3698385 * p - 1920000 * q) * u ^ 2 +
        (1076693849 - 73054806 * p - 38400000 * q) * u +
        (6232275572 - 577256239 * p - 307200000 * q) := by
      have : 0 ≤ 657 - 6 * p - 3 * q := by omega
      have : 0 ≤ 59560 - 1185 * p - 600 * q := by omega
      have : 0 ≤ 2857375 - 93620 * p - 48000 * q := by omega
      have : 0 ≤ 76389174 - 3698385 * p - 1920000 * q := by omega
      have : 0 ≤ 1076693849 - 73054806 * p - 38400000 * q := by omega
      have : 0 < 6232275572 - 577256239 * p - 307200000 * q := by omega
      positivity
    linarith
  have hge : a1 + 1 ≤ a0 := by
    by_contra! hlt
    have : (a0 + 1) * (t - 1) ^ 6 ≤ (a1 + 1) * (t - 1) ^ 6 :=
      mul_le_mul_of_nonneg_right (by omega) ht1.le
    linarith
  have hle : a0 ≤ a1 + 1 := by
    by_contra! hgt
    have : (a1 + 2) * (t - 1) ^ 6 ≤ a0 * (t - 1) ^ 6 :=
      mul_le_mul_of_nonneg_right (by omega) ht1.le
    linarith
  omega

private lemma outer_a3_eq {t a2 c2 a3 l2 : ℤ} (ht : 40 ≤ t)
    (hl2lo : 5 ≤ l2) (hl2hi : l2 ≤ 6)
    (ha2 : 6 * a2 = t - l2) (hc2 : 2 * c2 = t + l2)
    (h1 : a2 * (t + 1) ^ 6 + c2 * (t + 1) ^ 5 < (a3 + 1) * (t + 2) ^ 6)
    (h2 : a3 * (t + 2) ^ 6 < a2 * (t + 1) ^ 6 + (c2 + 1) * (t + 1) ^ 5) :
    a3 = a2 - 1 := by
  have ht2 : 0 < (t + 2) ^ 6 := by positivity
  have hlo : (a2 - 1) * (t + 2) ^ 6 < a2 * (t + 1) ^ 6 + c2 * (t + 1) ^ 5 := by
    have h6 : 6 * ((a2 * (t + 1) ^ 6 + c2 * (t + 1) ^ 5) - (a2 - 1) * (t + 2) ^ 6) =
        6 * (t + 2) ^ 6 - (t - l2) * ((t + 2) ^ 6 - (t + 1) ^ 6) + 3 * (t + l2) * (t + 1) ^ 5 := by
      linear_combination -((t + 2) ^ 6 - (t + 1) ^ 6) * ha2 + 3 * (t + 1) ^ 5 * hc2
    set u : ℤ := t - 40
    have hu : 0 ≤ u := by omega
    have hdiff : 6 * (t + 2) ^ 6 - (t - l2) * ((t + 2) ^ 6 - (t + 1) ^ 6) + 3 * (t + l2) * (t + 1) ^ 5 =
        3 * u ^ 6 + (9 * l2 + 762) * u ^ 5 + (1860 * l2 + 80650) * u ^ 4 +
        (153770 * l2 + 4552765) * u ^ 3 + (6356655 * l2 + 144573069) * u ^ 2 +
        (131396601 * l2 + 2448574612) * u + (1086496106 * l2 + 17279834464) := by
      dsimp [u]; ring
    have hpos : 0 < 3 * u ^ 6 + (9 * l2 + 762) * u ^ 5 + (1860 * l2 + 80650) * u ^ 4 +
        (153770 * l2 + 4552765) * u ^ 3 + (6356655 * l2 + 144573069) * u ^ 2 +
        (131396601 * l2 + 2448574612) * u + (1086496106 * l2 + 17279834464) := by
      have : 0 ≤ 9 * l2 + 762 := by omega
      have : 0 ≤ 1860 * l2 + 80650 := by omega
      have : 0 ≤ 153770 * l2 + 4552765 := by omega
      have : 0 ≤ 6356655 * l2 + 144573069 := by omega
      have : 0 ≤ 131396601 * l2 + 2448574612 := by omega
      have : 0 < 1086496106 * l2 + 17279834464 := by omega
      positivity
    linarith
  have hhi : a2 * (t + 1) ^ 6 + (c2 + 1) * (t + 1) ^ 5 < a2 * (t + 2) ^ 6 := by
    have h6 : 6 * (a2 * (t + 2) ^ 6 - (a2 * (t + 1) ^ 6 + (c2 + 1) * (t + 1) ^ 5)) =
        (t - l2) * ((t + 2) ^ 6 - (t + 1) ^ 6) - 3 * (t + l2 + 2) * (t + 1) ^ 5 := by
      linear_combination ((t + 2) ^ 6 - (t + 1) ^ 6) * ha2 - 3 * (t + 1) ^ 5 * hc2
    set u : ℤ := t - 40
    have hu : 0 ≤ u := by omega
    have hdiff : (t - l2) * ((t + 2) ^ 6 - (t + 1) ^ 6) - 3 * (t + l2 + 2) * (t + 1) ^ 5 =
        3 * u ^ 6 + (744 - 9 * l2) * u ^ 5 + (76880 - 1860 * l2) * u ^ 4 +
        (4236935 - 153770 * l2) * u ^ 3 + (131344311 - 6356655 * l2) * u ^ 2 +
        (2171536910 - 131396601 * l2) * u + (14959218794 - 1086496106 * l2) := by
      dsimp [u]; ring
    have hpos : 0 < 3 * u ^ 6 + (744 - 9 * l2) * u ^ 5 + (76880 - 1860 * l2) * u ^ 4 +
        (4236935 - 153770 * l2) * u ^ 3 + (131344311 - 6356655 * l2) * u ^ 2 +
        (2171536910 - 131396601 * l2) * u + (14959218794 - 1086496106 * l2) := by
      have : 0 ≤ 744 - 9 * l2 := by omega
      have : 0 ≤ 76880 - 1860 * l2 := by omega
      have : 0 ≤ 4236935 - 153770 * l2 := by omega
      have : 0 ≤ 131344311 - 6356655 * l2 := by omega
      have : 0 ≤ 2171536910 - 131396601 * l2 := by omega
      have : 0 < 14959218794 - 1086496106 * l2 := by omega
      positivity
    linarith
  have hge : a2 - 1 ≤ a3 := by
    by_contra! hlt
    have : (a3 + 1) * (t + 2) ^ 6 ≤ (a2 - 1) * (t + 2) ^ 6 :=
      mul_le_mul_of_nonneg_right (by omega) ht2.le
    linarith
  have hle : a3 ≤ a2 - 1 := by
    by_contra! hgt
    have : a2 * (t + 2) ^ 6 ≤ a3 * (t + 2) ^ 6 :=
      mul_le_mul_of_nonneg_right (by omega) ht2.le
    linarith
  omega

private lemma j_eq_one {r1 s1 r2 s2 k1 l1 k2 l2 : ℤ}
    (hr1lo : 0 ≤ r1) (hs1lo : 0 ≤ s1) (hr2lo : 0 ≤ r2) (hs2lo : 0 ≤ s2)
    (hj1lo : 1 ≤ r1 + s1) (hjeq : r1 + s1 = r2 + s2)
    (hd1lo : 0 ≤ r1 - s1) (hd1hi : r1 - s1 ≤ 2)
    (hd2lo : 0 ≤ r2 - s2) (hd2hi : r2 - s2 ≤ 2)
    (hk1hi : k1 ≤ 3) (hl1lo : 0 ≤ l1) (hk2lo : -3 ≤ k2) (hl2hi : l2 ≤ 6)
    (hmain_eq : 7 * (r1 + s1) + 3 * ((r2 - s2) - (r1 - s1)) = (k1 - l1) - (k2 - l2))
    (hd1_2_neg : r1 - s1 = 2 → k1 + l1 ≤ -2) :
    r1 = 1 ∧ s1 = 0 ∧ r2 = 1 ∧ s2 = 0 := by
  by_cases h2 : r1 - s1 = 2
  · have := hd1_2_neg h2
    omega
  · omega

private lemma large_base_impossible
    {t a0 a1 c1 e1 m1 a2 c2 e2 m2 a3 k1 r1 l1 s1 v1 k2 r2 u2 l2 s2 l0 k3 : ℤ}
    (ht : 70 ≤ t)
    (ha10 : 0 < a1) (ha1 : a1 ≤ t - 6) (hc10 : 0 ≤ c1) (hc1 : c1 < t)
    (he10 : 0 ≤ e1) (he1 : e1 < t) (_hm10 : 0 ≤ m1) (hm1 : m1 < t)
    (ha20 : 0 < a2) (ha2 : a2 ≤ t - 6) (hc20 : 0 ≤ c2) (hc2 : c2 < t + 1)
    (he20 : 0 ≤ e2) (he2 : e2 < t + 1) (hm20 : 0 ≤ m2)
    (hk1lo : -3 ≤ k1) (hk1hi : k1 ≤ 3) (hr1lo : 0 ≤ r1) (hr1hi : r1 ≤ 3)
    (hl1lo : 0 ≤ l1) (hl1hi : l1 ≤ 6) (hs1lo : 0 ≤ s1) (hs1hi : s1 ≤ 3)
    (hk2lo : -3 ≤ k2) (hk2hi : k2 ≤ 3) (hr2lo : 0 ≤ r2) (hr2hi : r2 ≤ 3)
    (hl2lo : 0 ≤ l2) (hl2hi : l2 ≤ 6) (hs2lo : 0 ≤ s2) (hs2hi : s2 ≤ 3)
    (hl0lo : 0 ≤ l0) (hl0hi : l0 ≤ 6) (hk3lo : -3 ≤ k3) (hk3hi : k3 ≤ 3)
    (h1u : 3 * a1 + c1 = r1 * t + k1) (h1l : 3 * a1 - c1 = s1 * t - l1)
    (h2u : 3 * a2 + c2 = r2 * (t + 1) + k2) (h2l : 3 * a2 - c2 = s2 * (t + 1) - l2)
    (hm1_eq : 2 * a1 - 2 * c1 + 2 * e1 - m1 - a2 = k2 * (t + 1))
    (hm2_eq : 2 * a2 + 2 * c2 + 2 * e2 + m2 - a1 = l1 * t)
    (hu2_eq : 9 * a1 - 4 * c1 + e1 + 3 * a2 - e2 - (r2 + 3 * k2) = u2 * (t + 1))
    (hv1_eq : 9 * a2 + 4 * c2 + e2 + 3 * a1 - e1 + (s1 + 3 * l1) = v1 * t)
    (hm0_eq : 2 * a1 + 2 * c1 + 2 * e1 + m1 - a0 = l0 * (t - 1))
    (hm3_eq : 2 * a2 - 2 * c2 + 2 * e2 - m2 - a3 = k3 * (t + 2))
    (hcross1 : a2 * (t + 1) ^ 6 + c2 * (t + 1) ^ 5 < a1 * t ^ 6 + (c1 + 1) * t ^ 5)
    (hcross2 : a1 * t ^ 6 + c1 * t ^ 5 < a2 * (t + 1) ^ 6 + (c2 + 1) * (t + 1) ^ 5)
    (ha0_1 : a1 * t ^ 6 + c1 * t ^ 5 < (a0 + 1) * (t - 1) ^ 6)
    (ha0_2 : a0 * (t - 1) ^ 6 < a1 * t ^ 6 + (c1 + 1) * t ^ 5)
    (ha3_1 : a2 * (t + 1) ^ 6 + c2 * (t + 1) ^ 5 < (a3 + 1) * (t + 2) ^ 6)
    (ha3_2 : a3 * (t + 2) ^ 6 < a2 * (t + 1) ^ 6 + (c2 + 1) * (t + 1) ^ 5) :
    False := by
  obtain ⟨ha1_6, hc1_2, hj1lo, hj1hi, _, hd1hi⟩ :=
    middle_base_params (by omega) ha10 ha1 hc10 hc1 hk1lo hk1hi hr1lo hr1hi hl1lo hl1hi hs1lo hs1hi h1u h1l
  obtain ⟨ha2_6, hc2_2, hj2lo, hj2hi, _, hd2hi⟩ :=
    middle_base_params (by omega) ha20 (by omega) hc20 hc2 hk2lo hk2hi hr2lo hr2hi hl2lo hl2hi hs2lo hs2hi h2u h2l
  have hd1lo : 0 ≤ r1 - s1 := by
    by_contra! hlt
    have : (r1 - s1) * t ≤ -1 * t := mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega
  have hd2lo : 0 ≤ r2 - s2 := by
    by_contra! hlt
    have : (r2 - s2) * (t + 1) ≤ -1 * (t + 1) := mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega
  obtain ⟨hdlo, hdhi, hlinlo, hlinhi⟩ :=
    leading_diff_bounds (by omega) hc10 hc1 ha20 ha2 hc20 hc2 hcross1 hcross2
  have hdiff6 : 6 * (a1 - a2) =
      (r1 + s1 - (r2 + s2)) * t - (r2 + s2) + (k1 - l1 - (k2 - l2)) := by
    linarith only [ha1_6, ha2_6]
  have hjeq : r1 + s1 = r2 + s2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (r1 + s1 - (r2 + s2)) * t ≤ -1 * t :=
        mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
    · have : 1 * t ≤ (r1 + s1 - (r2 + s2)) * t :=
        mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
  have hlin_scaled : (2 * (a1 - a2) - (2 * (r2 + s2) + (r2 - s2) - (r1 - s1))) * t =
      2 * ((a1 - a2) * t - (6 * a2 + c2 - c1)) +
      (2 * (r2 + s2) + (r2 - s2) + 3 * k2 - l2 - k1 - l1) := by
    linarith only [ha2_6, hc1_2, hc2_2]
  have hlin_zero : 2 * (a1 - a2) = 2 * (r2 + s2) + (r2 - s2) - (r1 - s1) := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (2 * (a1 - a2) - (2 * (r2 + s2) + (r2 - s2) - (r1 - s1))) * t ≤ -1 * t :=
        mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
    · have : 1 * t ≤ (2 * (a1 - a2) - (2 * (r2 + s2) + (r2 - s2) - (r1 - s1))) * t :=
        mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
  have hmain_eq : 7 * (r1 + s1) + 3 * ((r2 - s2) - (r1 - s1)) = (k1 - l1) - (k2 - l2) := by
    rw [← hjeq] at hdiff6 hlin_zero
    linarith only [hdiff6, hlin_zero]
  have hd1_2_neg : r1 - s1 = 2 → k1 + l1 ≤ -2 := by
    intro h
    rw [h] at hc1_2
    linarith only [hc1_2, hc1]
  have hd2_0_nonneg : r2 - s2 = 0 → 0 ≤ k2 + l2 := by
    intro h
    rw [h] at hc2_2
    linarith only [hc2_2, hc20]
  have hj1 : r1 = 1 ∧ s1 = 0 ∧ r2 = 1 ∧ s2 = 0 :=
    j_eq_one hr1lo hs1lo hr2lo hs2lo hj1lo hjeq hd1lo hd1hi hd2lo hd2hi
      hk1hi hl1lo hk2lo hl2hi hmain_eq hd1_2_neg
  rcases hj1 with ⟨rfl, rfl, rfl, rfl⟩
  have ha12_1 : a1 - a2 = 1 := by linarith only [hlin_zero]
  have hkl_7 : (k1 - l1) - (k2 - l2) = 7 := by linarith only [hmain_eq]
  have h6m1 : 6 * m1 = (-5 - 6 * k2) * t + 12 * e1 + (-4 * k1 - 8 * l1 - 7 * k2 + l2 - 1) := by
    linarith only [hm1_eq, ha1_6, hc1_2, ha2_6]
  have hk2_ge : -1 ≤ k2 := by
    by_contra! hlt
    have h1 : (1 : ℤ) * t ≤ (-11 - 6 * k2) * t :=
      mul_le_mul_of_nonneg_right (by linarith only [hlt]) (by linarith only [ht])
    have h2 : (-11 - 6 * k2) * t = (-5 - 6 * k2) * t - 6 * t := by ring
    linarith only [h1, h2, h6m1, hm1, he10, hk1hi, hl1hi, hl2lo, hlt, ht]
  have h6m2 : 6 * m2 = (6 * l1 - 7) * t - 12 * e2 + (k1 - l1 - 8 * k2 - 4 * l2 - 8) := by
    linarith only [hm2_eq, ha1_6, ha2_6, hc2_2]
  have hl1_ge : 2 ≤ l1 := by
    by_contra! hlt
    have h1 : (6 * l1 - 7) * t ≤ -1 * t :=
      mul_le_mul_of_nonneg_right (by linarith only [hlt]) (by linarith only [ht])
    linarith only [h1, h6m2, hm20, he20, hk1hi, hl1lo, hk2_ge, hl2lo, ht]
  have he12_u2 : 2 * (e1 - e2) + (-k1 - 7 * l1 - 5 * k2 - l2 - 1) = 2 * u2 * (t + 1) := by
    linarith only [hu2_eq, ha1_6, hc1_2, ha2_6]
  have hu2_lo : -1 ≤ u2 := by
    by_contra! hlt
    have h1 : 2 * u2 * (t + 1) ≤ -4 * (t + 1) :=
      mul_le_mul_of_nonneg_right (by linarith only [hlt]) (by linarith only [ht] : 0 ≤ t + 1)
    linarith only [h1, he12_u2, he10, he2, hk1hi, hl1hi, hk2hi, hl2hi, ht]
  have hu2_hi : u2 ≤ 1 := by
    by_contra! hgt
    have h1 : 4 * (t + 1) ≤ 2 * u2 * (t + 1) :=
      mul_le_mul_of_nonneg_right (by linarith only [hgt]) (by linarith only [ht] : 0 ≤ t + 1)
    linarith only [h1, he12_u2, he1, he20, hk1lo, hl1_ge, hk2_ge, hl2lo, ht]
  have huv_sum : 4 * t + (3 - l1 + k2) = (u2 + v1) * t + u2 := by
    linarith only [hu2_eq, hv1_eq, ha1_6, hc1_2, ha2_6, hc2_2]
  have huv_eq : u2 + v1 = 4 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (u2 + v1 - 4) * t ≤ -1 * t :=
        mul_le_mul_of_nonneg_right (by linarith only [hlt]) (by linarith only [ht])
      have h2 : (u2 + v1 - 4) * t = (u2 + v1) * t - 4 * t := by ring
      linarith only [h1, h2, huv_sum, hl1hi, hk2_ge, hu2_hi, ht]
    · have h1 : 1 * t ≤ (u2 + v1 - 4) * t :=
        mul_le_mul_of_nonneg_right (by linarith only [hgt]) (by linarith only [ht])
      have h2 : (u2 + v1 - 4) * t = (u2 + v1) * t - 4 * t := by ring
      linarith only [h1, h2, huv_sum, hl1_ge, hk2hi, hu2_lo, ht]
  have hu2_val : u2 = 3 - l1 + k2 := by
    rw [huv_eq] at huv_sum
    linarith only [huv_sum]
  have hl1k2_le : l1 + k2 ≤ 2 := by linarith only [hkl_7, hk1hi, hl2hi]
  have hcases : (l1 = 2 ∧ k2 = 0) ∨ (l1 = 3 ∧ k2 = -1) ∨ (l1 = 2 ∧ k2 = -1) := by
    clear * - hl1_ge hk2_ge hl1k2_le
    omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hu1 : u2 = 1 := by linarith only [hu2_val]
    rw [hu1] at he12_u2
    linarith only [he12_u2, he1, he20, hk1lo, hl2lo, hkl_7]
  · have hum1 : u2 = -1 := by linarith only [hu2_val]
    have hk1_3 : k1 = 3 := by linarith only [hkl_7, hk1hi, hl2hi]
    have hl2_6 : l2 = 6 := by linarith only [hkl_7, hk1hi, hl2hi]
    rw [hum1, hk1_3, hl2_6] at he12_u2
    rw [hk1_3, hl2_6] at h6m1 h6m2
    have he12_val : e1 - e2 = -t + 12 := by linarith only [he12_u2]
    have hm12_16 : m1 + m2 = 16 := by linarith only [h6m1, h6m2, he12_val]
    have ha0_eq : a0 = a1 + 1 :=
      outer_a0_eq (p := 0) (q := 6) (by linarith only [ht]) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by linarith only [ha1_6, hk1_3])
        (by linarith only [hc1_2, hk1_3]) ha0_1 ha0_2
    have ha3_eq : a3 = a2 - 1 :=
      outer_a3_eq (l2 := 6) (by linarith only [ht]) (by norm_num) (by norm_num)
        (by linarith only [ha2_6, hl2_6]) (by linarith only [hc2_2, hl2_6]) ha3_1 ha3_2
    have houter : 51 = l0 * (t - 1) - k3 * (t + 2) := by
      linarith only [hm0_eq, hm3_eq, ha0_eq, ha3_eq, ha12_1, he12_val, hm12_16,
        hc1_2, hc2_2, hk1_3, hl2_6]
    have hfactor : (l0 - k3) * t = 51 + l0 + 2 * k3 := by
      linarith only [houter]
    have hpos : 1 ≤ l0 - k3 := by
      by_contra! hle
      have h1 : (l0 - k3) * t ≤ 0 * t :=
        mul_le_mul_of_nonneg_right (by linarith only [hle]) (by linarith only [ht])
      linarith only [h1, hfactor, hl0lo, hk3lo]
    have hge : 1 * t ≤ (l0 - k3) * t :=
      mul_le_mul_of_nonneg_right hpos (by linarith only [ht])
    linarith only [hge, hfactor, hl0hi, hk3hi, ht]
  · have hu0 : u2 = 0 := by linarith only [hu2_val]
    rw [hu0] at he12_u2
    have he12_9 : e1 - e2 = 9 := by linarith only [he12_u2, hkl_7]
    have ha0_eq : a0 = a1 + 1 :=
      outer_a0_eq (p := k1 - 2) (q := k1 + 2) (by linarith only [ht])
        (by linarith only [hkl_7, hl2hi]) (by linarith only [hk1hi])
        (by linarith only [hkl_7, hl2hi]) (by linarith only [hk1hi])
        (by linarith only [ha1_6]) (by linarith only [hc1_2]) ha0_1 ha0_2
    have ha3_eq : a3 = a2 - 1 :=
      outer_a3_eq (l2 := l2) (by linarith only [ht]) (by linarith only [hkl_7, hk1hi])
        (by linarith only [hl2hi]) (by linarith only [ha2_6])
        (by linarith only [hc2_2]) ha3_1 ha3_2
    have houter : 3 * t + 39 = l0 * (t - 1) - k3 * (t + 2) := by
      linarith only [hm0_eq, hm3_eq, hm1_eq, hm2_eq, ha0_eq, ha3_eq, ha12_1, he12_9]
    have hfactor : (l0 - k3 - 3) * t = 39 + l0 + 2 * k3 := by
      linarith only [houter]
    have hpos : 1 ≤ l0 - k3 - 3 := by
      by_contra! hle
      have h1 : (l0 - k3 - 3) * t ≤ 0 * t :=
        mul_le_mul_of_nonneg_right (by linarith only [hle]) (by linarith only [ht])
      linarith only [h1, hfactor, hl0lo, hk3lo]
    have hge : 1 * t ≤ (l0 - k3 - 3) * t :=
      mul_le_mul_of_nonneg_right hpos (by linarith only [ht])
    linarith only [hge, hfactor, hl0hi, hk3hi, ht]

private def isPal7 (B n : ℕ) : Bool :=
  let d0 := n % B
  let q1 := n / B
  let d1 := q1 % B
  let q2 := q1 / B
  let d2 := q2 % B
  let q3 := q2 / B
  let q4 := q3 / B
  let d4 := q4 % B
  let q5 := q4 / B
  let d5 := q5 % B
  let d6 := q5 / B
  0 < d6 && d6 < B && d0 == d6 && d1 == d5 && d2 == d4

private lemma isPal7_of_form {B a c e m n : ℕ}
    (ha0 : 0 < a) (ha : a < B) (hc : c < B) (he : e < B) (hm : m < B)
    (hn : n = a * (B ^ 6 + 1) + c * (B ^ 5 + B) + e * (B ^ 4 + B ^ 2) + m * B ^ 3) :
    isPal7 B n = true := by
  have hB : 0 < B := lt_trans ha0 ha
  have h0 : n = a + B * (c + B * (e + B * (m + B * (e + B * (c + B * a))))) := by
    rw [hn]; ring
  have hd0 : n % B = a := by
    rw [h0, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  have hq1 : n / B = c + B * (e + B * (m + B * (e + B * (c + B * a)))) := by
    rw [h0, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt ha, zero_add]
  have hd1 : (n / B) % B = c := by
    rw [hq1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
  have hq2 : (n / B) / B = e + B * (m + B * (e + B * (c + B * a))) := by
    rw [hq1, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hc, zero_add]
  have hd2 : ((n / B) / B) % B = e := by
    rw [hq2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt he]
  have hq3 : ((n / B) / B) / B = m + B * (e + B * (c + B * a)) := by
    rw [hq2, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt he, zero_add]
  have hq4 : (((n / B) / B) / B) / B = e + B * (c + B * a) := by
    rw [hq3, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hm, zero_add]
  have hd4 : ((((n / B) / B) / B) / B) % B = e := by
    rw [hq4, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt he]
  have hq5 : ((((n / B) / B) / B) / B) / B = c + B * a := by
    rw [hq4, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt he, zero_add]
  have hd5 : (((((n / B) / B) / B) / B) / B) % B = c := by
    rw [hq5, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
  have hd6 : (((((n / B) / B) / B) / B) / B) / B = a := by
    rw [hq5, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hc, zero_add]
  simp [isPal7, hd0, hd1, hd2, hd4, hd5, hd6, ha0, ha]

private def checkA0A2K (t tm1 tp1 c6 c5 c4 c3 a1 c1 a0 a2 k2s : ℕ) : Bool :=
  let k2t := k2s * tp1
  let rhsE := 3 * tp1 + 4 * a1
  let rhsM := k2t + 4 * c1 + a2
  (List.range 7).all fun l0 =>
    let l0t := l0 * tm1
    let lhsE := l0t + k2t + a0 + a2
    if lhsE < rhsE || (lhsE - rhsE) % 4 != 0 then true
    else
      let e1 := (lhsE - rhsE) / 4
      if e1 >= t then true
      else
        let lhsM := l0t + 3 * tp1 + a0
        if lhsM < rhsM || (lhsM - rhsM) % 2 != 0 then true
        else
          let m1 := (lhsM - rhsM) / 2
          if m1 >= t then true
          else
            let n := a1 * c6 + c1 * c5 + e1 * c4 + m1 * c3
            !(isPal7 tm1 n && isPal7 tp1 n && isPal7 (t + 2) n)

private def checkQ2 (t tm1 tp1 c6 c5 c4 c3 a1 c1 a0 q2 : ℕ) : Bool :=
  let a2 := q2 / tp1
  let c2 := q2 % tp1
  let rem := (3 * a2 + c2) % tp1
  if rem ≤ 3 then
    checkA0A2K t tm1 tp1 c6 c5 c4 c3 a1 c1 a0 a2 (rem + 3)
  else if tp1 ≤ rem + 3 then
    checkA0A2K t tm1 tp1 c6 c5 c4 c3 a1 c1 a0 a2 (rem + 3 - tp1)
  else
    true

private def checkAC (t tm1 tp1 t5 t6 tm6 tp5 c6 c5 c4 c3 a1 c1 : ℕ) : Bool :=
  let lo := a1 * t6 + c1 * t5
  let a0 := lo / tm6
  let a0hi := (lo + t5 - 1) / tm6
  let q2 := lo / tp5
  checkQ2 t tm1 tp1 c6 c5 c4 c3 a1 c1 a0 q2 &&
  checkQ2 t tm1 tp1 c6 c5 c4 c3 a1 c1 a0 (q2 + 1) &&
  (if a0hi == a0 then true else
    checkQ2 t tm1 tp1 c6 c5 c4 c3 a1 c1 (a0 + 1) q2 &&
    checkQ2 t tm1 tp1 c6 c5 c4 c3 a1 c1 (a0 + 1) (q2 + 1))

private def checkRS (t tm1 tp1 t5 t6 tm6 tp5 c6 c5 c4 c3 r1 s1 : ℕ) : Bool :=
  (List.range 7).all fun k1s =>
    (List.range 7).all fun l1 =>
      let lhsA := (r1 + s1) * t + k1s
      let rhsA := l1 + 3
      let lhsC := r1 * t + k1s + l1
      let rhsC := s1 * t + 3
      if lhsA < rhsA || (lhsA - rhsA) % 6 != 0 || lhsC < rhsC || (lhsC - rhsC) % 2 != 0 then
        true
      else
        let a1 := (lhsA - rhsA) / 6
        let c1 := (lhsC - rhsC) / 2
        if 1 ≤ a1 && a1 + 6 ≤ t && c1 < t then
          checkAC t tm1 tp1 t5 t6 tm6 tp5 c6 c5 c4 c3 a1 c1
        else
          true

private def checkBase (t : ℕ) : Bool :=
  let tm1 := t - 1
  let tp1 := t + 1
  let t2 := t * t
  let t3 := t2 * t
  let t4 := t2 * t2
  let t5 := t4 * t
  let t6 := t3 * t3
  let tm2 := tm1 * tm1
  let tm6 := tm2 * tm2 * tm2
  let tp2 := tp1 * tp1
  let tp5 := tp2 * tp2 * tp1
  let c6 := t6 + 1
  let c5 := t5 + t
  let c4 := t4 + t2
  (List.range 4).all fun r1 =>
    (List.range 4).all fun s1 =>
      if 1 ≤ r1 + s1 && r1 + s1 ≤ 5 && s1 ≤ r1 + 1 && r1 ≤ s1 + 2 then
        checkRS t tm1 tp1 t5 t6 tm6 tp5 c6 c5 c4 t3 r1 s1
      else
        true

private def checkRange (lo len : ℕ) : Bool :=
  (List.range len).all fun dt => checkBase (dt + lo)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private lemma checkRange_9 : checkRange 9 10 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private lemma checkRange_19 : checkRange 19 10 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private lemma checkRange_29 : checkRange 29 10 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private lemma checkRange_39 : checkRange 39 10 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private lemma checkRange_49 : checkRange 49 10 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private lemma checkRange_59 : checkRange 59 11 = true := by decide

private lemma checkBase_of_le69 {t : ℕ} (htlo : 9 ≤ t) (hthi : t ≤ 69) :
    checkBase t = true := by
  have hget : ∀ lo len : ℕ, checkRange lo len = true → lo ≤ t → t < lo + len → checkBase t = true := by
    intro lo len hr h1 h2
    have hmem : t - lo ∈ List.range len := List.mem_range.mpr (by omega)
    have h := List.all_eq_true.mp hr (t - lo) hmem
    simpa [Nat.sub_add_cancel h1] using h
  by_cases h1 : t < 19
  · exact hget 9 10 checkRange_9 htlo h1
  by_cases h2 : t < 29
  · exact hget 19 10 checkRange_19 (by omega) h2
  by_cases h3 : t < 39
  · exact hget 29 10 checkRange_29 (by omega) h3
  by_cases h4 : t < 49
  · exact hget 39 10 checkRange_39 (by omega) h4
  by_cases h5 : t < 59
  · exact hget 49 10 checkRange_49 (by omega) h5
  · exact hget 59 11 checkRange_59 (by omega) (by omega)

private lemma t_pow5_le_pred_pow6 {t : ℕ} (ht : 9 ≤ t) : t ^ 5 ≤ (t - 1) ^ 6 := by
  have hZ : ((t : ℤ) ^ 5) ≤ ((t : ℤ) - 1) ^ 6 := by
    set u : ℤ := (t : ℤ) - 9
    have hu : 0 ≤ u := by omega
    have hexp : ((t : ℤ) - 1) ^ 6 - (t : ℤ) ^ 5 =
        u ^ 6 + 47 * u ^ 5 + 915 * u ^ 4 + 9430 * u ^ 3 +
        54150 * u ^ 2 + 163803 * u + 203095 := by
      dsimp [u]; ring
    have hpos : 0 ≤ u ^ 6 + 47 * u ^ 5 + 915 * u ^ 4 + 9430 * u ^ 3 +
        54150 * u ^ 2 + 163803 * u + 203095 := by positivity
    linarith
  have hsub : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
  rw [← hsub] at hZ
  exact_mod_cast hZ

private lemma small_base_impossible {t a0 a1 c1 e1 m1 a2 c2 : ℕ} {k1 r1 l1 s1 l0 k2 r2 : ℤ}
    (htlo : 9 ≤ t) (hthi : t ≤ 69)
    (ha10 : 0 < a1) (ha1 : a1 + 6 ≤ t) (hc1 : c1 < t) (he1 : e1 < t) (hm1 : m1 < t)
    (ha20 : 0 < a2) (hc2 : c2 < t + 1)
    (hk1lo : -3 ≤ k1) (hk1hi : k1 ≤ 3) (hr1lo : 0 ≤ r1) (hr1hi : r1 ≤ 3)
    (hl1lo : 0 ≤ l1) (hl1hi : l1 ≤ 6) (hs1lo : 0 ≤ s1) (hs1hi : s1 ≤ 3)
    (hl0lo : 0 ≤ l0) (hl0hi : l0 ≤ 6) (hk2lo : -3 ≤ k2) (hk2hi : k2 ≤ 3)
    (hr2lo : 0 ≤ r2)
    (h1u : 3 * (a1 : ℤ) + (c1 : ℤ) = r1 * (t : ℤ) + k1)
    (h1l : 3 * (a1 : ℤ) - (c1 : ℤ) = s1 * (t : ℤ) - l1)
    (h2u : 3 * (a2 : ℤ) + (c2 : ℤ) = r2 * ((t : ℤ) + 1) + k2)
    (hm0_eq : 2 * (a1 : ℤ) + 2 * (c1 : ℤ) + 2 * (e1 : ℤ) + (m1 : ℤ) - (a0 : ℤ) =
      l0 * ((t : ℤ) - 1))
    (hm1_eq : 2 * (a1 : ℤ) - 2 * (c1 : ℤ) + 2 * (e1 : ℤ) - (m1 : ℤ) - (a2 : ℤ) =
      k2 * ((t : ℤ) + 1))
    (ha0_lo : a0 * (t - 1) ^ 6 < a1 * t ^ 6 + (c1 + 1) * t ^ 5)
    (ha0_hi : a1 * t ^ 6 + c1 * t ^ 5 < (a0 + 1) * (t - 1) ^ 6)
    (hq2_lo : (a2 * (t + 1) + c2) * (t + 1) ^ 5 < a1 * t ^ 6 + (c1 + 1) * t ^ 5)
    (hq2_hi : a1 * t ^ 6 + c1 * t ^ 5 < (a2 * (t + 1) + c2 + 1) * (t + 1) ^ 5)
    (hpal0 : isPal7 (t - 1) (a1 * (t ^ 6 + 1) + c1 * (t ^ 5 + t) +
      e1 * (t ^ 4 + t ^ 2) + m1 * t ^ 3) = true)
    (hpal2 : isPal7 (t + 1) (a1 * (t ^ 6 + 1) + c1 * (t ^ 5 + t) +
      e1 * (t ^ 4 + t ^ 2) + m1 * t ^ 3) = true)
    (hpal3 : isPal7 (t + 2) (a1 * (t ^ 6 + 1) + c1 * (t ^ 5 + t) +
      e1 * (t ^ 4 + t ^ 2) + m1 * t ^ 3) = true) :
    False := by
  obtain ⟨ha6, hc2_eq, hjlo, hjhi, hdlo, hdhi⟩ :=
    middle_base_params (B := (t : ℤ)) (a := (a1 : ℤ)) (c := (c1 : ℤ))
      (by omega) (by exact_mod_cast ha10) (by omega) (by positivity) (by exact_mod_cast hc1)
      hk1lo hk1hi hr1lo hr1hi hl1lo hl1hi hs1lo hs1hi h1u h1l
  have hbase : checkBase t = true := checkBase_of_le69 htlo hthi
  have ht2 : t * t = t ^ 2 := by ring
  have ht3 : t ^ 2 * t = t ^ 3 := by ring
  have ht4 : t ^ 2 * t ^ 2 = t ^ 4 := by ring
  have ht5 : t ^ 4 * t = t ^ 5 := by ring
  have ht6 : t ^ 3 * t ^ 3 = t ^ 6 := by ring
  have htm6 : (t - 1) * (t - 1) * ((t - 1) * (t - 1)) * ((t - 1) * (t - 1)) = (t - 1) ^ 6 := by ring
  have htp5 : (t + 1) * (t + 1) * ((t + 1) * (t + 1)) * (t + 1) = (t + 1) ^ 5 := by ring
  simp only [checkBase, ht2, ht3, ht4, ht5, ht6, htm6, htp5] at hbase
  obtain ⟨rn, hrn_lt, hrn_eq⟩ : ∃ rn : ℕ, rn < 4 ∧ (rn : ℤ) = r1 :=
    ⟨r1.toNat, by omega, by omega⟩
  obtain ⟨sn, hsn_lt, hsn_eq⟩ : ∃ sn : ℕ, sn < 4 ∧ (sn : ℤ) = s1 :=
    ⟨s1.toNat, by omega, by omega⟩
  obtain ⟨k1s, hk1s_lt, hk1s_eq⟩ : ∃ k1s : ℕ, k1s < 7 ∧ (k1s : ℤ) = k1 + 3 :=
    ⟨(k1 + 3).toNat, by omega, by omega⟩
  obtain ⟨l1n, hl1n_lt, hl1n_eq⟩ : ∃ l1n : ℕ, l1n < 7 ∧ (l1n : ℤ) = l1 :=
    ⟨l1.toNat, by omega, by omega⟩
  obtain ⟨l0n, hl0n_lt, hl0n_eq⟩ : ∃ l0n : ℕ, l0n < 7 ∧ (l0n : ℤ) = l0 :=
    ⟨l0.toNat, by omega, by omega⟩
  obtain ⟨k2s, hk2s_lt, hk2s_eq⟩ : ∃ k2s : ℕ, k2s < 7 ∧ (k2s : ℤ) = k2 + 3 :=
    ⟨(k2 + 3).toNat, by omega, by omega⟩
  have hrs_cond : 1 ≤ rn + sn ∧ rn + sn ≤ 5 ∧ sn ≤ rn + 1 ∧ rn ≤ sn + 2 := by omega
  have h1 := List.all_eq_true.mp hbase rn (List.mem_range.mpr hrn_lt)
  have h2 := List.all_eq_true.mp h1 sn (List.mem_range.mpr hsn_lt)
  simp only [hrs_cond.1, hrs_cond.2.1, hrs_cond.2.2.1, hrs_cond.2.2.2,
    decide_true, Bool.and_self, ↓reduceIte] at h2
  have h3 := List.all_eq_true.mp h2 k1s (List.mem_range.mpr hk1s_lt)
  have h4 := List.all_eq_true.mp h3 l1n (List.mem_range.mpr hl1n_lt)
  have hA_eq : (rn + sn) * t + k1s = 6 * a1 + (l1n + 3) := by
    zify
    have hrt : ((rn : ℤ) + (sn : ℤ)) * (t : ℤ) = (r1 + s1) * (t : ℤ) := by rw [hrn_eq, hsn_eq]
    linarith only [ha6, hrt, hk1s_eq, hl1n_eq]
  have hC_eq : rn * t + k1s + l1n = 2 * c1 + (sn * t + 3) := by
    zify
    have hrt : (rn : ℤ) * (t : ℤ) = r1 * (t : ℤ) := by rw [hrn_eq]
    have hst : (sn : ℤ) * (t : ℤ) = s1 * (t : ℤ) := by rw [hsn_eq]
    linarith only [hc2_eq, hrt, hst, hk1s_eq, hl1n_eq]
  have hA_ge : ¬ ((rn + sn) * t + k1s < l1n + 3) := by omega
  have hA_mod : ((rn + sn) * t + k1s - (l1n + 3)) % 6 = 0 := by omega
  have hC_ge : ¬ (rn * t + k1s + l1n < sn * t + 3) := by omega
  have hC_mod : (rn * t + k1s + l1n - (sn * t + 3)) % 2 = 0 := by omega
  have ha_val : ((rn + sn) * t + k1s - (l1n + 3)) / 6 = a1 := by omega
  have hc_val : (rn * t + k1s + l1n - (sn * t + 3)) / 2 = c1 := by omega
  have ha1_ge1 : 1 ≤ a1 := by omega
  simp [hA_ge, hA_mod, hC_ge, hC_mod, ha_val, hc_val, ha1_ge1, ha1, hc1] at h4
  set lo : ℕ := a1 * t ^ 6 + c1 * t ^ 5
  have hlo_eq : a1 * t ^ 6 + (c1 + 1) * t ^ 5 = lo + t ^ 5 := by dsimp [lo]; ring
  have hd0_base : 0 < t - 1 := by omega
  have hd0_pos : 0 < (t - 1) ^ 6 := by positivity
  have hd2_pos : 0 < (t + 1) ^ 5 := by positivity
  have ha0_ge : lo / (t - 1) ^ 6 ≤ a0 := by
    have := (Nat.div_lt_iff_lt_mul hd0_pos).mpr ha0_hi
    omega
  have ha0_le_hi : a0 ≤ (lo + t ^ 5 - 1) / (t - 1) ^ 6 := by
    rw [Nat.le_div_iff_mul_le hd0_pos]
    have : a0 * (t - 1) ^ 6 < lo + t ^ 5 := by rwa [← hlo_eq]
    omega
  have ha0_le1 : a0 ≤ lo / (t - 1) ^ 6 + 1 := by
    have h1' : a0 * (t - 1) ^ 6 ≤ lo + (t - 1) ^ 6 :=
      le_of_lt (lt_of_lt_of_le (by rwa [← hlo_eq]) (Nat.add_le_add_left (t_pow5_le_pred_pow6 htlo) lo))
    have h2' := (Nat.le_div_iff_mul_le hd0_pos).mpr h1'
    rwa [Nat.add_div_right _ hd0_pos] at h2'
  set q2 : ℕ := a2 * (t + 1) + c2
  have hq2_cases : q2 = lo / (t + 1) ^ 5 ∨ q2 = lo / (t + 1) ^ 5 + 1 := by
    have hge : lo / (t + 1) ^ 5 ≤ q2 := by
      have := (Nat.div_lt_iff_lt_mul hd2_pos).mpr hq2_hi
      omega
    have hle : q2 ≤ lo / (t + 1) ^ 5 + 1 := by
      have ht5_le : t ^ 5 ≤ (t + 1) ^ 5 := Nat.pow_le_pow_left (by omega) 5
      have h1' : q2 * (t + 1) ^ 5 ≤ lo + (t + 1) ^ 5 :=
        le_of_lt (lt_of_lt_of_le (by rwa [← hlo_eq]) (Nat.add_le_add_left ht5_le lo))
      have h2' := (Nat.le_div_iff_mul_le hd2_pos).mpr h1'
      rwa [Nat.add_div_right _ hd2_pos] at h2'
    omega
  have hcheckQ2 : checkQ2 t (t - 1) (t + 1) (t ^ 6 + 1) (t ^ 5 + t) (t ^ 4 + t ^ 2) (t ^ 3) a1 c1 a0 q2 = true := by
    simp only [checkAC, Bool.and_eq_true] at h4
    by_cases ha0_eq : a0 = lo / (t - 1) ^ 6
    · rcases hq2_cases with hq | hq
      · rw [ha0_eq, hq]; exact h4.1.1
      · rw [ha0_eq, hq]; exact h4.1.2
    · have ha0_succ : a0 = lo / (t - 1) ^ 6 + 1 := by omega
      have hne : ((a1 * t ^ 6 + c1 * t ^ 5 + t ^ 5 - 1) / (t - 1) ^ 6 ==
          (a1 * t ^ 6 + c1 * t ^ 5) / (t - 1) ^ 6) = false := by
        simp only [beq_eq_false_iff_ne]
        dsimp [lo] at ha0_ge ha0_le_hi ha0_eq
        omega
      have h4r := h4.2
      rw [hne] at h4r
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h4r
      rcases hq2_cases with hq | hq
      · rw [ha0_succ, hq]; exact h4r.1
      · rw [ha0_succ, hq]; exact h4r.2
  have hq2_div : q2 / (t + 1) = a2 := by
    dsimp [q2]
    rw [mul_comm a2, Nat.mul_add_div (by omega : 0 < t + 1), Nat.div_eq_of_lt hc2, add_zero]
  have hq2_mod : q2 % (t + 1) = c2 := by
    dsimp [q2]
    rw [mul_comm a2, Nat.mul_add_mod, Nat.mod_eq_of_lt hc2]
  have hcheckA0A2K : checkA0A2K t (t - 1) (t + 1) (t ^ 6 + 1) (t ^ 5 + t) (t ^ 4 + t ^ 2) (t ^ 3) a1 c1 a0 a2 k2s = true := by
    simp only [checkQ2, hq2_div, hq2_mod] at hcheckQ2
    by_cases hk2_nonneg : 0 ≤ k2
    · obtain ⟨rn2, hrn2_eq⟩ : ∃ rn2 : ℕ, (rn2 : ℤ) = r2 := ⟨r2.toNat, by omega⟩
      obtain ⟨kn2, hkn2_eq⟩ : ∃ kn2 : ℕ, (kn2 : ℤ) = k2 := ⟨k2.toNat, by omega⟩
      have hnat : 3 * a2 + c2 = rn2 * (t + 1) + kn2 := by
        zify
        have hr2t : (rn2 : ℤ) * ((t : ℤ) + 1) = r2 * ((t : ℤ) + 1) := by rw [hrn2_eq]
        linarith only [h2u, hr2t, hkn2_eq]
      have hrem : (3 * a2 + c2) % (t + 1) = kn2 := by
        rw [hnat, mul_comm rn2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hrem_le : (3 * a2 + c2) % (t + 1) ≤ 3 := by omega
      have hk2s_val : (3 * a2 + c2) % (t + 1) + 3 = k2s := by omega
      simpa [hrem_le, hk2s_val] using hcheckQ2
    · have hr2_pos : 1 ≤ r2 := by
        by_contra! hle
        have : r2 * ((t : ℤ) + 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
        omega
      obtain ⟨rn2, hrn2_eq⟩ : ∃ rn2 : ℕ, (rn2 : ℤ) = r2 - 1 := ⟨(r2 - 1).toNat, by omega⟩
      obtain ⟨kn2, hkn2_eq⟩ : ∃ kn2 : ℕ, (kn2 : ℤ) = (t : ℤ) + 1 + k2 :=
        ⟨((t : ℤ) + 1 + k2).toNat, by omega⟩
      have hnat : 3 * a2 + c2 = rn2 * (t + 1) + kn2 := by
        zify
        have hr2t : (rn2 : ℤ) * ((t : ℤ) + 1) = (r2 - 1) * ((t : ℤ) + 1) := by rw [hrn2_eq]
        linarith only [h2u, hr2t, hkn2_eq]
      have hrem : (3 * a2 + c2) % (t + 1) = kn2 := by
        rw [hnat, mul_comm rn2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hrem_gt : ¬ ((3 * a2 + c2) % (t + 1) ≤ 3) := by omega
      have hrem_ge : t + 1 ≤ (3 * a2 + c2) % (t + 1) + 3 := by omega
      have hk2s_val : (3 * a2 + c2) % (t + 1) + 3 - (t + 1) = k2s := by omega
      simpa [hrem_gt, hrem_ge, hk2s_val] using hcheckQ2
  have h5 := List.all_eq_true.mp hcheckA0A2K l0n (List.mem_range.mpr hl0n_lt)
  have hE_eq : l0n * (t - 1) + k2s * (t + 1) + a0 + a2 = 4 * e1 + (3 * (t + 1) + 4 * a1) := by
    have hsub : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
    zify
    rw [hsub]
    have hl0t : (l0n : ℤ) * ((t : ℤ) - 1) = l0 * ((t : ℤ) - 1) := by rw [hl0n_eq]
    have hk2t : (k2s : ℤ) * ((t : ℤ) + 1) = (k2 + 3) * ((t : ℤ) + 1) := by rw [hk2s_eq]
    linarith only [hm0_eq, hm1_eq, hl0t, hk2t]
  have hM_eq : l0n * (t - 1) + 3 * (t + 1) + a0 = 2 * m1 + (k2s * (t + 1) + 4 * c1 + a2) := by
    have hsub : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
    zify
    rw [hsub]
    have hl0t : (l0n : ℤ) * ((t : ℤ) - 1) = l0 * ((t : ℤ) - 1) := by rw [hl0n_eq]
    have hk2t : (k2s : ℤ) * ((t : ℤ) + 1) = (k2 + 3) * ((t : ℤ) + 1) := by rw [hk2s_eq]
    linarith only [hm0_eq, hm1_eq, hl0t, hk2t]
  have hE_ge : ¬ (l0n * (t - 1) + k2s * (t + 1) + a0 + a2 < 3 * (t + 1) + 4 * a1) := by omega
  have hE_mod : (l0n * (t - 1) + k2s * (t + 1) + a0 + a2 - (3 * (t + 1) + 4 * a1)) % 4 = 0 := by omega
  have he_val : (l0n * (t - 1) + k2s * (t + 1) + a0 + a2 - (3 * (t + 1) + 4 * a1)) / 4 = e1 := by omega
  have hM_ge : ¬ (l0n * (t - 1) + 3 * (t + 1) + a0 < k2s * (t + 1) + 4 * c1 + a2) := by omega
  have hM_mod : (l0n * (t - 1) + 3 * (t + 1) + a0 - (k2s * (t + 1) + 4 * c1 + a2)) % 2 = 0 := by omega
  have hm_val : (l0n * (t - 1) + 3 * (t + 1) + a0 - (k2s * (t + 1) + 4 * c1 + a2)) / 2 = m1 := by omega
  have he_lt : ¬ (e1 ≥ t) := by omega
  have hm_lt : ¬ (m1 ≥ t) := by omega
  simp [hE_ge, hE_mod, he_val, he_lt, hM_ge, hM_mod, hm_val, hm_lt, hpal0, hpal2, hpal3] at h5

end OMA.P_oeis_a333512_R1_H1_R1_H2

open OMA.P_oeis_a333512_R1_H1_R1_H2 in
theorem OMA.solution : OMA.R_oeis_a333512_R1_H1_R1.H2 := by
  intro n b _hn hb _hlo hhi hall
  obtain ⟨a0, c0, e0, m0, ha00, ha0, hc0, he0, hm0, h0⟩ := hall 0 (by decide)
  obtain ⟨a1, c1, e1, m1, ha10, ha1, hc1, he1, hm1, h1⟩ := hall 1 (by decide)
  obtain ⟨a2, c2, e2, m2, ha20, ha2, hc2, he2, hm2, h2⟩ := hall 2 (by decide)
  obtain ⟨a3, c3, e3, m3, ha30, ha3, hc3, he3, hm3, h3⟩ := hall 3 (by decide)
  simp only [Nat.add_zero] at ha0 hc0 he0 hm0 h0
  set t : ℕ := b + 1
  have ht9 : 9 ≤ t := by omega
  have hb_eq : b = t - 1 := by omega
  have hb2_eq : b + 2 = t + 1 := by omega
  have hb3_eq : b + 3 = t + 2 := by omega
  have heq01 : (a0 : ℤ) * ((b : ℤ) ^ 6 + 1) + (c0 : ℤ) * ((b : ℤ) ^ 5 + (b : ℤ)) +
      (e0 : ℤ) * ((b : ℤ) ^ 4 + (b : ℤ) ^ 2) + (m0 : ℤ) * (b : ℤ) ^ 3 =
      (a1 : ℤ) * (((b : ℤ) + 1) ^ 6 + 1) + (c1 : ℤ) * (((b : ℤ) + 1) ^ 5 + ((b : ℤ) + 1)) +
      (e1 : ℤ) * (((b : ℤ) + 1) ^ 4 + ((b : ℤ) + 1) ^ 2) + (m1 : ℤ) * ((b : ℤ) + 1) ^ 3 := by
    exact_mod_cast h0.symm.trans h1
  have heq12 : (a1 : ℤ) * ((t : ℤ) ^ 6 + 1) + (c1 : ℤ) * ((t : ℤ) ^ 5 + (t : ℤ)) +
      (e1 : ℤ) * ((t : ℤ) ^ 4 + (t : ℤ) ^ 2) + (m1 : ℤ) * (t : ℤ) ^ 3 =
      (a2 : ℤ) * (((t : ℤ) + 1) ^ 6 + 1) + (c2 : ℤ) * (((t : ℤ) + 1) ^ 5 + ((t : ℤ) + 1)) +
      (e2 : ℤ) * (((t : ℤ) + 1) ^ 4 + ((t : ℤ) + 1) ^ 2) + (m2 : ℤ) * ((t : ℤ) + 1) ^ 3 := by
    have hnat : a1 * (t ^ 6 + 1) + c1 * (t ^ 5 + t) + e1 * (t ^ 4 + t ^ 2) + m1 * t ^ 3 =
        a2 * ((t + 1) ^ 6 + 1) + c2 * ((t + 1) ^ 5 + (t + 1)) +
        e2 * ((t + 1) ^ 4 + (t + 1) ^ 2) + m2 * (t + 1) ^ 3 := by
      simpa [t, add_assoc] using h1.symm.trans h2
    exact_mod_cast hnat
  have heq23 : (a2 : ℤ) * (((t : ℤ) + 1) ^ 6 + 1) + (c2 : ℤ) * (((t : ℤ) + 1) ^ 5 + ((t : ℤ) + 1)) +
      (e2 : ℤ) * (((t : ℤ) + 1) ^ 4 + ((t : ℤ) + 1) ^ 2) + (m2 : ℤ) * ((t : ℤ) + 1) ^ 3 =
      (a3 : ℤ) * ((((t : ℤ) + 1) + 1) ^ 6 + 1) +
      (c3 : ℤ) * ((((t : ℤ) + 1) + 1) ^ 5 + (((t : ℤ) + 1) + 1)) +
      (e3 : ℤ) * ((((t : ℤ) + 1) + 1) ^ 4 + (((t : ℤ) + 1) + 1) ^ 2) +
      (m3 : ℤ) * (((t : ℤ) + 1) + 1) ^ 3 := by
    have hnat : a2 * ((t + 1) ^ 6 + 1) + c2 * ((t + 1) ^ 5 + (t + 1)) +
        e2 * ((t + 1) ^ 4 + (t + 1) ^ 2) + m2 * (t + 1) ^ 3 =
        a3 * (((t + 1) + 1) ^ 6 + 1) + c3 * (((t + 1) + 1) ^ 5 + ((t + 1) + 1)) +
        e3 * (((t + 1) + 1) ^ 4 + ((t + 1) + 1) ^ 2) + m3 * ((t + 1) + 1) ^ 3 := by
      simpa [t, add_assoc] using h2.symm.trans h3
    exact_mod_cast hnat
  obtain ⟨k1, r1, _u1, hk1lo, hk1hi, hr1lo, hr1hi, _, h1u, _⟩ :=
    adjacent_upper (B := (b : ℤ)) (by omega)
      (by exact_mod_cast ha00) (by exact_mod_cast ha0) (by positivity) (by exact_mod_cast hc0)
      (by positivity) (by exact_mod_cast he0) (by positivity) (by exact_mod_cast hm0)
      (by exact_mod_cast ha10) (by exact_mod_cast ha1) (by positivity) (by exact_mod_cast hc1) heq01
  have h1u' : 3 * (a1 : ℤ) + (c1 : ℤ) = r1 * (t : ℤ) + k1 := by
    simpa [t] using h1u
  obtain ⟨l0, _s0, _v0, hl0lo, hl0hi, _, _, hm0_eq, _, _⟩ :=
    adjacent_lower (B := (b : ℤ)) (by omega)
      (by exact_mod_cast ha00) (by exact_mod_cast ha0) (by positivity) (by exact_mod_cast hc0)
      (by exact_mod_cast ha10) (by exact_mod_cast ha1) (by positivity) (by exact_mod_cast hc1)
      (by positivity) (by exact_mod_cast he1) (by positivity) (by exact_mod_cast hm1) heq01
  have hm0_eq' : 2 * (a1 : ℤ) + 2 * (c1 : ℤ) + 2 * (e1 : ℤ) + (m1 : ℤ) - (a0 : ℤ) =
      l0 * ((t : ℤ) - 1) := by
    have hbt : (b : ℤ) = (t : ℤ) - 1 := by omega
    rw [← hbt]; exact hm0_eq
  obtain ⟨l1, s1, v1, hl1lo, hl1hi, hs1lo, hs1hi, hm2_eq, h1l, hv1_eq⟩ :=
    adjacent_lower (B := (t : ℤ)) (by omega)
      (by exact_mod_cast ha10) (by exact_mod_cast ha1) (by positivity) (by exact_mod_cast hc1)
      (by exact_mod_cast ha20) (by omega) (by positivity) (by omega)
      (by positivity) (by omega) (by positivity) (by omega) heq12
  obtain ⟨k2, r2, u2, hk2lo, hk2hi, hr2lo, hr2hi, hm1_eq, h2u, hu2_eq⟩ :=
    adjacent_upper (B := (t : ℤ)) (by omega)
      (by exact_mod_cast ha10) (by exact_mod_cast ha1) (by positivity) (by exact_mod_cast hc1)
      (by positivity) (by exact_mod_cast he1) (by positivity) (by exact_mod_cast hm1)
      (by exact_mod_cast ha20) (by omega) (by positivity) (by omega) heq12
  obtain ⟨l2, s2, _v2, hl2lo, hl2hi, hs2lo, hs2hi, _, h2l, _⟩ :=
    adjacent_lower (B := (t : ℤ) + 1) (by omega)
      (by exact_mod_cast ha20) (by omega) (by positivity) (by omega)
      (by exact_mod_cast ha30) (by omega) (by positivity) (by omega)
      (by positivity) (by omega) (by positivity) (by omega) heq23
  obtain ⟨k3, _r3, _u3, hk3lo, hk3hi, _, _, hm3_eq, _, _⟩ :=
    adjacent_upper (B := (t : ℤ) + 1) (by omega)
      (by exact_mod_cast ha20) (by omega) (by positivity) (by omega)
      (by positivity) (by omega) (by positivity) (by omega)
      (by exact_mod_cast ha30) (by omega) (by positivity) (by omega) heq23
  have hm3_eq' : 2 * (a2 : ℤ) - 2 * (c2 : ℤ) + 2 * (e2 : ℤ) - (m2 : ℤ) - (a3 : ℤ) =
      k3 * ((t : ℤ) + 2) := by
    simpa [add_assoc] using hm3_eq
  obtain ⟨hlo0, hhi0⟩ := seven_digit_leading_bounds (B := (b : ℤ))
    (a := (a0 : ℤ)) (c := (c0 : ℤ)) (e := (e0 : ℤ)) (m := (m0 : ℤ))
    (by omega) (by exact_mod_cast ha00) (by exact_mod_cast ha0)
    (by positivity) (by exact_mod_cast hc0) (by positivity) (by exact_mod_cast he0)
    (by positivity) (by exact_mod_cast hm0)
  obtain ⟨hlo1, hhi1⟩ := seven_digit_bounds (B := (t : ℤ))
    (a := (a1 : ℤ)) (c := (c1 : ℤ)) (e := (e1 : ℤ)) (m := (m1 : ℤ))
    (by omega) (by exact_mod_cast ha10) (by exact_mod_cast ha1)
    (by positivity) (by exact_mod_cast hc1) (by positivity) (by exact_mod_cast he1)
    (by positivity) (by exact_mod_cast hm1)
  obtain ⟨hlo2, hhi2⟩ := seven_digit_bounds (B := (t : ℤ) + 1)
    (a := (a2 : ℤ)) (c := (c2 : ℤ)) (e := (e2 : ℤ)) (m := (m2 : ℤ))
    (by omega) (by exact_mod_cast ha20) (by omega)
    (by positivity) (by omega) (by positivity) (by omega)
    (by positivity) (by omega)
  obtain ⟨hlo3, hhi3⟩ := seven_digit_leading_bounds (B := (t : ℤ) + 2)
    (a := (a3 : ℤ)) (c := (c3 : ℤ)) (e := (e3 : ℤ)) (m := (m3 : ℤ))
    (by omega) (by exact_mod_cast ha30) (by omega)
    (by positivity) (by omega) (by positivity) (by omega)
    (by positivity) (by omega)
  have hhiZ : (a1 : ℤ) * ((t : ℤ) ^ 6 + 1) + (c1 : ℤ) * ((t : ℤ) ^ 5 + (t : ℤ)) +
      (e1 : ℤ) * ((t : ℤ) ^ 4 + (t : ℤ) ^ 2) + (m1 : ℤ) * (t : ℤ) ^ 3 < ((t : ℤ) - 1) ^ 7 := by
    have hnat : a1 * (t ^ 6 + 1) + c1 * (t ^ 5 + t) + e1 * (t ^ 4 + t ^ 2) + m1 * t ^ 3 < b ^ 7 := by
      simpa [t] using h1.symm.trans_lt hhi
    have hbt : (b : ℤ) = (t : ℤ) - 1 := by omega
    rw [← hbt]
    exact_mod_cast hnat
  have ha1_le : (a1 : ℤ) ≤ (t : ℤ) - 6 := by
    apply leading_le_sub_six (by omega)
    have hc1t5 : 0 ≤ (c1 : ℤ) * (t : ℤ) ^ 5 := by positivity
    linarith only [hlo1, hhiZ, hc1t5]
  have ha2_le : (a2 : ℤ) ≤ (t : ℤ) - 6 := by
    apply leading_le_sub_six (by omega)
    have ht6 : (t : ℤ) ^ 6 < ((t : ℤ) + 1) ^ 6 :=
      pow_lt_pow_left₀ (by omega) (by omega) (by decide)
    have hmul : (a2 : ℤ) * (t : ℤ) ^ 6 < (a2 : ℤ) * ((t : ℤ) + 1) ^ 6 :=
      mul_lt_mul_of_pos_left ht6 (by exact_mod_cast ha20)
    have hc2t5 : 0 ≤ (c2 : ℤ) * ((t : ℤ) + 1) ^ 5 := by positivity
    linarith only [hmul, hlo2, heq12, hhiZ, hc2t5]
  have heq01' : (a0 : ℤ) * ((b : ℤ) ^ 6 + 1) + (c0 : ℤ) * ((b : ℤ) ^ 5 + (b : ℤ)) +
      (e0 : ℤ) * ((b : ℤ) ^ 4 + (b : ℤ) ^ 2) + (m0 : ℤ) * (b : ℤ) ^ 3 =
      (a1 : ℤ) * ((t : ℤ) ^ 6 + 1) + (c1 : ℤ) * ((t : ℤ) ^ 5 + (t : ℤ)) +
      (e1 : ℤ) * ((t : ℤ) ^ 4 + (t : ℤ) ^ 2) + (m1 : ℤ) * (t : ℤ) ^ 3 := by
    simpa [t] using heq01
  have hbt : (b : ℤ) = (t : ℤ) - 1 := by omega
  have ha0_1 : (a1 : ℤ) * (t : ℤ) ^ 6 + (c1 : ℤ) * (t : ℤ) ^ 5 <
      ((a0 : ℤ) + 1) * ((t : ℤ) - 1) ^ 6 := by
    rw [← hbt]
    linarith only [hlo1, heq01', hhi0]
  have ha0_2 : (a0 : ℤ) * ((t : ℤ) - 1) ^ 6 <
      (a1 : ℤ) * (t : ℤ) ^ 6 + ((c1 : ℤ) + 1) * (t : ℤ) ^ 5 := by
    rw [← hbt]
    linarith only [hlo0, heq01', hhi1]
  by_cases hbig : 70 ≤ t
  · have hcross1 : (a2 : ℤ) * ((t : ℤ) + 1) ^ 6 + (c2 : ℤ) * ((t : ℤ) + 1) ^ 5 <
        (a1 : ℤ) * (t : ℤ) ^ 6 + ((c1 : ℤ) + 1) * (t : ℤ) ^ 5 := by
      linarith only [hlo2, heq12, hhi1]
    have hcross2 : (a1 : ℤ) * (t : ℤ) ^ 6 + (c1 : ℤ) * (t : ℤ) ^ 5 <
        (a2 : ℤ) * ((t : ℤ) + 1) ^ 6 + ((c2 : ℤ) + 1) * ((t : ℤ) + 1) ^ 5 := by
      linarith only [hlo1, heq12, hhi2]
    have heq23' : (a2 : ℤ) * (((t : ℤ) + 1) ^ 6 + 1) + (c2 : ℤ) * (((t : ℤ) + 1) ^ 5 + ((t : ℤ) + 1)) +
        (e2 : ℤ) * (((t : ℤ) + 1) ^ 4 + ((t : ℤ) + 1) ^ 2) + (m2 : ℤ) * ((t : ℤ) + 1) ^ 3 =
        (a3 : ℤ) * (((t : ℤ) + 2) ^ 6 + 1) + (c3 : ℤ) * (((t : ℤ) + 2) ^ 5 + ((t : ℤ) + 2)) +
        (e3 : ℤ) * (((t : ℤ) + 2) ^ 4 + ((t : ℤ) + 2) ^ 2) + (m3 : ℤ) * ((t : ℤ) + 2) ^ 3 := by
      simpa [add_assoc] using heq23
    have ha3_1 : (a2 : ℤ) * ((t : ℤ) + 1) ^ 6 + (c2 : ℤ) * ((t : ℤ) + 1) ^ 5 <
        ((a3 : ℤ) + 1) * ((t : ℤ) + 2) ^ 6 := by
      linarith only [hlo2, heq23', hhi3]
    have ha3_2 : (a3 : ℤ) * ((t : ℤ) + 2) ^ 6 <
        (a2 : ℤ) * ((t : ℤ) + 1) ^ 6 + ((c2 : ℤ) + 1) * ((t : ℤ) + 1) ^ 5 := by
      linarith only [hlo3, heq23', hhi2]
    exact large_base_impossible (by omega)
      (by exact_mod_cast ha10) ha1_le (by positivity) (by exact_mod_cast hc1)
      (by positivity) (by exact_mod_cast he1) (by positivity) (by exact_mod_cast hm1)
      (by exact_mod_cast ha20) ha2_le (by positivity) (by omega)
      (by positivity) (by omega) (by positivity)
      hk1lo hk1hi hr1lo hr1hi hl1lo hl1hi hs1lo hs1hi
      hk2lo hk2hi hr2lo hr2hi hl2lo hl2hi hs2lo hs2hi
      hl0lo hl0hi hk3lo hk3hi
      h1u' h1l h2u h2l hm1_eq hm2_eq hu2_eq hv1_eq hm0_eq' hm3_eq'
      hcross1 hcross2 ha0_1 ha0_2 ha3_1 ha3_2
  · have ha0_loN : a0 * (t - 1) ^ 6 < a1 * t ^ 6 + (c1 + 1) * t ^ 5 := by
      have hsub : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
      rw [← hsub] at ha0_2
      exact_mod_cast ha0_2
    have ha0_hiN : a1 * t ^ 6 + c1 * t ^ 5 < (a0 + 1) * (t - 1) ^ 6 := by
      have hsub : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
      rw [← hsub] at ha0_1
      exact_mod_cast ha0_1
    have hq2_loN : (a2 * (t + 1) + c2) * (t + 1) ^ 5 < a1 * t ^ 6 + (c1 + 1) * t ^ 5 := by
      have hZ : ((a2 : ℤ) * ((t : ℤ) + 1) + (c2 : ℤ)) * ((t : ℤ) + 1) ^ 5 <
          (a1 : ℤ) * (t : ℤ) ^ 6 + ((c1 : ℤ) + 1) * (t : ℤ) ^ 5 := by
        have hrew : ((a2 : ℤ) * ((t : ℤ) + 1) + (c2 : ℤ)) * ((t : ℤ) + 1) ^ 5 =
            (a2 : ℤ) * ((t : ℤ) + 1) ^ 6 + (c2 : ℤ) * ((t : ℤ) + 1) ^ 5 := by ring
        linarith only [hlo2, heq12, hhi1, hrew]
      exact_mod_cast hZ
    have hq2_hiN : a1 * t ^ 6 + c1 * t ^ 5 < (a2 * (t + 1) + c2 + 1) * (t + 1) ^ 5 := by
      have hZ : (a1 : ℤ) * (t : ℤ) ^ 6 + (c1 : ℤ) * (t : ℤ) ^ 5 <
          ((a2 : ℤ) * ((t : ℤ) + 1) + (c2 : ℤ) + 1) * ((t : ℤ) + 1) ^ 5 := by
        have hrew : ((a2 : ℤ) * ((t : ℤ) + 1) + (c2 : ℤ) + 1) * ((t : ℤ) + 1) ^ 5 =
            (a2 : ℤ) * ((t : ℤ) + 1) ^ 6 + ((c2 : ℤ) + 1) * ((t : ℤ) + 1) ^ 5 := by ring
        linarith only [hlo1, heq12, hhi2, hrew]
      exact_mod_cast hZ
    have hpal0 : isPal7 (t - 1) (a1 * (t ^ 6 + 1) + c1 * (t ^ 5 + t) +
        e1 * (t ^ 4 + t ^ 2) + m1 * t ^ 3) = true := by
      rw [← hb_eq]
      exact isPal7_of_form ha00 ha0 hc0 he0 hm0 (h1.symm.trans h0)
    have hpal2 : isPal7 (t + 1) (a1 * (t ^ 6 + 1) + c1 * (t ^ 5 + t) +
        e1 * (t ^ 4 + t ^ 2) + m1 * t ^ 3) = true := by
      rw [← hb2_eq]
      exact isPal7_of_form ha20 ha2 hc2 he2 hm2 (h1.symm.trans h2)
    have hpal3 : isPal7 (t + 2) (a1 * (t ^ 6 + 1) + c1 * (t ^ 5 + t) +
        e1 * (t ^ 4 + t ^ 2) + m1 * t ^ 3) = true := by
      rw [← hb3_eq]
      exact isPal7_of_form ha30 ha3 hc3 he3 hm3 (h1.symm.trans h3)
    exact small_base_impossible ht9 (by omega) ha10 (by omega) hc1 he1 hm1
      ha20 (by omega) hk1lo hk1hi hr1lo hr1hi hl1lo hl1hi hs1lo hs1hi hl0lo hl0hi hk2lo hk2hi hr2lo
      h1u' h1l h2u hm0_eq' hm1_eq ha0_loN ha0_hiN hq2_loN hq2_hiN hpal0 hpal2 hpal3
