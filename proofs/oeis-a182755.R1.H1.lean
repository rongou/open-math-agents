import OMAReductions.R_oeis_a182755_R1
-- Step oeis-a182755.R1.H1: hypothesis H1 of reduction oeis-a182755.R1
-- Credit: @moopmopper
-- H1: for 3 ≤ n, a n is the least h > a (n-1) with
--   a (n-2) * a (n-1) * h ∣ (a (n-2) + a (n-1)) * (a (n-2) + h) * (a (n-1) + h).
-- Closed forms: a (2m+1) = 90^m, a (2m+2) = 35 * 90^m, a (2m+3) = 90 * 90^m,
--   a (2m+4) = 3150 * 90^m.
-- Case A (n = 2m+3, x = 90^m): the triple is (x, 35x, 90x).
--   Membership: the product equals 130 * (x*35x*90x).
--   Minimality: let 35x < h < 90x and (36x)(x+h)(35x+h) = x*35x*h*q. Cancel x:
--   36(x+h)(35x+h) = 35xhq. Then 75 ≤ q ≤ 129, because
--   36(x+h)(35x+h) - 74*35xh = (h-35x)(36h-34x) + 70x^2 > 0 and
--   130*35xh - 36(x+h)(35x+h) = (90x-h)(36h-14x) > 0.
--   With B = 35q - 1296: (72h - Bx)^2 = (B^2 - 181440) x^2, so B^2 - 181440 is a perfect square
--   (x ≠ 0, and x^2 ∣ w^2 gives x ∣ w). For q = 75..129 the number B^2 - 181440 lies strictly
--   between two consecutive squares (table tabA, checked by the kernel): contradiction.
--   (The bound q ≥ 75 matters: q = 54 gives the square 414^2, with roots h = 14x and 5x/2.)
-- Case B (n = 2m+4, s = 90^m): the triple is (35s, 90s, 3150s). Membership: again the factor 130.
--   Minimality: let 90s < h < 3150s and (125s)(35s+h)(90s+h) = 35s*90s*h*q. Cancel 25s:
--   5(35s+h)(90s+h) = 126shq. Then 10 ≤ q ≤ 129, because
--   20*(5(35s+h)(90s+h) - 9*126sh) = (10h-509s)^2 + 55919 s^2 > 0 and
--   130*126sh - 5(35s+h)(90s+h) = (3150s-h)(5h-5s) > 0.
--   With B = 126q - 625: (10h - Bs)^2 = (B^2 - 315000) s^2, and for q = 10..129 the number
--   B^2 - 315000 lies strictly between two consecutive squares (table tabB): contradiction.

namespace OMA.P_oeis_a182755_R1_H1

open OMA.S_oeis_a182755

theorem a_step (k : ℕ) : a (k + 3) = 90 * a (k + 1) := rfl

theorem a_odd (m : ℕ) : a (2 * m + 1) = 90 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega, a_step, ih]
    ring

theorem a_even (m : ℕ) : a (2 * m + 2) = 35 * 90 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2 * (m + 1) + 2 = 2 * m + 1 + 3 by omega, a_step,
      show 2 * m + 1 + 1 = 2 * m + 2 by omega, ih]
    ring

theorem a_odd' (m : ℕ) : a (2 * m + 3) = 90 * 90 ^ m := by
  rw [a_step, a_odd]

theorem a_even' (m : ℕ) : a (2 * m + 4) = 3150 * 90 ^ m := by
  rw [show 2 * m + 4 = 2 * m + 1 + 3 by omega, a_step,
    show 2 * m + 1 + 1 = 2 * m + 2 by omega, a_even]
  ring

/-- If `w ^ 2 = D * x ^ 2` over the integers with `x ≠ 0`, then `D` is the square of a natural
number. -/
theorem sq_of_mul_sq (D x w : ℤ) (hx : x ≠ 0) (h : w ^ 2 = D * x ^ 2) :
    ∃ v : ℕ, D = (v : ℤ) ^ 2 := by
  have hdvd : x ^ 2 ∣ w ^ 2 := ⟨D, by linear_combination h⟩
  have hxw : x ∣ w := (Int.pow_dvd_pow_iff (n := 2) (by decide)).1 hdvd
  obtain ⟨c, rfl⟩ := hxw
  have h2 : x ^ 2 * D = x ^ 2 * c ^ 2 := by linear_combination -h
  have hD : D = c ^ 2 := mul_left_cancel₀ (pow_ne_zero 2 hx) h2
  exact ⟨c.natAbs, hD.trans (Int.natAbs_pow_two c).symm⟩

/-- A number strictly between two consecutive squares (all shifted by `c`) is not a square
(shifted by `c`). -/
theorem between_sq (t v c e : ℕ) (h1 : t ^ 2 + c < e) (h2 : e < (t + 1) ^ 2 + c)
    (hv : v ^ 2 + c = e) : False := by
  have t3 : t < v := by
    by_contra hc
    have hle : v ^ 2 ≤ t ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have t4 : v < t + 1 := by
    by_contra hc
    have hle : (t + 1) ^ 2 ≤ v ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  omega

/-- Integer square roots of `(35 * i + 1329) ^ 2 - 181440` for `i = 0, ..., 54`
(that is `q = i + 75`, `B = 35 * q - 1296`). -/
def tabA : List ℕ := [
    1258, 1295, 1332, 1369, 1405, 1442, 1478, 1515, 1551, 1587, 1624, 1660,
    1696, 1732, 1768, 1804, 1840, 1876, 1912, 1947, 1983, 2019, 2055, 2091,
    2126, 2162, 2198, 2233, 2269, 2304, 2340, 2376, 2411, 2447, 2482, 2518,
    2553, 2589, 2624, 2660, 2695, 2730, 2766, 2801, 2837, 2872, 2907, 2943,
    2978, 3014, 3049, 3084, 3120, 3155, 3190]

theorem tabA_spec : ∀ i : ℕ, i < 55 →
    (tabA.getD i 0) ^ 2 + 181440 < (35 * i + 1329) ^ 2 ∧
      (35 * i + 1329) ^ 2 < (tabA.getD i 0 + 1) ^ 2 + 181440 := by
  decide +kernel

/-- Integer square roots of `(126 * i + 635) ^ 2 - 315000` for `i = 0, ..., 119`
(that is `q = i + 10`, `B = 126 * q - 625`). -/
def tabB : List ℕ := [
    297, 513, 686, 843, 991, 1133, 1272, 1409, 1544, 1677, 1809, 1941,
    2072, 2202, 2332, 2461, 2590, 2719, 2848, 2976, 3104, 3232, 3360, 3488,
    3615, 3743, 3870, 3997, 4124, 4252, 4379, 4506, 4633, 4760, 4886, 5013,
    5140, 5267, 5393, 5520, 5647, 5773, 5900, 6026, 6153, 6279, 6406, 6532,
    6659, 6785, 6912, 7038, 7165, 7291, 7417, 7544, 7670, 7796, 7923, 8049,
    8175, 8302, 8428, 8554, 8680, 8807, 8933, 9059, 9185, 9312, 9438, 9564,
    9690, 9816, 9943, 10069, 10195, 10321, 10447, 10574, 10700, 10826, 10952, 11078,
    11204, 11331, 11457, 11583, 11709, 11835, 11961, 12087, 12214, 12340, 12466, 12592,
    12718, 12844, 12970, 13096, 13223, 13349, 13475, 13601, 13727, 13853, 13979, 14105,
    14231, 14358, 14484, 14610, 14736, 14862, 14988, 15114, 15240, 15366, 15492, 15618]

theorem tabB_spec : ∀ i : ℕ, i < 120 →
    (tabB.getD i 0) ^ 2 + 315000 < (126 * i + 635) ^ 2 ∧
      (126 * i + 635) ^ 2 < (tabB.getD i 0 + 1) ^ 2 + 315000 := by
  decide +kernel

theorem no_sq_A (q v : ℕ) (h75 : 75 ≤ q) (h129 : q ≤ 129)
    (hv : (35 * (q : ℤ) - 1296) ^ 2 - 181440 = (v : ℤ) ^ 2) : False := by
  obtain ⟨i, rfl⟩ : ∃ i, q = i + 75 := ⟨q - 75, by omega⟩
  have h1 : (v : ℤ) ^ 2 + 181440 = (35 * (i : ℤ) + 1329) ^ 2 := by
    push_cast at hv
    linear_combination -hv
  have h2 : v ^ 2 + 181440 = (35 * i + 1329) ^ 2 := by exact_mod_cast h1
  obtain ⟨t1, t2⟩ := tabA_spec i (by omega)
  exact between_sq _ v 181440 _ t1 t2 h2

theorem no_sq_B (q v : ℕ) (h10 : 10 ≤ q) (h129 : q ≤ 129)
    (hv : (126 * (q : ℤ) - 625) ^ 2 - 315000 = (v : ℤ) ^ 2) : False := by
  obtain ⟨i, rfl⟩ : ∃ i, q = i + 10 := ⟨q - 10, by omega⟩
  have h1 : (v : ℤ) ^ 2 + 315000 = (126 * (i : ℤ) + 635) ^ 2 := by
    push_cast at hv
    linear_combination -hv
  have h2 : v ^ 2 + 315000 = (126 * i + 635) ^ 2 := by exact_mod_cast h1
  obtain ⟨t1, t2⟩ := tabB_spec i (by omega)
  exact between_sq _ v 315000 _ t1 t2 h2

/-- Case A over the integers: bounds on the quotient and the completed square. -/
theorem coreA (x h q : ℤ) (hx : 0 < x) (h1 : 35 * x < h) (h2 : h < 90 * x)
    (hq : 36 * ((x + h) * (35 * x + h)) = 35 * x * h * q) :
    75 ≤ q ∧ q ≤ 129 ∧
      (72 * h - (35 * q - 1296) * x) ^ 2 = ((35 * q - 1296) ^ 2 - 181440) * x ^ 2 := by
  have hxh : 0 < x * h := mul_pos hx (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · by_contra hc
    have hc' : q ≤ 74 := by omega
    have p1 : 0 ≤ (74 - q) * (x * h) := mul_nonneg (by linarith) hxh.le
    have p2 : 0 < (h - 35 * x) * (36 * h - 34 * x) := mul_pos (by linarith) (by linarith)
    have p3 : 0 < x * x := mul_pos hx hx
    linarith [p1, p2, p3, hq]
  · by_contra hc
    have hc' : 130 ≤ q := by omega
    have p1 : 0 ≤ (q - 130) * (x * h) := mul_nonneg (by linarith) hxh.le
    have p2 : 0 < (90 * x - h) * (36 * h - 14 * x) := mul_pos (by linarith) (by linarith)
    linarith [p1, p2, hq]
  · linear_combination 144 * hq

/-- Case B over the integers: bounds on the quotient and the completed square. -/
theorem coreB (s h q : ℤ) (hs : 0 < s) (h1 : 90 * s < h) (h2 : h < 3150 * s)
    (hq : 5 * ((35 * s + h) * (90 * s + h)) = 126 * s * h * q) :
    10 ≤ q ∧ q ≤ 129 ∧
      (10 * h - (126 * q - 625) * s) ^ 2 = ((126 * q - 625) ^ 2 - 315000) * s ^ 2 := by
  have hsh : 0 < s * h := mul_pos hs (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · by_contra hc
    have hc' : q ≤ 9 := by omega
    have p1 : 0 ≤ (9 - q) * (s * h) := mul_nonneg (by linarith) hsh.le
    have p2 : 0 ≤ (10 * h - 509 * s) ^ 2 := sq_nonneg _
    have p3 : 0 < s * s := mul_pos hs hs
    linarith [p1, p2, p3, hq]
  · by_contra hc
    have hc' : 130 ≤ q := by omega
    have p1 : 0 ≤ (q - 130) * (s * h) := mul_nonneg (by linarith) hsh.le
    have p2 : 0 < (3150 * s - h) * (5 * h - 5 * s) := mul_pos (by linarith) (by linarith)
    linarith [p1, p2, hq]
  · linear_combination 20 * hq

/-- Case A: no `h` strictly between `35 * x` and `90 * x` satisfies the divisibility. -/
theorem minA (x h : ℕ) (hx : 0 < x) (h1 : 35 * x < h) (h2 : h < 90 * x) :
    ¬ (x * (35 * x) * h ∣ (x + 35 * x) * (x + h) * (35 * x + h)) := by
  rintro ⟨q, hq⟩
  have hxZ : (0 : ℤ) < (x : ℤ) := by exact_mod_cast hx
  have h1Z : 35 * (x : ℤ) < (h : ℤ) := by exact_mod_cast h1
  have h2Z : (h : ℤ) < 90 * (x : ℤ) := by exact_mod_cast h2
  have hqZ : ((x : ℤ) + 35 * (x : ℤ)) * ((x : ℤ) + (h : ℤ)) * (35 * (x : ℤ) + (h : ℤ)) =
      (x : ℤ) * (35 * (x : ℤ)) * (h : ℤ) * (q : ℤ) := by exact_mod_cast hq
  have hq' : 36 * (((x : ℤ) + (h : ℤ)) * (35 * (x : ℤ) + (h : ℤ))) =
      35 * (x : ℤ) * (h : ℤ) * (q : ℤ) := by
    apply mul_left_cancel₀ hxZ.ne'
    linear_combination hqZ
  obtain ⟨hq75, hq129, hid⟩ := coreA (x : ℤ) (h : ℤ) (q : ℤ) hxZ h1Z h2Z hq'
  obtain ⟨v, hv⟩ := sq_of_mul_sq _ _ _ hxZ.ne' hid
  exact no_sq_A q v (by exact_mod_cast hq75) (by exact_mod_cast hq129) hv

/-- Case B: no `h` strictly between `90 * s` and `3150 * s` satisfies the divisibility. -/
theorem minB (s h : ℕ) (hs : 0 < s) (h1 : 90 * s < h) (h2 : h < 3150 * s) :
    ¬ (35 * s * (90 * s) * h ∣ (35 * s + 90 * s) * (35 * s + h) * (90 * s + h)) := by
  rintro ⟨q, hq⟩
  have hsZ : (0 : ℤ) < (s : ℤ) := by exact_mod_cast hs
  have h1Z : 90 * (s : ℤ) < (h : ℤ) := by exact_mod_cast h1
  have h2Z : (h : ℤ) < 3150 * (s : ℤ) := by exact_mod_cast h2
  have hqZ : (35 * (s : ℤ) + 90 * (s : ℤ)) * (35 * (s : ℤ) + (h : ℤ)) * (90 * (s : ℤ) + (h : ℤ)) =
      35 * (s : ℤ) * (90 * (s : ℤ)) * (h : ℤ) * (q : ℤ) := by exact_mod_cast hq
  have hq' : 5 * ((35 * (s : ℤ) + (h : ℤ)) * (90 * (s : ℤ) + (h : ℤ))) =
      126 * (s : ℤ) * (h : ℤ) * (q : ℤ) := by
    have h25 : 25 * (s : ℤ) ≠ 0 := by omega
    apply mul_left_cancel₀ h25
    linear_combination hqZ
  obtain ⟨hq10, hq129, hid⟩ := coreB (s : ℤ) (h : ℤ) (q : ℤ) hsZ h1Z h2Z hq'
  obtain ⟨v, hv⟩ := sq_of_mul_sq _ _ _ hsZ.ne' hid
  exact no_sq_B q v (by exact_mod_cast hq10) (by exact_mod_cast hq129) hv

theorem isLeast_A (x : ℕ) (hx : 0 < x) :
    IsLeast {h : ℕ | 35 * x < h ∧
      x * (35 * x) * h ∣ (x + 35 * x) * (x + h) * (35 * x + h)} (90 * x) := by
  refine ⟨?_, ?_⟩
  · show 35 * x < 90 * x ∧
      x * (35 * x) * (90 * x) ∣ (x + 35 * x) * (x + 90 * x) * (35 * x + 90 * x)
    exact ⟨by omega, ⟨130, by ring⟩⟩
  · intro h hh
    obtain ⟨h1, hdvd⟩ := hh
    by_contra hlt
    exact minA x h hx h1 (by omega) hdvd

theorem isLeast_B (s : ℕ) (hs : 0 < s) :
    IsLeast {h : ℕ | 90 * s < h ∧
      35 * s * (90 * s) * h ∣ (35 * s + 90 * s) * (35 * s + h) * (90 * s + h)} (3150 * s) := by
  refine ⟨?_, ?_⟩
  · show 90 * s < 3150 * s ∧
      35 * s * (90 * s) * (3150 * s) ∣ (35 * s + 90 * s) * (35 * s + 3150 * s) * (90 * s + 3150 * s)
    exact ⟨by omega, ⟨130, by ring⟩⟩
  · intro h hh
    obtain ⟨h1, hdvd⟩ := hh
    by_contra hlt
    exact minB s h hs h1 (by omega) hdvd

end OMA.P_oeis_a182755_R1_H1

open OMA.P_oeis_a182755_R1_H1 OMA.S_oeis_a182755 in
theorem OMA.solution : OMA.R_oeis_a182755_R1.H1 := by
  intro n hn
  obtain ⟨m, hm | hm⟩ : ∃ m, n = 2 * m + 3 ∨ n = 2 * m + 4 := ⟨(n - 3) / 2, by omega⟩
  · subst hm
    rw [show 2 * m + 3 - 2 = 2 * m + 1 by omega, show 2 * m + 3 - 1 = 2 * m + 2 by omega,
      a_odd m, a_even m, a_odd' m]
    exact isLeast_A (90 ^ m) (by positivity)
  · subst hm
    rw [show 2 * m + 4 - 2 = 2 * m + 2 by omega, show 2 * m + 4 - 1 = 2 * m + 3 by omega,
      a_even m, a_odd' m, a_even' m]
    exact isLeast_B (90 ^ m) (by positivity)
