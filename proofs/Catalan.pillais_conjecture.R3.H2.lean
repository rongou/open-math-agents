import OMAReductions.R_Catalan_pillais_conjecture_R3

-- Elementary step of the conditional weighted Pillai reduction
-- Credit: @jsbls
-- SPDX-License-Identifier: Apache-2.0

namespace OMA.R_Catalan_pillais_conjecture_R3

open UniqueFactorizationMonoid

/-- Higher multiplicities in the base power do not affect its radical. -/
theorem radical_of_divisor {u a x n : ℕ} (ha : 0 < a) (hx : 0 < x)
    (hu : u ∣ a * x ^ n) : radical u ∣ radical a * radical x := by
  exact (radical_dvd_radical hu (by positivity)).trans
    (radical_mul_dvd.trans (Nat.mul_dvd_mul dvd_rfl radical_pow_dvd))

theorem radical_product_dvd {a b x y m n u v w : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y)
    (hu : u ∣ b * y ^ m) (hw : w ∣ a * x ^ n) :
    radical (u * v * w) ∣ (radical a * radical b * radical v) * (radical x * radical y) := by
  calc
    radical (u * v * w) ∣ radical (u * v) * radical w := radical_mul_dvd
    _ ∣ (radical b * radical y * radical v) * (radical a * radical x) :=
      Nat.mul_dvd_mul
        (radical_mul_dvd.trans (Nat.mul_dvd_mul (radical_of_divisor hb hy hu) dvd_rfl))
        (radical_of_divisor ha hx hw)
    _ = _ := by ac_rfl

/-- At least one exponent is at least three. This gives 6 = 2·3 and 5 = 3+2. -/
theorem product_sixth {x y m n X : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hm : 1 < m) (hn : 1 < n) (hpair : (m, n) ≠ (2, 2))
    (hxX : x ^ n ≤ X) (hyX : y ^ m ≤ X) : (x * y) ^ 6 ≤ X ^ 5 := by
  have step (p q : ℕ) (hp : p ^ 2 ≤ X) (hq : q ^ 3 ≤ X) : (p * q) ^ 6 ≤ X ^ 5 := by
    calc
      (p * q) ^ 6 = (p ^ 2) ^ 3 * (q ^ 3) ^ 2 := by rw [mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ X ^ 3 * X ^ 2 := Nat.mul_le_mul (Nat.pow_le_pow_left hp 3) (Nat.pow_le_pow_left hq 2)
      _ = X ^ 5 := (pow_add X 3 2).symm
  by_cases hm3 : 3 ≤ m
  · exact step x y ((Nat.pow_le_pow_right hx hn).trans hxX)
      ((Nat.pow_le_pow_right hy hm3).trans hyX)
  · have hn3 : 3 ≤ n := by
      by_contra h
      exact hpair (Prod.ext (by omega) (by omega))
    rw [mul_comm x y]
    exact step y x ((Nat.pow_le_pow_right hy hm).trans hyX)
      ((Nat.pow_le_pow_right hx hn3).trans hxX)

/-- The divisor estimate applies to an arbitrary positive middle term. -/
theorem radical_estimate :
    ∀ a b x y m n : ℕ, 0 < a → 0 < b → 1 < x → 1 < y → 1 < m → 1 < n →
      (m, n) ≠ (2, 2) → b * y ^ m ≤ a * x ^ n →
      ∀ u v w : ℕ, 0 < v → u ∣ b * y ^ m → w ∣ a * x ^ n →
        radical (u * v * w) ^ 6 ≤ (a * b * v) ^ 6 * (a * x ^ n) ^ 5 := by
  intro a b x y m n ha hb hx hy hm hn hpair hle u v w hv hu hw
  have hx0 : 0 < x := by omega
  have hy0 : 0 < y := by omega
  have hd : radical (u * v * w) ∣ a * b * v * (x * y) :=
    (radical_product_dvd ha hb hx0 hy0 hu hw).trans
      (Nat.mul_dvd_mul
        (Nat.mul_dvd_mul (Nat.mul_dvd_mul radical_dvd_self radical_dvd_self) radical_dvd_self)
        (Nat.mul_dvd_mul radical_dvd_self radical_dvd_self))
  have hxy := product_sixth hx0 hy0 hm hn hpair
    (Nat.le_mul_of_pos_left (x ^ n) ha) ((Nat.le_mul_of_pos_left _ hb).trans hle)
  calc
    radical (u * v * w) ^ 6 ≤ (a * b * v * (x * y)) ^ 6 :=
      Nat.pow_le_pow_left (Nat.le_of_dvd (by positivity) hd) 6
    _ = (a * b * v) ^ 6 * (x * y) ^ 6 := mul_pow _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ hxy

/-- Divide X = Y + c by gcd(X,Y). The quotient summands are positive and coprime. -/
theorem primitive_split {X Y c : ℕ} (hY : 0 < Y) (hc : 0 < c) (heq : X = Y + c) :
    ∃ g u v w : ℕ, 0 < g ∧ 0 < u ∧ 0 < v ∧ u.Coprime v ∧ u + v = w ∧
      g * u = Y ∧ g * v = c ∧ g * w = X := by
  let g := Nat.gcd X Y
  have hg : 0 < g := Nat.gcd_pos_of_pos_right X hY
  have dgX : g ∣ X := Nat.gcd_dvd_left X Y
  have dgY : g ∣ Y := Nat.gcd_dvd_right X Y
  have dgc : g ∣ c := by
    have h : X - Y = c := by omega
    exact h ▸ Nat.dvd_sub dgX dgY
  let u := Y / g
  let v := c / g
  let w := X / g
  have hu : 0 < u := Nat.div_pos (Nat.le_of_dvd hY dgY) hg
  have hv : 0 < v := Nat.div_pos (Nat.le_of_dvd hc dgc) hg
  have hgu : g * u = Y := Nat.mul_div_cancel' dgY
  have hgv : g * v = c := Nat.mul_div_cancel' dgc
  have hgw : g * w = X := Nat.mul_div_cancel' dgX
  have hsum : u + v = w := Nat.mul_left_cancel hg (by rw [mul_add, hgu, hgv, hgw, heq])
  have hcop : u.Coprime v := by
    rw [← Nat.coprime_self_add_right, hsum]
    exact (Nat.coprime_div_gcd_div_gcd (m := X) (n := Y) hg).symm
  exact ⟨g, u, v, w, hg, hu, hv, hcop, hsum, hgu, hgv, hgw⟩

/-- The normalization and the radical estimate are unconditional. -/
theorem normalize_weighted_powers : H2 := by
  intro a b c x y m n ha hb hc hx hy hm hn hpair hadd
  have hle : b * y ^ m ≤ a * x ^ n := by omega
  obtain ⟨g, u, v, w, hg, hu, hv, hcop, hsum, hgu, hgv, hgw⟩ :=
    primitive_split (by positivity) hc hadd
  refine ⟨g, u, v, hg, hu, hv, hcop, hgu, hgv, by rw [hsum, hgw], ?_⟩
  rw [hsum]
  have du : u ∣ b * y ^ m := by rw [← hgu]; exact dvd_mul_left _ _
  have dw : w ∣ a * x ^ n := by rw [← hgw]; exact dvd_mul_left _ _
  have hr := radical_estimate a b x y m n ha hb hx hy hm hn hpair hle u v w hv du dw
  have hvc : g * (a * b * v) = a * b * c := by rw [← hgv, mul_left_comm g]
  calc
    (g * radical (u * v * w)) ^ 6 = g ^ 6 * radical (u * v * w) ^ 6 := mul_pow _ _ _
    _ ≤ g ^ 6 * ((a * b * v) ^ 6 * (a * x ^ n) ^ 5) := Nat.mul_le_mul_left _ hr
    _ = (a * b * c) ^ 6 * (a * x ^ n) ^ 5 := by rw [← mul_assoc, ← mul_pow, hvc]

/-- Quantitative consequence for any natural abc constant C after clearing denominators. -/
theorem height_bound {C : ℕ}
    (hC : ∀ u v w : ℕ, 0 < u → 0 < v → u.Coprime v → u + v = w →
      w ^ 6 ≤ C ^ 6 * radical (u * v * w) ^ 7)
    {a b c x y m n : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : 1 < x) (hy : 1 < y) (hm : 1 < m) (hn : 1 < n) (hpair : (m, n) ≠ (2, 2))
    (heq : a * x ^ n - b * y ^ m = c) : a * x ^ n ≤ C ^ 36 * (a * b * c) ^ 42 := by
  obtain ⟨g, u, v, hg, hu, hv, hcop, _, _, hgw, hr⟩ :=
    normalize_weighted_powers a b c x y m n ha hb hc hx hy hm hn hpair (by omega)
  refine cancel_height (by positivity) ?_ hr
  calc
    (a * x ^ n) ^ 6 = g ^ 6 * (u + v) ^ 6 := by rw [← mul_pow, hgw]
    _ ≤ g ^ 7 * (C ^ 6 * radical (u * v * (u + v)) ^ 7) := Nat.mul_le_mul
      (Nat.pow_le_pow_right hg (by decide)) (hC u v (u + v) hu hv hcop rfl)
    _ = C ^ 6 * (g * radical (u * v * (u + v))) ^ 7 := by rw [mul_pow, mul_left_comm (g ^ 7)]

/-- The classical conditional implication, with just one explicit hypothesis. -/
theorem pillai_of_abc
    (habc : ∃ K : ℝ, ∀ u v w : ℕ, 0 < u → 0 < v → u.Coprime v → u + v = w →
      (w : ℝ) ≤ K * ((radical (u * v * w) : ℕ) : ℝ) ^ (7 / 6 : ℝ)) :
    type_of% @Catalan.pillais_conjecture :=
  main (fixed_gap_of_abc habc) normalize_weighted_powers

end OMA.R_Catalan_pillais_conjecture_R3

/-- This step proves only the normalization and radical estimate H2. -/
theorem OMA.solution : OMA.R_Catalan_pillais_conjecture_R3.H2 := by
  exact OMA.R_Catalan_pillais_conjecture_R3.normalize_weighted_powers
