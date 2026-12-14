import OMAReductions.R_oeis_a093328_R1_H2_R1

/-! Quadratic descent in `ℤ[√(-6)]` forces an imaginary coefficient to equal one, which a congruence modulo a power of three excludes. -/

namespace OMA.P_oeis_a093328_H1

open scoped BigOperators

abbrev R := Zsqrtd (-6)

-- adapted from `norm_def'` in oeis-a093328.R1.H2.R1.H2.R1.H2.lean
lemma norm_def' (z : R) : z.norm = z.re ^ 2 + 6 * z.im ^ 2 := by grind [Zsqrtd.norm]

-- adapted from `norm_nonneg'` in oeis-a093328.R1.H2.R1.H2.R1.H2.lean
lemma norm_nonneg' (z : R) : 0 ≤ z.norm := by
  rw [norm_def']; positivity

-- adapted from `norm_pow'` in oeis-a093328.R1.H2.R1.H2.R1.H2.lean
lemma norm_pow' (z : R) (n : ℕ) : (z ^ n).norm = z.norm ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Zsqrtd.norm_mul, ih, pow_succ]

-- adapted from `mul_star_self` in oeis-a093328.R1.H2.R1.H2.R1.H2.lean
lemma mul_star_self (z : R) : z * star z = ⟨z.norm, 0⟩ := by
  ext
  · simp [Zsqrtd.norm, star]
  · simp [star, mul_comm]

-- adapted from `star_norm'` in oeis-a093328.R1.H2.R1.H2.R1.H2.lean
lemma star_norm' (z : R) : (star z : R).norm = z.norm := by simp

-- adapted from `smul_int_eq` in oeis-a093328.R1.H2.R1.H2.R1.H2.lean
lemma smul_int_eq (c : ℤ) (z : R) : (c : R) * z = ⟨c * z.re, c * z.im⟩ := by aesop

-- adapted from `smul_nat_eq` in oeis-a093328.R1.H2.R1.H2.R1.H2.lean
lemma smul_nat_eq (c : ℕ) (z : R) : (c : R) * z = ⟨(c : ℤ) * z.re, (c : ℤ) * z.im⟩ := by aesop

-- adapted from `pow_two_R` in oeis-a093328.R1.H2.R1.H2.R1.H2.lean
lemma pow_two_R (n : ℕ) : (2 : R) ^ n = ⟨(2 : ℤ) ^ n, 0⟩ := by
  induction n with
  | zero => ext <;> simp
  | succ n ih => rw [pow_succ, ih, pow_succ]; ext <;> simp

-- adapted from `smul_pow_two_R` in oeis-a093328.R1.H2.R1.H2.R1.H2.lean
lemma smul_pow_two_R (n : ℕ) (z : R) : (2 : R) ^ n * z = ⟨(2 : ℤ) ^ n * z.re, (2 : ℤ) ^ n * z.im⟩ := by
  rw [pow_two_R]; ext <;> simp

-- adapted from `norm_pow_two_R` in oeis-a093328.R1.H2.R1.H2.R1.H2.lean
lemma norm_pow_two_R (n : ℕ) : ((2 : R) ^ n).norm = (2 : ℤ) ^ (2 * n) := by
  rw [pow_two_R, norm_def']; simp; ring

/-- Base case `k = 1`: if `z.norm = 2 ^ t` and `Odd p`, then `2 ^ s * z = w ^ p`. -/
-- adapted from `two_pow_descent` in oeis-a093328.R1.H2.R1.H2.R1.H2.lean
lemma two_pow_descent {p : ℕ} (hp : Odd p) :
    ∀ (t : ℕ) (z : R), z.norm = (2 : ℤ) ^ t → ∃ (s : ℕ) (w : R), (2 : R) ^ s * z = w ^ p := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro z hz
    rcases t with _ | _ | t
    · rw [norm_def', pow_zero] at hz
      have him : z.im = 0 := by nlinarith
      have hre2 : z.re ^ 2 = 1 := by nlinarith
      have hre : z.re = 1 ∨ z.re = -1 := sq_eq_one_iff.mp hre2
      rcases hre with h1 | h1
      · aesop
      · refine ⟨0, -1, ?_⟩
        obtain ⟨m, rfl⟩ := hp
        have hneg : (-1 : R) ^ (2 * m + 1) = -1 := by
          rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
        rw [pow_zero, one_mul, hneg]
        ext <;> simp [h1, him]
    · rw [norm_def', pow_one] at hz
      exfalso
      have him : z.im = 0 := by nlinarith
      rw [him] at hz
      have h1 : z.re ≤ 1 := by nlinarith
      have h2 : -1 ≤ z.re := by nlinarith
      interval_cases z.re <;> omega
    · have hnorm4 : (4 : ℤ) ∣ z.re ^ 2 + 6 * z.im ^ 2 := by
        rw [← norm_def', hz]
        exact ⟨(2 : ℤ) ^ t, by ring⟩
      have h2re : (2 : ℤ) ∣ z.re := by
        have h2 : (2 : ℤ) ∣ z.re ^ 2 := by omega
        exact Int.prime_two.dvd_of_dvd_pow h2
      obtain ⟨a, ha⟩ := h2re
      have h2im : (2 : ℤ) ∣ z.im := by
        have h4a : (4 : ℤ) ∣ 4 * a ^ 2 + 6 * z.im ^ 2 := by
          convert hnorm4 using 1
          rw [ha]; ring
        have h2 : (2 : ℤ) ∣ z.im ^ 2 := by omega
        exact Int.prime_two.dvd_of_dvd_pow h2
      obtain ⟨b, hb⟩ := h2im
      let z' : R := ⟨a, b⟩
      have hz_eq : z = (2 : R) * z' := by aesop
      have hz'_norm : z'.norm = (2 : ℤ) ^ t := by
        have hmul : z.norm = 4 * z'.norm := by
          rw [hz_eq, Zsqrtd.norm_mul]
          have : (2 : R).norm = 4 := by decide
          rw [this]
        have : (2 : ℤ) ^ (t + 2) = 4 * (2 : ℤ) ^ t := by ring
        omega
      obtain ⟨s', w', ih_eq⟩ := ih t (by omega) z' hz'_norm
      obtain ⟨m, rfl⟩ := hp
      refine ⟨s' + 2 * m, 2 * w', ?_⟩
      calc (2 : R) ^ (s' + 2 * m) * z
          = (2 : R) ^ (2 * m + 1) * ((2 : R) ^ s' * z') := by rw [hz_eq]; ring
        _ = (2 : R) ^ (2 * m + 1) * w' ^ (2 * m + 1) := by rw [ih_eq]
        _ = (2 * w') ^ (2 * m + 1) := (mul_pow 2 w' (2 * m + 1)).symm

/-- Every prime `q > 3` dividing `z.norm` with `¬ (q ∣ z.re ∧ q ∣ z.im)` is `w.norm` or `w.norm / 2`. -/
-- adapted from `prime_norm_rep` in oeis-a093328.R1.H2.R1.H2.R1.H2.lean
lemma prime_norm_rep {q : ℕ} (hq : q.Prime) (hq3 : 3 < q) {z : R}
    (hdvd : (q : ℤ) ∣ z.norm) (hprim : ¬ ((q : ℤ) ∣ z.re ∧ (q : ℤ) ∣ z.im)) :
    ∃ (δ : ℕ) (w : R), δ ≤ 1 ∧ w.norm = (2 : ℤ) ^ δ * (q : ℤ) := by
  have hqp : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hqb : ¬ (q : ℤ) ∣ z.im := by
    intro hb
    have hre2 : (q : ℤ) ∣ z.re ^ 2 := by
      rw [norm_def'] at hdvd
      obtain ⟨c, hc⟩ := hdvd
      obtain ⟨d, hd⟩ := hb
      exact ⟨c - 6 * q * d ^ 2, by rw [hd] at hc; linarith⟩
    exact hprim ⟨hqp.dvd_of_dvd_pow hre2, hb⟩
  have hqodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with rfl | h
    · omega
    · exact h
  let A := Nat.sqrt (2 * q) + 1
  let B := Nat.sqrt (q / 2) + 1
  have hAB : q < A * B := by
    have hA : 2 * q + 1 ≤ A ^ 2 := by
      have h1 := Nat.lt_succ_sqrt' (2 * q)
      grind
    have hB : q + 1 ≤ 2 * B ^ 2 := by
      have h1 : q / 2 + 1 ≤ B ^ 2 := Nat.lt_succ_sqrt' (q / 2)
      omega
    have hmul : (2 * q + 1) * (q + 1) ≤ A ^ 2 * (2 * B ^ 2) := Nat.mul_le_mul hA hB
    have hsq : q ^ 2 < (A * B) ^ 2 := by nlinarith
    by_contra hle
    have hle2 := Nat.mul_le_mul (not_lt.mp hle) (not_lt.mp hle)
    grind
  have : NeZero q := ⟨by omega⟩
  let f : Fin A × Fin B → ZMod q :=
    fun p => (p.1.1 : ZMod q) * (z.im : ZMod q) - (p.2.1 : ZMod q) * (z.re : ZMod q)
  have hcard : Fintype.card (ZMod q) < Fintype.card (Fin A × Fin B) := by aesop
  obtain ⟨x, y, hxy, hfxy⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  let u : ℤ := (x.1.1 : ℤ) - (y.1.1 : ℤ)
  let v : ℤ := (x.2.1 : ℤ) - (y.2.1 : ℤ)
  have huv_ne : u ≠ 0 ∨ v ≠ 0 := by
    by_contra h0
    have h0' : u = 0 ∧ v = 0 := by omega
    apply hxy
    ext
    · dsimp [u] at h0'; omega
    · dsimp [v] at h0'; omega
  have hu_bound : u ^ 2 ≤ 2 * (q : ℤ) := by
    have hx1 : x.1.1 ≤ Nat.sqrt (2 * q) := Nat.lt_succ_iff.mp x.1.2
    have hy1 : y.1.1 ≤ Nat.sqrt (2 * q) := Nat.lt_succ_iff.mp y.1.2
    have hs : (Nat.sqrt (2 * q)) ^ 2 ≤ 2 * q := Nat.sqrt_le' (2 * q)
    nlinarith
  have hv_bound : 2 * v ^ 2 ≤ (q : ℤ) - 1 := by
    have hs : (Nat.sqrt (q / 2)) ^ 2 ≤ q / 2 := Nat.sqrt_le' (q / 2)
    have h1 : -(Nat.sqrt (q / 2) : ℤ) ≤ v := by dsimp [v]; omega
    have h2 : v ≤ (Nat.sqrt (q / 2) : ℤ) := by dsimp [v]; omega
    have hsq : v ^ 2 ≤ (Nat.sqrt (q / 2) : ℤ) ^ 2 := by nlinarith
    have hs' : 2 * ((Nat.sqrt (q / 2) : ℤ) ^ 2) ≤ (q : ℤ) - 1 := by
      have hnat : 2 * (Nat.sqrt (q / 2)) ^ 2 ≤ q - 1 := by omega
      zify [show 1 ≤ q by omega] at hnat
      omega
    omega
  have hpos : 0 < u ^ 2 + 6 * v ^ 2 := by
    rcases huv_ne with hu | hv
    · positivity
    · positivity
  have hcong : (q : ℤ) ∣ u * z.im - v * z.re := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hsub : f x - f y = 0 := sub_eq_zero.mpr hfxy
    dsimp [f, u, v] at hsub ⊢
    push_cast
    grind
  have hdvd_mul : (q : ℤ) ∣ z.im ^ 2 * (u ^ 2 + 6 * v ^ 2) := by
    have hid : z.im ^ 2 * (u ^ 2 + 6 * v ^ 2) =
        (u * z.im - v * z.re) * (u * z.im + v * z.re) + v ^ 2 * z.norm := by
      rw [norm_def']; ring
    rw [hid]
    exact dvd_add (hcong.mul_right _) (hdvd.mul_left _)
  have hdvd_uv : (q : ℤ) ∣ u ^ 2 + 6 * v ^ 2 := by
    rcases hqp.dvd_or_dvd hdvd_mul with h1 | h2
    · exact absurd (hqp.dvd_of_dvd_pow h1) hqb
    · exact h2
  obtain ⟨m, hm⟩ := hdvd_uv
  have hm1 : 1 ≤ m := by nlinarith
  have hm4 : m ≤ 4 := by nlinarith
  interval_cases m
  · exact ⟨0, ⟨u, v⟩, by omega, by rw [norm_def']; linarith⟩
  · exact ⟨1, ⟨u, v⟩, by omega, by rw [norm_def']; linarith⟩
  · have h3u2 : (3 : ℤ) ∣ u ^ 2 := ⟨(q : ℤ) - 2 * v ^ 2, by linarith⟩
    have h3p : Prime (3 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_three
    obtain ⟨u', hu'⟩ := h3p.dvd_of_dvd_pow h3u2
    rw [hu'] at hm
    refine ⟨1, ⟨2 * v, u'⟩, by omega, ?_⟩
    rw [norm_def']; linarith
  · have h2u2 : (2 : ℤ) ∣ u ^ 2 := ⟨2 * (q : ℤ) - 3 * v ^ 2, by linarith⟩
    obtain ⟨u', hu'⟩ := Int.prime_two.dvd_of_dvd_pow h2u2
    rw [hu'] at hm
    have h2v : (2 : ℤ) ∣ v := by grind [Int.prime_two.dvd_of_dvd_pow]
    obtain ⟨v', hv'⟩ := h2v
    rw [hv'] at hm
    refine ⟨0, ⟨u', v'⟩, by omega, ?_⟩
    rw [norm_def']; nlinarith

/-- One step of `q`-division in `Zsqrtd (-6)`: either `q` divides both coords of `z * w` or `z * star w`. -/
-- adapted from `dvd_mul_or_mul_star` in oeis-a093328.R1.H2.R1.H2.R1.H2.lean
lemma dvd_mul_or_mul_star {q : ℕ} (hq : q.Prime) {z w : R}
    (hz : (q : ℤ) ∣ z.norm) (hw : (q : ℤ) ∣ w.norm) :
    (∃ z₁ : R, z * w = (q : R) * z₁) ∨ (∃ z₁ : R, z * star w = (q : R) * z₁) := by
  have hqp : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have him_prod : (q : ℤ) ∣ (z * w).im * (z * star w).im := by
    have hid : (z * w).im * (z * star w).im = z.im ^ 2 * w.norm - w.im ^ 2 * z.norm := by
      simp [norm_def', star]; ring
    rw [hid]
    exact dvd_sub (hw.mul_left _) (hz.mul_left _)
  have coord_of_im : ∀ u : R, (q : ℤ) ^ 2 ∣ u.norm → (q : ℤ) ∣ u.im → ∃ z₁ : R, u = (q : R) * z₁ := by
    intro u hun huim
    obtain ⟨b, hb⟩ := huim
    have hre2 : (q : ℤ) ^ 2 ∣ u.re ^ 2 := by
      rw [norm_def', hb] at hun
      obtain ⟨c, hc⟩ := hun
      exact ⟨c - 6 * b ^ 2, by linarith⟩
    have hre : (q : ℤ) ∣ u.re := hqp.dvd_of_dvd_pow ((dvd_pow_self (q : ℤ) (by decide : 2 ≠ 0)).trans hre2)
    obtain ⟨a, ha⟩ := hre
    refine ⟨⟨a, b⟩, ?_⟩
    rw [smul_nat_eq]; ext <;> simp [ha, hb]
  rcases hqp.dvd_or_dvd him_prod with h1 | h2
  · left
    refine coord_of_im (z * w) ?_ h1
    rw [Zsqrtd.norm_mul, sq]
    exact mul_dvd_mul hz hw
  · right
    refine coord_of_im (z * star w) ?_ h2
    rw [Zsqrtd.norm_mul, star_norm', sq]
    exact mul_dvd_mul hz hw

/-- Peeling `q ^ m` from `z` using `w` of norm `2 ^ δ * q`. -/
-- adapted from `peel_prime_pow` in oeis-a093328.R1.H2.R1.H2.R1.H2.lean
lemma peel_prime_pow {q : ℕ} (hq : q.Prime) (hq3 : 3 < q) {δ : ℕ} {w0 : R}
    (hw0 : w0.norm = (2 : ℤ) ^ δ * (q : ℤ)) :
    ∀ (m : ℕ) {z : R}, 1 ≤ m → (q : ℤ) ^ m ∣ z.norm → ¬ ((q : ℤ) ∣ z.re ∧ (q : ℤ) ∣ z.im) →
    ∃ (u z' : R), u.norm = (2 : ℤ) ^ δ * (q : ℤ) ∧
      (2 : R) ^ (m * δ) * z = z' * u ^ m ∧
      z'.norm * (q : ℤ) ^ m = (2 : ℤ) ^ (m * δ) * z.norm ∧
      ¬ ((q : ℤ) ∣ z'.re ∧ (q : ℤ) ∣ z'.im) := by
  have hq2_cop : IsCoprime (q : ℤ) 2 := by
    have hc : Nat.Coprime q 2 := hq.coprime_iff_not_dvd.mpr fun h => by
      have := Nat.le_of_dvd (by decide) h; omega
    exact hc.cast
  have step_cancel : ∀ (u z z₁ : R), u.norm = (2 : ℤ) ^ δ * (q : ℤ) →
      z * star u = (q : R) * z₁ → (2 : R) ^ δ * z = z₁ * u := by
    intro u z z₁ hun hzu
    have hmul : (z * star u) * u = ((q : R) * z₁) * u := congrArg (· * u) hzu
    have hsu : star u * u = (2 : R) ^ δ * (q : R) := by
      have h1 := mul_star_self (star u)
      rw [star_star, star_norm', hun] at h1
      rw [h1, pow_two_R, ← Int.cast_natCast q]
      ext <;> simp
    have hlhs : (z * star u) * u = (q : R) * ((2 : R) ^ δ * z) := by grind
    have hrhs : ((q : R) * z₁) * u = (q : R) * (z₁ * u) := mul_assoc _ _ _
    rw [hlhs, hrhs] at hmul
    have hq_ne : (q : ℤ) ≠ 0 := by positivity
    ext
    · simp_all [smul_nat_eq]
    · simp_all [smul_nat_eq]
  intro m z hm1 hqm hprim
  have hz1 : (q : ℤ) ∣ z.norm := (dvd_pow_self (q : ℤ) (by omega : m ≠ 0)).trans hqm
  have hw0_dvd : (q : ℤ) ∣ w0.norm := ⟨(2 : ℤ) ^ δ, by rw [hw0]; ring⟩
  have first_choice : ∃ (u z₁ : R), u.norm = (2 : ℤ) ^ δ * (q : ℤ) ∧
      (2 : R) ^ δ * z = z₁ * u := by
    rcases dvd_mul_or_mul_star hq hz1 hw0_dvd with ⟨z₁, h1⟩ | ⟨z₁, h2⟩
    · refine ⟨star w0, z₁, by rw [star_norm', hw0], ?_⟩
      exact step_cancel (star w0) z z₁ (by rw [star_norm', hw0]) (by simpa using h1)
    · grind
  obtain ⟨u, z₁, hu_norm, hz₁_eq⟩ := first_choice
  have hu_dvd : (q : ℤ) ∣ u.norm := ⟨(2 : ℤ) ^ δ, by rw [hu_norm]; ring⟩
  have chain : ∀ k : ℕ, 1 ≤ k → k ≤ m →
      ∃ z_k : R, (2 : R) ^ (k * δ) * z = z_k * u ^ k ∧
        z_k.norm * (q : ℤ) ^ k = (2 : ℤ) ^ (k * δ) * z.norm := by
    intro k hk1 hkm
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        refine ⟨z₁, by simpa using hz₁_eq, ?_⟩
        have hn := congrArg Zsqrtd.norm hz₁_eq
        rw [Zsqrtd.norm_mul, Zsqrtd.norm_mul, hu_norm, norm_pow_two_R] at hn
        have hpos2 : (2 : ℤ) ^ δ ≠ 0 := by positivity
        apply mul_left_cancel₀ hpos2
        have h22 : (2 : ℤ) ^ (2 * δ) = (2 : ℤ) ^ δ * (2 : ℤ) ^ δ := by rw [two_mul, pow_add]
        rw [h22] at hn
        rw [Nat.zero_add, one_mul, pow_one]
        linarith
      · obtain ⟨zk, hzk_eq, hzk_norm⟩ := ih (by omega) (by omega)
        have hq_zk : (q : ℤ) ∣ zk.norm := by
          obtain ⟨c, hc⟩ := hqm
          have hpow_split : (q : ℤ) ^ m = (q : ℤ) ^ k * ((q : ℤ) * (q : ℤ) ^ (m - k - 1)) := by
            rw [← pow_succ', ← pow_add]
            congr 1; omega
          have hmul_eq : zk.norm * (q : ℤ) ^ k = ((2 : ℤ) ^ (k * δ) * c * (q : ℤ) * (q : ℤ) ^ (m - k - 1)) * (q : ℤ) ^ k := by grind
          have hqk_ne : (q : ℤ) ^ k ≠ 0 := by positivity
          have hzk_val := mul_right_cancel₀ hqk_ne hmul_eq
          exact ⟨(2 : ℤ) ^ (k * δ) * c * (q : ℤ) ^ (m - k - 1), by linarith⟩
        rcases dvd_mul_or_mul_star hq hq_zk hu_dvd with ⟨w_bad, hbad⟩ | ⟨zk1, hgood⟩
        · exfalso
          have hpow_u : u ^ k = u * u ^ (k - 1) := by
            conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
          have hdiv_z : (2 : R) ^ (k * δ) * z = (q : R) * (w_bad * u ^ (k - 1)) := by grind
          have hre_div : (q : ℤ) ∣ (2 : ℤ) ^ (k * δ) * z.re := by
            have h1 := congrArg Zsqrtd.re hdiv_z
            rw [smul_pow_two_R, smul_nat_eq] at h1
            exact ⟨(w_bad * u ^ (k - 1)).re, h1⟩
          have him_div : (q : ℤ) ∣ (2 : ℤ) ^ (k * δ) * z.im := by
            have h1 := congrArg Zsqrtd.im hdiv_z
            rw [smul_pow_two_R, smul_nat_eq] at h1
            exact ⟨(w_bad * u ^ (k - 1)).im, h1⟩
          have hcop_pow : IsCoprime (q : ℤ) ((2 : ℤ) ^ (k * δ)) := hq2_cop.pow_right
          exact hprim ⟨hcop_pow.dvd_of_dvd_mul_left hre_div, hcop_pow.dvd_of_dvd_mul_left him_div⟩
        · have hstep := step_cancel u zk zk1 hu_norm hgood
          refine ⟨zk1, ?_, ?_⟩
          · calc (2 : R) ^ ((k + 1) * δ) * z
                = (2 : R) ^ δ * ((2 : R) ^ (k * δ) * z) := by rw [add_mul, one_mul, pow_add]; ring
              _ = ((2 : R) ^ δ * zk) * u ^ k := by rw [hzk_eq]; ring
              _ = (zk1 * u) * u ^ k := by rw [hstep]
              _ = zk1 * u ^ (k + 1) := by grind
          · have hn := congrArg Zsqrtd.norm hstep
            rw [Zsqrtd.norm_mul, Zsqrtd.norm_mul, hu_norm, norm_pow_two_R] at hn
            have h22 : (2 : ℤ) ^ (2 * δ) = (2 : ℤ) ^ δ * (2 : ℤ) ^ δ := by rw [two_mul, pow_add]
            rw [h22] at hn
            have hpos2 : (2 : ℤ) ^ δ ≠ 0 := by positivity
            have hn' : zk1.norm * (q : ℤ) = (2 : ℤ) ^ δ * zk.norm := by
              apply mul_left_cancel₀ hpos2; linarith
            calc zk1.norm * (q : ℤ) ^ (k + 1)
                = (zk1.norm * (q : ℤ)) * (q : ℤ) ^ k := by grind
              _ = (2 : ℤ) ^ δ * (zk.norm * (q : ℤ) ^ k) := by rw [hn']; ring
              _ = (2 : ℤ) ^ δ * ((2 : ℤ) ^ (k * δ) * z.norm) := by rw [hzk_norm]
              _ = (2 : ℤ) ^ ((k + 1) * δ) * z.norm := by rw [add_mul, one_mul, pow_add]; ring
  obtain ⟨zm, hzm_eq, hzm_norm⟩ := chain m hm1 le_rfl
  refine ⟨u, zm, hu_norm, hzm_eq, hzm_norm, ?_⟩
  rintro ⟨hqre, hqim⟩
  obtain ⟨a, ha⟩ := hqre
  obtain ⟨b, hb⟩ := hqim
  have hzm_q : zm = (q : R) * ⟨a, b⟩ := by aesop
  have hdiv_z : (2 : R) ^ (m * δ) * z = (q : R) * (⟨a, b⟩ * u ^ m) := by grind
  have hcop_pow : IsCoprime (q : ℤ) ((2 : ℤ) ^ (m * δ)) := hq2_cop.pow_right
  have hre_div : (q : ℤ) ∣ (2 : ℤ) ^ (m * δ) * z.re := by
    have h1 := congrArg Zsqrtd.re hdiv_z
    rw [smul_pow_two_R, smul_nat_eq] at h1
    exact ⟨(⟨a, b⟩ * u ^ m).re, h1⟩
  have him_div : (q : ℤ) ∣ (2 : ℤ) ^ (m * δ) * z.im := by
    have h1 := congrArg Zsqrtd.im hdiv_z
    rw [smul_pow_two_R, smul_nat_eq] at h1
    exact ⟨(⟨a, b⟩ * u ^ m).im, h1⟩
  exact hprim ⟨hcop_pow.dvd_of_dvd_mul_left hre_div, hcop_pow.dvd_of_dvd_mul_left him_div⟩

/-- Full power descent in `Zsqrtd (-6)`: if `z.norm = 2 ^ t * k ^ p` with `gcd(k, 6) = 1`
and no prime `> 3` dividing both coordinates of `z`, then `2 ^ s * z = w ^ p`. -/
-- adapted from `pow_descent` in oeis-a093328.R1.H2.R1.H2.R1.H2.lean
lemma pow_descent {p : ℕ} (hp_odd : Odd p) (hp_pos : 1 ≤ p) :
    ∀ (k : ℕ), Nat.Coprime k 6 →
    ∀ (t : ℕ) (z : R), z.norm = (2 : ℤ) ^ t * (k : ℤ) ^ p →
    (∀ r : ℕ, r.Prime → 3 < r → ¬ ((r : ℤ) ∣ z.re ∧ (r : ℤ) ∣ z.im)) →
    ∃ (s : ℕ) (w : R), (2 : R) ^ s * z = w ^ p := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk6 t z hzn hprim
    by_cases hk1 : k ≤ 1
    · have hk0 : k ≠ 0 := by
        rintro rfl
        simp at hk6
      have hkeq1 : k = 1 := by omega
      subst hkeq1
      simp only [Nat.cast_one, one_pow, mul_one] at hzn
      exact two_pow_descent hp_odd t z hzn
    · let q := k.minFac
      have hq : q.Prime := Nat.minFac_prime (by omega)
      have hqk : q ∣ k := Nat.minFac_dvd k
      have hq3 : 3 < q := by
        have hq2 : q ≠ 2 := fun h => by
          have : 2 ∣ Nat.gcd k 6 := Nat.dvd_gcd (h ▸ hqk) (by decide)
          omega
        have hq3' : q ≠ 3 := fun h => by
          have : 3 ∣ Nat.gcd k 6 := Nat.dvd_gcd (h ▸ hqk) (by decide)
          omega
        have := hq.two_le; omega
      let r := k.factorization q
      have hr_pos : 1 ≤ r := hq.dvd_iff_one_le_factorization (by omega) |>.mp hqk
      have hqr_dvd : q ^ r ∣ k := Nat.ordProj_dvd k q
      let k' := k / q ^ r
      have hk_split : k = q ^ r * k' := (Nat.mul_div_cancel' hqr_dvd).symm
      have hk'_lt : k' < k := Nat.div_lt_self (by omega) (one_lt_pow₀ (by omega) (by omega))
      have hk'_cop : Nat.Coprime k' 6 := by
        have hdvd_k : k' ∣ k := ⟨q ^ r, by rw [hk_split, mul_comm]⟩
        exact hk6.coprime_dvd_left hdvd_k
      have hq_zn : (q : ℤ) ^ (r * p) ∣ z.norm := by
        rw [hzn, hk_split]
        push_cast
        rw [mul_pow, ← pow_mul]
        exact ⟨(2 : ℤ) ^ t * (k' : ℤ) ^ p, by ring⟩
      obtain ⟨δ, w0, _, hw0⟩ := prime_norm_rep hq hq3
        ((dvd_pow_self (q : ℤ) (by positivity : r * p ≠ 0)).trans hq_zn) (hprim q hq hq3)
      obtain ⟨u, z', _, hz'_eq, hz'_norm_rel, hz'_qprim⟩ :=
        peel_prime_pow hq hq3 hw0 (r * p) (Nat.mul_pos hr_pos hp_pos) hq_zn (hprim q hq hq3)
      have hz'_norm : z'.norm = (2 : ℤ) ^ (t + r * p * δ) * (k' : ℤ) ^ p := by
        have h1 : z'.norm * (q : ℤ) ^ (r * p) =
            ((2 : ℤ) ^ (t + r * p * δ) * (k' : ℤ) ^ p) * (q : ℤ) ^ (r * p) := by
          rw [hz'_norm_rel, hzn, hk_split, pow_add]
          push_cast
          rw [mul_pow, ← pow_mul]
          ring
        exact mul_right_cancel₀ (by positivity : (q : ℤ) ^ (r * p) ≠ 0) h1
      have hz'_prim : ∀ ell : ℕ, ell.Prime → 3 < ell → ¬ ((ell : ℤ) ∣ z'.re ∧ (ell : ℤ) ∣ z'.im) := by
        intro ell hell hell3 ⟨hre, him⟩
        by_cases heq : ell = q
        · subst heq; exact hz'_qprim ⟨hre, him⟩
        · obtain ⟨a, ha⟩ := hre
          obtain ⟨b, hb⟩ := him
          have hz'_ell : z' = (ell : R) * ⟨a, b⟩ := by rw [smul_nat_eq]; ext <;> simp [ha, hb]
          have hdiv : (2 : R) ^ (r * p * δ) * z = (ell : R) * (⟨a, b⟩ * u ^ (r * p)) := by
            rw [hz'_eq, hz'_ell, mul_assoc]
          have hcop2 : IsCoprime (ell : ℤ) ((2 : ℤ) ^ (r * p * δ)) := by
            have hc : Nat.Coprime ell 2 := hell.coprime_iff_not_dvd.mpr fun h => by
              have := Nat.le_of_dvd (by decide) h; omega
            exact hc.cast.pow_right
          have hre_z : (ell : ℤ) ∣ (2 : ℤ) ^ (r * p * δ) * z.re := by
            have h1 := congrArg Zsqrtd.re hdiv
            rw [smul_pow_two_R, smul_nat_eq] at h1
            exact ⟨(⟨a, b⟩ * u ^ (r * p)).re, h1⟩
          have him_z : (ell : ℤ) ∣ (2 : ℤ) ^ (r * p * δ) * z.im := by
            have h1 := congrArg Zsqrtd.im hdiv
            rw [smul_pow_two_R, smul_nat_eq] at h1
            exact ⟨(⟨a, b⟩ * u ^ (r * p)).im, h1⟩
          exact hprim ell hell hell3
            ⟨hcop2.dvd_of_dvd_mul_left hre_z, hcop2.dvd_of_dvd_mul_left him_z⟩
      obtain ⟨s', w', ih_eq⟩ := ih k' hk'_lt hk'_cop (t + r * p * δ) z' hz'_norm hz'_prim
      refine ⟨s' + r * p * δ, w' * u ^ r, ?_⟩
      calc (2 : R) ^ (s' + r * p * δ) * z
          = (2 : R) ^ s' * ((2 : R) ^ (r * p * δ) * z) := by grind
        _ = ((2 : R) ^ s' * z') * u ^ (r * p) := by rw [hz'_eq]; ring
        _ = w' ^ p * (u ^ r) ^ p := by rw [ih_eq, pow_mul]
        _ = (w' * u ^ r) ^ p := (mul_pow w' (u ^ r) p).symm


-- adapted from `OMA.solution` in oeis-a093328.R1.H2.R1.H2.R1.H2.lean
lemma descent_form (n k p : ℕ) (h5 : 5 ≤ p) (hp4 : p % 4 = 1)
    (hk4 : k % 4 = 1) (heq : k ^ p = 2 * n ^ 2 + 3) :
    ∃ (s : ℕ) (x v : ℤ), 2 * s + 1 = p ∧ ¬ (3 : ℤ) ∣ x ∧
      (2 : R) ^ s * (⟨2 * (n : ℤ), 1⟩ : R) = (⟨2 * x, v⟩ : R) ^ p := by
  have hp_odd : Odd p := Nat.odd_iff.mpr (by omega)
  have hk_not3 : ¬ 3 ∣ k := by
    intro h3k
    obtain ⟨c, rfl⟩ := h3k
    have h9 : 9 ∣ (3 * c) ^ p := by
      have hp2 : 2 ≤ p := by omega
      have h1 : 3 ^ 2 ∣ 3 ^ p := Nat.pow_dvd_pow 3 hp2
      rw [mul_pow]
      grind
    rw [heq] at h9
    have hn3 : 3 ∣ n := by grind [Nat.prime_three.dvd_of_dvd_pow]
    obtain ⟨d, rfl⟩ := hn3
    grind
  have hk6 : Nat.Coprime k 6 := by
    rw [show 6 = 2 * 3 by rfl]
    refine Nat.Coprime.mul_right ?_ ?_
    · exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
    · exact (Nat.prime_three.coprime_iff_not_dvd.mpr hk_not3).symm
  let z : R := ⟨2 * (n : ℤ), 1⟩
  have hzn : z.norm = (2 : ℤ) ^ 1 * (k : ℤ) ^ p := by grind [norm_def']
  have hz_prim : ∀ r : ℕ, r.Prime → 3 < r → ¬ ((r : ℤ) ∣ z.re ∧ (r : ℤ) ∣ z.im) := by
    intro r _ hr3 ⟨_, him⟩
    dsimp [z] at him
    have : (r : ℤ) ≤ 1 := Int.le_of_dvd (by norm_num) him
    omega
  obtain ⟨s0, w0, hdesc0⟩ := pow_descent hp_odd (by omega) k hk6 1 z hzn hz_prim
  have strip2 : ∀ (s : ℕ) (w : R), (2 : R) ^ s * z = w ^ p →
      ∃ (s' : ℕ) (w' : R), (2 : R) ^ s' * z = w' ^ p ∧ ¬ ((2 : ℤ) ∣ w'.re ∧ (2 : ℤ) ∣ w'.im) := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro w hsw
      by_cases h2w : (2 : ℤ) ∣ w.re ∧ (2 : ℤ) ∣ w.im
      · obtain ⟨a, ha⟩ := h2w.1
        obtain ⟨b, hb⟩ := h2w.2
        let w' : R := ⟨a, b⟩
        have hw_eq : w = 2 * w' := by aesop
        have hn_eq := congrArg Zsqrtd.norm hsw
        rw [Zsqrtd.norm_mul, norm_pow_two_R, hzn, hw_eq, mul_pow,
          Zsqrtd.norm_mul, norm_pow', norm_pow'] at hn_eq
        have h2norm : (2 : R).norm = 4 := by decide
        rw [h2norm] at hn_eq
        have hdiv2 : (2 : ℤ) ^ (2 * p) ∣ (2 : ℤ) ^ (2 * s + 1) * (k : ℤ) ^ p := by
          refine ⟨w'.norm ^ p, ?_⟩
          have h4p : (4 : ℤ) ^ p = (2 : ℤ) ^ (2 * p) := by simp [pow_mul]
          calc (2 : ℤ) ^ (2 * s + 1) * (k : ℤ) ^ p
              = (2 : ℤ) ^ (2 * s) * ((2 : ℤ) ^ 1 * (k : ℤ) ^ p) := by rw [pow_add]; ring
            _ = (4 : ℤ) ^ p * w'.norm ^ p := hn_eq
            _ = (2 : ℤ) ^ (2 * p) * w'.norm ^ p := by rw [h4p]
        have hdiv_nat : 2 ^ (2 * p) ∣ 2 ^ (2 * s + 1) * k ^ p := Int.ofNat_dvd.mp (by push_cast; exact hdiv2)
        have hcop_k : Nat.Coprime (2 ^ (2 * p)) (k ^ p) :=
          ((Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬ 2 ∣ k)).pow_left _).pow_right _
        have hpow_le : 2 * p ≤ 2 * s + 1 :=
          (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp (hcop_k.dvd_of_dvd_mul_right hdiv_nat)
        have hps : p ≤ s := by omega
        have hcancel : (2 : R) ^ p * ((2 : R) ^ (s - p) * z) = (2 : R) ^ p * w' ^ p := by
          calc (2 : R) ^ p * ((2 : R) ^ (s - p) * z)
              = (2 : R) ^ s * z := by rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hps]
            _ = (2 * w') ^ p := by rw [← hw_eq, hsw]
            _ = (2 : R) ^ p * w' ^ p := mul_pow 2 w' p
        have h2p_ne : (2 : ℤ) ^ p ≠ 0 := by positivity
        have hsw' : (2 : R) ^ (s - p) * z = w' ^ p := by
          set lhs := (2 : R) ^ (s - p) * z
          ext
          · have h1 := congrArg Zsqrtd.re hcancel
            rw [smul_pow_two_R p lhs, smul_pow_two_R p (w' ^ p)] at h1
            exact mul_left_cancel₀ h2p_ne h1
          · have h1 := congrArg Zsqrtd.im hcancel
            rw [smul_pow_two_R p lhs, smul_pow_two_R p (w' ^ p)] at h1
            exact mul_left_cancel₀ h2p_ne h1
        exact ih (s - p) (by omega) w' hsw'
      · exact ⟨s, w, hsw, h2w⟩
  obtain ⟨s, w, hsw, hw_prim2⟩ := strip2 s0 w0 hdesc0
  have hnorm_sw := congrArg Zsqrtd.norm hsw
  rw [Zsqrtd.norm_mul, norm_pow_two_R, hzn, norm_pow'] at hnorm_sw
  have h2s_combine : (2 : ℤ) ^ (2 * s) * ((2 : ℤ) ^ 1 * (k : ℤ) ^ p) =
      (2 : ℤ) ^ (2 * s + 1) * (k : ℤ) ^ p := by rw [pow_add]; ring
  rw [h2s_combine] at hnorm_sw
  have h2_wn : (2 : ℤ) ∣ w.norm := by
    have h2_wp : (2 : ℤ) ∣ w.norm ^ p := ⟨(2 : ℤ) ^ (2 * s) * (k : ℤ) ^ p, by
      rw [← hnorm_sw, pow_succ]; ring⟩
    exact Int.prime_two.dvd_of_dvd_pow h2_wp
  have h2_wre : (2 : ℤ) ∣ w.re := by
    rw [norm_def'] at h2_wn
    have h2_sq : (2 : ℤ) ∣ w.re ^ 2 := by omega
    exact Int.prime_two.dvd_of_dvd_pow h2_sq
  obtain ⟨x, hx⟩ := h2_wre
  have hwn_half : w.norm = 2 * (2 * x ^ 2 + 3 * w.im ^ 2) := by
    rw [norm_def', hx]; ring
  have hodd_half : (2 * x ^ 2 + 3 * w.im ^ 2) % 2 = 1 := by
    have : w.im % 2 = 1 ∨ w.im % 2 = -1 := by omega
    have hsq : w.im ^ 2 % 2 = 1 := by
      rw [sq, Int.mul_emod]
      grind
    omega
  let K' : ℕ := (2 * x ^ 2 + 3 * w.im ^ 2).toNat
  have hK'_eq : (K' : ℤ) = 2 * x ^ 2 + 3 * w.im ^ 2 := Int.toNat_of_nonneg (by positivity)
  have hnat_eq : 2 ^ (2 * s + 1) * k ^ p = 2 ^ p * K' ^ p := by
    apply Int.ofNat.inj
    calc (2 : ℤ) ^ (2 * s + 1) * (k : ℤ) ^ p
        = w.norm ^ p := hnorm_sw
      _ = (2 * (K' : ℤ)) ^ p := by grind
      _ = (2 : ℤ) ^ p * (K' : ℤ) ^ p := mul_pow _ _ _
  have h2s1_eq_p : 2 * s + 1 = p := by
    have hcop1 : Nat.Coprime (2 ^ (2 * s + 1)) (K' ^ p) := by
      have hK'_odd : ¬ 2 ∣ K' := fun h => by
        omega
      exact ((Nat.prime_two.coprime_iff_not_dvd.mpr hK'_odd).pow_left _).pow_right _
    have hcop2 : Nat.Coprime (2 ^ p) (k ^ p) :=
      ((Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬ 2 ∣ k)).pow_left _).pow_right _
    have hd1 : 2 ^ (2 * s + 1) ∣ 2 ^ p := hcop1.dvd_of_dvd_mul_right ⟨k ^ p, hnat_eq.symm⟩
    have hd2 : 2 ^ p ∣ 2 ^ (2 * s + 1) := hcop2.dvd_of_dvd_mul_right ⟨K' ^ p, hnat_eq⟩
    exact le_antisymm ((Nat.pow_dvd_pow_iff_le_right (by decide)).mp hd1)
      ((Nat.pow_dvd_pow_iff_le_right (by decide)).mp hd2)
  have hKp_eq : K' ^ p = k ^ p :=
    mul_left_cancel₀ (by positivity : 2 ^ p ≠ 0) (by rw [← hnat_eq, h2s1_eq_p])
  have hK_eq_k : K' = k := by
    rcases lt_trichotomy K' k with hlt | rfl | hgt
    · exact absurd hKp_eq (ne_of_lt (Nat.pow_lt_pow_left hlt (by omega)))
    · rfl
    · exact absurd hKp_eq (ne_of_gt (Nat.pow_lt_pow_left hgt (by omega)))
  have hx3 : ¬ (3 : ℤ) ∣ x := by
    intro ⟨y, hy⟩
    apply hk_not3
    apply Int.ofNat_dvd.mp
    refine ⟨6 * y ^ 2 + w.im ^ 2, ?_⟩
    grind
  have hw : w = ⟨2 * x, w.im⟩ := by ext <;> simp [hx]
  refine ⟨s, x, w.im, h2s1_eq_p, hx3, ?_⟩
  change (2 : R) ^ s * z = _
  rw [← hw]
  exact hsw

lemma im_dvd_im_pow (z : R) (r : ℕ) : z.im ∣ (z ^ r).im := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, Zsqrtd.im_mul]
    exact dvd_add (dvd_mul_left _ _) (ih.mul_right _)

/-- Modulo a divisor of the square of the imaginary part times six, the
imaginary part of the power grows linearly if the real part is one. -/
lemma pow_coords {z : R} {M : ℤ} (ha : z.re ≡ 1 [ZMOD M])
    (hb : M ∣ 6 * z.im ^ 2) (r : ℕ) :
    (z ^ r).re ≡ 1 [ZMOD M] ∧ (z ^ r).im ≡ (r : ℤ) * z.im [ZMOD M] := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hcross : (-6 : ℤ) * (z ^ r).im * z.im ≡ 0 [ZMOD M] := by
      obtain ⟨c, hc⟩ := im_dvd_im_pow z r
      apply Int.modEq_zero_iff_dvd.mpr
      rw [hc, show -6 * (z.im * c) * z.im = (6 * z.im ^ 2) * (-c) by ring]
      exact hb.mul_right _
    rw [pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul]
    constructor
    · simpa using (ih.1.mul ha).add hcross
    · push_cast
      convert (ih.1.mul_right z.im).add (ih.2.mul ha) using 1
      ring

/-- Cubing increases the exact power of three in the imaginary coefficient by one. -/
lemma cube_coords (z : R) (ha : z.re % 3 = 1) (hb : ¬ (3 : ℤ) ∣ z.im) (j : ℕ) :
    ∃ c d : ℤ, ¬ (3 : ℤ) ∣ d ∧
      z ^ (3 ^ j : ℕ) = ⟨1 + 3 * (3 : ℤ) ^ j * c, (3 : ℤ) ^ j * d⟩ := by
  induction j with
  | zero =>
    refine ⟨z.re / 3, z.im, hb, ?_⟩
    rw [pow_zero, pow_one, pow_zero]
    ext
    · grind
    · simp
  | succ j ih =>
    obtain ⟨c, d, hd, he⟩ := ih
    let T : ℤ := 3 ^ j
    let a : ℤ := 1 + 3 * T * c
    let b : ℤ := T * d
    have ha3 : a ≡ 1 [ZMOD 3] := by grind [Int.modEq_iff_dvd.mpr]
    have hunit : ¬ (3 : ℤ) ∣ a ^ 2 - 2 * b ^ 2 := by
      have hb3 : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
      intro h
      have hm := (ha3.pow 2).sub ((Int.mod_modEq b 3).symm.pow 2 |>.mul_left 2)
      have h0 := (Int.modEq_zero_iff_dvd.mpr h).symm.trans hm
      rcases hb3 with hbr | hbr | hbr <;>
        rw [hbr, Int.ModEq] at h0 <;> norm_num at h0
    refine ⟨c * (1 + 3 * T * c + 3 * T ^ 2 * c ^ 2) - 2 * a * T * d ^ 2,
      d * (a ^ 2 - 2 * b ^ 2), ?_, ?_⟩
    · exact fun h => (Int.prime_three.dvd_mul.mp h).elim hd hunit
    · rw [pow_succ (3 : ℕ), pow_mul, he, pow_succ (3 : ℤ)]
      change (⟨a, b⟩ : R) ^ 3 = ⟨_, _⟩
      ext <;> simp only [pow_succ, pow_zero, one_mul, Zsqrtd.re_mul, Zsqrtd.im_mul] <;>
        dsimp [a, b, T] <;> ring

/-- For a positive exponent, the imaginary coefficient after multiplication
by `2x + √(-6)` differs from one modulo a power of three. -/
lemma im_mul_pow_ne_one (x : ℤ) (hx : ¬ (3 : ℤ) ∣ x) (z : R)
    (ha : z.re % 3 = 1) (hb : ¬ (3 : ℤ) ∣ z.im) (r : ℕ) (hr : 0 < r) :
    ((⟨2 * x, 1⟩ : R) * z ^ r).im ≠ 1 := by
  let j := padicValNat 3 r
  obtain ⟨e, he⟩ : 3 ^ j ∣ r := pow_padicValNat_dvd
  have he3 : ¬ (3 : ℤ) ∣ (e : ℤ) := by
    intro hd
    obtain ⟨f, hf⟩ := Int.ofNat_dvd.mp hd
    have hdiv : 3 ^ (j + 1) ∣ r := ⟨f, by rw [he, hf, pow_succ]; ring⟩
    have hle := (padicValNat_dvd_iff_le (p := 3) hr.ne').mp hdiv
    omega
  obtain ⟨c, d, hd, hzd⟩ := cube_coords z ha hb j
  let T : ℤ := 3 ^ j
  let u : R := ⟨1 + 3 * T * c, T * d⟩
  have hu : z ^ (3 ^ j : ℕ) = u := hzd
  have hure : u.re ≡ 1 [ZMOD 3 * T] :=
    Int.modEq_iff_dvd.mpr ⟨-c, by dsimp [u]; ring⟩
  have huim : 3 * T ∣ 6 * u.im ^ 2 :=
    ⟨2 * T * d ^ 2, by dsimp [u]; ring⟩
  obtain ⟨hre, him⟩ := pow_coords hure huim e
  intro h
  rw [he, pow_mul, hu, Zsqrtd.im_mul] at h
  have hm := (him.mul_left (2 * x)).add (hre.mul_left 1)
  change 2 * x * (u ^ e).im + 1 * (u ^ e).re ≡ _ [ZMOD 3 * T] at hm
  change 2 * x * (u ^ e).im + 1 * (u ^ e).re = 1 at h
  rw [h] at hm
  have hdiv : 3 * T ∣ T * (2 * x * (e : ℤ) * d) := by
    obtain ⟨g, hg⟩ := hm.dvd
    refine ⟨g, ?_⟩
    grind
  have hbad : (3 : ℤ) ∣ 2 * x * (e : ℤ) * d :=
    Int.dvd_of_mul_dvd_mul_left (show T ≠ 0 by dsimp [T]; positivity) (by
      simpa only [mul_comm 3 T] using hdiv)
  rcases Int.prime_three.dvd_mul.mp hbad with hbad | hbad
  · rcases Int.prime_three.dvd_mul.mp hbad with hbad | hbad
    · omega
    · exact he3 hbad
  · exact hd hbad

lemma normalize_power (n p s : ℕ) (x v : ℤ) (hp : 2 * s + 1 = p)
    (h : (2 : R) ^ s * (⟨2 * (n : ℤ), 1⟩ : R) = (⟨2 * x, v⟩ : R) ^ p) :
    (⟨2 * x, v⟩ : R) * (⟨2 * x ^ 2 - 3 * v ^ 2, 2 * x * v⟩ : R) ^ s =
      ⟨2 * (n : ℤ), 1⟩ := by
  let w : R := ⟨2 * x, v⟩
  let z : R := ⟨2 * x ^ 2 - 3 * v ^ 2, 2 * x * v⟩
  have hw : w ^ 2 = 2 * z := by
    rw [pow_two]
    ext <;> simp [w, z] <;> ring
  change (2 : R) ^ s * _ = w ^ p at h
  rw [← hp, pow_succ, pow_mul, hw, mul_pow] at h
  have hc : (2 : R) ^ s * (w * z ^ s) = (2 : R) ^ s * ⟨2 * (n : ℤ), 1⟩ := by grind
  ext
  · have hr := congrArg Zsqrtd.re hc
    rw [smul_pow_two_R, smul_pow_two_R] at hr
    exact mul_left_cancel₀ (by positivity : (2 : ℤ) ^ s ≠ 0) hr
  · have hi := congrArg Zsqrtd.im hc
    rw [smul_pow_two_R, smul_pow_two_R] at hi
    exact mul_left_cancel₀ (by positivity : (2 : ℤ) ^ s ≠ 0) hi

lemma normalized_im_ne_one (x v : ℤ) (hx : ¬ (3 : ℤ) ∣ x)
    (r : ℕ) (hr : 0 < r) :
    ((⟨2 * x, v⟩ : R) * ((⟨2 * x ^ 2 - 3 * v ^ 2, 2 * x * v⟩ : R) ^ 2) ^ r).im ≠ 1 := by
  let w : R := ⟨2 * x, v⟩
  let y : R := ⟨2 * x ^ 2 - 3 * v ^ 2, 2 * x * v⟩
  let z := y ^ 2
  have hzre : z.re = (2 * x ^ 2 - 3 * v ^ 2) ^ 2 - 6 * (2 * x * v) ^ 2 := by
    rw [show z = y * y by exact pow_two y]
    simp only [Zsqrtd.re_mul]
    ring
  have hzim : z.im = 4 * x * v * (2 * x ^ 2 - 3 * v ^ 2) := by
    rw [show z = y * y by exact pow_two y]
    simp only [Zsqrtd.im_mul]
    ring
  change (w * z ^ r).im ≠ 1
  intro h
  have hv : v ∣ 1 := by
    rw [← h, Zsqrtd.im_mul]
    have hvz : v ∣ z.im := ⟨4 * x * (2 * x ^ 2 - 3 * v ^ 2), by rw [hzim]; ring⟩
    exact dvd_add ((hvz.trans (im_dvd_im_pow z r)).mul_left _) (dvd_mul_right _ _)
  have hvunit : v = 1 ∨ v = -1 := Int.isUnit_iff.mp (isUnit_of_dvd_one hv)
  have hmod4 : z.re ≡ 1 [ZMOD 4] := by grind [Int.modEq_iff_dvd.mpr]
  have hz4 : z.im ≡ 0 [ZMOD 4] :=
    Int.modEq_zero_iff_dvd.mpr ⟨x * v * (2 * x ^ 2 - 3 * v ^ 2), by rw [hzim]; ring⟩
  have hz4' : (4 : ℤ) ∣ 6 * z.im ^ 2 :=
    (Int.modEq_zero_iff_dvd.mp hz4).trans ⟨6 * z.im, by ring⟩
  obtain ⟨hre4, him4⟩ := pow_coords hmod4 hz4' r
  have him4' : (z ^ r).im ≡ 0 [ZMOD 4] := him4.trans (by simpa using hz4.mul_left (r : ℤ))
  have hm := (him4'.mul_left w.re).add (hre4.mul_left w.im)
  rw [Zsqrtd.im_mul] at h
  rw [h] at hm
  have hv4 : (1 : ℤ) ≡ v [ZMOD 4] := by simpa [w] using hm
  have hv1 : v = 1 := hvunit.resolve_right (by
    intro hvn
    rw [hvn] at hv4
    norm_num [Int.ModEq] at hv4)
  have hx3 : x % 3 = 1 ∨ x % 3 = 2 := by omega
  have hre3 : z.re % 3 = 1 := by
    have hc := Int.mod_modEq x 3
    have hsq : x ^ 2 ≡ 1 [ZMOD 3] := by
      have hm := hc.symm.pow 2
      rcases hx3 with hh | hh <;> rw [hh] at hm
      · simpa using hm
      · exact hm.trans (by decide)
    have ha : 2 * x ^ 2 - 3 * v ^ 2 ≡ 2 [ZMOD 3] := by
      simpa only [zero_mul, sub_zero, mul_one] using (hsq.mul_left 2).sub
        ((Int.modulus_modEq_zero (n := (3 : ℤ))).mul_right (v ^ 2))
    have hm := (ha.pow 2).sub ((Int.modEq_zero_iff_dvd.mpr
      (show (3 : ℤ) ∣ 6 from by norm_num)).mul_right ((2 * x * v) ^ 2))
    rw [hzre]
    have hm' : (2 * x ^ 2 - 3 * v ^ 2) ^ 2 - 6 * (2 * x * v) ^ 2 ≡ 2 ^ 2 [ZMOD 3] := by grind
    exact (hm'.trans (by decide : (2 : ℤ) ^ 2 ≡ 1 [ZMOD 3])).eq
  have him3 : ¬ (3 : ℤ) ∣ z.im := by
    rw [hzim, hv1, mul_one, one_pow]
    intro hd
    rcases Int.prime_three.dvd_mul.mp hd with h0 | h0
    · omega
    · have h2 : (3 : ℤ) ∣ 2 * x ^ 2 := by omega
      exact (Int.prime_three.dvd_mul.mp h2).elim (by norm_num)
        (fun h3 => hx (Int.prime_three.dvd_of_dvd_pow h3))
  apply im_mul_pow_ne_one x hx z hre3 him3 r hr
  simpa only [w, hv1, Zsqrtd.im_mul] using h

end OMA.P_oeis_a093328_H1

theorem OMA.solution : OMA.R_oeis_a093328_R1_H2_R1.H1 := by
  open OMA.P_oeis_a093328_H1 in
  intro n k p _ hp5 hp4 hk4 h
  obtain ⟨s, x, v, hs, hx, hpow⟩ := descent_form n k p hp5 hp4 hk4 h
  have hnorm := normalize_power n p s x v hs hpow
  obtain ⟨r, hr⟩ : ∃ r : ℕ, s = 2 * r := ⟨s / 2, by omega⟩
  have hrpos : 0 < r := by omega
  rw [hr, pow_mul] at hnorm
  exact normalized_im_ne_one x v hx r hrpos (congrArg Zsqrtd.im hnorm)
