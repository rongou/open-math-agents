import OMAReductions.R_oeis_a093328_R1_H2_R1_H2_R1

/-!
# Proof of `oeis-a093328.R1.H2.R1.H2.R1.H2`: `k ^ p ≠ 2 * n ^ 2 + 3` for `k ≡ 3 (mod 8)`, `p ≡ ±1 (mod 8)`

Unconditionally resolves `k ^ p ≠ 2 * n ^ 2 + 3` for all prime exponents `p ≥ 5` with
`p ≡ ±1 (mod 8)` and `k ≡ 3 (mod 8)` via quadratic descent in `ℤ[√-6]` (`Zsqrtd (-6)`)
followed by a 2-adic valuation contradiction:

1. Multiplying `k ^ p = 2 * n ^ 2 + 3` by `2` gives `(2 * n) ^ 2 + 6 = 2 * k ^ p`, i.e.,
   `N(2 * n + √-6) = 2 * k ^ p` in `Zsqrtd (-6)` with `gcd(k, 6) = 1`.
2. For every prime `q > 3` dividing `a ^ 2 + 6 * b ^ 2` with `¬ (q ∣ a ∧ q ∣ b)`, a
   pigeonhole box of size `(⌊√(2q)⌋ + 1) * (⌊√(q/2)⌋ + 1) > q` yields `w ∈ Zsqrtd (-6)`
   with `N(w) = 2 ^ δ * q` (`δ ∈ {0, 1}`).
3. Peeling prime powers `q ^ (r * p)` one prime factor of `k` at a time gives
   `2 ^ s * (2 * n + √-6) = w ^ p` in `Zsqrtd (-6)`.
4. Stripping common factors of `2` from `w` and comparing `2`-adic valuations of norms
   forces `s = (p - 1) / 2 = m` and `w = ⟨4 * y, v⟩` with `Odd v` and `2 * (2 * y) ^ 2 + 3 * v ^ 2 = k`.
5. Expanding `(⟨4 * y, v⟩ ^ (2 * m + 1)).im = 2 ^ m` forces `v ∣ 2 ^ m`, hence `v = ±1`;
   modulo `2 ^ (m + 2)` eliminates `v = -1`, and comparing `2`-adic valuations of
   `2 ^ m * (1 - (-3) ^ m)` against `∑_{t=1}^m C(2m+1, 2t) * 16^t * y^(2t) * (-6)^(m-t)`
   eliminates `v = 1` for both `p ≡ 7 (mod 8)` (`m` odd) and `p ≡ 1 (mod 8)` (`4 ∣ m`).
-/

namespace OMA.P_oeis_a093328_H2

open scoped BigOperators

abbrev R := Zsqrtd (-6)

lemma norm_def' (z : R) : z.norm = z.re ^ 2 + 6 * z.im ^ 2 := by grind [Zsqrtd.norm]

lemma norm_nonneg' (z : R) : 0 ≤ z.norm := by
  rw [norm_def']; positivity

lemma norm_pow' (z : R) (n : ℕ) : (z ^ n).norm = z.norm ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Zsqrtd.norm_mul, ih, pow_succ]

lemma mul_star_self (z : R) : z * star z = ⟨z.norm, 0⟩ := by
  ext <;> simp [Zsqrtd.norm, star] <;> ring

lemma star_norm' (z : R) : (star z : R).norm = z.norm := by simp

lemma smul_int_eq (c : ℤ) (z : R) : (c : R) * z = ⟨c * z.re, c * z.im⟩ := by aesop

lemma smul_nat_eq (c : ℕ) (z : R) : (c : R) * z = ⟨(c : ℤ) * z.re, (c : ℤ) * z.im⟩ := by aesop

lemma pow_two_R (n : ℕ) : (2 : R) ^ n = ⟨(2 : ℤ) ^ n, 0⟩ := by
  induction n with
  | zero => ext <;> simp
  | succ n ih => rw [pow_succ, ih, pow_succ]; ext <;> simp <;> ring

lemma smul_pow_two_R (n : ℕ) (z : R) : (2 : R) ^ n * z = ⟨(2 : ℤ) ^ n * z.re, (2 : ℤ) ^ n * z.im⟩ := by
  rw [pow_two_R]; ext <;> simp

lemma norm_pow_two_R (n : ℕ) : ((2 : R) ^ n).norm = (2 : ℤ) ^ (2 * n) := by
  rw [pow_two_R, norm_def']; simp; ring

/-- Base case `k = 1`: if `z.norm = 2 ^ t` and `Odd p`, then `2 ^ s * z = w ^ p`. -/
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

/-- Powers of pure imaginary `⟨0, v⟩` in `Zsqrtd (-6)`. -/
lemma pure_im_even (v : ℤ) (j : ℕ) : (⟨0, v⟩ : R) ^ (2 * j) = ⟨(-6 : ℤ) ^ j * v ^ (2 * j), 0⟩ := by
  induction j with
  | zero => ext <;> simp
  | succ j ih =>
    have h2 : (⟨0, v⟩ : R) ^ 2 = ⟨-6 * v ^ 2, 0⟩ := by ext <;> simp [pow_two] <;> ring
    rw [show 2 * (j + 1) = 2 * j + 2 by ring, pow_add, ih, h2]
    ext <;> simp <;> ring

lemma pure_im_odd (v : ℤ) (j : ℕ) :
    (⟨0, v⟩ : R) ^ (2 * j + 1) = ⟨0, (-6 : ℤ) ^ j * v ^ (2 * j + 1)⟩ := by
  rw [pow_succ, pure_im_even]
  ext <;> simp <;> ring

lemma pure_re_pow (a : ℤ) (n : ℕ) : (⟨a, 0⟩ : R) ^ n = ⟨a ^ n, 0⟩ := by
  induction n with
  | zero => ext <;> simp
  | succ n ih => rw [pow_succ, ih, pow_succ]; ext <;> simp <;> ring

/-- Exact imaginary part of `⟨a, v⟩ ^ (2 * m + 1)` in `Zsqrtd (-6)`. -/
lemma im_pow_odd (a v : ℤ) (m : ℕ) :
    ((⟨a, v⟩ : R) ^ (2 * m + 1)).im =
      ∑ j ∈ Finset.range (m + 1),
        (Nat.choose (2 * m + 1) (2 * j + 1) : ℤ) * a ^ (2 * (m - j)) * (-6 : ℤ) ^ j * v ^ (2 * j + 1) := by
  have hsplit : (⟨a, v⟩ : R) = ⟨0, v⟩ + ⟨a, 0⟩ := by ext <;> simp
  let imHom : R →+ ℤ :=
    { toFun := Zsqrtd.im, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have himHom_apply : ∀ x : R, imHom x = x.im := fun _ => rfl
  change imHom ((⟨a, v⟩ : R) ^ (2 * m + 1)) = _
  rw [hsplit, Commute.add_pow (Commute.all _ _), map_sum]
  have hsum : ∀ N : ℕ,
      (∑ i ∈ Finset.range (2 * (N + 1)),
        imHom ((⟨0, v⟩ : R) ^ i * (⟨a, 0⟩ : R) ^ (2 * m + 1 - i) * (Nat.choose (2 * m + 1) i : R))) =
      ∑ j ∈ Finset.range (N + 1),
        (Nat.choose (2 * m + 1) (2 * j + 1) : ℤ) * a ^ (2 * (m - j)) * (-6 : ℤ) ^ j * v ^ (2 * j + 1) := by
    intro N
    induction N with
    | zero =>
      simp only [Nat.mul_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        zero_add, Nat.mul_zero]
      have h0 : imHom ((⟨0, v⟩ : R) ^ 0 * (⟨a, 0⟩ : R) ^ (2 * m + 1 - 0) * (Nat.choose (2 * m + 1) 0 : R)) = 0 := by simp [himHom_apply, pure_re_pow]
      have h1 : imHom ((⟨0, v⟩ : R) ^ 1 * (⟨a, 0⟩ : R) ^ (2 * m + 1 - 1) * (Nat.choose (2 * m + 1) 1 : R)) =
          (Nat.choose (2 * m + 1) 1 : ℤ) * a ^ (2 * m) * 1 * v ^ 1 := by
        have hsub : 2 * m + 1 - 1 = 2 * m := by omega
        rw [himHom_apply, hsub, pow_one, pure_re_pow, mul_comm _ (_ : R), smul_nat_eq]
        simp; ring
      rw [h0, h1]; simp
    | succ N ih =>
      rw [show 2 * (N + 1 + 1) = 2 * (N + 1) + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      conv_rhs => rw [Finset.sum_range_succ]
      have heven : imHom ((⟨0, v⟩ : R) ^ (2 * (N + 1)) * (⟨a, 0⟩ : R) ^ (2 * m + 1 - 2 * (N + 1)) *
          (Nat.choose (2 * m + 1) (2 * (N + 1)) : R)) = 0 := by
        rw [himHom_apply, pure_im_even, pure_re_pow, mul_comm _ (_ : R), smul_nat_eq]
        simp
      rw [heven, add_zero]
      congr 1
      by_cases hNm : N + 1 ≤ m
      · have hsub : 2 * m + 1 - (2 * (N + 1) + 1) = 2 * (m - (N + 1)) := by omega
        rw [himHom_apply, hsub, pure_im_odd, pure_re_pow, mul_comm _ (_ : R), smul_nat_eq]
        simp; ring
      · have hgt : 2 * m + 1 < 2 * (N + 1) + 1 := by omega
        rw [himHom_apply, Nat.choose_eq_zero_of_lt hgt]
        simp
  have heq_top : 2 * m + 1 + 1 = 2 * (m + 1) := by ring
  rw [heq_top]
  exact hsum m

/-- `2`-adic valuation bound on the `t`-th binomial term (`1 ≤ t ≤ m`):
`2 ^ (m + padicValNat 2 m + 3)` divides `C(2m+1, 2t) * 16 ^ t * (-6) ^ (m - t)`. -/
lemma term_two_pow_dvd {m t : ℕ} (hm : 1 ≤ m) (ht1 : 1 ≤ t) (htm : t ≤ m) :
    (2 : ℤ) ^ (m + padicValNat 2 m + 3) ∣
      (Nat.choose (2 * m + 1) (2 * t) : ℤ) * (16 : ℤ) ^ t * (-6 : ℤ) ^ (m - t) := by
  have hid1 : Nat.choose (2 * m + 1) (2 * t) * (2 * t) = (2 * m + 1) * Nat.choose (2 * m) (2 * t - 1) := by
    have h := Nat.add_one_mul_choose_eq (2 * m) (2 * t - 1)
    grind
  have hid2 : Nat.choose (2 * m) (2 * t - 1) * (2 * t - 1) = (2 * m) * Nat.choose (2 * m - 1) (2 * t - 2) := by
    have h := Nat.add_one_mul_choose_eq (2 * m - 1) (2 * t - 2)
    grind
  have hid : Nat.choose (2 * m + 1) (2 * t) * (2 * t * (2 * t - 1)) =
      (2 * m + 1) * (2 * m) * Nat.choose (2 * m - 1) (2 * t - 2) := by
    calc Nat.choose (2 * m + 1) (2 * t) * (2 * t * (2 * t - 1))
        = (Nat.choose (2 * m + 1) (2 * t) * (2 * t)) * (2 * t - 1) := by ring
      _ = (2 * m + 1) * (Nat.choose (2 * m) (2 * t - 1) * (2 * t - 1)) := by rw [hid1]; ring
      _ = (2 * m + 1) * (2 * m) * Nat.choose (2 * m - 1) (2 * t - 2) := by rw [hid2]; ring
  let N_nat := Nat.choose (2 * m + 1) (2 * t) * 2 ^ (4 * t + (m - t))
  have h16_6 : (Nat.choose (2 * m + 1) (2 * t) : ℤ) * (16 : ℤ) ^ t * (-6 : ℤ) ^ (m - t) =
      (N_nat : ℤ) * (-3 : ℤ) ^ (m - t) := by
    dsimp [N_nat]
    push_cast
    have h16 : (16 : ℤ) ^ t = (2 : ℤ) ^ (4 * t) := by simp [pow_mul]
    have h6 : (-6 : ℤ) ^ (m - t) = (2 : ℤ) ^ (m - t) * (-3 : ℤ) ^ (m - t) := by
      rw [show (-6 : ℤ) = 2 * (-3) by norm_num, mul_pow]
    rw [h16, h6, pow_add]
    ring
  rw [h16_6]
  suffices hdvd_nat : 2 ^ (m + padicValNat 2 m + 3) ∣ N_nat by
    exact (Int.ofNat_dvd.mpr hdvd_nat).mul_right _
  let vt := padicValNat 2 t
  let vm := padicValNat 2 m
  have ht_le_pow : 2 ^ vt ≤ t := Nat.le_of_dvd ht1 pow_padicValNat_dvd
  have hvt_lt : vt + 1 ≤ 2 * t := by
    have hlt : vt < 2 ^ vt := Nat.lt_pow_self (by decide : 1 < 2)
    omega
  have h3t : m + vm + 3 + (vt + 1) ≤ (4 * t + (m - t)) + (vm + 1) := by
    by_cases ht_eq1 : t = 1
    · subst ht_eq1
      have hvt0 : vt = 0 := by simp [vt]
      omega
    · omega
  obtain ⟨cm, hcm⟩ : 2 ^ vm ∣ m := pow_padicValNat_dvd
  have h2m_dvd : 2 ^ (vm + 1) ∣ (2 * m + 1) * (2 * m) * Nat.choose (2 * m - 1) (2 * t - 2) := by
    refine ⟨(2 * m + 1) * cm * Nat.choose (2 * m - 1) (2 * t - 2), ?_⟩
    grind
  have hprod_dvd : 2 ^ ((4 * t + (m - t)) + (vm + 1)) ∣ N_nat * (2 * t * (2 * t - 1)) := by
    dsimp [N_nat]
    rw [show Nat.choose (2 * m + 1) (2 * t) * 2 ^ (4 * t + (m - t)) * (2 * t * (2 * t - 1)) =
      2 ^ (4 * t + (m - t)) * (Nat.choose (2 * m + 1) (2 * t) * (2 * t * (2 * t - 1))) by ring, hid, pow_add]
    exact Nat.mul_dvd_mul_left _ h2m_dvd
  have hprod_dvd2 : 2 ^ (m + vm + 3) * 2 ^ (vt + 1) ∣ N_nat * (2 * t * (2 * t - 1)) := by
    rw [← pow_add]
    exact (Nat.pow_dvd_pow 2 h3t).trans hprod_dvd
  obtain ⟨qt, hqt⟩ : 2 ^ vt ∣ t := pow_padicValNat_dvd
  have hqt_not2 : ¬ 2 ∣ qt := by
    intro h2q
    obtain ⟨q', rfl⟩ := h2q
    have hvt1 : 2 ^ (vt + 1) ∣ t := ⟨q', by rw [hqt]; ring⟩
    have := (padicValNat_dvd_iff_le (p := 2) (by omega : t ≠ 0)).mp hvt1
    omega
  have hodd_cof : Nat.Coprime 2 (qt * (2 * t - 1)) := by grind [Nat.Coprime.mul_right, Nat.prime_two.coprime_iff_not_dvd.mpr]
  have hrhs_eq : N_nat * (2 * t * (2 * t - 1)) = (N_nat * (qt * (2 * t - 1))) * 2 ^ (vt + 1) := by grind
  rw [hrhs_eq] at hprod_dvd2
  have hcancel := Nat.dvd_of_mul_dvd_mul_right (by positivity : 0 < 2 ^ (vt + 1)) hprod_dvd2
  exact (hodd_cof.pow_left _).dvd_of_dvd_mul_right hcancel

/-- Exact `2`-adic upper bound on `1 - (-3) ^ m`: `¬ 2 ^ (padicValNat 2 m + 3) ∣ 1 - (-3) ^ m`. -/
lemma not_two_pow_dvd_one_sub_neg_three_pow (m : ℕ) (hm : 1 ≤ m) :
    ¬ ((2 : ℤ) ^ (padicValNat 2 m + 3) ∣ 1 - (-3 : ℤ) ^ m) := by
  let r := padicValNat 2 m
  obtain ⟨u, hu⟩ : 2 ^ r ∣ m := pow_padicValNat_dvd
  have hu_odd : u % 2 = 1 := by
    by_contra h0
    have h2u : 2 ∣ u := by omega
    obtain ⟨u', rfl⟩ := h2u
    have hr1 : 2 ^ (r + 1) ∣ m := ⟨u', by rw [hu]; ring⟩
    have := (padicValNat_dvd_iff_le (p := 2) (by omega : m ≠ 0)).mp hr1
    omega
  have hmain : ∀ k : ℕ,
      (1 ≤ k → (2 : ℤ) ^ (k + 2) ∣ (-3 : ℤ) ^ (2 ^ k * u) - 1) ∧
      ¬ ((2 : ℤ) ^ (k + 3) ∣ (-3 : ℤ) ^ (2 ^ k * u) - 1) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun h => by omega, ?_⟩
      simp only [pow_zero, one_mul, Nat.zero_add]
      obtain ⟨q, hq⟩ : ∃ q, u = 2 * q + 1 := ⟨u / 2, by omega⟩
      have hpow_odd : (-3 : ℤ) ^ u = (9 : ℤ) ^ q * (-3) := by simp [hq, pow_add, pow_mul]
      have h9 : ∀ q : ℕ, (9 : ℤ) ^ q % 8 = 1 := by
        intro q
        induction q with
        | zero => rfl
        | succ q ihq => rw [pow_succ, Int.mul_emod, ihq]; norm_num
      have hmod := h9 q
      rw [hpow_odd]
      rintro ⟨c, hc⟩
      have h23 : (2 : ℤ) ^ 3 = 8 := by norm_num
      rw [h23] at hc
      omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        simp only [Nat.zero_add, pow_one]
        have h9_16 : ∀ q : ℕ, (9 : ℤ) ^ (2 * q + 1) % 16 = 9 := by
          intro q
          induction q with
          | zero => rfl
          | succ q ihq =>
            rw [show 2 * (q + 1) + 1 = (2 * q + 1) + 2 by ring, pow_add, show (9 : ℤ) ^ 2 = 81 by norm_num]
            omega
        obtain ⟨q, hq⟩ : ∃ q, u = 2 * q + 1 := ⟨u / 2, by omega⟩
        have heq9 : (-3 : ℤ) ^ (2 * u) = (9 : ℤ) ^ (2 * q + 1) := by simp [hq, pow_mul]
        have hmod16 := h9_16 q
        rw [heq9]
        refine ⟨fun _ => ?_, ?_⟩
        · omega
        · omega
      · obtain ⟨ih_dvd_imp, ih_ndvd⟩ := ih
        have ih_dvd := ih_dvd_imp (by omega)
        let X := (-3 : ℤ) ^ (2 ^ k * u)
        have hsq : (-3 : ℤ) ^ (2 ^ (k + 1) * u) - 1 = (X - 1) * (X + 1) := by ring
        rw [hsq]
        obtain ⟨c, hc⟩ := ih_dvd
        have hc_odd : ¬ (2 : ℤ) ∣ c := by
          rintro ⟨c', rfl⟩
          apply ih_ndvd
          exact ⟨c', by rw [hc]; ring⟩
        have hX1_2 : (2 : ℤ) ∣ X + 1 ∧ ¬ (4 : ℤ) ∣ X + 1 := by
          have h8 : (8 : ℤ) ∣ (2 : ℤ) ^ (k + 2) :=
            ⟨(2 : ℤ) ^ (k - 1), by rw [show (8 : ℤ) = 2 ^ 3 by norm_num, ← pow_add, show 3 + (k - 1) = k + 2 by omega]⟩
          obtain ⟨d, hd⟩ := h8.trans ⟨c, hc⟩
          omega
        obtain ⟨e, he⟩ := hX1_2.1
        have he_odd : ¬ (2 : ℤ) ∣ e := fun ⟨e', he'⟩ => hX1_2.2 ⟨e', by linarith⟩
        refine ⟨fun _ => ⟨c * e, by rw [hc, he]; ring⟩, ?_⟩
        rintro ⟨f, hf⟩
        have hprod : (c * e) * (2 : ℤ) ^ (k + 3) = (2 * f) * (2 : ℤ) ^ (k + 3) := by grind
        have hce : c * e = 2 * f := mul_right_cancel₀ (by positivity) hprod
        have h2ce : (2 : ℤ) ∣ c * e := ⟨f, hce⟩
        rcases Int.prime_two.dvd_or_dvd h2ce with h2c | h2e
        · exact hc_odd h2c
        · exact he_odd h2e
  intro hdvd
  apply (hmain r).2
  have hneg : (-3 : ℤ) ^ (2 ^ r * u) - 1 = -(1 - (-3 : ℤ) ^ m) := by rw [← hu]; ring
  rw [hneg]
  exact dvd_neg.mpr hdvd

end OMA.P_oeis_a093328_H2

theorem OMA.solution : OMA.R_oeis_a093328_R1_H2_R1_H2_R1.H2 := by
  open OMA.P_oeis_a093328_H2 in
  intro n k p hp h5 _h8 hk8 _hnot heq
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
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
  have hwim_odd : ¬ (2 : ℤ) ∣ w.im := fun h => hw_prim2 ⟨h2_wre, h⟩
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
    push_cast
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
  have hx_even : (2 : ℤ) ∣ x := by
    have hv8 : w.im ^ 2 % 8 = 1 := by
      have hr : w.im % 8 = 1 ∨ w.im % 8 = 3 ∨ w.im % 8 = 5 ∨ w.im % 8 = 7 := by omega
      rw [sq, Int.mul_emod]
      rcases hr with h | h | h | h <;> rw [h] <;> norm_num
    have hx2_4 : (4 : ℤ) ∣ x ^ 2 := by omega
    have h2x2 : (2 : ℤ) ∣ x ^ 2 := (show (2 : ℤ) ∣ 4 by norm_num).trans hx2_4
    exact Int.prime_two.dvd_of_dvd_pow h2x2
  obtain ⟨y, rfl⟩ := hx_even
  let v := w.im
  have hw_val : w = ⟨4 * y, v⟩ := by ext <;> simp [v, hx] <;> ring
  have him_eq : (2 : ℤ) ^ s = ((⟨4 * y, v⟩ : R) ^ (2 * s + 1)).im := by
    have h1 := congrArg Zsqrtd.im hsw
    rw [smul_pow_two_R, hw_val, ← h2s1_eq_p] at h1
    grind
  rw [im_pow_odd (4 * y) v s] at him_eq
  have hv_dvd : v ∣ (2 : ℤ) ^ s := by
    rw [him_eq]
    refine Finset.dvd_sum fun j _ => ?_
    exact ⟨(Nat.choose (2 * s + 1) (2 * j + 1) : ℤ) * (4 * y) ^ (2 * (s - j)) * (-6 : ℤ) ^ j * v ^ (2 * j),
      by rw [pow_succ]; ring⟩
  have hv_unit : v = 1 ∨ v = -1 := by
    have hcop_v2 : IsCoprime v 2 := (Int.prime_two.coprime_iff_not_dvd.mpr hwim_odd).symm
    have hv1 : v ∣ 1 := hcop_v2.pow_right.dvd_of_dvd_mul_left (by simpa using hv_dvd)
    exact Int.isUnit_iff.mp (isUnit_of_dvd_one hv1)
  rw [Finset.sum_range_succ] at him_eq
  have htop_term : (Nat.choose (2 * s + 1) (2 * s + 1) : ℤ) * (4 * y) ^ (2 * (s - s)) *
      (-6 : ℤ) ^ s * v ^ (2 * s + 1) = (2 : ℤ) ^ s * (-3 : ℤ) ^ s * v ^ (2 * s + 1) := by
    rw [Nat.choose_self, Nat.sub_self, Nat.mul_zero, pow_zero, show (-6 : ℤ) = 2 * (-3) by norm_num, mul_pow]
    ring
  rw [htop_term] at him_eq
  have hsum_dvd : (2 : ℤ) ^ (s + padicValNat 2 s + 3) ∣
      ∑ j ∈ Finset.range s,
        (Nat.choose (2 * s + 1) (2 * j + 1) : ℤ) * (4 * y) ^ (2 * (s - j)) * (-6 : ℤ) ^ j * v ^ (2 * j + 1) := by
    refine Finset.dvd_sum fun j hj => ?_
    have hjs : j < s := Finset.mem_range.mp hj
    let t := s - j
    have ht1 : 1 ≤ t := by omega
    have hts : t ≤ s := by omega
    have hchoose : Nat.choose (2 * s + 1) (2 * j + 1) = Nat.choose (2 * s + 1) (2 * t) := by
      rw [← Nat.choose_symm (by omega : 2 * j + 1 ≤ 2 * s + 1)]
      grind
    have hpow4 : (4 * y) ^ (2 * t) = (16 : ℤ) ^ t * y ^ (2 * t) := by
      rw [mul_pow, pow_mul, show (4 : ℤ) ^ 2 = 16 by norm_num]
    have hsub_t : s - t = j := by omega
    have hterm_eq : (Nat.choose (2 * s + 1) (2 * j + 1) : ℤ) * (4 * y) ^ (2 * (s - j)) * (-6 : ℤ) ^ j * v ^ (2 * j + 1) =
        ((Nat.choose (2 * s + 1) (2 * t) : ℤ) * (16 : ℤ) ^ t * (-6 : ℤ) ^ (s - t)) * (y ^ (2 * t) * v ^ (2 * j + 1)) := by
      change (Nat.choose (2 * s + 1) (2 * j + 1) : ℤ) * (4 * y) ^ (2 * t) * (-6 : ℤ) ^ j * v ^ (2 * j + 1) = _
      rw [hchoose, hpow4, hsub_t]; ring
    rw [hterm_eq]
    exact (term_two_pow_dvd (by omega) ht1 hts).mul_right _
  rcases hv_unit with hv1 | hv1
  · rw [hv1] at him_eq hsum_dvd
    simp only [one_pow, mul_one] at him_eq hsum_dvd
    have hlhs_eq : ∑ j ∈ Finset.range s,
        (Nat.choose (2 * s + 1) (2 * j + 1) : ℤ) * (4 * y) ^ (2 * (s - j)) * (-6 : ℤ) ^ j =
        (2 : ℤ) ^ s * (1 - (-3 : ℤ) ^ s) := by linarith
    rw [hlhs_eq] at hsum_dvd
    obtain ⟨c, hc⟩ := hsum_dvd
    have hc' : (2 : ℤ) ^ s * (1 - (-3 : ℤ) ^ s) = (2 : ℤ) ^ s * ((2 : ℤ) ^ (padicValNat 2 s + 3) * c) := by
      rw [hc, pow_add]; ring
    have hdvd_diff : (2 : ℤ) ^ (padicValNat 2 s + 3) ∣ 1 - (-3 : ℤ) ^ s :=
      ⟨c, mul_left_cancel₀ (by positivity : (2 : ℤ) ^ s ≠ 0) hc'⟩
    exact not_two_pow_dvd_one_sub_neg_three_pow s (by omega) hdvd_diff
  · rw [hv1] at him_eq hsum_dvd
    have hv_pow : (-1 : ℤ) ^ (2 * s + 1) = -1 := by
      rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    rw [hv_pow] at him_eq
    have hlhs_eq : ∑ j ∈ Finset.range s,
        (Nat.choose (2 * s + 1) (2 * j + 1) : ℤ) * (4 * y) ^ (2 * (s - j)) * (-6 : ℤ) ^ j * (-1 : ℤ) ^ (2 * j + 1) =
        (2 : ℤ) ^ s * (1 + (-3 : ℤ) ^ s) := by linarith
    rw [hlhs_eq] at hsum_dvd
    have h4_dvd : (2 : ℤ) ^ s * 4 ∣ (2 : ℤ) ^ s * (1 + (-3 : ℤ) ^ s) := by
      have hle : s + 2 ≤ s + padicValNat 2 s + 3 := by omega
      have h1 : (2 : ℤ) ^ (s + 2) = (2 : ℤ) ^ s * 4 := by rw [pow_add]; ring
      rw [← h1]
      exact (pow_dvd_pow (2 : ℤ) hle).trans hsum_dvd
    obtain ⟨c, hc⟩ := h4_dvd
    have h4 : (4 : ℤ) ∣ 1 + (-3 : ℤ) ^ s :=
      ⟨c, mul_left_cancel₀ (by positivity : (2 : ℤ) ^ s ≠ 0) (by linarith)⟩
    have hmod4 : ∀ m : ℕ, (-3 : ℤ) ^ m % 4 = 1 := by
      intro m
      induction m with
      | zero => rfl
      | succ m ihm => rw [pow_succ, Int.mul_emod, ihm]; norm_num
    have := hmod4 s
    obtain ⟨d, hd⟩ := h4
    omega
