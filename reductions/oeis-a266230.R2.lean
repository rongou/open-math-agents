import OMAStatements.S_oeis_a266230

/-!
# Bounded denominators for the sum of two positive cubes minus a square

Four residue classes admit positive integer witnesses on both sides of zero.
Every integer also has positive rational witnesses with denominators dividing
216 for the square and 36 for each cube. Every positive modulus admits solutions.
The two remaining steps ask for divisibility of the coordinates at 3 and at 2.

Sun posed the integer problem in OEIS A266230. The modulo-192 identity appears
in uvdose's 2024 Math Stack Exchange question. Its August 13 comment also gives
the multiple-of-72 identity after substituting t = -3k and dividing by 729.
The two modulo-336 identities below arose from matching coefficients with
leading terms 7t², 21t², and 98t³.

https://oeis.org/A266230
https://math.stackexchange.com/q/4958101
Credit: @YizhiJiao
-/

namespace OMA.R_oeis_a266230_R2

/-- On the remaining multiples of eight, normalize a representation at the prime three. -/
def H1 : Prop := ∀ m : ℤ, 8 ∣ m → ¬ 9 ∣ m → m % 192 ≠ 112 →
    m % 336 ≠ 272 → m % 336 ≠ 320 →
    (∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 729 * m + x ^ 2 = y ^ 3 + z ^ 3) →
    ∃ u v w : ℤ, 0 < u ∧ 0 < v ∧ 0 < w ∧
      729 * m + (27 * u) ^ 2 = (9 * v) ^ 3 + (9 * w) ^ 3

/-- On targets outside the multiples of eight, normalize a representation at the prime two. -/
def H2 : Prop := ∀ m : ℤ, ¬ 8 ∣ m →
    (∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 64 * m + x ^ 2 = y ^ 3 + z ^ 3) →
    ∃ u v w : ℤ, 0 < u ∧ 0 < v ∧ 0 < w ∧
      64 * m + (8 * u) ^ 2 = (4 * v) ^ 3 + (4 * w) ^ 3

/-- At m = 72k the cube bases are (k - 1)² and 2(k² + k + 1).
The signed square base is 3(k³ + k² + 3k - 1). At k = 1 use 1³ + 8³ - 21². -/
theorem multiple_seventy_two (m : ℤ) (hm : 72 ∣ m) :
    ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ m + x ^ 2 = y ^ 3 + z ^ 3 := by
  obtain ⟨k, rfl⟩ := hm
  by_cases hp : 2 ≤ k
  · obtain ⟨s, rfl⟩ : ∃ s : ℕ, k = (s : ℤ) + 2 := ⟨(k - 2).toNat, by omega⟩
    refine ⟨3 * ((s : ℤ) ^ 3 + 7 * s ^ 2 + 19 * s + 17), ((s : ℤ) + 1) ^ 2,
      2 * ((s : ℤ) ^ 2 + 5 * s + 7), ?_, ?_, ?_, ?_⟩ <;> first | positivity | ring
  by_cases hn : k < 0
  · obtain ⟨s, rfl⟩ : ∃ s : ℕ, k = -(s : ℤ) - 1 := ⟨(-k - 1).toNat, by omega⟩
    refine ⟨3 * ((s : ℤ) ^ 3 + 2 * s ^ 2 + 4 * s + 4), ((s : ℤ) + 2) ^ 2,
      2 * ((s : ℤ) ^ 2 + s + 1), ?_, ?_, ?_, ?_⟩ <;> first | positivity | ring
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · exact ⟨3, 1, 2, by norm_num⟩
  · exact ⟨21, 1, 8, by norm_num⟩

set_option maxRecDepth 4096 in
/-- At m = 192t - 80 the two cubes have bases 2t² + 2t and 2t² - 2t + 4.
The square has signed base 4t³ + 12t - 12. Replace the witnesses at t = 0 and t = -1. -/
theorem class_one_twelve (m : ℤ) (hm : m % 192 = 112) :
    ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ m + x ^ 2 = y ^ 3 + z ^ 3 := by
  obtain ⟨t, rfl⟩ : ∃ t : ℤ, m = 192 * t - 80 := ⟨(m + 80) / 192, by omega⟩
  by_cases hp : 1 ≤ t
  · obtain ⟨s, rfl⟩ : ∃ s : ℕ, t = (s : ℤ) + 1 := ⟨(t - 1).toNat, by omega⟩
    refine ⟨4 * (s : ℤ) ^ 3 + 12 * s ^ 2 + 24 * s + 4, 2 * (s : ℤ) ^ 2 + 6 * s + 4,
      2 * (s : ℤ) ^ 2 + 2 * s + 4, ?_, ?_, ?_, ?_⟩ <;> first | positivity | ring
  by_cases hn : t ≤ -2
  · obtain ⟨s, rfl⟩ : ∃ s : ℕ, t = -(s : ℤ) - 2 := ⟨(-t - 2).toNat, by omega⟩
    refine ⟨4 * (s : ℤ) ^ 3 + 24 * s ^ 2 + 60 * s + 68, 2 * ((s : ℤ) + 1) * (s + 2),
      2 * ((s : ℤ) + 2) ^ 2 + 2 * (s + 2) + 4, ?_, ?_, ?_, ?_⟩ <;> first | positivity | ring
  rcases (show t = 0 ∨ t = -1 by omega) with rfl | rfl
  · exact ⟨36, 6, 10, by norm_num⟩
  · exact ⟨20, 4, 4, by norm_num⟩

set_option maxRecDepth 4096 in
/-- For m = 336t - 64 use the signed square base 98t³ + 84t² - 6 and
the cube bases 7t² + 13t - 1 and 21t² + 11t - 3. -/
theorem class_two_seventy_two (m : ℤ) (hm : m % 336 = 272) :
    ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ m + x ^ 2 = y ^ 3 + z ^ 3 := by
  obtain ⟨t, rfl⟩ : ∃ t : ℤ, m = 336 * t - 64 := ⟨(m + 64) / 336, by omega⟩
  by_cases hp : 1 ≤ t
  · obtain ⟨s, rfl⟩ : ∃ s : ℕ, t = (s : ℤ) + 1 := ⟨(t - 1).toNat, by omega⟩
    refine ⟨98 * (s : ℤ) ^ 3 + 378 * s ^ 2 + 462 * s + 176, 7 * (s : ℤ) ^ 2 + 27 * s + 19,
      21 * (s : ℤ) ^ 2 + 53 * s + 29, ?_, ?_, ?_, ?_⟩ <;> first | positivity | ring
  by_cases hn : t ≤ -2
  · obtain ⟨s, rfl⟩ : ∃ s : ℕ, t = -(s : ℤ) - 2 := ⟨(-t - 2).toNat, by omega⟩
    refine ⟨98 * (s : ℤ) ^ 3 + 504 * s ^ 2 + 840 * s + 454, 7 * (s : ℤ) ^ 2 + 15 * s + 1,
      21 * (s : ℤ) ^ 2 + 73 * s + 59, ?_, ?_, ?_, ?_⟩ <;> first | positivity | ring
  rcases (show t = 0 ∨ t = -1 by omega) with rfl | rfl
  · exact ⟨48, 8, 12, by norm_num⟩
  · exact ⟨34, 3, 9, by norm_num⟩

set_option maxRecDepth 4096 in
/-- For m = 336t - 352 use the signed square base 98t³ - 168t² + 72t - 6 and
the cube bases 7t² + t - 7 and 21t² - 25t + 3. -/
theorem class_three_twenty (m : ℤ) (hm : m % 336 = 320) :
    ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ m + x ^ 2 = y ^ 3 + z ^ 3 := by
  obtain ⟨t, rfl⟩ : ∃ t : ℤ, m = 336 * t - 352 := ⟨(m + 352) / 336, by omega⟩
  by_cases hp : 2 ≤ t
  · obtain ⟨s, rfl⟩ : ∃ s : ℕ, t = (s : ℤ) + 2 := ⟨(t - 2).toNat, by omega⟩
    refine ⟨98 * (s : ℤ) ^ 3 + 420 * s ^ 2 + 576 * s + 250, 7 * (s : ℤ) ^ 2 + 29 * s + 23,
      21 * (s : ℤ) ^ 2 + 59 * s + 37, ?_, ?_, ?_, ?_⟩ <;> first | positivity | ring
  by_cases hn : t ≤ -2
  · obtain ⟨s, rfl⟩ : ∃ s : ℕ, t = -(s : ℤ) - 2 := ⟨(-t - 2).toNat, by omega⟩
    refine ⟨98 * (s : ℤ) ^ 3 + 756 * s ^ 2 + 1920 * s + 1606, 7 * (s : ℤ) ^ 2 + 27 * s + 19,
      21 * (s : ℤ) ^ 2 + 109 * s + 137, ?_, ?_, ?_, ?_⟩ <;> first | positivity | ring
  rcases (show t = -1 ∨ t = 0 ∨ t = 1 by omega) with rfl | rfl | rfl
  · exact ⟨34, 5, 7, by norm_num⟩
  · exact ⟨19, 1, 2, by norm_num⟩
  · exact ⟨5, 1, 2, by norm_num⟩

theorem bounded_denominators (m : ℤ) :
    ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 6 ^ 6 * m + x ^ 2 = y ^ 3 + z ^ 3 :=
  multiple_seventy_two _ ⟨648 * m, by ring⟩

/-- The polynomial t(1 + 6t)² has derivative congruent to one modulo six. -/
lemma lift_six (u : ℤ) (k : ℕ) :
    ∃ t : ℤ, (6 : ℤ) ^ k ∣ u - t * (1 + 6 * t) ^ 2 := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨t, q, hq⟩ := ih
    let d := (6 : ℤ) ^ k * q
    refine ⟨t + d, -q * (4 * t + 2 * d + 18 * t ^ 2 + 18 * t * d + 6 * d ^ 2), ?_⟩
    dsimp [d]
    rw [pow_succ (6 : ℤ) k]
    linear_combination hq

lemma local_at_six (m : ℤ) {p : ℕ} (hp : (p : ℤ) ∣ 6) (k : ℕ) :
    ∃ x y z : ZMod (p ^ k), (m : ZMod (p ^ k)) + x ^ 2 = y ^ 3 + z ^ 3 := by
  have h6 : (6 : ℤ) ∣ m - m ^ 3 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).mp
    push_cast
    exact (show ∀ r : ZMod 6, r - r ^ 3 = 0 by decide) _
  obtain ⟨u, hu⟩ := h6
  obtain ⟨t, q, hq⟩ := lift_six u k
  have h : (6 : ℤ) ^ k ∣ m + (1 + 6 * t) ^ 2 - ((1 + 6 * t) ^ 3 + m ^ 3) := by
    refine ⟨6 * q, ?_⟩
    linear_combination hu + 6 * hq
  have hd : ((p ^ k : ℕ) : ℤ) ∣ m + (1 + 6 * t) ^ 2 - ((1 + 6 * t) ^ 3 + m ^ 3) := by
    push_cast
    exact (pow_dvd_pow_of_dvd hp k).trans h
  have hr := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ k)).mpr hd
  push_cast at hr
  exact ⟨1 + 6 * (t : ZMod (p ^ k)), 1 + 6 * (t : ZMod (p ^ k)), m, sub_eq_zero.mp hr⟩

lemma local_away_from_six (m : ℤ) {q : ℕ} (hq : Nat.Coprime 72 q) :
    ∃ x y z : ZMod q, (m : ZMod q) + x ^ 2 = y ^ 3 + z ^ 3 := by
  obtain ⟨a, ha⟩ := Int.mod_coprime hq
  have hm : 72 * a * m ≡ m [ZMOD q] := by simpa using ha.mul_right m
  have hc := (ZMod.intCast_eq_intCast_iff _ _ _).mpr hm
  obtain ⟨x, y, z, _, _, _, he⟩ := multiple_seventy_two (72 * a * m) ⟨a * m, by ring⟩
  have hr := congrArg (fun n : ℤ => (n : ZMod q)) he
  change (↑(72 * a * m + x ^ 2 : ℤ) : ZMod q) = ↑(y ^ 3 + z ^ 3 : ℤ) at hr
  push_cast at hr hc
  rw [hc] at hr
  exact ⟨x, y, z, hr⟩

/-- Every residue class has witnesses for every positive modulus. -/
theorem locally_representable (m : ℤ) (q : ℕ) (hq : q ≠ 0) :
    ∃ x y z : ZMod q, (m : ZMod q) + x ^ 2 = y ^ 3 + z ^ 3 := by
  revert hq
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => exact fun _ => ⟨0, 0, 0, Subsingleton.elim _ _⟩
  | prime_pow p k hp _ =>
    intro _
    by_cases h2 : p = 2
    · subst p
      exact local_at_six m (by norm_num) k
    by_cases h3 : p = 3
    · subst p
      exact local_at_six m (by norm_num) k
    have hc2 := (Nat.coprime_primes hp Nat.prime_two).mpr h2
    have hc3 := (Nat.coprime_primes hp Nat.prime_three).mpr h3
    exact local_away_from_six m
      (((hc2.symm.pow_left 3).mul_left (hc3.symm.pow_left 2)).pow_right k)
  | coprime a b ha hb hab ia ib =>
    intro _
    obtain ⟨xa, ya, za, ea⟩ := ia (by omega)
    obtain ⟨xb, yb, zb, eb⟩ := ib (by omega)
    let e := ZMod.chineseRemainder hab
    refine ⟨e.symm (xa, xb), e.symm (ya, yb), e.symm (za, zb), e.injective ?_⟩
    simp only [map_add, map_pow, map_intCast, RingEquiv.apply_symm_apply]
    exact Prod.ext ea eb

theorem multiples_of_eight (h : H1) (m : ℤ) (hm : 8 ∣ m) :
    ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ m + x ^ 2 = y ^ 3 + z ^ 3 := by
  by_cases h9 : 9 ∣ m
  · exact multiple_seventy_two _ (by omega)
  by_cases h192 : m % 192 = 112
  · exact class_one_twelve _ h192
  by_cases h272 : m % 336 = 272
  · exact class_two_seventy_two _ h272
  by_cases h320 : m % 336 = 320
  · exact class_three_twenty _ h320
  have seed := multiple_seventy_two (729 * m) (by omega)
  obtain ⟨u, v, w, hu, hv, hw, he⟩ := h m hm h9 h192 h272 h320 seed
  exact ⟨u, v, w, hu, hv, hw, by nlinarith only [he]⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a266230.main := by
  intro h3 h2 m
  by_cases hm : 8 ∣ m
  · exact multiples_of_eight h3 m hm
  have seed := multiples_of_eight h3 (64 * m) ⟨8 * m, by ring⟩
  obtain ⟨u, v, w, hu, hv, hw, he⟩ := h2 m hm seed
  exact ⟨u, v, w, hu, hv, hw, by nlinarith only [he]⟩

end OMA.R_oeis_a266230_R2
