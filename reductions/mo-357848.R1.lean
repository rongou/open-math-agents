import OMAStatements.S_mo_357848

/-!
# Two fixed diagonal cubics above the cube sums `6p`

The coefficient products of the four forms are `6` times a cube. A point
on any form therefore gives a rational cube sum for `6p` when `p ≥ 5`.
This uses the split cubic identity of Jha, Majumdar and Sury, Lemma 1.14
of *Binary cubic forms and rational cube sum problem*.

The answer by dan_fulea to Henri Cohen's question observes that two
different descent classes give all four. This proof gives rational formulas
for the other two forms from a point on each of `(1,6)` and `(2,3)`.
The split asks for a point on at least one of these two curves when `6p`
is a cube sum, and for equivalence of solubility on this fixed pair.
The case `p = 2` has direct witnesses.

https://mathoverflow.net/questions/357848
https://www.isibang.ac.in/~sury/jms.pdf
Credit: @UlteriorAI.
-/

namespace OMA.R_mo_357848_R1

open OMA.S_mo_357848 (Rep)

/-- When `6p` is a rational cube sum, at least one of the two forms represents `p`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → p % 3 = 2 → Rep 1 1 (6 * p) → Rep 1 6 p ∨ Rep 2 3 p

/-- The two forms with coefficient product six represent the same primes in this class. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → p % 3 = 2 → (Rep 1 6 p ↔ Rep 2 3 p)

/-- An explicit decomposition of `s*t*(s+t)` into two rational cubes. -/
lemma product_cube_sum (s t : ℚ) (h : s + t ≠ 0) :
    ∃ u v : ℚ, s * t * (s + t) = u ^ 3 + v ^ 3 := by
  let f (a b : ℚ) := a ^ 3 + 6 * a ^ 2 * b + 3 * a * b ^ 2 - b ^ 3
  let d := 3 * (s ^ 2 + s * t + t ^ 2)
  have hd : d ≠ 0 := by
    dsimp [d]
    nlinarith [sq_pos_of_ne_zero h, sq_nonneg (s - t)]
  refine ⟨f s t / d, f t s / d, ?_⟩
  rw [div_pow, div_pow, ← add_div, eq_div_iff (pow_ne_zero 3 hd)]
  dsimp [f, d]
  ring

private lemma prime_ne_scalar_cube {p a : ℕ} (hp : p.Prime) (ha : ¬ p ∣ a)
    (x : ℚ) : (p : ℚ) ≠ a * x ^ 3 := by
  intro h
  let : Fact p.Prime := ⟨hp⟩
  have hn : (a : ℚ) * x ^ 3 ≠ 0 := h ▸ Nat.cast_ne_zero.mpr hp.ne_zero
  have hv := congrArg (padicValRat p) h
  rw [padicValRat.self hp.one_lt,
    padicValRat.mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
    padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd ha, padicValRat.pow] at hv
  omega

/-- If `a*b = m*k³`, a representation of `p` by `(a,b)` gives a cube
sum for `m*p`. The valuation at `p` excludes zero coordinates. -/
lemma cube_sum_of_rep {p a b m k : ℕ} (hp : p.Prime)
    (ha : ¬ p ∣ a) (hb : ¬ p ∣ b) (hk : k ≠ 0) (hab : a * b = m * k ^ 3)
    (hr : Rep a b p) : Rep 1 1 (m * p) := by
  obtain ⟨x, y, he⟩ := hr
  have hx : x ≠ 0 := by
    intro hz
    exact prime_ne_scalar_cube hp hb y (by simpa [hz] using he)
  have hy : y ≠ 0 := by
    intro hz
    exact prime_ne_scalar_cube hp ha x (by simpa [hz] using he)
  have hprod : (a : ℚ) * b = m * (k : ℚ) ^ 3 := by exact_mod_cast hab
  have hsum : (a : ℚ) * x ^ 3 + (b : ℚ) * y ^ 3 ≠ 0 := by
    rw [← he]
    exact Nat.cast_ne_zero.mpr hp.ne_zero
  obtain ⟨u, v, huv⟩ := product_cube_sum _ _ hsum
  rw [← he] at huv
  let d := (k : ℚ) * x * y
  have hd : d ≠ 0 := mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hk) hx) hy
  refine ⟨u / d, v / d, ?_⟩
  push_cast
  rw [one_mul, one_mul, div_pow, div_pow, ← add_div, eq_div_iff (pow_ne_zero 3 hd), ← huv]
  dsimp [d]
  linear_combination -((p : ℚ) * x ^ 3 * y ^ 3) * hprod

private lemma zero_of_prime_cube_ratio {q : ℕ} (hq : q.Prime) {x y : ℚ}
    (h : x ^ 3 = q * y ^ 3) : x = 0 ∧ y = 0 := by
  by_cases hy : y = 0
  · exact ⟨by simpa [hy] using h, hy⟩
  exfalso
  apply prime_ne_scalar_cube hq hq.not_dvd_one (x / y)
  rw [Nat.cast_one, one_mul, div_pow, eq_div_iff (pow_ne_zero 3 hy)]
  exact h.symm

/-- Equality of the products forces equality of a pair of cubic summands.
Their coefficient ratio is then the noncube 2 or 3. -/
private lemma distinct_products {p x y u v : ℚ} (hp : p ≠ 0)
    (hxy : p = x ^ 3 + 6 * y ^ 3) (huv : p = 2 * u ^ 3 + 3 * v ^ 3) :
    x * y - u * v ≠ 0 := by
  intro hz
  have hprod := congrArg (fun t : ℚ => t ^ 3) (sub_eq_zero.mp hz)
  have hroots : (x ^ 3 - 2 * u ^ 3) * (x ^ 3 - 3 * v ^ 3) = 0 := by
    linear_combination x ^ 3 * (huv - hxy) - 6 * hprod
  rcases mul_eq_zero.mp hroots with h | h
  · obtain ⟨hx, hu⟩ := zero_of_prime_cube_ratio Nat.prime_two (sub_eq_zero.mp h)
    have h' : v ^ 3 = 2 * y ^ 3 := by
      rw [hx] at hxy
      rw [hu] at huv
      linarith
    obtain ⟨_, hy⟩ := zero_of_prime_cube_ratio Nat.prime_two h'
    exact hp (by simpa [hx, hy] using hxy)
  · obtain ⟨hx, hv⟩ := zero_of_prime_cube_ratio Nat.prime_three (sub_eq_zero.mp h)
    have h' : u ^ 3 = 3 * y ^ 3 := by
      rw [hx] at hxy
      rw [hv] at huv
      linarith
    obtain ⟨_, hy⟩ := zero_of_prime_cube_ratio Nat.prime_three h'
    exact hp (by simpa [hx, hy] using hxy)

/-- Chord formula for two diagonal cubics with the same coefficient product. -/
private lemma compose_reps {p : ℕ} {c d x y u v : ℚ} (hc : c ≠ 0)
    (hxy : (p : ℚ) = x ^ 3 + c * d * y ^ 3)
    (huv : (p : ℚ) = c * u ^ 3 + d * v ^ 3) (hz : x * y - u * v ≠ 0) :
    Rep (c ^ 2) (c ^ 2 * d) p := by
  let z := x * y - u * v
  let r := c * y * u ^ 2 - x ^ 2 * v
  let s := x * v ^ 2 - c * y ^ 2 * u
  have hid : c * (p : ℚ) * z ^ 3 = r ^ 3 + d * s ^ 3 := by
    rw [hxy]
    dsimp [z, r, s]
    linear_combination
      (x ^ 3 * v ^ 3 + c ^ 2 * y ^ 3 * u ^ 3 + c * x ^ 3 * y ^ 3 -
        3 * c * x ^ 2 * y ^ 2 * u * v) * (huv - hxy)
  refine ⟨r / (c * z), s / (c * z), ?_⟩
  calc
    (p : ℚ) = (c * (p : ℚ) * z ^ 3) / (c * z ^ 3) := by
      field_simp [hc, show z ≠ 0 from hz]
    _ = (r ^ 3 + d * s ^ 3) / (c * z ^ 3) := by rw [hid]
    _ = _ := by field_simp [hc, show z ≠ 0 from hz]

/-- A pair of points on the first two forms gives witnesses on both remaining forms. -/
lemma remaining_reps {p : ℕ} (hp : p ≠ 0) (ha : Rep 1 6 p) (hb : Rep 2 3 p) :
    Rep 4 12 p ∧ Rep 9 18 p := by
  obtain ⟨x, y, hxy⟩ := ha
  obtain ⟨u, v, huv⟩ := hb
  rw [one_mul] at hxy
  have hz := distinct_products (Nat.cast_ne_zero.mpr hp) hxy huv
  constructor
  · have h := compose_reps (c := 2) (d := 3) (by norm_num) (by norm_num; exact hxy) huv hz
    norm_num at h
    exact h
  · have h := compose_reps (c := 3) (d := 2) (x := x) (y := y) (u := v) (v := u)
      (by norm_num) (by norm_num; exact hxy) (by rwa [add_comm]) (by rwa [mul_comm v u])
    norm_num at h
    exact h

theorem main : H1 → H2 → type_of% @OMA.S_mo_357848.main := by
  intro h1 h2 p hp hmod
  have all_of_pair (a : Rep 1 6 p) (b : Rep 2 3 p) :
      (Rep 1 6 p ↔ Rep 2 3 p) ∧ (Rep 1 6 p ↔ Rep 4 12 p) ∧ (Rep 1 6 p ↔ Rep 9 18 p) := by
    obtain ⟨c, d⟩ := remaining_reps hp.ne_zero a b
    exact And.intro (iff_of_true a b) ⟨iff_of_true a c, iff_of_true a d⟩
  by_cases htwo : p = 2
  · subst p
    apply all_of_pair
    · exact ⟨2, -1, by norm_num⟩
    · exact ⟨1, 0, by norm_num⟩
  have hge : 5 ≤ p := by
    have := hp.two_le
    omega
  by_cases hsum : Rep 1 1 (6 * p)
  · have hab := h2 p hp hge hmod
    obtain a | b := h1 p hp hge hmod hsum
    · exact all_of_pair a (hab.mp a)
    · exact all_of_pair (hab.mpr b) b
  · have hp36 : ¬ p ∣ 36 := by
      intro h
      have hd : p ∣ 2 * 3 := hp.dvd_of_dvd_pow (show p ∣ (2 * 3) ^ 2 by simpa using h)
      obtain h2 | h3 := hp.dvd_mul.mp hd
      · exact (by omega : ¬ p ≤ 2) (Nat.le_of_dvd (by decide : 0 < 2) h2)
      · exact (by omega : ¬ p ≤ 3) (Nat.le_of_dvd (by decide : 0 < 3) h3)
    have exclude (a b k : ℕ) (ha : a ∣ 36) (hb : b ∣ 36) (hk : k ≠ 0)
        (hab : a * b = 6 * k ^ 3) : ¬ Rep a b p :=
      fun h => hsum (cube_sum_of_rep hp (fun e => hp36 (e.trans ha))
        (fun e => hp36 (e.trans hb)) hk hab h)
    have na := exclude 1 6 1 (by decide) (by decide) (by decide) (by decide)
    have nb := exclude 2 3 1 (by decide) (by decide) (by decide) (by decide)
    have nc := exclude 4 12 2 (by decide) (by decide) (by decide) (by decide)
    have nd := exclude 9 18 3 (by decide) (by decide) (by decide) (by decide)
    exact ⟨iff_of_false na nb, iff_of_false na nc, iff_of_false na nd⟩

end OMA.R_mo_357848_R1
