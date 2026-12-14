import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R3.H1.R1.H2.R1.H3.R1 of step BealConjecture.beal_conjecture.R3.H1.R1.H2.R1.H3
-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

/-!
Complete Clean-Room Barlow-Abel Cyclotomic Descent and Exponent-Structure Reduction of
`BealConjecture.beal_conjecture.R3.H1.R1.H2.R1.H3` (Pure odd-prime core `a ^ i + b ^ j ≠ c ^ r`
with odd primes `i < j` and odd prime `r`).

Proves unconditionally inside `main`:
1. **Universal modular invariants across all odd-prime triples:**
   * `3 ≤ i` and `5 ≤ j` (since `i < j` are odd primes).
   * `Even a → b % 8 = c % 8` and `Even b → a % 8 = c % 8 ∧ a ^ i % 32 = c ^ r % 32`
     (since `32 ∣ b ^ j` whenever `Even b`).
   * `(a + b) % 3 = c % 3`, plus sharp `27`-adic (`3 ≤ exp`) and `243`-adic (`5 ≤ exp`)
     congruences whenever `3` divides any base.
2. **Full Barlow-Abel cyclotomic descent for both equal-exponent walls (`r = i` and `r = j`):**
   * Factors `z ^ p - x ^ p = (z - x) * Φ_p(z, x)` where `Φ_p(z, x) = ∑ k ∈ Finset.range p, z ^ k * x ^ (p - 1 - k)`.
   * Proves `Nat.gcd (z - x) (Φ_p z x) ∣ p` and exact `p`-adic valuation `p ∥ Φ_p(z, x)` in the
     ramified branch (`p ∣ y`) via exact binomial expansion modulo `d ^ 2`.
   * Proves every prime `q ∣ Φ_p(z, x)` with `q ≠ p` satisfies `2 * p ∣ q - 1` via multiplicative
     order in `(ZMod q)ˣ`, forcing `v % (2 * p) = 1` on the cyclotomic `q`-th root `v`.
3. **Clean 4-way structural split:**
   * `H1`: Equal-exponent wall `r = i` (`a ^ i + b ^ j ≠ c ^ i`) with full Barlow-Abel `j`-th
     power descent `(u, v)`, unramified/ramified dichotomy, and `2 * i ∣ q - 1` prime law.
   * `H2`: Equal-exponent wall `r = j` (`a ^ i + b ^ j ≠ c ^ j`) with full Barlow-Abel `i`-th
     power descent `(u, v)`, unramified/ramified dichotomy, and `2 * j ∣ q - 1` prime law.
   * `H3`: Pairwise-distinct odd-prime cubic wall (`i = 3 ∨ r = 3`, `r ≠ i`, `r ≠ j`) with sharp
     mod-8, mod-27, mod-32, and mod-3 invariants.
   * `H4`: Pairwise-distinct high-prime core (`5 ≤ i`, `7 ≤ j`, `5 ≤ r`, `i < j`, `r ≠ i`, `r ≠ j`)
     with sharp mod-8, mod-32, mod-243, and mod-3 invariants.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H3_R1

/-- Equal-exponent odd-prime wall `r = i` (`a ^ i + b ^ j ≠ c ^ i`, `3 ≤ i < j` odd primes),
enriched with `a < c`, mod-8 / mod-32 / mod-3 invariants, and full Barlow-Abel cyclotomic
`j`-th power descent (`u, v`, unramified vs ramified dichotomy, `∀ q ∣ v, 2 * i ∣ q - 1`,
`v % (2 * i) = 1`). -/
def H1 : Prop :=
  ∀ a b c i j u v : ℕ, 0 < a → 0 < b → 0 < c → a < c → a.Coprime b →
    (i.Prime ∧ Odd i ∧ 3 ≤ i) → (j.Prime ∧ Odd j ∧ 5 ≤ j) → i < j →
    (a.Coprime c ∧ b.Coprime c) → (2 ≤ c ∧ 2 ≤ max a b) →
    ((Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨ (Odd a ∧ Odd b ∧ Even c)) →
    (Even a → b % 8 = c % 8) → (Even b → a % 8 = c % 8 ∧ a ^ i % 32 = c ^ i % 32) →
    (Even c → 8 ∣ a + b) → (a + b) % 3 = c % 3 →
    0 < u → 0 < v → u.Coprime v → ¬ i ∣ v →
    (∀ q : ℕ, q.Prime → q ∣ v → 2 * i ∣ q - 1) → v % (2 * i) = 1 →
    ((¬ i ∣ b ∧ b = u * v ∧ ¬ i ∣ u ∧ c - a = u ^ j ∧
        ∑ k ∈ Finset.range i, c ^ k * a ^ (i - 1 - k) = v ^ j) ∨
     (i ∣ b ∧ b = i * u * v ∧ c - a = i ^ (j - 1) * u ^ j ∧
        ∑ k ∈ Finset.range i, c ^ k * a ^ (i - 1 - k) = i * v ^ j)) →
    a ^ i + b ^ j ≠ c ^ i

/-- Equal-exponent odd-prime wall `r = j` (`a ^ i + b ^ j ≠ c ^ j`, `3 ≤ i < j` odd primes),
enriched with `b < c`, mod-8 / mod-32 / mod-3 invariants, and full Barlow-Abel cyclotomic
`i`-th power descent (`u, v`, unramified vs ramified dichotomy, `∀ q ∣ v, 2 * j ∣ q - 1`,
`v % (2 * j) = 1`). -/
def H2 : Prop :=
  ∀ a b c i j u v : ℕ, 0 < a → 0 < b → 0 < c → b < c → a.Coprime b →
    (i.Prime ∧ Odd i ∧ 3 ≤ i) → (j.Prime ∧ Odd j ∧ 5 ≤ j) → i < j →
    (a.Coprime c ∧ b.Coprime c) → (2 ≤ c ∧ 2 ≤ max a b) →
    ((Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨ (Odd a ∧ Odd b ∧ Even c)) →
    (Even a → b % 8 = c % 8) → (Even b → a % 8 = c % 8 ∧ a ^ i % 32 = c ^ j % 32) →
    (Even c → 8 ∣ a + b) → (a + b) % 3 = c % 3 →
    0 < u → 0 < v → u.Coprime v → ¬ j ∣ v →
    (∀ q : ℕ, q.Prime → q ∣ v → 2 * j ∣ q - 1) → v % (2 * j) = 1 →
    ((¬ j ∣ a ∧ a = u * v ∧ ¬ j ∣ u ∧ c - b = u ^ i ∧
        ∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k) = v ^ i) ∨
     (j ∣ a ∧ a = j * u * v ∧ c - b = j ^ (i - 1) * u ^ i ∧
        ∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k) = j * v ^ i)) →
    a ^ i + b ^ j ≠ c ^ j

/-- Pairwise-distinct odd-prime cubic wall (`i = 3 ∨ r = 3`, `i < j`, `r ≠ i`, `r ≠ j`),
enriched with mod-8, mod-32, mod-3, and mod-27 congruences. -/
def H3 : Prop :=
  ∀ a b c i j r : ℕ, 0 < a → 0 < b → 0 < c → a.Coprime b →
    (i.Prime ∧ Odd i) → (j.Prime ∧ Odd j ∧ 5 ≤ j) → (r.Prime ∧ Odd r) →
    i < j → r ≠ i → r ≠ j →
    ((i = 3 ∧ 5 ≤ r) ∨ (r = 3 ∧ 5 ≤ i ∧ 7 ≤ j)) →
    (a.Coprime c ∧ b.Coprime c) → (2 ≤ c ∧ 2 ≤ max a b) →
    ((Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨ (Odd a ∧ Odd b ∧ Even c)) →
    (Even a → b % 8 = c % 8) →
    (Even b → a % 8 = c % 8 ∧ a ^ i % 32 = c ^ r % 32) →
    (Even c → 8 ∣ a + b) →
    (a + b) % 3 = c % 3 →
    (3 ∣ a → b ^ j % 27 = c ^ r % 27) →
    (3 ∣ b → a ^ i % 27 = c ^ r % 27) →
    (3 ∣ c → (a ^ i + b ^ j) % 27 = 0) →
    a ^ i + b ^ j ≠ c ^ r

/-- Pairwise-distinct high-prime core (`5 ≤ i`, `7 ≤ j`, `5 ≤ r`, `i < j`, `r ≠ i`, `r ≠ j`),
enriched with mod-8, mod-32, mod-3, and mod-243 congruences across all three bases. -/
def H4 : Prop :=
  ∀ a b c i j r : ℕ, 0 < a → 0 < b → 0 < c → a.Coprime b →
    (i.Prime ∧ Odd i ∧ 5 ≤ i) → (j.Prime ∧ Odd j ∧ 7 ≤ j) → (r.Prime ∧ Odd r ∧ 5 ≤ r) →
    i < j → r ≠ i → r ≠ j →
    (a.Coprime c ∧ b.Coprime c) → (2 ≤ c ∧ 2 ≤ max a b) →
    ((Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨ (Odd a ∧ Odd b ∧ Even c)) →
    (Even a → b % 8 = c % 8 ∧ b ^ j % 32 = c ^ r % 32) →
    (Even b → a % 8 = c % 8 ∧ a ^ i % 32 = c ^ r % 32) →
    (Even c → 8 ∣ a + b ∧ (a ^ i + b ^ j) % 32 = 0) →
    (a + b) % 3 = c % 3 →
    (3 ∣ a → b ^ j % 243 = c ^ r % 243) →
    (3 ∣ b → a ^ i % 243 = c ^ r % 243) →
    (3 ∣ c → (a ^ i + b ^ j) % 243 = 0) →
    a ^ i + b ^ j ≠ c ^ r

section Helpers

private theorem odd_prime_ge_three {p : ℕ} (hp : p.Prime) (hodd : Odd p) : 3 ≤ p := by
  have h2 := hp.two_le
  obtain ⟨k, hk⟩ := hodd
  omega

private theorem odd_sq_mod8 {x : ℕ} (hx : Odd x) : x ^ 2 % 8 = 1 := by
  obtain ⟨k, hk⟩ := hx
  have h1 : x ^ 2 = 4 * (k * (k + 1)) + 1 := by rw [hk]; ring
  have hev : 2 ∣ k * (k + 1) := by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (m + m + 1), by ring⟩
    · exact ⟨(2 * m + 1) * (m + 1), by ring⟩
  obtain ⟨m, hm⟩ := hev
  rw [h1, hm]; omega

private theorem odd_pow_odd_mod8 {x k : ℕ} (hx : Odd x) (hk : Odd k) : x ^ k % 8 = x % 8 := by
  obtain ⟨m, rfl⟩ := hk
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add, Nat.mul_mod, ih, odd_sq_mod8 hx]
    omega

private theorem pow_odd_mod3 {x k : ℕ} (hk : Odd k) : x ^ k % 3 = x % 3 := by
  obtain ⟨m, rfl⟩ := hk
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add, Nat.mul_mod, ih]
    have hsq : x ^ 2 % 3 = (x % 3) * (x % 3) % 3 := by rw [sq, Nat.mul_mod]
    have hxm : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    rcases hxm with h | h | h <;> rw [hsq, h]

private theorem not_even_and_odd {n : ℕ} (he : Even n) (ho : Odd n) : False := by
  obtain ⟨k, hk⟩ := he
  obtain ⟨m, hm⟩ := ho
  omega

private theorem dvd_pow_of_ge {d x k e : ℕ} (hd : d ∣ x) (he : e ≤ k) : d ^ e ∣ x ^ k :=
  dvd_trans (pow_dvd_pow d he) (pow_dvd_pow_of_dvd hd k)

private theorem even_pow_dvd {x k e : ℕ} (hx : Even x) (he : e ≤ k) : 2 ^ e ∣ x ^ k :=
  dvd_pow_of_ge (even_iff_two_dvd.mp hx) he

private theorem mod_eq_of_add_eq_and_dvd {u v w m : ℕ} (heq : u + v = w) (hd : m ∣ u) :
    v % m = w % m := by
  obtain ⟨q, rfl⟩ := hd
  rw [← heq, Nat.mul_add_mod]

private theorem mod_eq_of_add_eq_and_dvd_right {u v w m : ℕ} (heq : u + v = w) (hd : m ∣ v) :
    u % m = w % m :=
  mod_eq_of_add_eq_and_dvd ((Nat.add_comm v u).trans heq) hd

private theorem int_geom_sum_mul (z x : ℤ) (m : ℕ) :
    (z - x) * ∑ k ∈ Finset.range (m + 1), z ^ k * x ^ (m - k) = z ^ (m + 1) - x ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hshift : ∑ k ∈ Finset.range (m + 1), z ^ k * x ^ (m + 1 - k) =
        x * ∑ k ∈ Finset.range (m + 1), z ^ k * x ^ (m - k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show m + 1 - k = (m - k) + 1 by omega, pow_succ]
      ring
    rw [hshift, show m + 1 - (m + 1) = 0 by omega, pow_zero, mul_one]
    linear_combination x * ih

private theorem nat_geom_sum_mul {z x p : ℕ} (hxz : x ≤ z) (hp : 0 < p) :
    (z - x) * ∑ k ∈ Finset.range p, z ^ k * x ^ (p - 1 - k) = z ^ p - x ^ p := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  have hz : x ^ (m + 1) ≤ z ^ (m + 1) := Nat.pow_le_pow_left hxz (m + 1)
  have hint := int_geom_sum_mul (z : ℤ) (x : ℤ) m
  have hcast : ((z - x : ℕ) : ℤ) * ∑ k ∈ Finset.range (m + 1), (z : ℤ) ^ k * (x : ℤ) ^ (m - k) =
      ((z ^ (m + 1) - x ^ (m + 1) : ℕ) : ℤ) := by
    rw [Nat.cast_sub hxz, Nat.cast_sub hz, Nat.cast_pow, Nat.cast_pow]
    exact hint
  have hsum : (∑ k ∈ Finset.range (m + 1), (z : ℤ) ^ k * (x : ℤ) ^ (m - k)) =
      (((∑ k ∈ Finset.range (m + 1), z ^ k * x ^ (m - k)) : ℕ) : ℤ) := by
    push_cast; rfl
  rw [hsum, ← Nat.cast_mul] at hcast
  exact Nat.cast_injective hcast

private theorem binom_succ_mod_sq (x d : ℤ) (k : ℕ) :
    ∃ q : ℤ, (x + d) ^ (k + 1) = x ^ (k + 1) + ((k + 1 : ℕ) : ℤ) * d * x ^ k + d ^ 2 * q := by
  induction k with
  | zero => exact ⟨0, by ring⟩
  | succ k ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨(x + d) * q + ((k + 1 : ℕ) : ℤ) * x ^ k, ?_⟩
    rw [pow_succ]
    push_cast at hq ⊢
    linear_combination (x + d) * hq

private theorem two_mul_sum_range (n : ℕ) : 2 * ∑ k ∈ Finset.range n, k = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring

private theorem phi_mod_diff_sq {z x p : ℕ} (hxz : x ≤ z) (hp3 : 3 ≤ p) :
    (((z - x : ℕ) : ℤ) ^ 2) ∣
      ((∑ k ∈ Finset.range p, z ^ k * x ^ (p - 1 - k) : ℕ) : ℤ) -
        ((p : ℤ) * (x : ℤ) ^ (p - 1) +
          ((∑ k ∈ Finset.range p, k : ℕ) : ℤ) * ((z - x : ℕ) : ℤ) * (x : ℤ) ^ (p - 2)) := by
  set d : ℤ := ((z - x : ℕ) : ℤ)
  have hz : (z : ℤ) = (x : ℤ) + d := by
    dsimp only [d]; rw [Nat.cast_sub hxz]; ring
  have hterm : ∀ k ∈ Finset.range p,
      d ^ 2 ∣ ((z ^ k * x ^ (p - 1 - k) : ℕ) : ℤ) -
        ((x : ℤ) ^ (p - 1) + (k : ℤ) * d * (x : ℤ) ^ (p - 2)) := by
    intro k hk
    have hkp : k < p := Finset.mem_range.mp hk
    cases k with
    | zero =>
      refine ⟨0, ?_⟩
      simp
    | succ m =>
      obtain ⟨q, hq⟩ := binom_succ_mod_sq (x : ℤ) d m
      refine ⟨q * (x : ℤ) ^ (p - 1 - (m + 1)), ?_⟩
      push_cast
      rw [hz, hq]
      have h1 : (x : ℤ) ^ (m + 1) * (x : ℤ) ^ (p - 1 - (m + 1)) = (x : ℤ) ^ (p - 1) := by
        rw [← pow_add, show m + 1 + (p - 1 - (m + 1)) = p - 1 by omega]
      have h2 : (x : ℤ) ^ m * (x : ℤ) ^ (p - 1 - (m + 1)) = (x : ℤ) ^ (p - 2) := by
        rw [← pow_add, show m + (p - 1 - (m + 1)) = p - 2 by omega]
      push_cast
      linear_combination h1 + ((m : ℤ) + 1) * d * h2
  have hsum_dvd := Finset.dvd_sum hterm
  have hrewrite :
      ∑ k ∈ Finset.range p, (((z ^ k * x ^ (p - 1 - k) : ℕ) : ℤ) -
        ((x : ℤ) ^ (p - 1) + (k : ℤ) * d * (x : ℤ) ^ (p - 2))) =
      ((∑ k ∈ Finset.range p, z ^ k * x ^ (p - 1 - k) : ℕ) : ℤ) -
        ((p : ℤ) * (x : ℤ) ^ (p - 1) +
          ((∑ k ∈ Finset.range p, k : ℕ) : ℤ) * d * (x : ℤ) ^ (p - 2)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← Finset.sum_mul, ← Finset.sum_mul]
    push_cast
    ring
  rwa [hrewrite] at hsum_dvd

private theorem phi_gcd_dvd_prime {x z p : ℕ} (hxz : x.Coprime z) (hxlt : x < z)
    (hp3 : 3 ≤ p) :
    Nat.gcd (z - x) (∑ k ∈ Finset.range p, z ^ k * x ^ (p - 1 - k)) ∣ p := by
  set d := z - x
  set Φ := ∑ k ∈ Finset.range p, z ^ k * x ^ (p - 1 - k)
  set g := Nat.gcd d Φ
  have hgd : g ∣ d := Nat.gcd_dvd_left d Φ
  have hgΦ : g ∣ Φ := Nat.gcd_dvd_right d Φ
  have hmod := phi_mod_diff_sq (Nat.le_of_lt hxlt) hp3
  have hd_dvd : (d : ℤ) ∣ (Φ : ℤ) - (p : ℤ) * (x : ℤ) ^ (p - 1) := by
    have hd2 : (d : ℤ) ∣ (d : ℤ) ^ 2 := ⟨(d : ℤ), by ring⟩
    have h1 := dvd_trans hd2 hmod
    have h2 : (d : ℤ) ∣ ((∑ k ∈ Finset.range p, k : ℕ) : ℤ) * (d : ℤ) * (x : ℤ) ^ (p - 2) :=
      ⟨((∑ k ∈ Finset.range p, k : ℕ) : ℤ) * (x : ℤ) ^ (p - 2), by ring⟩
    have h3 := dvd_add h1 h2
    have h4 : ((Φ : ℤ) - ((p : ℤ) * (x : ℤ) ^ (p - 1) +
        ((∑ k ∈ Finset.range p, k : ℕ) : ℤ) * (d : ℤ) * (x : ℤ) ^ (p - 2))) +
        ((∑ k ∈ Finset.range p, k : ℕ) : ℤ) * (d : ℤ) * (x : ℤ) ^ (p - 2) =
        (Φ : ℤ) - (p : ℤ) * (x : ℤ) ^ (p - 1) := by ring
    rwa [h4] at h3
  have hg_px : g ∣ p * x ^ (p - 1) := by
    have hg1 : (g : ℤ) ∣ (Φ : ℤ) - (p : ℤ) * (x : ℤ) ^ (p - 1) :=
      dvd_trans (Int.natCast_dvd_natCast.mpr hgd) hd_dvd
    have hg2 : (g : ℤ) ∣ (Φ : ℤ) := Int.natCast_dvd_natCast.mpr hgΦ
    have hg3 : (g : ℤ) ∣ (p : ℤ) * (x : ℤ) ^ (p - 1) := by
      have h4 := dvd_sub hg2 hg1
      have h5 : (Φ : ℤ) - ((Φ : ℤ) - (p : ℤ) * (x : ℤ) ^ (p - 1)) = (p : ℤ) * (x : ℤ) ^ (p - 1) := by ring
      rwa [h5] at h4
    exact Int.natCast_dvd_natCast.mp (by simpa using hg3)
  have hgx : g.Coprime x := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have h1 : Nat.gcd g x ∣ x := Nat.gcd_dvd_right g x
    have h2 : Nat.gcd g x ∣ d := dvd_trans (Nat.gcd_dvd_left g x) hgd
    have h3 : Nat.gcd g x ∣ z := by
      have hz : z = d + x := by dsimp only [d]; omega
      rw [hz]; exact dvd_add h2 h1
    have h4 : Nat.gcd g x ∣ Nat.gcd x z := Nat.dvd_gcd h1 h3
    rw [hxz.gcd_eq_one] at h4
    exact Nat.dvd_one.mp h4
  exact (hgx.pow_right (p - 1)).dvd_of_dvd_mul_right hg_px

private theorem phi_prime_dvd {x z p l : ℕ} (hxz : x.Coprime z) (hxlt : x < z)
    (hp : p.Prime) (hp_odd : Odd p) (hl : l.Prime) (hlp : l ≠ p)
    (hdvd : l ∣ ∑ k ∈ Finset.range p, z ^ k * x ^ (p - 1 - k)) :
    2 * p ∣ l - 1 := by
  have hp3 : 3 ≤ p := odd_prime_ge_three hp hp_odd
  have hnlx : ¬ l ∣ x := by
    intro hlx
    have hzx : l ∣ z ^ p - x ^ p := by
      rw [← nat_geom_sum_mul (Nat.le_of_lt hxlt) hp.pos]
      exact dvd_mul_of_dvd_right hdvd (z - x)
    have hlxp : l ∣ x ^ p := dvd_pow hlx hp.ne_zero
    have hlzp : l ∣ z ^ p := by
      have hle : x ^ p ≤ z ^ p := Nat.pow_le_pow_left (Nat.le_of_lt hxlt) p
      rw [← Nat.sub_add_cancel hle]
      exact dvd_add hzx hlxp
    have hlz : l ∣ z := hl.dvd_of_dvd_pow hlzp
    exact hl.not_dvd_one (hxz.gcd_eq_one ▸ Nat.dvd_gcd hlx hlz)
  have hnlsub : ¬ l ∣ z - x := by
    intro hlsub
    have hgcd := phi_gcd_dvd_prime hxz hxlt hp3
    have hlp' : l ∣ p := dvd_trans (Nat.dvd_gcd hlsub hdvd) hgcd
    rcases (Nat.dvd_prime hp).mp hlp' with h1 | heq
    · exact hl.ne_one h1
    · exact hlp heq
  have : Fact l.Prime := ⟨hl⟩
  have hx0 : (x : ZMod l) ≠ 0 := fun h0 => hnlx ((ZMod.natCast_eq_zero_iff x l).mp h0)
  have hzp : (z : ZMod l) ^ p = (x : ZMod l) ^ p := by
    have hdiv : l ∣ z ^ p - x ^ p := by
      rw [← nat_geom_sum_mul (Nat.le_of_lt hxlt) hp.pos]
      exact dvd_mul_of_dvd_right hdvd (z - x)
    have h0 : ((z ^ p - x ^ p : ℕ) : ZMod l) = 0 := (ZMod.natCast_eq_zero_iff _ l).mpr hdiv
    rw [Nat.cast_sub (Nat.pow_le_pow_left (Nat.le_of_lt hxlt) p), Nat.cast_pow, Nat.cast_pow] at h0
    exact sub_eq_zero.mp h0
  have hne : (z : ZMod l) / (x : ZMod l) ≠ 1 := by
    intro h1
    have hzx : (z : ZMod l) = (x : ZMod l) := (div_eq_one_iff_eq hx0).mp h1
    have h0 : ((z - x : ℕ) : ZMod l) = 0 := by
      rw [Nat.cast_sub (Nat.le_of_lt hxlt), hzx, sub_self]
    exact hnlsub ((ZMod.natCast_eq_zero_iff _ l).mp h0)
  have hpow1 : ((z : ZMod l) / (x : ZMod l)) ^ p = 1 := by
    rw [div_pow, hzp, div_self (pow_ne_zero p hx0)]
  have hnz : (z : ZMod l) ≠ 0 := by
    intro hz0
    have : (x : ZMod l) ^ p = 0 := by rw [← hzp, hz0, zero_pow hp.ne_zero]
    exact hx0 (eq_zero_of_pow_eq_zero this)
  have hpl : p ∣ l - 1 := by
    rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hpow1) with h | h
    · exfalso
      have hh := pow_orderOf_eq_one ((z : ZMod l) / (x : ZMod l))
      rw [h, pow_one] at hh
      exact hne hh
    · simpa [h] using ZMod.orderOf_dvd_card_sub_one (div_ne_zero hnz hx0)
  have h2l : 2 ∣ l - 1 := by
    have hl2 : l ≠ 2 := by
      intro hl2
      rw [hl2] at hpl
      have hle := Nat.le_of_dvd (by decide) hpl
      omega
    rcases hl.eq_two_or_odd with h2 | hodd
    · exact absurd h2 hl2
    · have := hl.two_le; omega
  have hcop2p : Nat.Coprime 2 p := (hp.coprime_iff_not_dvd.mpr (fun h => by
    have hle := Nat.le_of_dvd (by decide) h; omega)).symm
  exact hcop2p.mul_dvd_of_dvd_of_dvd h2l hpl

private theorem mod_one_of_prime_dvd {v m : ℕ} (hv : 0 < v) (hm : 2 ≤ m)
    (h : ∀ q : ℕ, q.Prime → q ∣ v → m ∣ q - 1) : v % m = 1 := by
  induction v using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn1 : n = 1
    · rw [hn1, Nat.mod_eq_of_lt (by omega)]
    · have hgt : 1 < n := by omega
      set q := n.minFac
      have hqp : q.Prime := Nat.minFac_prime (by omega)
      have hqd : q ∣ n := Nat.minFac_dvd n
      have hq1 : m ∣ q - 1 := h q hqp hqd
      have hqmod : q % m = 1 := by
        obtain ⟨k, hk⟩ := hq1
        have hq2 := hqp.two_le
        have : q = m * k + 1 := by omega
        rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      obtain ⟨r, hr⟩ := hqd
      have hrpos : 0 < r := by
        rcases Nat.eq_zero_or_pos r with rfl | hpos
        · simp at hr; omega
        · exact hpos
      have hrlt : r < n := by
        have hq2 := hqp.two_le
        nlinarith
      have hrmod : r % m = 1 := ih r hrlt hrpos (fun l hl hlr => h l hl (dvd_trans hlr ⟨q, by rw [hr, mul_comm]⟩))
      rw [hr, Nat.mul_mod, hqmod, hrmod, one_mul, Nat.mod_eq_of_lt (by omega)]

private theorem coprime_mul_eq_pow_both {a b c k : ℕ} (hcop : a.Coprime b)
    (hmul : a * b = c ^ k) : ∃ x y : ℕ, a = x ^ k ∧ b = y ^ k := by
  obtain ⟨x, hx⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.gcd_eq_one) hmul
  obtain ⟨y, hy⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.symm.gcd_eq_one)
    ((Nat.mul_comm b a).trans hmul)
  exact ⟨x, y, hx, hy⟩

private theorem coprime_of_pow_coprime {u v q : ℕ} (hq : 0 < q) (h : (u ^ q).Coprime (v ^ q)) :
    u.Coprime v := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  set l := (Nat.gcd u v).minFac
  have hlp : l.Prime := Nat.minFac_prime hne
  have hld : l ∣ Nat.gcd u v := Nat.minFac_dvd _
  have hlu : l ∣ u ^ q := dvd_pow (dvd_trans hld (Nat.gcd_dvd_left u v)) (by omega)
  have hlv : l ∣ v ^ q := dvd_pow (dvd_trans hld (Nat.gcd_dvd_right u v)) (by omega)
  exact hlp.not_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd hlu hlv)

private theorem barlow_abel_odd_prime_diff {x y z p q : ℕ}
    (hy : 0 < y) (hxz : x.Coprime z)
    (hp : p.Prime) (hp_odd : Odd p) (hq : q.Prime) (hq_odd : Odd q)
    (heq : x ^ p + y ^ q = z ^ p) :
    x < z ∧
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u.Coprime v ∧ ¬ p ∣ v ∧
      (∀ l : ℕ, l.Prime → l ∣ v → 2 * p ∣ l - 1) ∧ v % (2 * p) = 1 ∧
      ((¬ p ∣ y ∧ y = u * v ∧ ¬ p ∣ u ∧ z - x = u ^ q ∧
          ∑ k ∈ Finset.range p, z ^ k * x ^ (p - 1 - k) = v ^ q) ∨
       (p ∣ y ∧ y = p * u * v ∧ z - x = p ^ (q - 1) * u ^ q ∧
          ∑ k ∈ Finset.range p, z ^ k * x ^ (p - 1 - k) = p * v ^ q)) := by
  have hp3 : 3 ≤ p := odd_prime_ge_three hp hp_odd
  have hq3 : 3 ≤ q := odd_prime_ge_three hq hq_odd
  have hxlt : x < z := by
    by_contra hle
    have hge : z ≤ x := Nat.le_of_not_lt hle
    have hpow : z ^ p ≤ x ^ p := Nat.pow_le_pow_left hge p
    have hyq : 0 < y ^ q := pow_pos hy q
    omega
  refine ⟨hxlt, ?_⟩
  set Φ := ∑ k ∈ Finset.range p, z ^ k * x ^ (p - 1 - k)
  have hfac : (z - x) * Φ = y ^ q := by
    rw [nat_geom_sum_mul (Nat.le_of_lt hxlt) hp.pos]
    omega
  have hΦ_pos : 0 < Φ := by
    have hmul_pos : 0 < (z - x) * Φ := by rw [hfac]; exact pow_pos hy q
    exact Nat.pos_of_mul_pos_left hmul_pos
  have hgcd_p : Nat.gcd (z - x) Φ ∣ p := phi_gcd_dvd_prime hxz hxlt hp3
  by_cases hpy : p ∣ y
  · -- Ramified branch: p ∣ y
    have hp_sub : p ∣ z - x := by
      have : Fact p.Prime := ⟨hp⟩
      have hy0 : (y : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff y p).mpr hpy
      have hcast := congrArg (Nat.cast (R := ZMod p)) heq
      push_cast at hcast
      rw [hy0, zero_pow hq.ne_zero, add_zero, ZMod.pow_card, ZMod.pow_card] at hcast
      have hsub0 : ((z - x : ℕ) : ZMod p) = 0 := by
        rw [Nat.cast_sub (Nat.le_of_lt hxlt), hcast, sub_self]
      exact (ZMod.natCast_eq_zero_iff _ p).mp hsub0
    have hmod := phi_mod_diff_sq (Nat.le_of_lt hxlt) hp3
    have hp_sum : p ∣ ∑ k ∈ Finset.range p, k := by
      have h2s := two_mul_sum_range p
      obtain ⟨m, hm⟩ := hp_odd
      have h1 : 2 * ∑ k ∈ Finset.range p, k = 2 * (p * m) := by
        rw [h2s, show p - 1 = 2 * m by omega]; ring
      exact ⟨m, by omega⟩
    have hp2_Φ : (p ^ 2 : ℤ) ∣ (Φ : ℤ) - (p : ℤ) * (x : ℤ) ^ (p - 1) := by
      have hd1 : (p ^ 2 : ℤ) ∣ (((z - x : ℕ) : ℤ) ^ 2) :=
        pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr hp_sub) 2
      have h1 := dvd_trans hd1 hmod
      have h2 : (p ^ 2 : ℤ) ∣ ((∑ k ∈ Finset.range p, k : ℕ) : ℤ) * ((z - x : ℕ) : ℤ) * (x : ℤ) ^ (p - 2) := by
        obtain ⟨a1, ha1⟩ := hp_sum
        obtain ⟨a2, ha2⟩ := hp_sub
        refine ⟨(a1 : ℤ) * (a2 : ℤ) * (x : ℤ) ^ (p - 2), ?_⟩
        rw [ha1, ha2]; push_cast; ring
      have h3 := dvd_add h1 h2
      have h4 : ((Φ : ℤ) - ((p : ℤ) * (x : ℤ) ^ (p - 1) +
          ((∑ k ∈ Finset.range p, k : ℕ) : ℤ) * ((z - x : ℕ) : ℤ) * (x : ℤ) ^ (p - 2))) +
          ((∑ k ∈ Finset.range p, k : ℕ) : ℤ) * ((z - x : ℕ) : ℤ) * (x : ℤ) ^ (p - 2) =
          (Φ : ℤ) - (p : ℤ) * (x : ℤ) ^ (p - 1) := by ring
      rwa [h4] at h3
    have hp_Φ : p ∣ Φ := by
      have h1 : (p : ℤ) ∣ (Φ : ℤ) - (p : ℤ) * (x : ℤ) ^ (p - 1) :=
        dvd_trans ⟨(p : ℤ), by ring⟩ hp2_Φ
      have h2 : (p : ℤ) ∣ (p : ℤ) * (x : ℤ) ^ (p - 1) := dvd_mul_right _ _
      have h3 := dvd_add h1 h2
      have h4 : ((Φ : ℤ) - (p : ℤ) * (x : ℤ) ^ (p - 1)) + (p : ℤ) * (x : ℤ) ^ (p - 1) = (Φ : ℤ) := by ring
      rw [h4] at h3
      exact Int.natCast_dvd_natCast.mp h3
    have hnp2_Φ : ¬ p ^ 2 ∣ Φ := by
      intro hdiv
      have h1 : (p ^ 2 : ℤ) ∣ (Φ : ℤ) := by exact_mod_cast hdiv
      have h2 : (p ^ 2 : ℤ) ∣ (p : ℤ) * (x : ℤ) ^ (p - 1) := by
        have h3 := dvd_sub h1 hp2_Φ
        have h4 : (Φ : ℤ) - ((Φ : ℤ) - (p : ℤ) * (x : ℤ) ^ (p - 1)) = (p : ℤ) * (x : ℤ) ^ (p - 1) := by ring
        rwa [h4] at h3
      obtain ⟨k, hk⟩ := h2
      have hpx_int : (p : ℤ) ∣ (x : ℤ) ^ (p - 1) := by
        refine ⟨k, ?_⟩
        have hp0 : (p : ℤ) ≠ 0 := by omega
        exact mul_left_cancel₀ hp0 (by linear_combination hk)
      have hpx_pow : p ∣ x ^ (p - 1) := Int.natCast_dvd_natCast.mp (by simpa using hpx_int)
      have hpx : p ∣ x := hp.dvd_of_dvd_pow hpx_pow
      have hpz : p ∣ z := by
        have hz : z = (z - x) + x := by omega
        rw [hz]; exact dvd_add hp_sub hpx
      exact hp.not_dvd_one (hxz.gcd_eq_one ▸ Nat.dvd_gcd hpx hpz)
    obtain ⟨Φ₁, hΦ₁⟩ := hp_Φ
    have hnp_Φ₁ : ¬ p ∣ Φ₁ := by
      intro h
      obtain ⟨k, hk⟩ := h
      exact hnp2_Φ ⟨k, by rw [hΦ₁, hk]; ring⟩
    obtain ⟨y₁, hy₁⟩ := hpy
    have hcop_sub_Φ₁ : (z - x).Coprime Φ₁ := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hd : Nat.gcd (z - x) Φ₁ ∣ p := by
        have h1 : Nat.gcd (z - x) Φ₁ ∣ Φ := dvd_trans (Nat.gcd_dvd_right _ _) ⟨p, by rw [hΦ₁, mul_comm]⟩
        exact dvd_trans (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) h1) hgcd_p
      rcases (Nat.dvd_prime hp).mp hd with h1 | heq
      · exact h1
      · exfalso; exact hnp_Φ₁ (heq ▸ Nat.gcd_dvd_right _ _)
    have hfac1 : (z - x) * Φ₁ = p ^ (q - 1) * y₁ ^ q := by
      have h1 : p * ((z - x) * Φ₁) = p * (p ^ (q - 1) * y₁ ^ q) := by
        calc
          p * ((z - x) * Φ₁) = (z - x) * (p * Φ₁) := by ring
          _ = y ^ q := by rw [← hΦ₁, hfac]
          _ = p ^ q * y₁ ^ q := by rw [hy₁, mul_pow]
          _ = p * (p ^ (q - 1) * y₁ ^ q) := by
            rw [← mul_assoc, ← pow_succ', show q - 1 + 1 = q by omega]
      exact Nat.eq_of_mul_eq_mul_left hp.pos h1
    have hcop_p_Φ₁ : (p ^ (q - 1)).Coprime Φ₁ :=
      (hp.coprime_iff_not_dvd.mpr hnp_Φ₁).pow_left (q - 1)
    have hpq_sub : p ^ (q - 1) ∣ z - x := by
      have h1 : p ^ (q - 1) ∣ (z - x) * Φ₁ := ⟨y₁ ^ q, hfac1⟩
      exact hcop_p_Φ₁.dvd_of_dvd_mul_right h1
    obtain ⟨A, hA⟩ := hpq_sub
    have hAF : A * Φ₁ = y₁ ^ q := by
      have h1 : p ^ (q - 1) * (A * Φ₁) = p ^ (q - 1) * y₁ ^ q := by
        rw [← mul_assoc, ← hA, hfac1]
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos (q - 1)) h1
    have hcop_AF : A.Coprime Φ₁ := by
      rw [hA] at hcop_sub_Φ₁
      exact (Nat.coprime_mul_iff_left.mp hcop_sub_Φ₁).2
    obtain ⟨u, v, hu_eq, hv_eq⟩ := coprime_mul_eq_pow_both hcop_AF hAF
    have hcop_uv : u.Coprime v := coprime_of_pow_coprime hq.pos (by rw [← hu_eq, ← hv_eq]; exact hcop_AF)
    have hA_pos : 0 < A := by
      rcases Nat.eq_zero_or_pos A with h0 | hpos
      · rw [h0, mul_zero] at hA; omega
      · exact hpos
    have hΦ₁_pos : 0 < Φ₁ := by
      rcases Nat.eq_zero_or_pos Φ₁ with h0 | hpos
      · rw [h0, mul_zero] at hΦ₁; omega
      · exact hpos
    have hu_pos : 0 < u := by
      rcases Nat.eq_zero_or_pos u with rfl | hpos
      · rw [zero_pow hq.ne_zero] at hu_eq; omega
      · exact hpos
    have hv_pos : 0 < v := by
      rcases Nat.eq_zero_or_pos v with rfl | hpos
      · rw [zero_pow hq.ne_zero] at hv_eq; omega
      · exact hpos
    have hnp_v : ¬ p ∣ v := fun h => hnp_Φ₁ (by rw [hv_eq]; exact dvd_pow h hq.ne_zero)
    have hy1_eq : y₁ = u * v := by
      have hpow_eq : y₁ ^ q = (u * v) ^ q := by rw [mul_pow, ← hu_eq, ← hv_eq, hAF]
      exact (Nat.pow_left_inj hq.ne_zero).mp hpow_eq
    have hprime_v : ∀ l : ℕ, l.Prime → l ∣ v → 2 * p ∣ l - 1 := by
      intro l hl hlv
      have hl_ne : l ≠ p := fun h => hnp_v (h ▸ hlv)
      have hlΦ : l ∣ Φ := by
        rw [hΦ₁, hv_eq]
        exact dvd_mul_of_dvd_right (dvd_pow hlv hq.ne_zero) p
      exact phi_prime_dvd hxz hxlt hp hp_odd hl hl_ne hlΦ
    have hv_mod : v % (2 * p) = 1 := mod_one_of_prime_dvd hv_pos (by omega) hprime_v
    refine ⟨u, v, hu_pos, hv_pos, hcop_uv, hnp_v, hprime_v, hv_mod, Or.inr ?_⟩
    refine ⟨⟨y₁, hy₁⟩, ?_, ?_, ?_⟩
    · rw [hy₁, hy1_eq]; ring
    · rw [hA, hu_eq]
    · rw [hΦ₁, hv_eq]
  · -- Unramified branch: ¬ p ∣ y
    have hcop_sub_Φ : (z - x).Coprime Φ := by
      rw [Nat.coprime_iff_gcd_eq_one]
      rcases (Nat.dvd_prime hp).mp hgcd_p with h1 | heq
      · exact h1
      · exfalso
        have hp_yq : p ∣ y ^ q := by
          rw [← hfac]
          exact dvd_mul_of_dvd_left (heq ▸ Nat.gcd_dvd_left (z - x) Φ) Φ
        exact hpy (hp.dvd_of_dvd_pow hp_yq)
    obtain ⟨u, v, hu_eq, hv_eq⟩ := coprime_mul_eq_pow_both hcop_sub_Φ hfac
    have hcop_uv : u.Coprime v := coprime_of_pow_coprime hq.pos (by rw [← hu_eq, ← hv_eq]; exact hcop_sub_Φ)
    have hu_pos : 0 < u := by
      rcases Nat.eq_zero_or_pos u with rfl | hpos
      · rw [zero_pow hq.ne_zero] at hu_eq; omega
      · exact hpos
    have hv_pos : 0 < v := by
      rcases Nat.eq_zero_or_pos v with rfl | hpos
      · rw [zero_pow hq.ne_zero] at hv_eq; omega
      · exact hpos
    have hy_eq : y = u * v := by
      have hpow_eq : y ^ q = (u * v) ^ q := by rw [mul_pow, ← hu_eq, ← hv_eq, hfac]
      exact (Nat.pow_left_inj hq.ne_zero).mp hpow_eq
    have hnp_u : ¬ p ∣ u := fun h => hpy (by rw [hy_eq]; exact dvd_mul_of_dvd_left h v)
    have hnp_v : ¬ p ∣ v := fun h => hpy (by rw [hy_eq]; exact dvd_mul_of_dvd_right h u)
    have hprime_v : ∀ l : ℕ, l.Prime → l ∣ v → 2 * p ∣ l - 1 := by
      intro l hl hlv
      have hl_ne : l ≠ p := fun h => hnp_v (h ▸ hlv)
      have hlΦ : l ∣ Φ := by rw [hv_eq]; exact dvd_pow hlv hq.ne_zero
      exact phi_prime_dvd hxz hxlt hp hp_odd hl hl_ne hlΦ
    have hv_mod : v % (2 * p) = 1 := mod_one_of_prime_dvd hv_pos (by omega) hprime_v
    exact ⟨u, v, hu_pos, hv_pos, hcop_uv, hnp_v, hprime_v, hv_mod,
      Or.inl ⟨hpy, hy_eq, hnp_u, hu_eq, hv_eq⟩⟩

private theorem odd_gt_odd_ge {i j : ℕ} (hi : Odd i) (hj : Odd j) (hi3 : 3 ≤ i) (hij : i < j) :
    5 ≤ j := by
  obtain ⟨ki, hki⟩ := hi
  obtain ⟨kj, hkj⟩ := hj
  omega

private theorem odd_ne3_ge5 {p : ℕ} (hp : Odd p) (hp3 : 3 ≤ p) (hne : p ≠ 3) : 5 ≤ p := by
  obtain ⟨k, hk⟩ := hp; omega

private theorem odd_gt5_ge7 {i j : ℕ} (hi : Odd i) (hj : Odd j) (hi5 : 5 ≤ i) (hij : i < j) :
    7 ≤ j := by
  obtain ⟨ki, hki⟩ := hi
  obtain ⟨kj, hkj⟩ := hj
  omega

private theorem three_le_of_five_le {n : ℕ} (h : 5 ≤ n) : 3 ≤ n := by omega

private theorem five_le_of_seven_le {n : ℕ} (h : 7 ≤ n) : 5 ≤ n := by omega

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 a b c i j r ha hb hc hab ⟨hiP, hiO⟩ ⟨hjP, hjO⟩ ⟨hrP, hrO⟩ hij
    ⟨hac, hbc⟩ hbounds hpar hec heq
  have hi3 : 3 ≤ i := odd_prime_ge_three hiP hiO
  have hj5 : 5 ≤ j := odd_gt_odd_ge hiO hjO hi3 hij
  have hj3 : 3 ≤ j := three_le_of_five_le hj5
  have hr3 : 3 ≤ r := odd_prime_ge_three hrP hrO
  have hmod8_a : Even a → b % 8 = c % 8 := by
    intro hea
    have hbc_odd : Odd b ∧ Odd c := by
      rcases hpar with ⟨_, hbo, hco⟩ | ⟨hao, _, _⟩ | ⟨hao, _, _⟩
      · exact ⟨hbo, hco⟩
      · exact absurd hea (fun h => not_even_and_odd h hao)
      · exact absurd hea (fun h => not_even_and_odd h hao)
    have h8a : 8 ∣ a ^ i := by simpa using even_pow_dvd hea hi3
    have hmod := mod_eq_of_add_eq_and_dvd heq h8a
    rw [odd_pow_odd_mod8 hbc_odd.1 hjO, odd_pow_odd_mod8 hbc_odd.2 hrO] at hmod
    exact hmod
  have hmod8_b : Even b → a % 8 = c % 8 ∧ a ^ i % 32 = c ^ r % 32 := by
    intro heb
    have hac_odd : Odd a ∧ Odd c := by
      rcases hpar with ⟨_, hbo, _⟩ | ⟨hao, _, hco⟩ | ⟨_, hbo, _⟩
      · exact absurd heb (fun h => not_even_and_odd h hbo)
      · exact ⟨hao, hco⟩
      · exact absurd heb (fun h => not_even_and_odd h hbo)
    have h8b : 8 ∣ b ^ j := by simpa using even_pow_dvd heb hj3
    have h32b : 32 ∣ b ^ j := by simpa using even_pow_dvd heb hj5
    have hmod8 := mod_eq_of_add_eq_and_dvd_right heq h8b
    rw [odd_pow_odd_mod8 hac_odd.1 hiO, odd_pow_odd_mod8 hac_odd.2 hrO] at hmod8
    exact ⟨hmod8, mod_eq_of_add_eq_and_dvd_right heq h32b⟩
  have hmod3 : (a + b) % 3 = c % 3 := by
    have h1 := congrArg (fun n => n % 3) heq
    rw [Nat.add_mod, pow_odd_mod3 hiO, pow_odd_mod3 hjO, ← Nat.add_mod, pow_odd_mod3 hrO] at h1
    exact h1
  by_cases hri : r = i
  · subst r
    obtain ⟨hac_lt, u, v, hu, hv, huv, hniv, hqv, hvmod, hbranch⟩ :=
      barlow_abel_odd_prime_diff hb hac hiP hiO hjP hjO heq
    exact h1 a b c i j u v ha hb hc hac_lt hab ⟨hiP, hiO, hi3⟩ ⟨hjP, hjO, hj5⟩ hij
      ⟨hac, hbc⟩ hbounds hpar hmod8_a hmod8_b hec hmod3 hu hv huv hniv hqv hvmod hbranch heq
  · by_cases hrj : r = j
    · subst r
      obtain ⟨hbc_lt, u, v, hu, hv, huv, hnjv, hqv, hvmod, hbranch⟩ :=
        barlow_abel_odd_prime_diff ha hbc hjP hjO hiP hiO ((Nat.add_comm _ _).trans heq)
      exact h2 a b c i j u v ha hb hc hbc_lt hab ⟨hiP, hiO, hi3⟩ ⟨hjP, hjO, hj5⟩ hij
        ⟨hac, hbc⟩ hbounds hpar hmod8_a hmod8_b hec hmod3 hu hv huv hnjv hqv hvmod hbranch heq
    · by_cases h3ir : i = 3 ∨ r = 3
      · have hcase3 : (i = 3 ∧ 5 ≤ r) ∨ (r = 3 ∧ 5 ≤ i ∧ 7 ≤ j) := by
          rcases h3ir with hi_eq | hr_eq
          · left
            have hr_ne3 : r ≠ 3 := fun h => hri (h.trans hi_eq.symm)
            exact ⟨hi_eq, odd_ne3_ge5 hrO hr3 hr_ne3⟩
          · right
            have hi_ne3 : i ≠ 3 := fun h => hri (hr_eq.trans h.symm)
            have hi5 : 5 ≤ i := odd_ne3_ge5 hiO hi3 hi_ne3
            exact ⟨hr_eq, hi5, odd_gt5_ge7 hiO hjO hi5 hij⟩
        have h27a : 3 ∣ a → b ^ j % 27 = c ^ r % 27 := fun h =>
          mod_eq_of_add_eq_and_dvd heq (by simpa using dvd_pow_of_ge h hi3)
        have h27b : 3 ∣ b → a ^ i % 27 = c ^ r % 27 := fun h =>
          mod_eq_of_add_eq_and_dvd_right heq (by simpa using dvd_pow_of_ge h hj3)
        have h27c : 3 ∣ c → (a ^ i + b ^ j) % 27 = 0 := fun h => by
          rw [heq]; exact Nat.mod_eq_zero_of_dvd (by simpa using dvd_pow_of_ge h hr3)
        exact h3 a b c i j r ha hb hc hab ⟨hiP, hiO⟩ ⟨hjP, hjO, hj5⟩ ⟨hrP, hrO⟩ hij hri hrj
          hcase3 ⟨hac, hbc⟩ hbounds hpar hmod8_a hmod8_b hec hmod3 h27a h27b h27c heq
      · have hi_ne3 : i ≠ 3 := fun h => h3ir (Or.inl h)
        have hr_ne3 : r ≠ 3 := fun h => h3ir (Or.inr h)
        have hi5 : 5 ≤ i := odd_ne3_ge5 hiO hi3 hi_ne3
        have hj7 : 7 ≤ j := odd_gt5_ge7 hiO hjO hi5 hij
        have hr5 : 5 ≤ r := odd_ne3_ge5 hrO hr3 hr_ne3
        have hmod32_a : Even a → b % 8 = c % 8 ∧ b ^ j % 32 = c ^ r % 32 := fun hea =>
          ⟨hmod8_a hea, mod_eq_of_add_eq_and_dvd heq (by simpa using even_pow_dvd hea hi5)⟩
        have hmod32_c : Even c → 8 ∣ a + b ∧ (a ^ i + b ^ j) % 32 = 0 := fun hec' =>
          ⟨hec hec', by rw [heq]; exact Nat.mod_eq_zero_of_dvd (by simpa using even_pow_dvd hec' hr5)⟩
        have h243a : 3 ∣ a → b ^ j % 243 = c ^ r % 243 := fun h =>
          mod_eq_of_add_eq_and_dvd heq (by simpa using dvd_pow_of_ge h hi5)
        have h243b : 3 ∣ b → a ^ i % 243 = c ^ r % 243 := fun h =>
          mod_eq_of_add_eq_and_dvd_right heq (by simpa using dvd_pow_of_ge h (five_le_of_seven_le hj7))
        have h243c : 3 ∣ c → (a ^ i + b ^ j) % 243 = 0 := fun h => by
          rw [heq]; exact Nat.mod_eq_zero_of_dvd (by simpa using dvd_pow_of_ge h hr5)
        exact h4 a b c i j r ha hb hc hab ⟨hiP, hiO, hi5⟩ ⟨hjP, hjO, hj7⟩ ⟨hrP, hrO, hr5⟩
          hij hri hrj ⟨hac, hbc⟩ hbounds hpar hmod32_a hmod8_b hmod32_c hmod3
          h243a h243b h243c heq

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H3_R1
