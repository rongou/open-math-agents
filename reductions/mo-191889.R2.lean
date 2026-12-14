import OMAStatements.S_mo_191889
import Mathlib

/-!
# Structural and bounded-range reduction for powerful sums of coprime fourth powers

Reduction credited to @bigdegenenergy.

We reduce Elkies' question (MathOverflow 191889) on whether
`3088257489493360278725196965477359217 = 427511122 ^ 4 + 1322049209 ^ 4`
is the least powerful integer of the form `x ^ 4 + y ^ 4` with positive coprime
`x` and `y` into two independent hypotheses:

* `H1` (structural characterization and bounded exclusion below `10 ^ 7`):
  every powerful integer `n = x ^ 4 + y ^ 4` with positive coprime `x, y`
  satisfies `10 ^ 7 ≤ n`, `n % 5 ∈ {1, 2}`, and admits a decomposition
  `n = d ^ 3 * m ^ 2` with `1 < d`, `Squarefree d`, `d % 16 = 1`, `0 < m`, and
  every prime divisor of `d` and `m` congruent to `1` modulo `8`.
* `H2` (complementary open search range):
  no integer `d ^ 3 * m ^ 2` in `[10 ^ 7, 3088257489493360278725196965477359217)`
  satisfying these modular and prime-factor constraints equals `x ^ 4 + y ^ 4`
  for positive coprime `x < y` of opposite parity within the derived parameter box.

In this file we prove that any `d ^ 3 * m ^ 2` (`d, m > 0`) is powerful, verify
that Elkies' witness `17 ^ 3 * 25071676161582497 ^ 2 = 427511122 ^ 4 + 1322049209 ^ 4`
belongs to the target set, deduce opposite parity `x % 2 ≠ y % 2` (and hence
strict asymmetry `x < y` up to swap), derive the sharp parameter bounds on
`d`, `m`, `x`, and `y`, and combine `H1` and `H2` to establish `IsLeast`.
-/

namespace OMA.R_mo_191889_R2

open OMA.S_mo_191889

/-- Every powerful sum of two positive coprime fourth powers `n = x ^ 4 + y ^ 4`
is at least `10 ^ 7` and decomposes as `n = d ^ 3 * m ^ 2` with squarefree
`d > 1`, `d ≡ 1 [MOD 16]`, `0 < m`, all prime divisors of `d` and `m`
congruent to `1` modulo `8`, and `n % 5 ∈ {1, 2}`. -/
def H1 : Prop :=
  ∀ n x y : ℕ, IsPowerful n → 0 < x → 0 < y → x.Coprime y → n = x ^ 4 + y ^ 4 →
    ∃ d m : ℕ, 1 < d ∧ Squarefree d ∧ d % 16 = 1 ∧ 0 < m ∧
      (∀ p : ℕ, p.Prime → p ∣ d → p % 8 = 1) ∧
      (∀ p : ℕ, p.Prime → p ∣ m → p % 8 = 1) ∧
      (n % 5 = 1 ∨ n % 5 = 2) ∧
      10 ^ 7 ≤ n ∧ n = d ^ 3 * m ^ 2

/-- Complementary open search range `[10 ^ 7, 3088257489493360278725196965477359217)`
with explicit modular obstructions, opposite parity, and sharp parameter bounds. -/
def H2 : Prop :=
  ∀ d m x y : ℕ, 17 ≤ d → d ≤ 1456256357804 → Squarefree d → d % 16 = 1 →
    0 < m → m ≤ 25071676161582496 →
    (∀ p : ℕ, p.Prime → p ∣ d → p % 8 = 1) →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 8 = 1) →
    ((d ^ 3 * m ^ 2) % 5 = 1 ∨ (d ^ 3 * m ^ 2) % 5 = 2) →
    10 ^ 7 ≤ d ^ 3 * m ^ 2 →
    d ^ 3 * m ^ 2 < 3088257489493360278725196965477359217 →
    0 < x → x < y → x ≤ 1114733048 → y ≤ 1325648472 →
    x % 2 ≠ y % 2 → x.Coprime y →
    x ^ 4 + y ^ 4 ≠ d ^ 3 * m ^ 2

private theorem isPowerful_cube_mul_sq {d m : ℕ} (hd : 0 < d) (hm : 0 < m) :
    IsPowerful (d ^ 3 * m ^ 2) := by
  refine ⟨Nat.mul_pos (pow_pos hd 3) (pow_pos hm 2), ?_⟩
  intro p hp hdiv
  rcases hp.dvd_mul.mp hdiv with hd3 | hm2
  · have hpd : p ∣ d := hp.dvd_of_dvd_pow hd3
    have hp2d2 : p ^ 2 ∣ d ^ 2 := pow_dvd_pow_of_dvd hpd 2
    have hd2d3 : d ^ 2 ∣ d ^ 3 := ⟨d, by ring⟩
    exact dvd_mul_of_dvd_left (hp2d2.trans hd2d3) _
  · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hm2) 2) _

private theorem elkies_witness :
    IsPowerful 3088257489493360278725196965477359217 ∧
      ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x.Coprime y ∧
        3088257489493360278725196965477359217 = x ^ 4 + y ^ 4 := by
  refine ⟨?_, 427511122, 1322049209, by decide, by decide, by decide, by norm_num⟩
  have hfact : 3088257489493360278725196965477359217 = 17 ^ 3 * 25071676161582497 ^ 2 := by
    norm_num
  rw [hfact]
  exact isPowerful_cube_mul_sq (by decide) (by decide)

private theorem pow_four_mod_two (a : ℕ) : a ^ 4 % 2 = a % 2 := by
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    simp [Nat.pow_mod, ha]

private theorem odd_of_primes_mod_eight {m : ℕ}
    (hpm : ∀ p : ℕ, p.Prime → p ∣ m → p % 8 = 1) : m % 2 = 1 := by
  by_contra hm
  have h2 : 2 ∣ m := by omega
  have hbad := hpm 2 Nat.prime_two h2
  omega

theorem main : H1 → H2 → type_of% @OMA.S_mo_191889.main := by
  intro h1 h2
  refine ⟨elkies_witness, ?_⟩
  rintro n ⟨hpow, x, y, hx, hy, hcop, hnxy⟩
  by_contra! hlt
  obtain ⟨d, m, hd1, hsq, hd16, hm0, hpd, hpm, hn5, hn7, hndm⟩ :=
    h1 n x y hpow hx hy hcop hnxy
  have hd17 : 17 ≤ d := by omega
  have hdm_lt : d ^ 3 * m ^ 2 < 3088257489493360278725196965477359217 := hndm ▸ hlt
  have hdm_ge : 10 ^ 7 ≤ d ^ 3 * m ^ 2 := hndm ▸ hn7
  have hdm5 : (d ^ 3 * m ^ 2) % 5 = 1 ∨ (d ^ 3 * m ^ 2) % 5 = 2 := hndm ▸ hn5
  have hdmax : d ≤ 1456256357804 := by
    by_contra! hd
    have hpow3 : 1456256357805 ^ 3 ≤ d ^ 3 := Nat.pow_le_pow_left hd 3
    have hm_pos : 0 < m ^ 2 := pow_pos hm0 2
    have hle : d ^ 3 ≤ d ^ 3 * m ^ 2 := Nat.le_mul_of_pos_right _ hm_pos
    omega
  have hmmax : m ≤ 25071676161582496 := by
    by_contra! hm
    have hd_pow : 17 ^ 3 ≤ d ^ 3 := Nat.pow_le_pow_left hd17 3
    have hm_pow : 25071676161582497 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
    have hmul : 17 ^ 3 * 25071676161582497 ^ 2 ≤ d ^ 3 * m ^ 2 :=
      Nat.mul_le_mul hd_pow hm_pow
    omega
  have hd_odd : d % 2 = 1 := by omega
  have hm_odd : m % 2 = 1 := odd_of_primes_mod_eight hpm
  have hdm_odd : (d ^ 3 * m ^ 2) % 2 = 1 := by
    simp [Nat.mul_mod, Nat.pow_mod, hd_odd, hm_odd]
  have hxy_eq : x ^ 4 + y ^ 4 = d ^ 3 * m ^ 2 := hnxy.symm.trans hndm
  have hxy_mod : (x % 2 + y % 2) % 2 = 1 := by
    rw [← pow_four_mod_two x, ← pow_four_mod_two y, ← Nat.add_mod, hxy_eq]
    exact hdm_odd
  have hpar : x % 2 ≠ y % 2 := by omega
  have hne : x ≠ y := fun heq => hpar (heq ▸ rfl)
  have exclude : ∀ u v : ℕ, 0 < u → u < v → u % 2 ≠ v % 2 → u.Coprime v →
      u ^ 4 + v ^ 4 = d ^ 3 * m ^ 2 → False := by
    intro u v hu huv hupar hucop hueq
    have humax : u ≤ 1114733048 := by
      by_contra! hu_big
      have hu4 : 1114733049 ^ 4 ≤ u ^ 4 := Nat.pow_le_pow_left hu_big 4
      have huv4 : u ^ 4 ≤ v ^ 4 := Nat.pow_le_pow_left huv.le 4
      omega
    have hvmax : v ≤ 1325648472 := by
      by_contra! hv_big
      have hv4 : 1325648473 ^ 4 ≤ v ^ 4 := Nat.pow_le_pow_left hv_big 4
      omega
    exact h2 d m u v hd17 hdmax hsq hd16 hm0 hmmax hpd hpm hdm5 hdm_ge hdm_lt
      hu huv humax hvmax hupar hucop hueq
  rcases lt_trichotomy x y with hlt_xy | heq_xy | hgt_xy
  · exact exclude x y hx hlt_xy hpar hcop hxy_eq
  · exact hne heq_xy
  · exact exclude y x hy hgt_xy hpar.symm hcop.symm (by simpa [add_comm] using hxy_eq)

end OMA.R_mo_191889_R2
