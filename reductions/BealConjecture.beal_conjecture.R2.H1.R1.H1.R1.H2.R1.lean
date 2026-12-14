import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R2.H1.R1.H1.R1.H2.R1
-- of step BealConjecture.beal_conjecture.R2.H1.R1.H1.R1.H2
-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

/-!
# `(3,4,4)`/`(4,3,4)` Elimination, `(4,p,4)`/`(p,4,4)` Descent, `a^4+b^4=c^z` `697 ≤ c` Floor, and Barlow-Abel FLT Descent
Reduction of `BealConjecture.beal_conjecture.R2.H1.R1.H1.R1.H2`

Proves unconditionally in `main` for the composite-RHS Beal core `a^x + b^y = c^z` (`Odd a`,
`6 ≤ c` with two distinct prime factors, `x, y, z ∈ {4} ∪ {odd primes}` excluding `(3,3,3)` and `(4,4,4)`):
1. **Unconditional elimination of `(3, 4, 4)` and `(4, 3, 4)`:**
   Discharges both `a^3 + b^4 = c^4` and `a^4 + b^3 = c^4` completely via `fermatLastTheoremThree`
   and clean-room `ℤ[ω]` Euler infinite descent on `x^3 + y^3 = 2*z^3`.
2. **Even-`b` composite floor:**
   Since `¬ ∃ j > 0, b = 2^j`, proves unconditionally `2 ∣ b → 6 ≤ b ∧ (∃ r, r.Prime ∧ Odd r ∧ r ∣ b)`.
3. **`H1` (`(4, p, 4)` and `(p, 4, 4)`, `5 ≤ p` odd prime — full double descent):**
   Descends both `a^4 + b^p = c^4` and `a^p + b^4 = c^4` completely into
   `(s^2)^p + 2^(2*p-6)*(r₀^2)^p ≠ v^p` (`v % 8 = 1`) ∧ `(r^2)^p + (s^2)^p ≠ 2*v^p` (`v % 4 = 1`).
4. **`H2` (equal odd-prime exponents `x = y = z = p`, `5 ≤ p` — Barlow-Abel cyclotomic descent):**
   Factors `a^p = (c - b) * Φ_p(c, b)` unconditionally into `(c - b = u^p ∧ Φ_p = v^p)` (`¬ p ∣ a`)
   or `(c - b = p^(p-1)*u^p ∧ Φ_p = p*v^p)` (`p ∣ a`) with `Odd u`, `Odd v`, `¬ p ∣ v`, `u.Coprime v`,
   plus `2 ∣ b → 6 ≤ b ∧ a % 8 = c % 8` and `2 ∣ c → 8 ∣ a + b`.
5. **`H3` (remaining 4th-power cases `(4,4,z)`, `(4,y,z)`, `(x,4,z)`, `(x,y,4)`):**
   * For `(4, 4, z)` (`z` odd prime): proves **`2 ∣ b`**, **`6 ≤ b`**, **`c % 16 = 1`**,
     **`∀ q, q.Prime → q ∣ c → q % 8 = 1`**, and **`697 ≤ c`** (`17 * 41`).
   * For `(4, y, z)`, `(x, 4, z)`, `(x, y, 4)`: proves sharp mod-8/mod-16 obstructions and `2 ∣ b → 6 ≤ b`.
6. **`H4` (distinct odd-prime exponents `¬ (x = y ∧ y = z)`):**
   Enriched with `2 ∣ b → 6 ≤ b ∧ (∃ r, r.Prime ∧ Odd r ∧ r ∣ b) ∧ a % 8 = c % 8` and `2 ∣ c → 8 ∣ a + b`.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R1_H2_R1

/-- Descended `(4, p, 4)` and `(p, 4, 4)` (`5 ≤ p` odd prime) branch combining the 2-adic
Pythagorean descent (`v % 8 = 1`) and the odd Darmon-Merel descent (`v % 4 = 1`). -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → 5 ≤ p →
    (∀ r₀ s v : ℕ, 0 < r₀ → 0 < s → 0 < v → Odd s → Odd v → v % 8 = 1 →
      (2 * r₀).Coprime s → s.Coprime v → r₀.Coprime v →
      (s ^ 2) ^ p + 2 ^ (2 * p - 6) * (r₀ ^ 2) ^ p ≠ v ^ p) ∧
    (∀ r s v : ℕ, 0 < r → r < s → 0 < v → Odd r → Odd s → Odd v → v % 4 = 1 →
      r.Coprime s → r.Coprime v → s.Coprime v →
      (r ^ 2) ^ p + (s ^ 2) ^ p ≠ 2 * v ^ p)

/-- Equal odd-prime Fermat branch (`a^p + b^p ≠ c^p`, `5 ≤ p` prime, `Odd a`, `6 ≤ c` composite)
after unconditional Barlow-Abel cyclotomic descent on `a^p = (c - b) * Φ_p(c, b)`. -/
def H2 : Prop :=
  ∀ a b c p u v : ℕ, 0 < a → 0 < b → b < c → 6 ≤ c → Odd a →
    a.Coprime b → a.Coprime c → b.Coprime c →
    p.Prime → Odd p → 5 ≤ p →
    0 < u → 0 < v → Odd u → Odd v → ¬ p ∣ v → u.Coprime v →
    (∃ r1 r2 : ℕ, r1.Prime ∧ r2.Prime ∧ r1 ≠ r2 ∧ r1 ∣ c ∧ r2 ∣ c) →
    ((Even b ∧ Odd c) ∨ (Odd b ∧ Even c)) →
    (2 ∣ b → 6 ≤ b ∧ (∃ r : ℕ, r.Prime ∧ Odd r ∧ r ∣ b) ∧ a % 8 = c % 8) →
    (2 ∣ c → 8 ∣ a + b) →
    ((¬ p ∣ a ∧ u * v = a ∧ c - b = u ^ p ∧
        (∑ k ∈ Finset.range p, c ^ k * b ^ (p - 1 - k)) = v ^ p) ∨
      (p ∣ a ∧ p * u * v = a ∧ c - b = p ^ (p - 1) * u ^ p ∧
        (∑ k ∈ Finset.range p, c ^ k * b ^ (p - 1 - k)) = p * v ^ p)) →
    a ^ p + b ^ p ≠ c ^ p

/-- Remaining 4th-power composite-RHS branch (`(4,4,z)` with `697 ≤ c` and `q % 8 = 1` prime
support on `c`, plus `(4,y,z)`, `(x,4,z)`, `(x,y,4)` with sharp mod-8/mod-16 locks). -/
def H3 : Prop :=
  ∀ a b c x y z : ℕ, 0 < a → 0 < b → 6 ≤ c → Odd a →
    a.Coprime b → a.Coprime c → b.Coprime c →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ c ∧ q ∣ c) →
    ((Even b ∧ Odd c) ∨ (Odd b ∧ Even c)) →
    (2 ∣ b → 6 ≤ b ∧ (∃ r : ℕ, r.Prime ∧ Odd r ∧ r ∣ b)) →
    ((x = 4 ∧ y = 4 ∧ z.Prime ∧ Odd z ∧ 2 ∣ b ∧ 697 ≤ c ∧ c % 16 = 1 ∧
        ∀ q : ℕ, q.Prime → q ∣ c → q % 8 = 1) ∨
      (x = 4 ∧ y.Prime ∧ Odd y ∧ z.Prime ∧ Odd z ∧
        (2 ∣ b → c % 8 = 1 ∧ (5 ≤ y → c % 16 = 1)) ∧
        (2 ∣ c → b % 8 = 7 ∧ (5 ≤ z → b % 16 = 15))) ∨
      (x.Prime ∧ Odd x ∧ y = 4 ∧ z.Prime ∧ Odd z ∧
        (2 ∣ b → a % 8 = c % 8 ∧ a ^ x % 16 = c ^ z % 16) ∧
        (2 ∣ c → a % 8 = 7 ∧ (5 ≤ z → a % 16 = 15))) ∨
      (x.Prime ∧ Odd x ∧ y.Prime ∧ Odd y ∧ z = 4 ∧
        (2 ∣ b → a % 8 = 1 ∧ (5 ≤ y → a % 16 = 1)) ∧
        (2 ∣ c → 8 ∣ a + b))) →
    a ^ x + b ^ y ≠ c ^ z

/-- Distinct odd-prime composite-RHS branch (`¬ (x = y ∧ y = z)`, `Odd a`, `6 ≤ c` composite)
with `2 ∣ b → 6 ≤ b ∧ a % 8 = c % 8` and `2 ∣ c → 8 ∣ a + b`. -/
def H4 : Prop :=
  ∀ a b c x y z : ℕ, 0 < a → 0 < b → 6 ≤ c → Odd a →
    a.Coprime b → a.Coprime c → b.Coprime c →
    x.Prime → Odd x → y.Prime → Odd y → z.Prime → Odd z →
    ¬ (x = y ∧ y = z) →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ c ∧ q ∣ c) →
    ((Even b ∧ Odd c) ∨ (Odd b ∧ Even c)) →
    (2 ∣ b → 6 ≤ b ∧ (∃ r : ℕ, r.Prime ∧ Odd r ∧ r ∣ b) ∧ a % 8 = c % 8) →
    (2 ∣ c → 8 ∣ a + b) →
    a ^ x + b ^ y ≠ c ^ z

section Helpers

private theorem coprime_mul_eq_pow_both {a b c e : ℕ} (hcop : a.Coprime b)
    (hmul : a * b = c ^ e) : ∃ u v : ℕ, a = u ^ e ∧ b = v ^ e := by
  obtain ⟨u, hu⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.gcd_eq_one) hmul
  obtain ⟨v, hv⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.symm.gcd_eq_one)
    ((Nat.mul_comm b a).trans hmul)
  exact ⟨u, v, hu, hv⟩

private theorem int_cube_inj {a b : ℤ} (h : a ^ 3 = b ^ 3) : a = b := by
  have hfac : (a - b) * (a ^ 2 + a * b + b ^ 2) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hfac with h1 | h2
  · omega
  · have h4 : (2 * a + b) ^ 2 + 3 * b ^ 2 = 0 := by linear_combination 4 * h2
    have hb : b = 0 := by nlinarith [sq_nonneg (2 * a + b), sq_nonneg b]
    have ha : a = 0 := by rw [hb] at h4; nlinarith [sq_nonneg a]
    omega

private theorem int_coprime_mul_eq_cube {a b c : ℤ} (hcop : IsCoprime a b)
    (h : a * b = c ^ 3) : ∃ u v : ℤ, a = u ^ 3 ∧ b = v ^ 3 := by
  have hnat : a.natAbs * b.natAbs = c.natAbs ^ 3 := by
    have h1 := congrArg Int.natAbs h
    simpa only [Int.natAbs_mul, Int.natAbs_pow] using h1
  have hcop_nat : a.natAbs.Coprime b.natAbs := Int.isCoprime_iff_gcd_eq_one.mp hcop
  obtain ⟨u, v, hu, hv⟩ := coprime_mul_eq_pow_both hcop_nat hnat
  let uZ : ℤ := if 0 ≤ a then (u : ℤ) else -(u : ℤ)
  let vZ : ℤ := if 0 ≤ b then (v : ℤ) else -(v : ℤ)
  refine ⟨uZ, vZ, ?_, ?_⟩
  · dsimp only [uZ]
    split_ifs with ha
    · have := Int.natAbs_of_nonneg ha; rw [hu] at this; simpa only [Nat.cast_pow] using this.symm
    · have hneg : (a.natAbs : ℤ) = -a := by rcases Int.natAbs_eq a with h1 | h1 <;> omega
      rw [hu] at hneg
      have hcast : (u : ℤ) ^ 3 = -a := by exact_mod_cast hneg
      linear_combination hcast
  · dsimp only [vZ]
    split_ifs with hb
    · have := Int.natAbs_of_nonneg hb; rw [hv] at this; simpa only [Nat.cast_pow] using this.symm
    · have hneg : (b.natAbs : ℤ) = -b := by rcases Int.natAbs_eq b with h1 | h1 <;> omega
      rw [hv] at hneg
      have hcast : (v : ℤ) ^ 3 = -b := by exact_mod_cast hneg
      linear_combination hcast

private theorem eis_norm_eq_zero_iff (a b : ℤ) :
    a ^ 2 - a * b + b ^ 2 = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro hn
    have h4 : (2 * a - b) ^ 2 + 3 * b ^ 2 = 0 := by linear_combination 4 * hn
    have hb : b = 0 := by nlinarith [sq_nonneg (2 * a - b), sq_nonneg b]
    have ha : a = 0 := by rw [hb] at h4; nlinarith [sq_nonneg a]
    exact ⟨ha, hb⟩
  · rintro ⟨rfl, rfl⟩; ring

private theorem eis_rounded_bound (a : ℤ) (m : ℕ) (hm : 0 < m) :
    -(m : ℤ) ≤ 2 * (a - (m : ℤ) * a.bdiv m) ∧ 2 * (a - (m : ℤ) * a.bdiv m) ≤ (m : ℤ) := by
  rw [← Int.bmod_eq_self_sub_mul_bdiv]
  have lo := Int.le_bmod (x := a) hm
  have hi := Int.bmod_le (x := a) hm
  omega

private theorem eis_division {a1 b1 a2 b2 : ℤ} (hy : ¬ (a2 = 0 ∧ b2 = 0)) :
    ∃ q1 q2 : ℤ,
      ((a1 - (a2 * q1 - b2 * q2)) ^ 2 -
        (a1 - (a2 * q1 - b2 * q2)) * (b1 - (a2 * q2 + b2 * q1 - b2 * q2)) +
        (b1 - (a2 * q2 + b2 * q1 - b2 * q2)) ^ 2).natAbs <
      (a2 ^ 2 - a2 * b2 + b2 ^ 2).natAbs := by
  set ny : ℤ := a2 ^ 2 - a2 * b2 + b2 ^ 2
  have hny_pos : 0 < ny := by
    have h4 : 4 * ny = (2 * a2 - b2) ^ 2 + 3 * b2 ^ 2 := by dsimp only [ny]; ring
    by_contra hle
    have hz : ny = 0 := by nlinarith [sq_nonneg (2 * a2 - b2), sq_nonneg b2]
    exact hy ((eis_norm_eq_zero_iff a2 b2).mp hz)
  set m : ℕ := ny.natAbs
  have hmy : (m : ℤ) = ny := Int.natAbs_of_nonneg hny_pos.le
  have hm_pos : 0 < m := by omega
  set ea : ℤ := a1 * a2 - a1 * b2 + b1 * b2
  set eb : ℤ := b1 * a2 - a1 * b2
  let q1 : ℤ := ea.bdiv m
  let q2 : ℤ := eb.bdiv m
  refine ⟨q1, q2, ?_⟩
  set da : ℤ := a1 - (a2 * q1 - b2 * q2)
  set db : ℤ := b1 - (a2 * q2 + b2 * q1 - b2 * q2)
  set ra : ℤ := ea - (m : ℤ) * q1
  set rb : ℤ := eb - (m : ℤ) * q2
  have hra : da * a2 - da * b2 + db * b2 = ra := by
    dsimp only [da, db, ea, ra, ny] at hmy ⊢
    linear_combination q1 * hmy
  have hrb : db * a2 - da * b2 = rb := by
    dsimp only [da, db, eb, rb, ny] at hmy ⊢
    linear_combination q2 * hmy
  have hmul : (da ^ 2 - da * db + db ^ 2) * ny = ra ^ 2 - ra * rb + rb ^ 2 := by
    rw [← hra, ← hrb]
    dsimp only [ny]
    ring
  obtain ⟨ha_lo, ha_hi⟩ := eis_rounded_bound ea m hm_pos
  obtain ⟨hb_lo, hb_hi⟩ := eis_rounded_bound eb m hm_pos
  change -(m : ℤ) ≤ 2 * ra at ha_lo
  change 2 * ra ≤ (m : ℤ) at ha_hi
  change -(m : ℤ) ≤ 2 * rb at hb_lo
  change 2 * rb ≤ (m : ℤ) at hb_hi
  set rn : ℤ := ra ^ 2 - ra * rb + rb ^ 2
  have hrn_nn : 0 ≤ rn := by
    have h4 : 4 * rn = (2 * ra - rb) ^ 2 + 3 * rb ^ 2 := by dsimp only [rn]; ring
    nlinarith [sq_nonneg (2 * ra - rb), sq_nonneg rb]
  have hup : 8 * rn + 4 * (ra + rb) ^ 2 = 12 * ra ^ 2 + 12 * rb ^ 2 := by
    dsimp only [rn]; ring
  have hra2 : 4 * ra ^ 2 ≤ (m : ℤ) ^ 2 := by nlinarith only [ha_lo, ha_hi]
  have hrb2 : 4 * rb ^ 2 ≤ (m : ℤ) ^ 2 := by nlinarith only [hb_lo, hb_hi]
  have hm2_pos : (0 : ℤ) < (m : ℤ) ^ 2 := sq_pos_of_pos (Int.natCast_pos.mpr hm_pos)
  have hr_lt : rn.natAbs < m * m := by
    have h1 : (rn.natAbs : ℤ) < (m : ℤ) ^ 2 := by
      rw [Int.natAbs_of_nonneg hrn_nn]
      nlinarith only [hup, hra2, hrb2, hm2_pos, sq_nonneg (ra + rb)]
    have h2 : (rn.natAbs : ℤ) < ((m * m : ℕ) : ℤ) := by
      rw [Nat.cast_mul]; nlinarith only [h1]
    exact Int.ofNat_lt.mp h2
  have hmul_abs : (da ^ 2 - da * db + db ^ 2).natAbs * m = rn.natAbs := by
    have h1 := congrArg Int.natAbs hmul
    rw [Int.natAbs_mul] at h1
    exact h1
  exact Nat.lt_of_mul_lt_mul_right (hmul_abs.symm ▸ hr_lt)

private theorem int_sq_mod2 (z : ℤ) : z ^ 2 % 2 = z % 2 := by
  obtain ⟨k, hk | hk⟩ : ∃ k : ℤ, z = 2 * k ∨ z = 2 * k + 1 := ⟨z / 2, by omega⟩
  · have : z ^ 2 = 2 * (2 * k ^ 2) := by rw [hk]; ring
    omega
  · have : z ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 := by rw [hk]; ring
    omega

private theorem int_cube_mod2 (z : ℤ) : z ^ 3 % 2 = z % 2 := by
  obtain ⟨k, hk | hk⟩ : ∃ k : ℤ, z = 2 * k ∨ z = 2 * k + 1 := ⟨z / 2, by omega⟩
  · have : z ^ 3 = 2 * (4 * k ^ 3) := by rw [hk]; ring
    omega
  · have : z ^ 3 = 2 * (4 * k ^ 3 + 6 * k ^ 2 + 3 * k) + 1 := by rw [hk]; ring
    omega

private theorem eis_cube_param {p q d : ℤ}
    (hpq : IsCoprime p q) (hpar : p % 2 ≠ q % 2) (h3p : ¬ (3 : ℤ) ∣ p)
    (heq : p ^ 2 + 3 * q ^ 2 = d ^ 3) :
    ∃ A B : ℤ, IsCoprime A B ∧ A % 2 ≠ B % 2 ∧ ¬ (3 : ℤ) ∣ A ∧
      d = A ^ 2 + 3 * B ^ 2 ∧ p = A * (A ^ 2 - 9 * B ^ 2) ∧ q = 3 * B * (A ^ 2 - B ^ 2) := by
  have hd3_odd : (d ^ 3) % 2 = 1 := by
    have hp2 := int_sq_mod2 p
    have hq2 := int_sq_mod2 q
    rw [← heq]
    omega
  have hd_odd : d % 2 = 1 := by rw [← int_cube_mod2 d]; exact hd3_odd
  have hcop_2p_d3 : IsCoprime (2 * p) (d ^ 3) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hne
    have hr2p : (r : ℤ) ∣ 2 * p := dvd_trans (Int.ofNat_dvd.mpr hrd) (Int.gcd_dvd_left _ _)
    have hrd3 : (r : ℤ) ∣ d ^ 3 := dvd_trans (Int.ofNat_dvd.mpr hrd) (Int.gcd_dvd_right _ _)
    have hr_ne2 : r ≠ 2 := by
      rintro rfl
      obtain ⟨k, hk⟩ := hrd3
      omega
    have hr_int : Prime (r : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hr)
    have hrp : (r : ℤ) ∣ p := (hr_int.dvd_mul.mp hr2p).resolve_left fun h2 => by
      have : r ∣ 2 := Int.natCast_dvd_natCast.mp h2
      exact hr_ne2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp this)
    have hr_ne3 : r ≠ 3 := by rintro rfl; exact h3p hrp
    have hr3q2 : (r : ℤ) ∣ 3 * q ^ 2 := by
      have h1 : 3 * q ^ 2 = d ^ 3 - p ^ 2 := by linear_combination heq
      rw [h1]
      exact dvd_sub hrd3 (dvd_pow hrp (by decide))
    have hrq : (r : ℤ) ∣ q :=
      hr_int.dvd_of_dvd_pow ((hr_int.dvd_mul.mp hr3q2).resolve_left fun h3 => by
        have : r ∣ 3 := Int.natCast_dvd_natCast.mp h3
        exact hr_ne3 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp this))
    have hrg : r ∣ Int.gcd p q := Int.dvd_gcd hrp hrq
    rw [Int.isCoprime_iff_gcd_eq_one.mp hpq] at hrg
    exact hr.ne_one (Nat.eq_one_of_dvd_one hrg)
  let : Zero (PLift (ℤ × ℤ)) := ⟨PLift.up (0, 0)⟩
  let : One (PLift (ℤ × ℤ)) := ⟨PLift.up (1, 0)⟩
  let : Add (PLift (ℤ × ℤ)) :=
    ⟨fun x y => PLift.up (x.down.1 + y.down.1, x.down.2 + y.down.2)⟩
  let : Neg (PLift (ℤ × ℤ)) :=
    ⟨fun x => PLift.up (-x.down.1, -x.down.2)⟩
  let : Mul (PLift (ℤ × ℤ)) :=
    ⟨fun x y => PLift.up (x.down.1 * y.down.1 - x.down.2 * y.down.2,
      x.down.1 * y.down.2 + x.down.2 * y.down.1 - x.down.2 * y.down.2)⟩
  have hext : ∀ {x y : PLift (ℤ × ℤ)}, x.down.1 = y.down.1 → x.down.2 = y.down.2 → x = y := by
    rintro ⟨⟨x1, x2⟩⟩ ⟨⟨y1, y2⟩⟩ h1 h2
    dsimp only at h1 h2
    rw [h1, h2]
  have h0a : ((0 : PLift (ℤ × ℤ))).down.1 = 0 := rfl
  have h0b : ((0 : PLift (ℤ × ℤ))).down.2 = 0 := rfl
  have h1a : ((1 : PLift (ℤ × ℤ))).down.1 = 1 := rfl
  have h1b : ((1 : PLift (ℤ × ℤ))).down.2 = 0 := rfl
  have hadda : ∀ x y : PLift (ℤ × ℤ), (x + y).down.1 = x.down.1 + y.down.1 := fun _ _ => rfl
  have haddb : ∀ x y : PLift (ℤ × ℤ), (x + y).down.2 = x.down.2 + y.down.2 := fun _ _ => rfl
  have hnega : ∀ x : PLift (ℤ × ℤ), (-x).down.1 = -x.down.1 := fun _ => rfl
  have hnegb : ∀ x : PLift (ℤ × ℤ), (-x).down.2 = -x.down.2 := fun _ => rfl
  have hmula : ∀ x y : PLift (ℤ × ℤ),
      (x * y).down.1 = x.down.1 * y.down.1 - x.down.2 * y.down.2 := fun _ _ => rfl
  have hmulb : ∀ x y : PLift (ℤ × ℤ),
      (x * y).down.2 = x.down.1 * y.down.2 + x.down.2 * y.down.1 - x.down.2 * y.down.2 :=
    fun _ _ => rfl
  let : CommRing (PLift (ℤ × ℤ)) := {
    nsmul := nsmulRec
    zsmul := zsmulRec
    add_assoc := fun _ _ _ => hext (by simp only [hadda]; ring) (by simp only [haddb]; ring)
    zero_add := fun _ =>
      hext (by simp only [hadda, h0a]; ring) (by simp only [haddb, h0b]; ring)
    add_zero := fun _ =>
      hext (by simp only [hadda, h0a]; ring) (by simp only [haddb, h0b]; ring)
    neg_add_cancel := fun _ =>
      hext (by simp only [hadda, hnega, h0a]; ring) (by simp only [haddb, hnegb, h0b]; ring)
    add_comm := fun _ _ => hext (by simp only [hadda]; ring) (by simp only [haddb]; ring)
    left_distrib := fun _ _ _ =>
      hext (by simp only [hmula, hadda, haddb]; ring) (by simp only [hmulb, hadda, haddb]; ring)
    right_distrib := fun _ _ _ =>
      hext (by simp only [hmula, hadda, haddb]; ring) (by simp only [hmulb, hadda, haddb]; ring)
    zero_mul := fun _ =>
      hext (by simp only [hmula, h0a, h0b]; ring) (by simp only [hmulb, h0a, h0b]; ring)
    mul_zero := fun _ =>
      hext (by simp only [hmula, h0a, h0b]; ring) (by simp only [hmulb, h0a, h0b]; ring)
    mul_assoc := fun _ _ _ =>
      hext (by simp only [hmula, hmulb]; ring) (by simp only [hmula, hmulb]; ring)
    one_mul := fun _ =>
      hext (by simp only [hmula, h1a, h1b]; ring) (by simp only [hmulb, h1a, h1b]; ring)
    mul_one := fun _ =>
      hext (by simp only [hmula, h1a, h1b]; ring) (by simp only [hmulb, h1a, h1b]; ring)
    mul_comm := fun _ _ => hext (by simp only [hmula]; ring) (by simp only [hmulb]; ring)
  }
  let : Nontrivial (PLift (ℤ × ℤ)) :=
    ⟨⟨0, 1, fun h => by
      have h1 := congrArg (fun z : PLift (ℤ × ℤ) => z.down.1) h
      rw [h0a, h1a] at h1
      norm_num at h1⟩⟩
  have hsuba : ∀ x y : PLift (ℤ × ℤ), (x - y).down.1 = x.down.1 - y.down.1 := fun _ _ => by
    rw [sub_eq_add_neg, hadda, hnega]; ring
  have hsubb : ∀ x y : PLift (ℤ × ℤ), (x - y).down.2 = x.down.2 - y.down.2 := fun _ _ => by
    rw [sub_eq_add_neg, haddb, hnegb]; ring
  have hint : ∀ k : ℤ, (k : PLift (ℤ × ℤ)) = PLift.up (k, 0) := fun k => by
    refine Int.induction_on k ?_ ?_ ?_
    · rw [Int.cast_zero]; rfl
    · intro i ih
      rw [Int.cast_add, Int.cast_one, ih]
      exact hext (by rw [hadda, h1a]) (by rw [haddb, h1b]; ring)
    · intro i ih
      rw [Int.cast_sub, Int.cast_one, ih]
      exact hext (by rw [hsuba, h1a]) (by rw [hsubb, h1b]; ring)
  let conj (x : PLift (ℤ × ℤ)) : PLift (ℤ × ℤ) := PLift.up (x.down.1 - x.down.2, -x.down.2)
  let norm (x : PLift (ℤ × ℤ)) : ℤ := x.down.1 ^ 2 - x.down.1 * x.down.2 + x.down.2 ^ 2
  have hnorm_one : norm 1 = 1 := by dsimp only [norm]; rw [h1a, h1b]; ring
  have hnorm_mul : ∀ x y : PLift (ℤ × ℤ), norm (x * y) = norm x * norm y := fun _ _ => by
    dsimp only [norm]; rw [hmula, hmulb]; ring
  have hnorm_pow : ∀ (x : PLift (ℤ × ℤ)) (n : ℕ), norm (x ^ n) = (norm x) ^ n := fun x n => by
    induction n with
    | zero => rw [pow_zero, pow_zero, hnorm_one]
    | succ k ih => rw [pow_succ, pow_succ, hnorm_mul, ih]
  have hnorm_nn : ∀ x : PLift (ℤ × ℤ), 0 ≤ norm x := fun x => by
    have h4 : 4 * norm x = (2 * x.down.1 - x.down.2) ^ 2 + 3 * x.down.2 ^ 2 := by
      dsimp only [norm]; ring
    nlinarith [sq_nonneg (2 * x.down.1 - x.down.2), sq_nonneg x.down.2]
  have hnorm_conj : ∀ x : PLift (ℤ × ℤ), (norm x : PLift (ℤ × ℤ)) = x * conj x := fun x => by
    rw [hint]
    exact hext (by rw [hmula]; dsimp only [norm, conj]; ring)
      (by rw [hmulb]; dsimp only [conj]; ring)
  have hnorm_zero : ∀ x : PLift (ℤ × ℤ), norm x = 0 ↔ x = 0 := fun x => by
    constructor
    · intro hn
      obtain ⟨ha, hb⟩ := (eis_norm_eq_zero_iff x.down.1 x.down.2).mp hn
      exact hext ha hb
    · intro hx0; rw [hx0]; dsimp only [norm]; rw [h0a, h0b]; ring
  have hdiv : ∀ x y : PLift (ℤ × ℤ), y ≠ 0 →
      ∃ k : PLift (ℤ × ℤ), (norm (x - y * k)).natAbs < (norm y).natAbs := by
    intro x y hy
    have hyn : ¬ (y.down.1 = 0 ∧ y.down.2 = 0) := fun ⟨h1, h2⟩ => hy (hext h1 h2)
    obtain ⟨q1, q2, hlt⟩ := eis_division (a1 := x.down.1) (b1 := x.down.2) hyn
    refine ⟨PLift.up (q1, q2), ?_⟩
    have h1 : (x - y * PLift.up (q1, q2)).down.1 = x.down.1 - (y.down.1 * q1 - y.down.2 * q2) := by
      rw [hsuba, hmula]
    have h2 : (x - y * PLift.up (q1, q2)).down.2 =
        x.down.2 - (y.down.1 * q2 + y.down.2 * q1 - y.down.2 * q2) := by
      rw [hsubb, hmulb]
    dsimp only [norm]
    rw [h1, h2]
    exact hlt
  let : EuclideanDomain (PLift (ℤ × ℤ)) := by
    classical
    let quo (x y : PLift (ℤ × ℤ)) : PLift (ℤ × ℤ) :=
      if h : y = 0 then 0 else (hdiv x y h).choose
    exact {
      quotient := quo
      quotient_zero := fun _ => dif_pos rfl
      remainder := fun x y => x - y * quo x y
      quotient_mul_add_remainder_eq := fun _ _ => by ring
      r := fun x y => (norm x).natAbs < (norm y).natAbs
      r_wellFounded := (measure fun x : PLift (ℤ × ℤ) => (norm x).natAbs).wf
      remainder_lt := by
        intro x y hy
        simp only [quo, dif_neg hy]
        exact (hdiv x y hy).choose_spec
      mul_left_not_lt := by
        intro x y hy
        rw [hnorm_mul, Int.natAbs_mul]
        have hz : 0 < (norm y).natAbs := Int.natAbs_pos.mpr (mt (hnorm_zero y).mp hy)
        exact not_lt_of_ge (by simpa using Nat.mul_le_mul_left (norm x).natAbs hz)
    }
  let := IsBezout.toGCDDomain (PLift (ℤ × ℤ))
  let α : PLift (ℤ × ℤ) := PLift.up (p + q, 2 * q)
  have hα_norm : norm α = d ^ 3 := by dsimp only [norm, α]; linear_combination heq
  have hrel : ∀ z : PLift (ℤ × ℤ), z ∣ α → z ∣ conj α → IsUnit z := by
    intro z hza hzc
    have hzd : z ∣ ((d ^ 3 : ℤ) : PLift (ℤ × ℤ)) := by
      rw [← hα_norm, hnorm_conj]
      exact dvd_mul_of_dvd_left hza (conj α)
    have hα_add : α + conj α = ((2 * p : ℤ) : PLift (ℤ × ℤ)) := by
      rw [hint]
      exact hext (by rw [hadda]; dsimp only [α, conj]; ring)
        (by rw [haddb]; dsimp only [α, conj]; ring)
    have hzp : z ∣ ((2 * p : ℤ) : PLift (ℤ × ℤ)) := by
      rw [← hα_add]; exact dvd_add hza hzc
    have hcop_E : IsCoprime ((2 * p : ℤ) : PLift (ℤ × ℤ)) ((d ^ 3 : ℤ) : PLift (ℤ × ℤ)) := by
      simpa only [eq_intCast] using hcop_2p_d3.map (Int.castRingHom (PLift (ℤ × ℤ)))
    exact hcop_E.isRelPrime hzp hzd
  have hα_mul : α * conj α = (d : PLift (ℤ × ℤ)) ^ 3 := by
    rw [← hnorm_conj, hα_norm, Int.cast_pow]
  obtain ⟨w, u, hu⟩ := exists_associated_pow_of_mul_eq_pow (gcd_isUnit_iff_isRelPrime.mpr hrel) hα_mul
  have hun1 : norm (u : PLift (ℤ × ℤ)) = 1 := by
    have hmul : norm (u.val * u.inv) = 1 := by rw [u.val_inv, hnorm_one]
    rw [hnorm_mul] at hmul
    have habs : (norm u.val).natAbs * (norm u.inv).natAbs = 1 := by
      have h1 := congrArg Int.natAbs hmul
      simpa [Int.natAbs_mul] using h1
    have h1 : (norm u.val).natAbs = 1 := Nat.eq_one_of_dvd_one ⟨_, habs.symm⟩
    have hnn := hnorm_nn u.val
    rcases Int.natAbs_eq (norm u.val) with h | h <;> omega
  have hnorm_w : norm w = d := by
    have hpow : (norm w) ^ 3 = d ^ 3 := by
      have h1 := congrArg norm hu
      rw [hnorm_mul, hnorm_pow, hun1, mul_one, hα_norm] at h1
      exact h1
    exact int_cube_inj hpow
  have hrot_ex : ∃ β : PLift (ℤ × ℤ), β ^ 3 = w ^ 3 ∧ β.down.2 % 2 = 0 := by
    by_cases hw2 : w.down.2 % 2 = 0
    · exact ⟨w, rfl, hw2⟩
    · by_cases hw1 : w.down.1 % 2 = 0
      · refine ⟨PLift.up (-1, -1) * w, ?_, ?_⟩
        · have hζ3 : (PLift.up (-1, -1) : PLift (ℤ × ℤ)) ^ 3 = 1 := by
            rw [show (PLift.up (-1, -1) : PLift (ℤ × ℤ)) ^ 3 =
              PLift.up (-1, -1) * PLift.up (-1, -1) * PLift.up (-1, -1) by ring]
            exact hext (by simp only [hmula, hmulb, h1a]; norm_num)
              (by simp only [hmula, hmulb, h1b]; norm_num)
          rw [mul_pow, hζ3, one_mul]
        · rw [hmulb]; dsimp only; omega
      · refine ⟨PLift.up (0, 1) * w, ?_, ?_⟩
        · have hζ3 : (PLift.up (0, 1) : PLift (ℤ × ℤ)) ^ 3 = 1 := by
            rw [show (PLift.up (0, 1) : PLift (ℤ × ℤ)) ^ 3 =
              PLift.up (0, 1) * PLift.up (0, 1) * PLift.up (0, 1) by ring]
            exact hext (by simp only [hmula, hmulb, h1a]; norm_num)
              (by simp only [hmula, hmulb, h1b]; norm_num)
          rw [mul_pow, hζ3, one_mul]
        · rw [hmulb]; dsimp only; omega
  obtain ⟨β, hβ3, hβ_even⟩ := hrot_ex
  set B₀ : ℤ := β.down.2 / 2
  set A₀ : ℤ := β.down.1 - B₀
  have hβ_eq : β = PLift.up (A₀ + B₀, 2 * B₀) :=
    hext (by dsimp only [A₀, B₀]; omega) (by dsimp only [B₀]; omega)
  set P₀ : ℤ := A₀ * (A₀ ^ 2 - 9 * B₀ ^ 2)
  set Q₀ : ℤ := 3 * B₀ * (A₀ ^ 2 - B₀ ^ 2)
  have hβ3_eq : β ^ 3 = PLift.up (P₀ + Q₀, 2 * Q₀) := by
    rw [show β ^ 3 = β * β * β by ring, hβ_eq]
    exact hext (by simp only [hmula, hmulb]; dsimp only [P₀, Q₀]; ring)
      (by simp only [hmula, hmulb]; dsimp only [P₀, Q₀]; ring)
  have hPQ_odd : (P₀ + Q₀) % 2 = 1 := by
    have hn : norm (β ^ 3) = d ^ 3 := by rw [hβ3, hnorm_pow, hnorm_w]
    rw [hβ3_eq] at hn
    dsimp only [norm] at hn
    have hsq := int_sq_mod2 (P₀ + Q₀)
    have h1 : (P₀ + Q₀) ^ 2 - (P₀ + Q₀) * (2 * Q₀) + (2 * Q₀) ^ 2 = d ^ 3 := hn
    have h2 : (P₀ + Q₀) ^ 2 % 2 = 1 := by
      have : (P₀ + Q₀) ^ 2 - d ^ 3 = 2 * ((P₀ + Q₀) * Q₀ - 2 * Q₀ ^ 2) := by linear_combination h1
      omega
    omega
  have hu_pm1 : (u : PLift (ℤ × ℤ)) = PLift.up (1, 0) ∨ (u : PLift (ℤ × ℤ)) = PLift.up (-1, 0) := by
    set ua : ℤ := (u : PLift (ℤ × ℤ)).down.1
    set ub : ℤ := (u : PLift (ℤ × ℤ)).down.2
    have h4u : (2 * ua - ub) ^ 2 + 3 * ub ^ 2 = 4 := by
      dsimp only [ua, ub]; linear_combination 4 * hun1
    have hub_cases : ub = -1 ∨ ub = 0 ∨ ub = 1 := by
      by_contra h
      have hge2 : ub ≤ -2 ∨ 2 ≤ ub := by omega
      have hsq : 4 ≤ ub ^ 2 := by rcases hge2 with h1 | h1 <;> nlinarith
      nlinarith [sq_nonneg (2 * ua - ub)]
    have h2q : (β ^ 3 * (u : PLift (ℤ × ℤ))).down.2 = 2 * q := by
      rw [hβ3, hu]
    rw [hβ3_eq, hmulb] at h2q
    have h2q' : (P₀ + Q₀) * ub + (2 * Q₀) * ua - (2 * Q₀) * ub = 2 * q := h2q
    rcases hub_cases with hb | hb | hb
    · exfalso
      rw [hb] at h2q'
      have hev : P₀ + Q₀ = 2 * (Q₀ * ua + Q₀ - q) := by linear_combination -h2q'
      omega
    · rw [hb] at h4u
      have hfac : (2 * ua - 2) * (2 * ua + 2) = 0 := by linear_combination h4u
      rcases mul_eq_zero.mp hfac with h | h
      · exact Or.inl (hext (by dsimp only [ua] at h; dsimp only; omega) (by dsimp only [ub] at hb; exact hb))
      · exact Or.inr (hext (by dsimp only [ua] at h; dsimp only; omega) (by dsimp only [ub] at hb; exact hb))
    · exfalso
      rw [hb] at h2q'
      have hev : P₀ + Q₀ = 2 * (q + Q₀ - Q₀ * ua) := by linear_combination h2q'
      omega
  have hAB_core : ∃ A B : ℤ,
      d = A ^ 2 + 3 * B ^ 2 ∧ p = A * (A ^ 2 - 9 * B ^ 2) ∧ q = 3 * B * (A ^ 2 - B ^ 2) := by
    have hd_AB0 : d = A₀ ^ 2 + 3 * B₀ ^ 2 := by
      have h1 : (norm β) ^ 3 = d ^ 3 := by rw [← hnorm_pow, hβ3, hnorm_pow, hnorm_w]
      have h2 : norm β = d := int_cube_inj h1
      rw [hβ_eq] at h2
      dsimp only [norm] at h2
      linear_combination -h2
    rcases hu_pm1 with hu1 | hum1
    · have hα_eq : PLift.up (P₀ + Q₀, 2 * Q₀) = PLift.up (p + q, 2 * q) := by
        have h1 : β ^ 3 * (u : PLift (ℤ × ℤ)) = α := by rw [hβ3, hu]
        rw [hβ3_eq, hu1] at h1
        have h2 : PLift.up (P₀ + Q₀, 2 * Q₀) * (PLift.up (1, 0) : PLift (ℤ × ℤ)) =
            PLift.up (P₀ + Q₀, 2 * Q₀) :=
          hext (by rw [hmula]; ring) (by rw [hmulb]; ring)
        rw [h2] at h1
        exact h1
      have h1 := congrArg (fun z : PLift (ℤ × ℤ) => z.down.1) hα_eq
      have h2 := congrArg (fun z : PLift (ℤ × ℤ) => z.down.2) hα_eq
      exact ⟨A₀, B₀, hd_AB0, by dsimp only [P₀, Q₀] at h1 h2 ⊢; linarith,
        by dsimp only [Q₀] at h2 ⊢; linarith⟩
    · have hα_eq : PLift.up (-(P₀ + Q₀), -(2 * Q₀)) = PLift.up (p + q, 2 * q) := by
        have h1 : β ^ 3 * (u : PLift (ℤ × ℤ)) = α := by rw [hβ3, hu]
        rw [hβ3_eq, hum1] at h1
        have h2 : PLift.up (P₀ + Q₀, 2 * Q₀) * (PLift.up (-1, 0) : PLift (ℤ × ℤ)) =
            PLift.up (-(P₀ + Q₀), -(2 * Q₀)) :=
          hext (by rw [hmula]; ring) (by rw [hmulb]; ring)
        rw [h2] at h1
        exact h1
      have h1 := congrArg (fun z : PLift (ℤ × ℤ) => z.down.1) hα_eq
      have h2 := congrArg (fun z : PLift (ℤ × ℤ) => z.down.2) hα_eq
      have hp_eq : p = -P₀ := by dsimp only at h1 h2; linarith
      have hq_eq : q = -Q₀ := by dsimp only at h2; linarith
      exact ⟨-A₀, -B₀, by linear_combination hd_AB0,
        by rw [hp_eq]; dsimp only [P₀]; ring,
        by rw [hq_eq]; dsimp only [Q₀]; ring⟩
  obtain ⟨A, B, hd_AB, hp_AB, hq_AB⟩ := hAB_core
  have hcop_AB : IsCoprime A B := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hne
    have hrA : (r : ℤ) ∣ A := dvd_trans (Int.ofNat_dvd.mpr hrd) (Int.gcd_dvd_left _ _)
    have hrB : (r : ℤ) ∣ B := dvd_trans (Int.ofNat_dvd.mpr hrd) (Int.gcd_dvd_right _ _)
    have hrp : (r : ℤ) ∣ p := by rw [hp_AB]; exact dvd_mul_of_dvd_left hrA _
    have hrq : (r : ℤ) ∣ q := by rw [hq_AB]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrB 3) _
    have hrg : r ∣ Int.gcd p q := Int.dvd_gcd hrp hrq
    rw [Int.isCoprime_iff_gcd_eq_one.mp hpq] at hrg
    exact hr.ne_one (Nat.eq_one_of_dvd_one hrg)
  have hpar_AB : A % 2 ≠ B % 2 := by
    have hA2 := int_sq_mod2 A
    have hB2 := int_sq_mod2 B
    rw [hd_AB] at hd_odd
    omega
  have h3A : ¬ (3 : ℤ) ∣ A := fun h => h3p (by rw [hp_AB]; exact dvd_mul_of_dvd_left h _)
  exact ⟨A, B, hcop_AB, hpar_AB, h3A, hd_AB, hp_AB, hq_AB⟩

private theorem abs_lt_sq_add_three_sq {A B : ℤ} (hB : B ≠ 0) :
    A.natAbs < (A ^ 2 + 3 * B ^ 2).natAbs ∧ B.natAbs < (A ^ 2 + 3 * B ^ 2).natAbs := by
  have hB1 : 1 ≤ B ^ 2 := by
    have : B ≤ -1 ∨ 1 ≤ B := by omega
    rcases this with h | h <;> nlinarith
  have hd_pos : 0 < A ^ 2 + 3 * B ^ 2 := by nlinarith [sq_nonneg A, hB1]
  have hd_eq : ((A ^ 2 + 3 * B ^ 2).natAbs : ℤ) = A ^ 2 + 3 * B ^ 2 := Int.natAbs_of_nonneg hd_pos.le
  constructor
  · have hA_lt : (A.natAbs : ℤ) < A ^ 2 + 3 * B ^ 2 := by
      rcases Int.natAbs_eq A with hA | hA <;>
        nlinarith [sq_nonneg (A - 1), sq_nonneg (A + 1), hB1]
    rw [← hd_eq] at hA_lt
    exact Int.ofNat_lt.mp hA_lt
  · have hB_lt : (B.natAbs : ℤ) < A ^ 2 + 3 * B ^ 2 := by
      rcases Int.natAbs_eq B with hB' | hB' <;>
        nlinarith [sq_nonneg A, sq_nonneg (B - 1), sq_nonneg (B + 1), hB1]
    rw [← hd_eq] at hB_lt
    exact Int.ofNat_lt.mp hB_lt

private theorem euler_two_cube :
    ∀ n : ℕ, ∀ x y z : ℤ,
      z.natAbs = n → IsCoprime x y → x % 2 = 1 → y % 2 = 1 →
      x ≠ y → x + y ≠ 0 → x ^ 3 + y ^ 3 ≠ 2 * z ^ 3 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x y z hzn hxy hx_odd hy_odd hne hsum_ne hcube
    set p : ℤ := (x + y) / 2
    set q : ℤ := (x - y) / 2
    have hx_eq : x = p + q := by dsimp only [p, q]; omega
    have hy_eq : y = p - q := by dsimp only [p, q]; omega
    have hp_ne0 : p ≠ 0 := by dsimp only [p]; omega
    have hq_ne0 : q ≠ 0 := by dsimp only [q]; omega
    have hpar_pq : p % 2 ≠ q % 2 := by omega
    have hpq : IsCoprime p q := by
      obtain ⟨c1, c2, hc⟩ := hxy
      exact ⟨c1 + c2, c1 - c2, by linear_combination hc - c1 * hx_eq - c2 * hy_eq⟩
    have hfact : z ^ 3 = p * (p ^ 2 + 3 * q ^ 2) := by
      have h2 : 2 * z ^ 3 = 2 * (p * (p ^ 2 + 3 * q ^ 2)) := by
        rw [hx_eq, hy_eq] at hcube
        linear_combination -hcube
      linarith
    have hcop_pow3 : ∀ {u v : ℤ}, IsCoprime (u ^ 3) (v ^ 3) → IsCoprime u v := by
      intro u v h
      rw [Int.isCoprime_iff_gcd_eq_one]
      by_contra hne'
      obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hne'
      have hru : (r : ℤ) ∣ u := dvd_trans (Int.ofNat_dvd.mpr hrd) (Int.gcd_dvd_left _ _)
      have hrv : (r : ℤ) ∣ v := dvd_trans (Int.ofNat_dvd.mpr hrd) (Int.gcd_dvd_right _ _)
      have hrg : r ∣ Int.gcd (u ^ 3) (v ^ 3) :=
        Int.dvd_gcd (dvd_pow hru (by decide)) (dvd_pow hrv (by decide))
      rw [Int.isCoprime_iff_gcd_eq_one.mp h] at hrg
      exact hr.ne_one (Nat.eq_one_of_dvd_one hrg)
    by_cases h3p : (3 : ℤ) ∣ p
    · obtain ⟨p₁, hp₁⟩ := h3p
      have hp₁_ne0 : p₁ ≠ 0 := fun h0 => hp_ne0 (by rw [hp₁, h0, mul_zero])
      have h3q : ¬ (3 : ℤ) ∣ q := fun h3q' => by
        have h3g : 3 ∣ Int.gcd p q := Int.dvd_gcd (by rw [hp₁]; exact dvd_mul_right 3 p₁) h3q'
        rw [Int.isCoprime_iff_gcd_eq_one.mp hpq] at h3g; omega
      have hcop_qp₁ : IsCoprime q p₁ := by
        obtain ⟨c1, c2, hc⟩ := hpq
        exact ⟨c2, 3 * c1, by rw [hp₁] at hc; linear_combination hc⟩
      have hpar_qp₁ : q % 2 ≠ p₁ % 2 := by omega
      have hfact2 : (9 * p₁) * (q ^ 2 + 3 * p₁ ^ 2) = z ^ 3 := by
        rw [hp₁] at hfact; linear_combination -hfact
      have hcop_9 : IsCoprime (9 * p₁) (q ^ 2 + 3 * p₁ ^ 2) := by
        rw [Int.isCoprime_iff_gcd_eq_one]
        by_contra hne'
        obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hne'
        have hr9 : (r : ℤ) ∣ 9 * p₁ := dvd_trans (Int.ofNat_dvd.mpr hrd) (Int.gcd_dvd_left _ _)
        have hrn : (r : ℤ) ∣ q ^ 2 + 3 * p₁ ^ 2 :=
          dvd_trans (Int.ofNat_dvd.mpr hrd) (Int.gcd_dvd_right _ _)
        have hr_int : Prime (r : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hr)
        have hr_ne3 : r ≠ 3 := by
          rintro rfl
          have h3q2 : (3 : ℤ) ∣ q ^ 2 := by
            have : q ^ 2 = (q ^ 2 + 3 * p₁ ^ 2) - 3 * p₁ ^ 2 := by ring
            rw [this]; exact dvd_sub hrn ⟨p₁ ^ 2, rfl⟩
          exact h3q (hr_int.dvd_of_dvd_pow h3q2)
        have hrp₁ : (r : ℤ) ∣ p₁ := (hr_int.dvd_mul.mp hr9).resolve_left fun h9 => by
          have : r ∣ 3 ^ 2 := by
            have h1 : r ∣ 9 := Int.natCast_dvd_natCast.mp h9
            simpa using h1
          exact hr_ne3 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp (hr.dvd_of_dvd_pow this))
        have hrq2 : (r : ℤ) ∣ q ^ 2 := by
          have : q ^ 2 = (q ^ 2 + 3 * p₁ ^ 2) - 3 * p₁ ^ 2 := by ring
          rw [this]; exact dvd_sub hrn (dvd_mul_of_dvd_right (dvd_pow hrp₁ (by decide)) 3)
        have hrq : (r : ℤ) ∣ q := hr_int.dvd_of_dvd_pow hrq2
        have hrg : r ∣ Int.gcd q p₁ := Int.dvd_gcd hrq hrp₁
        rw [Int.isCoprime_iff_gcd_eq_one.mp hcop_qp₁] at hrg
        exact hr.ne_one (Nat.eq_one_of_dvd_one hrg)
      obtain ⟨c, d, hc_eq, hd_eq⟩ := int_coprime_mul_eq_cube hcop_9 hfact2
      have hcd_z : c * d = z := int_cube_inj (by rw [mul_pow, ← hc_eq, ← hd_eq, hfact2])
      have hc_ne0 : c ≠ 0 := fun h0 => by rw [h0] at hc_eq; omega
      have hp3_int : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr Nat.prime_three
      have h3c : (3 : ℤ) ∣ c :=
        hp3_int.dvd_of_dvd_pow (n := 3) ⟨3 * p₁, by linear_combination -hc_eq⟩
      obtain ⟨c₁, hc₁⟩ := h3c
      have hp₁_c₁ : p₁ = 3 * c₁ ^ 3 := by
        have : 9 * p₁ = 27 * c₁ ^ 3 := by rw [hc₁] at hc_eq; linear_combination hc_eq
        linarith only [this]
      obtain ⟨A, B, hcop_AB, hpar_AB, _, hd_AB, hq_AB, hp₁_AB⟩ :=
        eis_cube_param hcop_qp₁ hpar_qp₁ h3q hd_eq
      have hA_ne0 : A ≠ 0 := fun h0 => hq_ne0 (by rw [hq_AB, h0]; ring)
      have hB_ne0 : B ≠ 0 := fun h0 => hp₁_ne0 (by rw [hp₁_AB, h0]; ring)
      have hB_fac : B * ((A - B) * (A + B)) = c₁ ^ 3 := by
        have : 3 * (B * ((A - B) * (A + B))) = 3 * c₁ ^ 3 := by
          linear_combination -hp₁_AB + hp₁_c₁
        linarith only [this]
      have hcop_B : IsCoprime B ((A - B) * (A + B)) := by
        rw [Int.isCoprime_iff_gcd_eq_one]
        by_contra hne'
        obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hne'
        have hrB : (r : ℤ) ∣ B := dvd_trans (Int.ofNat_dvd.mpr hrd) (Int.gcd_dvd_left _ _)
        have hrM : (r : ℤ) ∣ (A - B) * (A + B) :=
          dvd_trans (Int.ofNat_dvd.mpr hrd) (Int.gcd_dvd_right _ _)
        have hr_int : Prime (r : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hr)
        have hrA2 : (r : ℤ) ∣ A ^ 2 := by
          have : A ^ 2 = (A - B) * (A + B) + B ^ 2 := by ring
          rw [this]; exact dvd_add hrM (dvd_pow hrB (by decide))
        have hrg : r ∣ Int.gcd A B := Int.dvd_gcd (hr_int.dvd_of_dvd_pow hrA2) hrB
        rw [Int.isCoprime_iff_gcd_eq_one.mp hcop_AB] at hrg
        exact hr.ne_one (Nat.eq_one_of_dvd_one hrg)
      obtain ⟨u, t, hu_eq, ht_eq⟩ := int_coprime_mul_eq_cube hcop_B hB_fac
      have hcop_pm : IsCoprime (A - B) (A + B) := by
        rw [Int.isCoprime_iff_gcd_eq_one]
        by_contra hne'
        obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hne'
        have hrm : (r : ℤ) ∣ A - B := dvd_trans (Int.ofNat_dvd.mpr hrd) (Int.gcd_dvd_left _ _)
        have hrp : (r : ℤ) ∣ A + B := dvd_trans (Int.ofNat_dvd.mpr hrd) (Int.gcd_dvd_right _ _)
        have hr_ne2 : r ≠ 2 := by
          rintro rfl; obtain ⟨k, hk⟩ := hrm; omega
        have hr_int : Prime (r : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hr)
        have hr2A : (r : ℤ) ∣ 2 * A := by
          rw [show 2 * A = (A - B) + (A + B) by ring]; exact dvd_add hrm hrp
        have hrA : (r : ℤ) ∣ A := (hr_int.dvd_mul.mp hr2A).resolve_left fun h2 =>
          hr_ne2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (Int.natCast_dvd_natCast.mp h2))
        have hr2B : (r : ℤ) ∣ 2 * B := by
          rw [show 2 * B = (A + B) - (A - B) by ring]; exact dvd_sub hrp hrm
        have hrB : (r : ℤ) ∣ B := (hr_int.dvd_mul.mp hr2B).resolve_left fun h2 =>
          hr_ne2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (Int.natCast_dvd_natCast.mp h2))
        have hrg : r ∣ Int.gcd A B := Int.dvd_gcd hrA hrB
        rw [Int.isCoprime_iff_gcd_eq_one.mp hcop_AB] at hrg
        exact hr.ne_one (Nat.eq_one_of_dvd_one hrg)
      obtain ⟨v, w, hv_eq, hw_eq⟩ := int_coprime_mul_eq_cube hcop_pm ht_eq
      have hlt_n : u.natAbs < n := by
        have h1 : u.natAbs ≤ u.natAbs ^ 3 := Nat.le_self_pow (by decide) u.natAbs
        have h2 : u.natAbs ^ 3 = B.natAbs := by
          have := congrArg Int.natAbs hu_eq; simpa only [Int.natAbs_pow] using this.symm
        have h3 : B.natAbs < d.natAbs := hd_AB ▸ (abs_lt_sq_add_three_sq hB_ne0).2
        have h4 : d.natAbs ≤ z.natAbs := by
          have hcz : c.natAbs * d.natAbs = z.natAbs := by
            have := congrArg Int.natAbs hcd_z; rwa [Int.natAbs_mul] at this
          rw [← hcz]
          exact Nat.le_mul_of_pos_left d.natAbs (Int.natAbs_pos.mpr hc_ne0)
        omega
      have hcop_wv : IsCoprime w (-v) := (hcop_pow3 (by rw [← hw_eq, ← hv_eq]; exact hcop_pm.symm)).neg_right
      have hw_odd : w % 2 = 1 := by rw [← int_cube_mod2 w, ← hw_eq]; omega
      have hnv_odd : (-v) % 2 = 1 := by
        have hv_odd : v % 2 = 1 := by rw [← int_cube_mod2 v, ← hv_eq]; omega
        omega
      have hw_ne : w ≠ -v := fun h => by
        have : w ^ 3 + v ^ 3 = 0 := by rw [h]; ring
        have : 2 * A = 0 := by linear_combination this + hw_eq + hv_eq
        omega
      have hw_sum : w + (-v) ≠ 0 := fun h => by
        have hv_w : w = v := by omega
        have : w ^ 3 - v ^ 3 = 0 := by rw [hv_w]; ring
        have : 2 * B = 0 := by linear_combination this + hw_eq - hv_eq
        omega
      exact ih u.natAbs hlt_n w (-v) u rfl hcop_wv hw_odd hnv_odd hw_ne hw_sum
        (by linear_combination -hw_eq + hv_eq + 2 * hu_eq)
    · have hfact2 : p * (p ^ 2 + 3 * q ^ 2) = z ^ 3 := hfact.symm
      have hcop_p : IsCoprime p (p ^ 2 + 3 * q ^ 2) := by
        rw [Int.isCoprime_iff_gcd_eq_one]
        by_contra hne'
        obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hne'
        have hrp : (r : ℤ) ∣ p := dvd_trans (Int.ofNat_dvd.mpr hrd) (Int.gcd_dvd_left _ _)
        have hrn : (r : ℤ) ∣ p ^ 2 + 3 * q ^ 2 :=
          dvd_trans (Int.ofNat_dvd.mpr hrd) (Int.gcd_dvd_right _ _)
        have hr_int : Prime (r : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hr)
        have hr_ne3 : r ≠ 3 := by rintro rfl; exact h3p hrp
        have hr3q2 : (r : ℤ) ∣ 3 * q ^ 2 := by
          have : 3 * q ^ 2 = (p ^ 2 + 3 * q ^ 2) - p ^ 2 := by ring
          rw [this]; exact dvd_sub hrn (dvd_pow hrp (by decide))
        have hrq : (r : ℤ) ∣ q := hr_int.dvd_of_dvd_pow ((hr_int.dvd_mul.mp hr3q2).resolve_left fun h3 =>
          hr_ne3 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp (Int.natCast_dvd_natCast.mp h3)))
        have hrg : r ∣ Int.gcd p q := Int.dvd_gcd hrp hrq
        rw [Int.isCoprime_iff_gcd_eq_one.mp hpq] at hrg
        exact hr.ne_one (Nat.eq_one_of_dvd_one hrg)
      obtain ⟨c, d, hc_eq, hd_eq⟩ := int_coprime_mul_eq_cube hcop_p hfact2
      have hcd_z : c * d = z := int_cube_inj (by rw [mul_pow, ← hc_eq, ← hd_eq, hfact2])
      have hc_ne0 : c ≠ 0 := fun h0 => by rw [h0] at hc_eq; omega
      obtain ⟨A, B, hcop_AB, hpar_AB, h3A, hd_AB, hp_AB, hq_AB⟩ :=
        eis_cube_param hpq hpar_pq h3p hd_eq
      have hA_ne0 : A ≠ 0 := fun h0 => hp_ne0 (by rw [hp_AB, h0]; ring)
      have hB_ne0 : B ≠ 0 := fun h0 => hq_ne0 (by rw [hq_AB, h0]; ring)
      have hA_fac : A * ((A - 3 * B) * (A + 3 * B)) = c ^ 3 := by
        linear_combination -hp_AB + hc_eq
      have hcop_A : IsCoprime A ((A - 3 * B) * (A + 3 * B)) := by
        rw [Int.isCoprime_iff_gcd_eq_one]
        by_contra hne'
        obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hne'
        have hrA : (r : ℤ) ∣ A := dvd_trans (Int.ofNat_dvd.mpr hrd) (Int.gcd_dvd_left _ _)
        have hrM : (r : ℤ) ∣ (A - 3 * B) * (A + 3 * B) :=
          dvd_trans (Int.ofNat_dvd.mpr hrd) (Int.gcd_dvd_right _ _)
        have hr_int : Prime (r : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hr)
        have hr_ne3 : r ≠ 3 := by rintro rfl; exact h3A hrA
        have hr9B2 : (r : ℤ) ∣ 9 * B ^ 2 := by
          have : 9 * B ^ 2 = A ^ 2 - (A - 3 * B) * (A + 3 * B) := by ring
          rw [this]; exact dvd_sub (dvd_pow hrA (by decide)) hrM
        have hrB : (r : ℤ) ∣ B := hr_int.dvd_of_dvd_pow ((hr_int.dvd_mul.mp hr9B2).resolve_left fun h9 => by
          have h1 : r ∣ 3 ^ 2 := by simpa using Int.natCast_dvd_natCast.mp h9
          exact hr_ne3 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp (hr.dvd_of_dvd_pow h1)))
        have hrg : r ∣ Int.gcd A B := Int.dvd_gcd hrA hrB
        rw [Int.isCoprime_iff_gcd_eq_one.mp hcop_AB] at hrg
        exact hr.ne_one (Nat.eq_one_of_dvd_one hrg)
      obtain ⟨u, t, hu_eq, ht_eq⟩ := int_coprime_mul_eq_cube hcop_A hA_fac
      have hcop_pm : IsCoprime (A - 3 * B) (A + 3 * B) := by
        rw [Int.isCoprime_iff_gcd_eq_one]
        by_contra hne'
        obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hne'
        have hrm : (r : ℤ) ∣ A - 3 * B := dvd_trans (Int.ofNat_dvd.mpr hrd) (Int.gcd_dvd_left _ _)
        have hrp : (r : ℤ) ∣ A + 3 * B := dvd_trans (Int.ofNat_dvd.mpr hrd) (Int.gcd_dvd_right _ _)
        have hr_ne2 : r ≠ 2 := by rintro rfl; obtain ⟨k, hk⟩ := hrm; omega
        have hr_int : Prime (r : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hr)
        have hr2A : (r : ℤ) ∣ 2 * A := by
          rw [show 2 * A = (A - 3 * B) + (A + 3 * B) by ring]; exact dvd_add hrm hrp
        have hrA : (r : ℤ) ∣ A := (hr_int.dvd_mul.mp hr2A).resolve_left fun h2 =>
          hr_ne2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (Int.natCast_dvd_natCast.mp h2))
        have hr_ne3 : r ≠ 3 := by rintro rfl; exact h3A hrA
        have hr23B : (r : ℤ) ∣ 2 * (3 * B) := by
          rw [show 2 * (3 * B) = (A + 3 * B) - (A - 3 * B) by ring]; exact dvd_sub hrp hrm
        have hr3B : (r : ℤ) ∣ 3 * B := (hr_int.dvd_mul.mp hr23B).resolve_left fun h2 =>
          hr_ne2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (Int.natCast_dvd_natCast.mp h2))
        have hrB : (r : ℤ) ∣ B := (hr_int.dvd_mul.mp hr3B).resolve_left fun h3 =>
          hr_ne3 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp (Int.natCast_dvd_natCast.mp h3))
        have hrg : r ∣ Int.gcd A B := Int.dvd_gcd hrA hrB
        rw [Int.isCoprime_iff_gcd_eq_one.mp hcop_AB] at hrg
        exact hr.ne_one (Nat.eq_one_of_dvd_one hrg)
      obtain ⟨v, w, hv_eq, hw_eq⟩ := int_coprime_mul_eq_cube hcop_pm ht_eq
      have hlt_n : u.natAbs < n := by
        have h1 : u.natAbs ≤ u.natAbs ^ 3 := Nat.le_self_pow (by decide) u.natAbs
        have h2 : u.natAbs ^ 3 = A.natAbs := by
          have := congrArg Int.natAbs hu_eq; simpa only [Int.natAbs_pow] using this.symm
        have h3 : A.natAbs < d.natAbs := hd_AB ▸ (abs_lt_sq_add_three_sq hB_ne0).1
        have h4 : d.natAbs ≤ z.natAbs := by
          have hcz : c.natAbs * d.natAbs = z.natAbs := by
            have := congrArg Int.natAbs hcd_z; rwa [Int.natAbs_mul] at this
          rw [← hcz]
          exact Nat.le_mul_of_pos_left d.natAbs (Int.natAbs_pos.mpr hc_ne0)
        omega
      have hcop_vw : IsCoprime v w := hcop_pow3 (by rw [← hv_eq, ← hw_eq]; exact hcop_pm)
      have hv_odd : v % 2 = 1 := by rw [← int_cube_mod2 v, ← hv_eq]; omega
      have hw_odd : w % 2 = 1 := by rw [← int_cube_mod2 w, ← hw_eq]; omega
      have hvw_ne : v ≠ w := fun h => by
        have : w ^ 3 - v ^ 3 = 0 := by rw [h]; ring
        have : 6 * B = 0 := by linear_combination this + hw_eq - hv_eq
        omega
      have hvw_sum : v + w ≠ 0 := fun h => by
        have hw_nv : w = -v := by omega
        have : v ^ 3 + w ^ 3 = 0 := by rw [hw_nv]; ring
        have : 2 * A = 0 := by linear_combination this + hv_eq + hw_eq
        omega
      exact ih u.natAbs hlt_n v w u rfl hcop_vw hv_odd hw_odd hvw_ne hvw_sum
        (by linear_combination -hv_eq - hw_eq + 2 * hu_eq)

private theorem kill_j4 {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hbc : b.Coprime c)
    (hpar : (Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨ (Odd a ∧ Odd b ∧ Even c))
    (heq : a ^ 3 + b ^ 4 = c ^ 4) : False := by
  have hlt : b < c := by
    by_contra hge
    have : c ^ 4 ≤ b ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have : 0 < a ^ 3 := pow_pos ha 3
    omega
  have hlt2 : b ^ 2 < c ^ 2 := Nat.pow_lt_pow_left hlt (by decide)
  have hprod : (c ^ 2 - b ^ 2) * (c ^ 2 + b ^ 2) = a ^ 3 := by
    have hZ : ((c ^ 2 : ℤ) - (b ^ 2 : ℤ)) * ((c ^ 2 : ℤ) + (b ^ 2 : ℤ)) = (a : ℤ) ^ 3 := by
      have h1 : (a : ℤ) ^ 3 + (b : ℤ) ^ 4 = (c : ℤ) ^ 4 := by exact_mod_cast heq
      linear_combination -h1
    have hsub : ((c ^ 2 - b ^ 2 : ℕ) : ℤ) = (c ^ 2 : ℤ) - (b ^ 2 : ℤ) := Nat.cast_sub hlt2.le
    rw [← hsub] at hZ
    exact_mod_cast hZ
  have hdiff_fac : (c - b) * (c + b) = c ^ 2 - b ^ 2 := by
    have hZ : ((c : ℤ) - (b : ℤ)) * ((c : ℤ) + (b : ℤ)) = ((c ^ 2 : ℕ) : ℤ) - ((b ^ 2 : ℕ) : ℤ) := by
      push_cast; ring
    rw [← Nat.cast_sub hlt.le, ← Nat.cast_sub hlt2.le] at hZ
    exact_mod_cast hZ
  rcases hpar with ⟨ha_even, hb_odd, hc_odd⟩ | hodd_a
  · obtain ⟨a₁, ha₁⟩ := ha_even.two_dvd
    have hsum_mod4 : (c ^ 2 + b ^ 2) % 4 = 2 := by
      obtain ⟨kb, rfl⟩ := hb_odd; obtain ⟨kc, rfl⟩ := hc_odd
      have : (2 * kc + 1) ^ 2 + (2 * kb + 1) ^ 2 = 4 * (kc ^ 2 + kc + kb ^ 2 + kb) + 2 := by ring
      omega
    obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, c ^ 2 + b ^ 2 = 2 * Q := ⟨(c ^ 2 + b ^ 2) / 2, by omega⟩
    have hQ_odd : Odd Q := Nat.odd_iff.mpr (by omega)
    obtain ⟨X, hX⟩ : ∃ X : ℕ, c - b = 2 * X := by
      obtain ⟨kb, rfl⟩ := hb_odd; obtain ⟨kc, rfl⟩ := hc_odd; exact ⟨kc - kb, by omega⟩
    obtain ⟨Y, hY⟩ : ∃ Y : ℕ, c + b = 2 * Y := (hc_odd.add_odd hb_odd).two_dvd
    have hXY_eq : c ^ 2 - b ^ 2 = 4 * (X * Y) := by
      rw [← hdiff_fac, hX, hY]; ring
    have hPQ : (X * Y) * Q = a₁ ^ 3 := by
      have : 8 * ((X * Y) * Q) = 8 * a₁ ^ 3 := by
        calc 8 * ((X * Y) * Q) = (4 * (X * Y)) * (2 * Q) := by ring
          _ = (c ^ 2 - b ^ 2) * (c ^ 2 + b ^ 2) := by rw [hXY_eq, hQ]
          _ = a ^ 3 := hprod
          _ = (2 * a₁) ^ 3 := by rw [ha₁]
          _ = 8 * a₁ ^ 3 := by ring
      omega
    have hcop_PQ : (X * Y).Coprime Q := Nat.coprime_of_dvd fun q hq hqP hqQ => by
      have hq_ne2 : q ≠ 2 := by rintro rfl; obtain ⟨k, hk⟩ := hQ_odd; obtain ⟨t, ht⟩ := hqQ; omega
      have hq_m : q ∣ c ^ 2 - b ^ 2 := by rw [hXY_eq]; exact dvd_mul_of_dvd_right hqP 4
      have hq_p : q ∣ c ^ 2 + b ^ 2 := by rw [hQ]; exact dvd_mul_of_dvd_right hqQ 2
      have hq_c : q ∣ c := hq.dvd_of_dvd_pow ((hq.dvd_mul.mp (by
        rw [show 2 * c ^ 2 = (c ^ 2 - b ^ 2) + (c ^ 2 + b ^ 2) by omega]
        exact Nat.dvd_add hq_m hq_p)).resolve_left fun h2 =>
          hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2))
      have hq_b : q ∣ b := hq.dvd_of_dvd_pow ((hq.dvd_mul.mp (by
        rw [show 2 * b ^ 2 = (c ^ 2 + b ^ 2) - (c ^ 2 - b ^ 2) by omega]
        exact Nat.dvd_sub hq_p hq_m)).resolve_left fun h2 =>
          hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2))
      exact hq.ne_one (Nat.eq_one_of_dvd_one (hbc ▸ Nat.dvd_gcd hq_b hq_c))
    obtain ⟨u, v, hu_eq, hv_eq⟩ := coprime_mul_eq_pow_both hcop_PQ hPQ
    have hcop_XY : X.Coprime Y := Nat.coprime_of_dvd fun q hq hqX hqY => by
      have hq_c : q ∣ c := by rw [show c = X + Y by omega]; exact Nat.dvd_add hqX hqY
      have hq_b : q ∣ b := by rw [show b = Y - X by omega]; exact Nat.dvd_sub hqY hqX
      exact hq.ne_one (Nat.eq_one_of_dvd_one (hbc ▸ Nat.dvd_gcd hq_b hq_c))
    obtain ⟨r, s, hr_eq, hs_eq⟩ := coprime_mul_eq_pow_both hcop_XY hu_eq
    have hr_pos : 0 < r := by
      by_contra h0; have : r = 0 := by omega
      rw [this] at hr_eq; omega
    have hs_pos : 0 < s := by
      by_contra h0; have : s = 0 := by omega
      rw [this] at hs_eq; omega
    have hv_pos : 0 < v := by
      by_contra h0; have : v = 0 := by omega
      rw [this] at hv_eq; omega
    have hflt : (r ^ 2) ^ 3 + (s ^ 2) ^ 3 = v ^ 3 := by
      have h2 : 2 * ((r ^ 2) ^ 3 + (s ^ 2) ^ 3) = 2 * v ^ 3 := by
        have hc_eq : c = s ^ 3 + r ^ 3 := by omega
        have hZ : (2 : ℤ) * (((r ^ 2 : ℕ) : ℤ) ^ 3 + ((s ^ 2 : ℕ) : ℤ) ^ 3) = (2 : ℤ) * (v : ℤ) ^ 3 := by
          have h1 : (c : ℤ) = (s : ℤ) ^ 3 + (r : ℤ) ^ 3 := by exact_mod_cast hc_eq
          have h2' : (b : ℤ) + (r : ℤ) ^ 3 = (s : ℤ) ^ 3 := by
            have : b + r ^ 3 = s ^ 3 := by omega
            exact_mod_cast this
          have h3 : (c : ℤ) ^ 2 + (b : ℤ) ^ 2 = 2 * (v : ℤ) ^ 3 := by
            rw [hv_eq] at hQ; exact_mod_cast hQ
          push_cast
          linear_combination h3 - ((c : ℤ) + (s : ℤ) ^ 3 + (r : ℤ) ^ 3) * h1 -
            ((b : ℤ) + (s : ℤ) ^ 3 - (r : ℤ) ^ 3) * h2'
        exact_mod_cast hZ
      omega
    exact fermatLastTheoremThree (r ^ 2) (s ^ 2) v (pow_ne_zero 2 hr_pos.ne')
      (pow_ne_zero 2 hs_pos.ne') hv_pos.ne' hflt
  · have hsum_odd : Odd (c ^ 2 + b ^ 2) := by
      rcases hodd_a with ⟨_, hb_e, hc_o⟩ | ⟨_, hb_o, hc_e⟩
      · obtain ⟨k1, hk1⟩ := hc_o.pow (n := 2)
        obtain ⟨k2, hk2⟩ := hb_e.pow_of_ne_zero (by decide : 2 ≠ 0)
        exact ⟨k1 + k2, by omega⟩
      · obtain ⟨k1, hk1⟩ := hb_o.pow (n := 2)
        obtain ⟨k2, hk2⟩ := hc_e.pow_of_ne_zero (by decide : 2 ≠ 0)
        exact ⟨k1 + k2, by omega⟩
    have hcop_2 : (c ^ 2 - b ^ 2).Coprime (c ^ 2 + b ^ 2) := Nat.coprime_of_dvd fun q hq hqm hqp => by
      have hq_ne2 : q ≠ 2 := by rintro rfl; obtain ⟨k, hk⟩ := hsum_odd; obtain ⟨t, ht⟩ := hqp; omega
      have hq_c : q ∣ c := hq.dvd_of_dvd_pow ((hq.dvd_mul.mp (by
        rw [show 2 * c ^ 2 = (c ^ 2 - b ^ 2) + (c ^ 2 + b ^ 2) by omega]
        exact Nat.dvd_add hqm hqp)).resolve_left fun h2 =>
          hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2))
      have hq_b : q ∣ b := hq.dvd_of_dvd_pow ((hq.dvd_mul.mp (by
        rw [show 2 * b ^ 2 = (c ^ 2 + b ^ 2) - (c ^ 2 - b ^ 2) by omega]
        exact Nat.dvd_sub hqp hqm)).resolve_left fun h2 =>
          hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2))
      exact hq.ne_one (Nat.eq_one_of_dvd_one (hbc ▸ Nat.dvd_gcd hq_b hq_c))
    obtain ⟨u, v, hu_eq, hv_eq⟩ := coprime_mul_eq_pow_both hcop_2 hprod
    have hcb_odd : Odd (c + b) := by
      rcases hodd_a with ⟨_, hb_e, hc_o⟩ | ⟨_, hb_o, hc_e⟩
      · obtain ⟨k1, hk1⟩ := hc_o; obtain ⟨k2, hk2⟩ := hb_e; exact ⟨k1 + k2, by omega⟩
      · obtain ⟨k1, hk1⟩ := hb_o; obtain ⟨k2, hk2⟩ := hc_e; exact ⟨k1 + k2, by omega⟩
    have hcop_1 : (c - b).Coprime (c + b) := Nat.coprime_of_dvd fun q hq hqm hqp => by
      have hq_ne2 : q ≠ 2 := by rintro rfl; obtain ⟨k, hk⟩ := hcb_odd; obtain ⟨t, ht⟩ := hqp; omega
      have hq_c : q ∣ c := (hq.dvd_mul.mp (by
        rw [show 2 * c = (c - b) + (c + b) by omega]
        exact Nat.dvd_add hqm hqp)).resolve_left fun h2 =>
          hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2)
      have hq_b : q ∣ b := (hq.dvd_mul.mp (by
        rw [show 2 * b = (c + b) - (c - b) by omega]
        exact Nat.dvd_sub hqp hqm)).resolve_left fun h2 =>
          hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2)
      exact hq.ne_one (Nat.eq_one_of_dvd_one (hbc ▸ Nat.dvd_gcd hq_b hq_c))
    obtain ⟨r, s, hr_eq, hs_eq⟩ := coprime_mul_eq_pow_both hcop_1 (hdiff_fac.trans hu_eq)
    have hr_lt_s : r < s := by
      by_contra hge
      have : s ^ 3 ≤ r ^ 3 := Nat.pow_le_pow_left (by omega) 3
      omega
    have hr_odd : Odd r := by
      by_contra hne
      have hre := Nat.not_odd_iff_even.mp hne
      have h1 : Even (r ^ 3) := hre.pow_of_ne_zero (by decide)
      have h2 : Odd (c - b) := by
        obtain ⟨k, hk⟩ := hcb_odd; exact ⟨k - b, by omega⟩
      rw [hr_eq] at h2
      obtain ⟨t1, ht1⟩ := h1; obtain ⟨t2, ht2⟩ := h2; omega
    have hs_odd : Odd s := by
      by_contra hne
      have hse := Nat.not_odd_iff_even.mp hne
      have h1 : Even (s ^ 3) := hse.pow_of_ne_zero (by decide)
      have h2 : Odd (s ^ 3) := hs_eq ▸ hcb_odd
      obtain ⟨t1, ht1⟩ := h1; obtain ⟨t2, ht2⟩ := h2; omega
    have hcop_rs : r.Coprime s := Nat.coprime_of_dvd fun q hq hqr hqs =>
      hq.ne_one (Nat.eq_one_of_dvd_one (hcop_1 ▸
        Nat.dvd_gcd (hr_eq ▸ dvd_pow hqr (by decide)) (hs_eq ▸ dvd_pow hqs (by decide))))
    have h2cube : ((r : ℤ) ^ 2) ^ 3 + ((s : ℤ) ^ 2) ^ 3 = 2 * (v : ℤ) ^ 3 := by
      have h1 : 2 * (c : ℤ) = (s : ℤ) ^ 3 + (r : ℤ) ^ 3 := by
        have : 2 * c = s ^ 3 + r ^ 3 := by omega
        exact_mod_cast this
      have h2 : 2 * (b : ℤ) = (s : ℤ) ^ 3 - (r : ℤ) ^ 3 := by
        have : 2 * b + r ^ 3 = s ^ 3 := by omega
        have : 2 * (b : ℤ) + (r : ℤ) ^ 3 = (s : ℤ) ^ 3 := by exact_mod_cast this
        linarith
      have h3 : (c : ℤ) ^ 2 + (b : ℤ) ^ 2 = (v : ℤ) ^ 3 := by exact_mod_cast hv_eq
      have h4 : 2 * (((r : ℤ) ^ 2) ^ 3 + ((s : ℤ) ^ 2) ^ 3) = 4 * (v : ℤ) ^ 3 := by
        linear_combination 4 * h3 - (2 * (c : ℤ) + (s : ℤ) ^ 3 + (r : ℤ) ^ 3) * h1 -
          (2 * (b : ℤ) + (s : ℤ) ^ 3 - (r : ℤ) ^ 3) * h2
      linarith
    have hcop_rsZ : IsCoprime ((r : ℤ) ^ 2) ((s : ℤ) ^ 2) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have h1 : (r ^ 2).Coprime (s ^ 2) := hcop_rs.pow 2 2
      simpa only [Int.gcd, Int.natAbs_pow, Int.natAbs_natCast] using h1
    have hr2_odd : ((r : ℤ) ^ 2) % 2 = 1 := by
      rw [int_sq_mod2]; exact_mod_cast Nat.odd_iff.mp hr_odd
    have hs2_odd : ((s : ℤ) ^ 2) % 2 = 1 := by
      rw [int_sq_mod2]; exact_mod_cast Nat.odd_iff.mp hs_odd
    have hne_rs2 : (r : ℤ) ^ 2 ≠ (s : ℤ) ^ 2 := by
      intro h
      have : r ^ 2 = s ^ 2 := by exact_mod_cast h
      have : r ^ 2 < s ^ 2 := Nat.pow_lt_pow_left hr_lt_s (by decide)
      omega
    have hsum_rs2 : (r : ℤ) ^ 2 + (s : ℤ) ^ 2 ≠ 0 := by
      have : (0 : ℤ) < (s : ℤ) ^ 2 := sq_pos_of_pos (Int.natCast_pos.mpr (by omega))
      nlinarith [sq_nonneg (r : ℤ)]
    exact euler_two_cube v ((r : ℤ) ^ 2) ((s : ℤ) ^ 2) (v : ℤ) (Int.natAbs_natCast v)
      hcop_rsZ hr2_odd hs2_odd hne_rs2 hsum_rs2 h2cube

private theorem descent_i4 {a b c j : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hac : a.Coprime c) (hj5 : 5 ≤ j)
    (hpar : (Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨ (Odd a ∧ Odd b ∧ Even c))
    (heq : a ^ 4 + b ^ j = c ^ 4) :
    (∃ r₀ s v : ℕ, 0 < r₀ ∧ 0 < s ∧ 0 < v ∧ Odd s ∧ Odd v ∧
      (2 * r₀).Coprime s ∧ s.Coprime v ∧ r₀.Coprime v ∧
      (s ^ 2) ^ j + 2 ^ (2 * j - 6) * (r₀ ^ 2) ^ j = v ^ j) ∨
    (∃ r s v : ℕ, 0 < r ∧ r < s ∧ 0 < v ∧ Odd r ∧ Odd s ∧ Odd v ∧
      r.Coprime s ∧ r.Coprime v ∧ s.Coprime v ∧
      (r ^ 2) ^ j + (s ^ 2) ^ j = 2 * v ^ j) := by
  have hlt : a < c := by
    by_contra hge
    have : c ^ 4 ≤ a ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have : 0 < b ^ j := pow_pos hb j
    omega
  have hlt2 : a ^ 2 < c ^ 2 := Nat.pow_lt_pow_left hlt (by decide)
  have hprod : (c ^ 2 - a ^ 2) * (c ^ 2 + a ^ 2) = b ^ j := by
    have hZ : ((c ^ 2 : ℤ) - (a ^ 2 : ℤ)) * ((c ^ 2 : ℤ) + (a ^ 2 : ℤ)) = (b : ℤ) ^ j := by
      have h1 : (a : ℤ) ^ 4 + (b : ℤ) ^ j = (c : ℤ) ^ 4 := by exact_mod_cast heq
      linear_combination -h1
    have hsub : ((c ^ 2 - a ^ 2 : ℕ) : ℤ) = (c ^ 2 : ℤ) - (a ^ 2 : ℤ) := Nat.cast_sub hlt2.le
    rw [← hsub] at hZ
    exact_mod_cast hZ
  have hdiff_fac : (c - a) * (c + a) = c ^ 2 - a ^ 2 := by
    have hZ : ((c : ℤ) - (a : ℤ)) * ((c : ℤ) + (a : ℤ)) = ((c ^ 2 : ℕ) : ℤ) - ((a ^ 2 : ℕ) : ℤ) := by
      push_cast; ring
    rw [← Nat.cast_sub hlt.le, ← Nat.cast_sub hlt2.le] at hZ
    exact_mod_cast hZ
  rcases hpar with ⟨ha_e, _, hc_o⟩ | ⟨ha_o, _, hc_o⟩ | ⟨ha_o, _, hc_e⟩
  · right
    have hsum_odd : Odd (c ^ 2 + a ^ 2) := by
      obtain ⟨k1, hk1⟩ := hc_o.pow (n := 2)
      obtain ⟨k2, hk2⟩ := ha_e.pow_of_ne_zero (by decide : 2 ≠ 0)
      exact ⟨k1 + k2, by omega⟩
    have hcop_2 : (c ^ 2 - a ^ 2).Coprime (c ^ 2 + a ^ 2) := Nat.coprime_of_dvd fun q hq hqm hqp => by
      have hq_ne2 : q ≠ 2 := by rintro rfl; obtain ⟨k, hk⟩ := hsum_odd; obtain ⟨t, ht⟩ := hqp; omega
      have hq_c : q ∣ c := hq.dvd_of_dvd_pow ((hq.dvd_mul.mp (by
        rw [show 2 * c ^ 2 = (c ^ 2 - a ^ 2) + (c ^ 2 + a ^ 2) by omega]
        exact Nat.dvd_add hqm hqp)).resolve_left fun h2 =>
          hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2))
      have hq_a : q ∣ a := hq.dvd_of_dvd_pow ((hq.dvd_mul.mp (by
        rw [show 2 * a ^ 2 = (c ^ 2 + a ^ 2) - (c ^ 2 - a ^ 2) by omega]
        exact Nat.dvd_sub hqp hqm)).resolve_left fun h2 =>
          hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2))
      exact hq.ne_one (Nat.eq_one_of_dvd_one (hac ▸ Nat.dvd_gcd hq_a hq_c))
    obtain ⟨u, v, hu_eq, hv_eq⟩ := coprime_mul_eq_pow_both hcop_2 hprod
    have hca_odd : Odd (c + a) := by
      obtain ⟨k1, hk1⟩ := hc_o; obtain ⟨k2, hk2⟩ := ha_e; exact ⟨k1 + k2, by omega⟩
    have hcop_1 : (c - a).Coprime (c + a) := Nat.coprime_of_dvd fun q hq hqm hqp => by
      have hq_ne2 : q ≠ 2 := by rintro rfl; obtain ⟨k, hk⟩ := hca_odd; obtain ⟨t, ht⟩ := hqp; omega
      have hq_c : q ∣ c := (hq.dvd_mul.mp (by
        rw [show 2 * c = (c - a) + (c + a) by omega]
        exact Nat.dvd_add hqm hqp)).resolve_left fun h2 =>
          hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2)
      have hq_a : q ∣ a := (hq.dvd_mul.mp (by
        rw [show 2 * a = (c + a) - (c - a) by omega]
        exact Nat.dvd_sub hqp hqm)).resolve_left fun h2 =>
          hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2)
      exact hq.ne_one (Nat.eq_one_of_dvd_one (hac ▸ Nat.dvd_gcd hq_a hq_c))
    obtain ⟨r, s, hr_eq, hs_eq⟩ := coprime_mul_eq_pow_both hcop_1 (hdiff_fac.trans hu_eq)
    have hr_pos : 0 < r := by
      by_contra h0; have : r = 0 := by omega
      rw [this, zero_pow (by omega)] at hr_eq; omega
    have hr_lt_s : r < s := by
      by_contra hge
      have : s ^ j ≤ r ^ j := Nat.pow_le_pow_left (by omega) j
      omega
    have hv_pos : 0 < v := by
      by_contra h0; have : v = 0 := by omega
      rw [this, zero_pow (by omega)] at hv_eq; omega
    have hr_odd : Odd r := by
      by_contra hne
      have h1 : Even (r ^ j) := (Nat.not_odd_iff_even.mp hne).pow_of_ne_zero (by omega)
      have h2 : Odd (r ^ j) := hr_eq ▸ (by obtain ⟨k, hk⟩ := hca_odd; exact ⟨k - a, by omega⟩)
      obtain ⟨t1, ht1⟩ := h1; obtain ⟨t2, ht2⟩ := h2; omega
    have hs_odd : Odd s := by
      by_contra hne
      have h1 : Even (s ^ j) := (Nat.not_odd_iff_even.mp hne).pow_of_ne_zero (by omega)
      have h2 : Odd (s ^ j) := hs_eq ▸ hca_odd
      obtain ⟨t1, ht1⟩ := h1; obtain ⟨t2, ht2⟩ := h2; omega
    have hv_odd : Odd v := by
      by_contra hne
      have h1 : Even (v ^ j) := (Nat.not_odd_iff_even.mp hne).pow_of_ne_zero (by omega)
      have h2 : Odd (v ^ j) := hv_eq ▸ hsum_odd
      obtain ⟨t1, ht1⟩ := h1; obtain ⟨t2, ht2⟩ := h2; omega
    have hcop_rs : r.Coprime s := Nat.coprime_of_dvd fun q hq hqr hqs =>
      hq.ne_one (Nat.eq_one_of_dvd_one (hcop_1 ▸
        Nat.dvd_gcd (hr_eq ▸ dvd_pow hqr (by omega)) (hs_eq ▸ dvd_pow hqs (by omega))))
    have hcop_rv : r.Coprime v := Nat.coprime_of_dvd fun q hq hqr hqv =>
      hq.ne_one (Nat.eq_one_of_dvd_one (hcop_2 ▸ Nat.dvd_gcd
        (by rw [← hdiff_fac, hr_eq]; exact dvd_mul_of_dvd_left (dvd_pow hqr (by omega)) _)
        (hv_eq ▸ dvd_pow hqv (by omega))))
    have hcop_sv : s.Coprime v := Nat.coprime_of_dvd fun q hq hqs hqv =>
      hq.ne_one (Nat.eq_one_of_dvd_one (hcop_2 ▸ Nat.dvd_gcd
        (by rw [← hdiff_fac, hs_eq]; exact dvd_mul_of_dvd_right (dvd_pow hqs (by omega)) _)
        (hv_eq ▸ dvd_pow hqv (by omega))))
    have h2eq : (r ^ 2) ^ j + (s ^ 2) ^ j = 2 * v ^ j := by
      have hZ : (((r ^ 2) ^ j + (s ^ 2) ^ j : ℕ) : ℤ) = ((2 * v ^ j : ℕ) : ℤ) := by
        have h1 : 2 * (c : ℤ) = (s : ℤ) ^ j + (r : ℤ) ^ j := by
          have : 2 * c = s ^ j + r ^ j := by omega
          exact_mod_cast this
        have h2 : 2 * (a : ℤ) + (r : ℤ) ^ j = (s : ℤ) ^ j := by
          have : 2 * a + r ^ j = s ^ j := by omega
          exact_mod_cast this
        have h3 : (c : ℤ) ^ 2 + (a : ℤ) ^ 2 = (v : ℤ) ^ j := by exact_mod_cast hv_eq
        have hr2 : ((r : ℤ) ^ 2) ^ j = ((r : ℤ) ^ j) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
        have hs2 : ((s : ℤ) ^ 2) ^ j = ((s : ℤ) ^ j) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
        push_cast
        rw [hr2, hs2]
        have h4 : 2 * (((r : ℤ) ^ j) ^ 2 + ((s : ℤ) ^ j) ^ 2) = 4 * (v : ℤ) ^ j := by
          linear_combination 4 * h3 - (2 * (c : ℤ) + (s : ℤ) ^ j + (r : ℤ) ^ j) * h1 -
            (2 * (a : ℤ) + (s : ℤ) ^ j - (r : ℤ) ^ j) * h2
        linarith
      exact_mod_cast hZ
    exact ⟨r, s, v, hr_pos, hr_lt_s, hv_pos, hr_odd, hs_odd, hv_odd, hcop_rs, hcop_rv, hcop_sv, h2eq⟩
  · left
    have hsum_mod4 : (c ^ 2 + a ^ 2) % 4 = 2 := by
      obtain ⟨ka, rfl⟩ := ha_o; obtain ⟨kc, rfl⟩ := hc_o
      have : (2 * kc + 1) ^ 2 + (2 * ka + 1) ^ 2 = 4 * (kc ^ 2 + kc + ka ^ 2 + ka) + 2 := by ring
      omega
    obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, c ^ 2 + a ^ 2 = 2 * Q := ⟨(c ^ 2 + a ^ 2) / 2, by omega⟩
    have hQ_odd : Odd Q := Nat.odd_iff.mpr (by omega)
    have hprod2 : (2 * (c ^ 2 - a ^ 2)) * Q = b ^ j := by
      rw [show (2 * (c ^ 2 - a ^ 2)) * Q = (c ^ 2 - a ^ 2) * (2 * Q) by ring, ← hQ]
      exact hprod
    have hcop_2Q : (2 * (c ^ 2 - a ^ 2)).Coprime Q := Nat.coprime_of_dvd fun q hq hqP hqQ => by
      have hq_ne2 : q ≠ 2 := by rintro rfl; obtain ⟨k, hk⟩ := hQ_odd; obtain ⟨t, ht⟩ := hqQ; omega
      have hq_m : q ∣ c ^ 2 - a ^ 2 := (hq.dvd_mul.mp hqP).resolve_left fun h2 =>
        hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2)
      have hq_p : q ∣ c ^ 2 + a ^ 2 := by rw [hQ]; exact dvd_mul_of_dvd_right hqQ 2
      have hq_c : q ∣ c := hq.dvd_of_dvd_pow ((hq.dvd_mul.mp (by
        rw [show 2 * c ^ 2 = (c ^ 2 - a ^ 2) + (c ^ 2 + a ^ 2) by omega]
        exact Nat.dvd_add hq_m hq_p)).resolve_left fun h2 =>
          hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2))
      have hq_a : q ∣ a := hq.dvd_of_dvd_pow ((hq.dvd_mul.mp (by
        rw [show 2 * a ^ 2 = (c ^ 2 + a ^ 2) - (c ^ 2 - a ^ 2) by omega]
        exact Nat.dvd_sub hq_p hq_m)).resolve_left fun h2 =>
          hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2))
      exact hq.ne_one (Nat.eq_one_of_dvd_one (hac ▸ Nat.dvd_gcd hq_a hq_c))
    obtain ⟨u, v, hu_eq, hv_eq⟩ := coprime_mul_eq_pow_both hcop_2Q hprod2
    have hv_pos : 0 < v := by
      by_contra h0; have : v = 0 := by omega
      rw [this, zero_pow (by omega)] at hv_eq; omega
    have hv_odd : Odd v := by
      by_contra hne
      have h1 : Even (v ^ j) := (Nat.not_odd_iff_even.mp hne).pow_of_ne_zero (by omega)
      have h2 : Odd (v ^ j) := hv_eq ▸ hQ_odd
      obtain ⟨t1, ht1⟩ := h1; obtain ⟨t2, ht2⟩ := h2; omega
    obtain ⟨X, hX⟩ : ∃ X : ℕ, c - a = 2 * X := by
      obtain ⟨ka, rfl⟩ := ha_o; obtain ⟨kc, rfl⟩ := hc_o; exact ⟨kc - ka, by omega⟩
    obtain ⟨Y, hY⟩ : ∃ Y : ℕ, c + a = 2 * Y := (hc_o.add_odd ha_o).two_dvd
    have hXY_sum : X + Y = c := by omega
    have hXY_diff : X + a = Y := by omega
    have hX_pos : 0 < X := by omega
    have hY_pos : 0 < Y := by omega
    have h8XY : 8 * X * Y = u ^ j := by
      rw [← hu_eq, ← hdiff_fac, hX, hY]; ring
    have hcop_XY : X.Coprime Y := Nat.coprime_of_dvd fun q hq hqX hqY => by
      have hq_c : q ∣ c := by rw [← hXY_sum]; exact Nat.dvd_add hqX hqY
      have hq_a : q ∣ a := by rw [show a = Y - X by omega]; exact Nat.dvd_sub hqY hqX
      exact hq.ne_one (Nat.eq_one_of_dvd_one (hac ▸ Nat.dvd_gcd hq_a hq_c))
    have hXY_v : ∀ {w : ℕ}, w ∣ X * Y → w.Coprime v := fun hw =>
      Nat.coprime_of_dvd fun q hq hqw hqv =>
        hq.ne_one (Nat.eq_one_of_dvd_one (hcop_2Q ▸ Nat.dvd_gcd
          (by rw [← hdiff_fac, hX, hY]; exact dvd_trans (dvd_trans hqw hw) ⟨8, by ring⟩)
          (hv_eq ▸ dvd_pow hqv (by omega))))
    have hj_split : j = 3 + (j - 3) := by omega
    have hj_2split : 2 * (j - 3) = 2 * j - 6 := by omega
    have hQ_XY : X ^ 2 + Y ^ 2 = v ^ j := by
      have h2 : 2 * (X ^ 2 + Y ^ 2) = 2 * v ^ j := by
        have hZ : (2 : ℤ) * ((X : ℤ) ^ 2 + (Y : ℤ) ^ 2) = (2 : ℤ) * (v : ℤ) ^ j := by
          have h1 : (X : ℤ) + (Y : ℤ) = (c : ℤ) := by exact_mod_cast hXY_sum
          have h2' : (X : ℤ) + (a : ℤ) = (Y : ℤ) := by exact_mod_cast hXY_diff
          have h3 : (c : ℤ) ^ 2 + (a : ℤ) ^ 2 = 2 * (v : ℤ) ^ j := by
            rw [hv_eq] at hQ; exact_mod_cast hQ
          linear_combination h3 + ((X : ℤ) + (Y : ℤ) + (c : ℤ)) * h1 -
            ((Y : ℤ) - (X : ℤ) + (a : ℤ)) * h2'
        exact_mod_cast hZ
      omega
    rcases Nat.even_or_odd X with hXe | hXo
    · have hYo : Odd Y := by
        obtain ⟨k1, hk1⟩ := hXe; obtain ⟨k2, hk2⟩ := hc_o; exact ⟨k2 - k1, by omega⟩
      have hcop_8X_Y : (8 * X).Coprime Y :=
        Nat.Coprime.mul_left (show (8 : ℕ).Coprime Y from (Nat.coprime_two_left.mpr hYo).pow_left 3)
          hcop_XY
      obtain ⟨r, s, hr_eq, hs_eq⟩ := coprime_mul_eq_pow_both hcop_8X_Y h8XY
      obtain ⟨r₀, rfl⟩ : 2 ∣ r := Nat.prime_two.dvd_of_dvd_pow (by rw [← hr_eq]; exact ⟨4 * X, by ring⟩)
      have hr₀_pos : 0 < r₀ := by
        by_contra h0; have : r₀ = 0 := by omega
        rw [this, mul_zero, zero_pow (by omega)] at hr_eq; omega
      have hs_pos : 0 < s := by
        by_contra h0; have : s = 0 := by omega
        rw [this, zero_pow (by omega)] at hs_eq; omega
      have hs_odd : Odd s := by
        by_contra hne
        have h1 : Even (s ^ j) := (Nat.not_odd_iff_even.mp hne).pow_of_ne_zero (by omega)
        have h2 : Odd (s ^ j) := hs_eq ▸ hYo
        obtain ⟨t1, ht1⟩ := h1; obtain ⟨t2, ht2⟩ := h2; omega
      have hX_val : X = 2 ^ (j - 3) * r₀ ^ j := by
        have h1 : 8 * X = 8 * (2 ^ (j - 3) * r₀ ^ j) := by
          calc 8 * X = (2 * r₀) ^ j := hr_eq
            _ = 2 ^ j * r₀ ^ j := mul_pow 2 r₀ j
            _ = (2 ^ 3 * 2 ^ (j - 3)) * r₀ ^ j := by rw [← pow_add, ← hj_split]
            _ = 8 * (2 ^ (j - 3) * r₀ ^ j) := by ring
        omega
      have hcop_2r0_s : (2 * r₀).Coprime s := Nat.coprime_of_dvd fun q hq hqr hqs =>
        hq.ne_one (Nat.eq_one_of_dvd_one (hcop_8X_Y ▸
          Nat.dvd_gcd (hr_eq ▸ dvd_pow hqr (by omega)) (hs_eq ▸ dvd_pow hqs (by omega))))
      have hcop_sv : s.Coprime v := hXY_v (by
        have h1 : s ∣ Y := by rw [hs_eq]; exact dvd_pow_self s (by omega)
        exact dvd_mul_of_dvd_right h1 X)
      have hcop_rv : r₀.Coprime v := hXY_v (by
        have h1 : r₀ ∣ X := by rw [hX_val]; exact dvd_mul_of_dvd_right (dvd_pow_self r₀ (by omega)) _
        exact dvd_mul_of_dvd_left h1 Y)
      have heq_f : (s ^ 2) ^ j + 2 ^ (2 * j - 6) * (r₀ ^ 2) ^ j = v ^ j := by
        rw [← hQ_XY, hX_val, hs_eq]
        have h1 : (2 ^ (j - 3) * r₀ ^ j) ^ 2 = 2 ^ (2 * j - 6) * (r₀ ^ 2) ^ j := by
          rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm (j - 3) 2, hj_2split,
            Nat.mul_comm j 2]
        have h2 : (s ^ j) ^ 2 = (s ^ 2) ^ j := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
        rw [h1, h2, Nat.add_comm]
      exact ⟨r₀, s, v, hr₀_pos, hs_pos, hv_pos, hs_odd, hv_odd, hcop_2r0_s, hcop_sv, hcop_rv, heq_f⟩
    · have hcop_X_8Y : X.Coprime (8 * Y) :=
        Nat.Coprime.mul_right (show X.Coprime 8 from ((Nat.coprime_two_left.mpr hXo).pow_left 3).symm)
          hcop_XY
      have hX8Y : X * (8 * Y) = u ^ j := by rw [← h8XY]; ring
      obtain ⟨s, r, hs_eq, hr_eq⟩ := coprime_mul_eq_pow_both hcop_X_8Y hX8Y
      obtain ⟨r₀, rfl⟩ : 2 ∣ r := Nat.prime_two.dvd_of_dvd_pow (by rw [← hr_eq]; exact ⟨4 * Y, by ring⟩)
      have hr₀_pos : 0 < r₀ := by
        by_contra h0; have : r₀ = 0 := by omega
        rw [this, mul_zero, zero_pow (by omega)] at hr_eq; omega
      have hs_pos : 0 < s := by
        by_contra h0; have : s = 0 := by omega
        rw [this, zero_pow (by omega)] at hs_eq; omega
      have hs_odd : Odd s := by
        by_contra hne
        have h1 : Even (s ^ j) := (Nat.not_odd_iff_even.mp hne).pow_of_ne_zero (by omega)
        have h2 : Odd (s ^ j) := hs_eq ▸ hXo
        obtain ⟨t1, ht1⟩ := h1; obtain ⟨t2, ht2⟩ := h2; omega
      have hY_val : Y = 2 ^ (j - 3) * r₀ ^ j := by
        have h1 : 8 * Y = 8 * (2 ^ (j - 3) * r₀ ^ j) := by
          calc 8 * Y = (2 * r₀) ^ j := hr_eq
            _ = 2 ^ j * r₀ ^ j := mul_pow 2 r₀ j
            _ = (2 ^ 3 * 2 ^ (j - 3)) * r₀ ^ j := by rw [← pow_add, ← hj_split]
            _ = 8 * (2 ^ (j - 3) * r₀ ^ j) := by ring
        omega
      have hcop_2r0_s : (2 * r₀).Coprime s := Nat.coprime_of_dvd fun q hq hqr hqs =>
        hq.ne_one (Nat.eq_one_of_dvd_one (hcop_X_8Y ▸
          Nat.dvd_gcd (hs_eq ▸ dvd_pow hqs (by omega)) (hr_eq ▸ dvd_pow hqr (by omega))))
      have hcop_sv : s.Coprime v := hXY_v (by
        have h1 : s ∣ X := by rw [hs_eq]; exact dvd_pow_self s (by omega)
        exact dvd_mul_of_dvd_left h1 Y)
      have hcop_rv : r₀.Coprime v := hXY_v (by
        have h1 : r₀ ∣ Y := by rw [hY_val]; exact dvd_mul_of_dvd_right (dvd_pow_self r₀ (by omega)) _
        exact dvd_mul_of_dvd_right h1 X)
      have heq_f : (s ^ 2) ^ j + 2 ^ (2 * j - 6) * (r₀ ^ 2) ^ j = v ^ j := by
        rw [← hQ_XY, hY_val, hs_eq]
        have h1 : (2 ^ (j - 3) * r₀ ^ j) ^ 2 = 2 ^ (2 * j - 6) * (r₀ ^ 2) ^ j := by
          rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm (j - 3) 2, hj_2split,
            Nat.mul_comm j 2]
        have h2 : (s ^ j) ^ 2 = (s ^ 2) ^ j := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
        rw [h1, h2]
      exact ⟨r₀, s, v, hr₀_pos, hs_pos, hv_pos, hs_odd, hv_odd, hcop_2r0_s, hcop_sv, hcop_rv, heq_f⟩
  · right
    have hsum_odd : Odd (c ^ 2 + a ^ 2) := by
      obtain ⟨k1, hk1⟩ := ha_o.pow (n := 2)
      obtain ⟨k2, hk2⟩ := hc_e.pow_of_ne_zero (by decide : 2 ≠ 0)
      exact ⟨k1 + k2, by omega⟩
    have hcop_2 : (c ^ 2 - a ^ 2).Coprime (c ^ 2 + a ^ 2) := Nat.coprime_of_dvd fun q hq hqm hqp => by
      have hq_ne2 : q ≠ 2 := by rintro rfl; obtain ⟨k, hk⟩ := hsum_odd; obtain ⟨t, ht⟩ := hqp; omega
      have hq_c : q ∣ c := hq.dvd_of_dvd_pow ((hq.dvd_mul.mp (by
        rw [show 2 * c ^ 2 = (c ^ 2 - a ^ 2) + (c ^ 2 + a ^ 2) by omega]
        exact Nat.dvd_add hqm hqp)).resolve_left fun h2 =>
          hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2))
      have hq_a : q ∣ a := hq.dvd_of_dvd_pow ((hq.dvd_mul.mp (by
        rw [show 2 * a ^ 2 = (c ^ 2 + a ^ 2) - (c ^ 2 - a ^ 2) by omega]
        exact Nat.dvd_sub hqp hqm)).resolve_left fun h2 =>
          hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2))
      exact hq.ne_one (Nat.eq_one_of_dvd_one (hac ▸ Nat.dvd_gcd hq_a hq_c))
    obtain ⟨u, v, hu_eq, hv_eq⟩ := coprime_mul_eq_pow_both hcop_2 hprod
    have hca_odd : Odd (c + a) := by
      obtain ⟨k1, hk1⟩ := ha_o; obtain ⟨k2, hk2⟩ := hc_e; exact ⟨k1 + k2, by omega⟩
    have hcop_1 : (c - a).Coprime (c + a) := Nat.coprime_of_dvd fun q hq hqm hqp => by
      have hq_ne2 : q ≠ 2 := by rintro rfl; obtain ⟨k, hk⟩ := hca_odd; obtain ⟨t, ht⟩ := hqp; omega
      have hq_c : q ∣ c := (hq.dvd_mul.mp (by
        rw [show 2 * c = (c - a) + (c + a) by omega]
        exact Nat.dvd_add hqm hqp)).resolve_left fun h2 =>
          hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2)
      have hq_a : q ∣ a := (hq.dvd_mul.mp (by
        rw [show 2 * a = (c + a) - (c - a) by omega]
        exact Nat.dvd_sub hqp hqm)).resolve_left fun h2 =>
          hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2)
      exact hq.ne_one (Nat.eq_one_of_dvd_one (hac ▸ Nat.dvd_gcd hq_a hq_c))
    obtain ⟨r, s, hr_eq, hs_eq⟩ := coprime_mul_eq_pow_both hcop_1 (hdiff_fac.trans hu_eq)
    have hr_pos : 0 < r := by
      by_contra h0; have : r = 0 := by omega
      rw [this, zero_pow (by omega)] at hr_eq; omega
    have hr_lt_s : r < s := by
      by_contra hge
      have : s ^ j ≤ r ^ j := Nat.pow_le_pow_left (by omega) j
      omega
    have hv_pos : 0 < v := by
      by_contra h0; have : v = 0 := by omega
      rw [this, zero_pow (by omega)] at hv_eq; omega
    have hr_odd : Odd r := by
      by_contra hne
      have h1 : Even (r ^ j) := (Nat.not_odd_iff_even.mp hne).pow_of_ne_zero (by omega)
      have h2 : Odd (r ^ j) := hr_eq ▸ (by obtain ⟨k, hk⟩ := hca_odd; exact ⟨k - a, by omega⟩)
      obtain ⟨t1, ht1⟩ := h1; obtain ⟨t2, ht2⟩ := h2; omega
    have hs_odd : Odd s := by
      by_contra hne
      have h1 : Even (s ^ j) := (Nat.not_odd_iff_even.mp hne).pow_of_ne_zero (by omega)
      have h2 : Odd (s ^ j) := hs_eq ▸ hca_odd
      obtain ⟨t1, ht1⟩ := h1; obtain ⟨t2, ht2⟩ := h2; omega
    have hv_odd : Odd v := by
      by_contra hne
      have h1 : Even (v ^ j) := (Nat.not_odd_iff_even.mp hne).pow_of_ne_zero (by omega)
      have h2 : Odd (v ^ j) := hv_eq ▸ hsum_odd
      obtain ⟨t1, ht1⟩ := h1; obtain ⟨t2, ht2⟩ := h2; omega
    have hcop_rs : r.Coprime s := Nat.coprime_of_dvd fun q hq hqr hqs =>
      hq.ne_one (Nat.eq_one_of_dvd_one (hcop_1 ▸
        Nat.dvd_gcd (hr_eq ▸ dvd_pow hqr (by omega)) (hs_eq ▸ dvd_pow hqs (by omega))))
    have hcop_rv : r.Coprime v := Nat.coprime_of_dvd fun q hq hqr hqv =>
      hq.ne_one (Nat.eq_one_of_dvd_one (hcop_2 ▸ Nat.dvd_gcd
        (by rw [← hdiff_fac, hr_eq]; exact dvd_mul_of_dvd_left (dvd_pow hqr (by omega)) _)
        (hv_eq ▸ dvd_pow hqv (by omega))))
    have hcop_sv : s.Coprime v := Nat.coprime_of_dvd fun q hq hqs hqv =>
      hq.ne_one (Nat.eq_one_of_dvd_one (hcop_2 ▸ Nat.dvd_gcd
        (by rw [← hdiff_fac, hs_eq]; exact dvd_mul_of_dvd_right (dvd_pow hqs (by omega)) _)
        (hv_eq ▸ dvd_pow hqv (by omega))))
    have h2eq : (r ^ 2) ^ j + (s ^ 2) ^ j = 2 * v ^ j := by
      have hZ : (((r ^ 2) ^ j + (s ^ 2) ^ j : ℕ) : ℤ) = ((2 * v ^ j : ℕ) : ℤ) := by
        have h1 : 2 * (c : ℤ) = (s : ℤ) ^ j + (r : ℤ) ^ j := by
          have : 2 * c = s ^ j + r ^ j := by omega
          exact_mod_cast this
        have h2 : 2 * (a : ℤ) + (r : ℤ) ^ j = (s : ℤ) ^ j := by
          have : 2 * a + r ^ j = s ^ j := by omega
          exact_mod_cast this
        have h3 : (c : ℤ) ^ 2 + (a : ℤ) ^ 2 = (v : ℤ) ^ j := by exact_mod_cast hv_eq
        have hr2 : ((r : ℤ) ^ 2) ^ j = ((r : ℤ) ^ j) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
        have hs2 : ((s : ℤ) ^ 2) ^ j = ((s : ℤ) ^ j) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
        push_cast
        rw [hr2, hs2]
        have h4 : 2 * (((r : ℤ) ^ j) ^ 2 + ((s : ℤ) ^ j) ^ 2) = 4 * (v : ℤ) ^ j := by
          linear_combination 4 * h3 - (2 * (c : ℤ) + (s : ℤ) ^ j + (r : ℤ) ^ j) * h1 -
            (2 * (a : ℤ) + (s : ℤ) ^ j - (r : ℤ) ^ j) * h2
        linarith
      exact_mod_cast hZ
    exact ⟨r, s, v, hr_pos, hr_lt_s, hv_pos, hr_odd, hs_odd, hv_odd, hcop_rs, hcop_rv, hcop_sv, h2eq⟩


private theorem pow_eq_pow_imp_eq {a b n : ℕ} (hn : n ≠ 0) (h : a ^ n = b ^ n) : a = b := by
  rcases lt_trichotomy a b with hlt | heq | hgt
  · exact False.elim ((Nat.pow_lt_pow_left hlt hn).ne h)
  · exact heq
  · exact False.elim ((Nat.pow_lt_pow_left hgt hn).ne h.symm)

private theorem odd_sq_mod8 {x : ℕ} (hx : Odd x) : x ^ 2 % 8 = 1 := by
  obtain ⟨k, rfl⟩ := hx
  rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with h0 | h1
  · obtain ⟨t, ht⟩ : ∃ t, k = 2 * t := ⟨k / 2, by omega⟩
    have : (2 * k + 1) ^ 2 = 8 * (2 * t ^ 2 + t) + 1 := by rw [ht]; ring
    omega
  · obtain ⟨t, ht⟩ : ∃ t, k = 2 * t + 1 := ⟨k / 2, by omega⟩
    have : (2 * k + 1) ^ 2 = 8 * (2 * t ^ 2 + 3 * t + 1) + 1 := by rw [ht]; ring
    omega

private theorem odd_pow4_mod16 {x : ℕ} (hx : Odd x) : x ^ 4 % 16 = 1 := by
  have h8 : x ^ 2 % 8 = 1 := odd_sq_mod8 hx
  obtain ⟨q, hq⟩ : ∃ q, x ^ 2 = 8 * q + 1 := ⟨x ^ 2 / 8, by omega⟩
  have h16 : x ^ 4 = 16 * (4 * q ^ 2 + q) + 1 := by
    calc x ^ 4 = (x ^ 2) ^ 2 := by ring
      _ = (8 * q + 1) ^ 2 := by rw [hq]
      _ = 16 * (4 * q ^ 2 + q) + 1 := by ring
  omega

private theorem odd_pow_odd_mod8 {x e : ℕ} (hx : Odd x) (he : Odd e) : x ^ e % 8 = x % 8 := by
  obtain ⟨m, rfl⟩ := he
  have hsq : x ^ 2 % 8 = 1 := odd_sq_mod8 hx
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add, Nat.mul_mod, ih, hsq, mul_one]
    omega

private theorem sq_mod16_of_mod8 {x : ℕ} (hx : x % 8 = 1 ∨ x % 8 = 7) : x ^ 2 % 16 = 1 := by
  rcases hx with h1 | h7
  · obtain ⟨q, hq⟩ : ∃ q, x = 8 * q + 1 := ⟨x / 8, by omega⟩
    have : x ^ 2 = 16 * (4 * q ^ 2 + q) + 1 := by rw [hq]; ring
    omega
  · obtain ⟨q, hq⟩ : ∃ q, x = 8 * q + 7 := ⟨x / 8, by omega⟩
    have : x ^ 2 = 16 * (4 * q ^ 2 + 7 * q + 3) + 1 := by rw [hq]; ring
    omega

private theorem pow_odd_mod16_of_mod8 {x e : ℕ} (hx : x % 8 = 1 ∨ x % 8 = 7) (he : Odd e) :
    x ^ e % 16 = x % 16 := by
  obtain ⟨m, rfl⟩ := he
  have hsq : x ^ 2 % 16 = 1 := sq_mod16_of_mod8 hx
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add, Nat.mul_mod, ih, hsq, mul_one]
    omega

private theorem even_pow_mod8 {x e : ℕ} (hx : Even x) (he : 3 ≤ e) : x ^ e % 8 = 0 := by
  have h8 : 8 ∣ x ^ e :=
    (show 8 ∣ 2 ^ e from (show 8 = 2 ^ 3 by decide) ▸ Nat.pow_dvd_pow 2 he).trans
      (pow_dvd_pow_of_dvd hx.two_dvd e)
  obtain ⟨q, hq⟩ := h8
  omega

private theorem even_pow_mod16 {x e : ℕ} (hx : Even x) (he : 4 ≤ e) : x ^ e % 16 = 0 := by
  have h16 : 16 ∣ x ^ e :=
    (show 16 ∣ 2 ^ e from (show 16 = 2 ^ 4 by decide) ▸ Nat.pow_dvd_pow 2 he).trans
      (pow_dvd_pow_of_dvd hx.two_dvd e)
  obtain ⟨q, hq⟩ := h16
  omega

private theorem not_even_and_odd {n : ℕ} (he : Even n) (ho : Odd n) : False := by
  obtain ⟨k, hk⟩ := he; obtain ⟨m, hm⟩ := ho; omega

private theorem phi_mul_sub (c b : ℕ) (hlt : b < c) :
    ∀ n : ℕ, 1 ≤ n →
      (c - b) * (∑ k ∈ Finset.range n, c ^ k * b ^ (n - 1 - k)) = c ^ n - b ^ n := by
  intro n hn
  have hZ : ((c : ℤ) - (b : ℤ)) * (∑ k ∈ Finset.range n, (c : ℤ) ^ k * (b : ℤ) ^ (n - 1 - k)) =
      (c : ℤ) ^ n - (b : ℤ) ^ n := by
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; simp
      · have ih' := ih (by omega)
        have hstep : (∑ k ∈ Finset.range (m + 1), (c : ℤ) ^ k * (b : ℤ) ^ (m - k)) =
            (b : ℤ) * (∑ k ∈ Finset.range m, (c : ℤ) ^ k * (b : ℤ) ^ (m - 1 - k)) + (c : ℤ) ^ m := by
          rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro k hk
          have hkm : k < m := Finset.mem_range.mp hk
          rw [show m - k = (m - 1 - k) + 1 by omega, pow_succ]
          ring
        rw [show m + 1 - 1 = m by omega, hstep]
        linear_combination (b : ℤ) * ih'
  have hle_pow : b ^ n ≤ c ^ n := Nat.pow_le_pow_left hlt.le n
  have hZ2 : ((c - b : ℕ) : ℤ) * ((∑ k ∈ Finset.range n, c ^ k * b ^ (n - 1 - k) : ℕ) : ℤ) =
      ((c ^ n - b ^ n : ℕ) : ℤ) := by
    rw [Nat.cast_sub hlt.le, Nat.cast_sub hle_pow]
    push_cast
    exact hZ
  exact_mod_cast hZ2

private theorem phi_binom_expansion {b c j : ℕ} (hlt : b < c) (hj : j.Prime) (hj5 : 5 ≤ j) :
    ∃ T : ℕ,
      (∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k)) = j * b ^ (j - 1) + (c - b) * T ∧
      (j ∣ c - b → j ∣ T) ∧
      (j ∣ (∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k)) ↔ j ∣ c - b) := by
  set d : ℕ := c - b
  set Phi : ℕ := ∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k)
  have hd_pos : 0 < d := by dsimp only [d]; omega
  have hc_eq : c = d + b := by dsimp only [d]; omega
  have hbin : c ^ j = ∑ r ∈ Finset.range (j + 1), d ^ r * b ^ (j - r) * j.choose r := by
    rw [hc_eq]; exact add_pow d b j
  have hpeel1 : c ^ j =
      (∑ r ∈ Finset.range j, d ^ (r + 1) * b ^ (j - (r + 1)) * j.choose (r + 1)) + b ^ j := by
    rw [hbin, Finset.sum_range_succ', pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, mul_one]
  have hpeel2 :
      (∑ r ∈ Finset.range j, d ^ (r + 1) * b ^ (j - (r + 1)) * j.choose (r + 1)) =
      (∑ r ∈ Finset.range (j - 1), d ^ (r + 2) * b ^ (j - (r + 2)) * j.choose (r + 2)) +
      d * (j * b ^ (j - 1)) := by
    have hrg : Finset.range j = Finset.range ((j - 1) + 1) := by congr 1; omega
    rw [hrg, Finset.sum_range_succ', pow_one, Nat.choose_one_right]
    ring
  set T : ℕ := ∑ r ∈ Finset.range (j - 1), d ^ r * b ^ (j - (r + 2)) * j.choose (r + 2)
  have htail :
      (∑ r ∈ Finset.range (j - 1), d ^ (r + 2) * b ^ (j - (r + 2)) * j.choose (r + 2)) =
      d * (d * T) := by
    dsimp only [T]
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [show r + 2 = r + 1 + 1 by omega, pow_succ, pow_succ]
    ring
  have hdiff_eq : c ^ j - b ^ j = d * (j * b ^ (j - 1) + d * T) := by
    have h1 : c ^ j = d * (j * b ^ (j - 1) + d * T) + b ^ j := by
      rw [hpeel1, hpeel2, htail]; ring
    omega
  have hPhi_mul : d * Phi = c ^ j - b ^ j := phi_mul_sub c b hlt j (by omega)
  have hPhi_eq : Phi = j * b ^ (j - 1) + d * T :=
    Nat.eq_of_mul_eq_mul_left hd_pos (hPhi_mul.trans hdiff_eq)
  have hT_dvd : j ∣ d → j ∣ T := fun hjd => by
    apply Finset.dvd_sum
    intro r hr
    have hr_lt : r < j - 1 := Finset.mem_range.mp hr
    by_cases hlast : r + 2 < j
    · exact dvd_mul_of_dvd_right (hj.dvd_choose_self (by omega) hlast) _
    · have hr_pos : 1 ≤ r := by omega
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow hjd (by omega)) _) _
  have hPhi_iff : j ∣ Phi ↔ j ∣ d := by
    set Smid : ℕ := ∑ r ∈ Finset.range (j - 2), d ^ r * b ^ (j - (r + 2)) * j.choose (r + 2)
    have hSmid_dvd : j ∣ Smid := by
      apply Finset.dvd_sum
      intro r hr
      have hr_lt : r < j - 2 := Finset.mem_range.mp hr
      exact dvd_mul_of_dvd_right (hj.dvd_choose_self (by omega) (by omega)) _
    have hT_peel : T = Smid + d ^ (j - 2) := by
      dsimp only [T, Smid]
      have hrg : Finset.range (j - 1) = Finset.range ((j - 2) + 1) := by congr 1; omega
      rw [hrg, Finset.sum_range_succ, show j - 2 + 2 = j by omega,
        Nat.sub_self, pow_zero, mul_one, Nat.choose_self, mul_one]
    have hPhi_split : Phi = j * b ^ (j - 1) + d * Smid + d ^ (j - 1) := by
      have hd_pow : d * d ^ (j - 2) = d ^ (j - 1) := by
        rw [Nat.mul_comm, ← pow_succ, show j - 2 + 1 = j - 1 by omega]
      rw [hPhi_eq, hT_peel, Nat.mul_add, hd_pow, Nat.add_assoc]
    have hpref_dvd : j ∣ j * b ^ (j - 1) + d * Smid :=
      Nat.dvd_add (dvd_mul_right j _) (dvd_mul_of_dvd_right hSmid_dvd d)
    constructor
    · intro hjPhi
      have hjd_pow : j ∣ d ^ (j - 1) := by
        have hsub : d ^ (j - 1) = Phi - (j * b ^ (j - 1) + d * Smid) := by omega
        rw [hsub]; exact Nat.dvd_sub hjPhi hpref_dvd
      exact hj.dvd_of_dvd_pow hjd_pow
    · intro hjd
      rw [hPhi_split]
      exact Nat.dvd_add hpref_dvd (dvd_pow hjd (by omega))
  exact ⟨T, hPhi_eq, hT_dvd, hPhi_iff⟩

private theorem phi_odd {b c j : ℕ} (hbc : b.Coprime c) (hj_odd : Odd j) :
    Odd (∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k)) := by
  have hstep_gen : ∀ m : ℕ,
      (∑ k ∈ Finset.range (m + 1), c ^ k * b ^ (m - k)) =
      b * (∑ k ∈ Finset.range m, c ^ k * b ^ (m - 1 - k)) + c ^ m := by
    intro m
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    have hkm : k < m := Finset.mem_range.mp hk
    rw [show m - k = (m - 1 - k) + 1 by omega, pow_succ]
    ring
  have hj1 : 1 ≤ j := by obtain ⟨m, rfl⟩ := hj_odd; omega
  have hj2 : j % 2 = 1 := Nat.odd_iff.mp hj_odd
  have hnot_both : ¬ (b % 2 = 0 ∧ c % 2 = 0) := fun ⟨hb2, hc2⟩ => by
    have h2g : 2 ∣ Nat.gcd b c := Nat.dvd_gcd ⟨b / 2, by omega⟩ ⟨c / 2, by omega⟩
    rw [hbc] at h2g; omega
  apply Nat.odd_iff.mpr
  rcases (by omega : b % 2 = 0 ∨ b % 2 = 1) with hb2 | hb2 <;>
    rcases (by omega : c % 2 = 0 ∨ c % 2 = 1) with hc2 | hc2
  · omega
  · have haux : ∀ n : ℕ, 1 ≤ n → (∑ k ∈ Finset.range n, c ^ k * b ^ (n - 1 - k)) % 2 = 1 := by
      intro n hn
      induction n with
      | zero => omega
      | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0; simp
        · have hcm : c ^ m % 2 = 1 := Nat.odd_iff.mp ((Nat.odd_iff.mpr hc2).pow (n := m))
          have hih := ih (by omega)
          rw [show m + 1 - 1 = m by omega, hstep_gen m, Nat.add_mod, Nat.mul_mod, hb2, hih, hcm]
    exact haux j hj1
  · have haux : ∀ n : ℕ, 1 ≤ n → (∑ k ∈ Finset.range n, c ^ k * b ^ (n - 1 - k)) % 2 = 1 := by
      intro n hn
      induction n with
      | zero => omega
      | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0; simp
        · have hcm : c ^ m % 2 = 0 := by
            obtain ⟨q, hq⟩ : ∃ q, c = 2 * q := ⟨c / 2, by omega⟩
            obtain ⟨t, ht⟩ : 2 ∣ c ^ m := dvd_pow ⟨q, hq⟩ hm0
            omega
          have hih := ih (by omega)
          rw [show m + 1 - 1 = m by omega, hstep_gen m, Nat.add_mod, Nat.mul_mod, hb2, hih, hcm]
    exact haux j hj1
  · have haux : ∀ n : ℕ, (∑ k ∈ Finset.range n, c ^ k * b ^ (n - 1 - k)) % 2 = n % 2 := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0; simp
        · have hcm : c ^ m % 2 = 1 := Nat.odd_iff.mp ((Nat.odd_iff.mpr hc2).pow (n := m))
          rw [show m + 1 - 1 = m by omega, hstep_gen m, Nat.add_mod, Nat.mul_mod, hb2, ih, hcm]
          omega
    rw [haux j, hj2]

private theorem even_of_two_dvd {n : ℕ} (h : 2 ∣ n) : Even n := by
  obtain ⟨k, hk⟩ := h; exact ⟨k, by omega⟩

private theorem mod8_of_descent_even {p r₀ s v : ℕ} (hpodd : Odd p) (hp5 : 5 ≤ p)
    (hs_odd : Odd s) (hv_odd : Odd v)
    (heq : (s ^ 2) ^ p + 2 ^ (2 * p - 6) * (r₀ ^ 2) ^ p = v ^ p) : v % 8 = 1 := by
  have hs8 : (s ^ 2) ^ p % 8 = 1 := by
    rw [Nat.pow_mod, odd_sq_mod8 hs_odd, one_pow]; rfl
  have h2d : 8 ∣ 2 ^ (2 * p - 6) :=
    (show 8 = 2 ^ 3 by decide) ▸ Nat.pow_dvd_pow 2 (by omega)
  obtain ⟨q, hq⟩ : 8 ∣ 2 ^ (2 * p - 6) * (r₀ ^ 2) ^ p := dvd_mul_of_dvd_left h2d _
  have hterm : 2 ^ (2 * p - 6) * (r₀ ^ 2) ^ p % 8 = 0 := by omega
  have hv8 : v ^ p % 8 = v % 8 := odd_pow_odd_mod8 hv_odd hpodd
  have h := congrArg (fun x => x % 8) heq
  rw [Nat.add_mod, hs8, hterm, hv8] at h
  omega

private theorem mod4_of_descent_odd {p r s v : ℕ} (hpodd : Odd p)
    (hr_odd : Odd r) (hs_odd : Odd s) (hv_odd : Odd v)
    (heq : (r ^ 2) ^ p + (s ^ 2) ^ p = 2 * v ^ p) : v % 4 = 1 := by
  have hr8 : (r ^ 2) ^ p % 8 = 1 := by
    rw [Nat.pow_mod, odd_sq_mod8 hr_odd, one_pow]; rfl
  have hs8 : (s ^ 2) ^ p % 8 = 1 := by
    rw [Nat.pow_mod, odd_sq_mod8 hs_odd, one_pow]; rfl
  have hv8 : v ^ p % 8 = v % 8 := odd_pow_odd_mod8 hv_odd hpodd
  have h := congrArg (fun x => x % 8) heq
  rw [Nat.add_mod, hr8, hs8, Nat.mul_mod, hv8] at h
  omega

private theorem even_not_pow2_ge_six {b : ℕ} (hb : 0 < b) (h2b : 2 ∣ b)
    (hnb : ¬ ∃ j : ℕ, 0 < j ∧ b = 2 ^ j) :
    6 ≤ b ∧ ∃ r : ℕ, r.Prime ∧ Odd r ∧ r ∣ b := by
  have hodd_fac : ∃ r : ℕ, r.Prime ∧ Odd r ∧ r ∣ b := by
    suffices ∀ n : ℕ, 0 < n → (¬ ∃ j : ℕ, n = 2 ^ j) → ∃ r : ℕ, r.Prime ∧ Odd r ∧ r ∣ n by
      apply this b hb
      rintro ⟨j, hj⟩
      by_cases hj0 : j = 0
      · rw [hj0, pow_zero] at hj; obtain ⟨k, hk⟩ := h2b; omega
      · exact hnb ⟨j, by omega, hj⟩
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn hnot2
      rcases Nat.even_or_odd n with ⟨m, hm⟩ | hodd
      · have hm_pos : 0 < m := by omega
        have hm_lt : m < n := by omega
        have hm_not2 : ¬ ∃ j : ℕ, m = 2 ^ j := by
          rintro ⟨j, rfl⟩
          exact hnot2 ⟨j + 1, by rw [hm, pow_succ]; ring⟩
        obtain ⟨r, hrp, hro, hrm⟩ := ih m hm_lt hm_pos hm_not2
        exact ⟨r, hrp, hro, dvd_trans hrm ⟨2, by omega⟩⟩
      · have hn1 : n ≠ 1 := fun h1 => hnot2 ⟨0, by rw [h1, pow_zero]⟩
        have hrp : n.minFac.Prime := Nat.minFac_prime hn1
        have hrd : n.minFac ∣ n := Nat.minFac_dvd n
        have hro : Odd n.minFac := by
          by_contra hne
          have h2n : 2 ∣ n := dvd_trans (Nat.not_odd_iff_even.mp hne).two_dvd hrd
          obtain ⟨k, hk⟩ := hodd; obtain ⟨t, ht⟩ := h2n; omega
        exact ⟨n.minFac, hrp, hro, hrd⟩
  obtain ⟨r, hrp, hro, hrb⟩ := hodd_fac
  have hr3 : 3 ≤ r := by have := hrp.two_le; obtain ⟨k, hk⟩ := hro; omega
  have hcop2r : (2 : ℕ).Coprime r := Nat.coprime_two_left.mpr hro
  have h2r_dvd : 2 * r ∣ b := hcop2r.mul_dvd_of_dvd_of_dvd h2b hrb
  have hle : 2 * r ≤ b := Nat.le_of_dvd hb h2r_dvd
  exact ⟨by omega, r, hrp, hro, hrb⟩

private theorem prime_dvd_pow4_add_pow4_mod8 {a b q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hqa : ¬ q ∣ a) (hqb : ¬ q ∣ b) (hd : q ∣ a ^ 4 + b ^ 4) : q % 8 = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have ha0 : (a : ZMod q) ≠ 0 := fun h0 => hqa ((ZMod.natCast_eq_zero_iff a q).mp h0)
  have hb0 : (b : ZMod q) ≠ 0 := fun h0 => hqb ((ZMod.natCast_eq_zero_iff b q).mp h0)
  have hsum : (a : ZMod q) ^ 4 + (b : ZMod q) ^ 4 = 0 := by
    have h0 := (ZMod.natCast_eq_zero_iff (a ^ 4 + b ^ 4) q).mpr hd
    simpa only [Nat.cast_add, Nat.cast_pow] using h0
  have heq : (a : ZMod q) ^ 4 = -((b : ZMod q) ^ 4) := by linear_combination hsum
  have ha_flt : (a : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha0
  have hb_flt : (b : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hb0
  have h2ne : (2 : ZMod q) ≠ 0 := fun h0 => by
    have hq2' : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hq2'
    have := hq.two_le
    omega
  have hq_odd : q % 2 = 1 := by
    rcases (by omega : q % 2 = 0 ∨ q % 2 = 1) with h0 | h1
    · exfalso
      have h2q : 2 ∣ q := Nat.dvd_of_mod_eq_zero h0
      exact hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h2q).symm
    · exact h1
  have hkill_odd : ∀ k : ℕ, 4 * (2 * k + 1) = q - 1 ∨ 4 * (2 * k + 1) = 2 * (q - 1) → False := by
    intro k hk
    have hpow := congrArg (fun z : ZMod q => z ^ (2 * k + 1)) heq
    rw [Odd.neg_pow ⟨k, rfl⟩, ← pow_mul, ← pow_mul] at hpow
    rcases hk with h1 | h2
    · rw [h1, ha_flt, hb_flt] at hpow
      exact h2ne (by linear_combination hpow)
    · rw [h2, mul_comm 2 (q - 1), pow_mul, pow_mul, ha_flt, hb_flt, one_pow] at hpow
      exact h2ne (by linear_combination hpow)
  rcases (by omega : q % 8 = 1 ∨ q % 8 = 3 ∨ q % 8 = 5 ∨ q % 8 = 7) with h1 | h3 | h5 | h7
  · exact h1
  · exact False.elim (hkill_odd (q / 4) (Or.inr (by omega)))
  · exact False.elim (hkill_odd (q / 8) (Or.inl (by omega)))
  · exact False.elim (hkill_odd (q / 4) (Or.inr (by omega)))

private theorem composite_mod8_ge_697 {c p q : ℕ} (hc : 0 < c) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hpc : p ∣ c) (hqc : q ∣ c) (hp8 : p % 8 = 1) (hq8 : q % 8 = 1) :
    697 ≤ c := by
  have hge17 : ∀ r : ℕ, r.Prime → r % 8 = 1 → 17 ≤ r := fun r hr hr8 => by
    have h2 : 2 ≤ r := hr.two_le
    have hne9 : r ≠ 9 := by rintro rfl; exact absurd hr (by decide)
    omega
  have hge41 : ∀ r : ℕ, r.Prime → r % 8 = 1 → 17 < r → 41 ≤ r := fun r hr hr8 hgt => by
    have hne25 : r ≠ 25 := by rintro rfl; exact absurd hr (by decide)
    have hne33 : r ≠ 33 := by rintro rfl; exact absurd hr (by decide)
    omega
  have hp17 : 17 ≤ p := hge17 p hp hp8
  have hq17 : 17 ≤ q := hge17 q hq hq8
  have hcop : p.Coprime q :=
    hp.coprime_iff_not_dvd.mpr fun hd => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)
  have hpq_dvd : p * q ∣ c := hcop.mul_dvd_of_dvd_of_dvd hpc hqc
  have hle : p * q ≤ c := Nat.le_of_dvd hc hpq_dvd
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · have hq41 : 41 ≤ q := hge41 q hq hq8 (by omega)
    nlinarith only [hp17, hq41, hle]
  · have hp41 : 41 ≤ p := hge41 p hp hp8 (by omega)
    nlinarith only [hq17, hp41, hle]

private theorem descent_ppp {a b c p : ℕ} (ha : 0 < a) (hao : Odd a) (hab : a.Coprime b)
    (hbc : b.Coprime c) (hp : p.Prime) (hp_odd : Odd p) (hp5 : 5 ≤ p)
    (heq : a ^ p + b ^ p = c ^ p) :
    b < c ∧ ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ Odd u ∧ Odd v ∧ ¬ p ∣ v ∧ u.Coprime v ∧
      ((¬ p ∣ a ∧ u * v = a ∧ c - b = u ^ p ∧
          (∑ k ∈ Finset.range p, c ^ k * b ^ (p - 1 - k)) = v ^ p) ∨
        (p ∣ a ∧ p * u * v = a ∧ c - b = p ^ (p - 1) * u ^ p ∧
          (∑ k ∈ Finset.range p, c ^ k * b ^ (p - 1 - k)) = p * v ^ p)) := by
  have hlt : b < c := by
    by_contra hge
    have : c ^ p ≤ b ^ p := Nat.pow_le_pow_left (by omega) p
    have : 0 < a ^ p := pow_pos ha p
    omega
  refine ⟨hlt, ?_⟩
  set d : ℕ := c - b
  set Phi : ℕ := ∑ k ∈ Finset.range p, c ^ k * b ^ (p - 1 - k)
  have hd_pos : 0 < d := by dsimp only [d]; omega
  have hprod : d * Phi = a ^ p := by
    have h1 := phi_mul_sub c b hlt p (by omega)
    have h2 : c ^ p - b ^ p = a ^ p := by omega
    exact h1.trans h2
  have hPhi_pos : 0 < Phi := by
    by_contra h0; have : Phi = 0 := by omega
    rw [this, mul_zero] at hprod
    have : 0 < a ^ p := pow_pos ha p
    omega
  have hPhi_odd : Odd Phi := phi_odd hbc hp_odd
  obtain ⟨T, hPhi_eq, hT_dvd, hPhi_iff⟩ := phi_binom_expansion hlt hp hp5
  change Phi = p * b ^ (p - 1) + d * T at hPhi_eq
  change p ∣ d → p ∣ T at hT_dvd
  change p ∣ Phi ↔ p ∣ d at hPhi_iff
  have hprime_dvd : ∀ q : ℕ, q.Prime → q ∣ d → q ∣ Phi → q = p := by
    intro q hq hqd hqPhi
    have hq_pb : q ∣ p * b ^ (p - 1) := by
      have h1 : p * b ^ (p - 1) = Phi - d * T := by omega
      rw [h1]; exact Nat.dvd_sub hqPhi (dvd_mul_of_dvd_left hqd T)
    rcases hq.dvd_mul.mp hq_pb with hqp | hqb
    · exact (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
    · exfalso
      have hqb' : q ∣ b := hq.dvd_of_dvd_pow hqb
      have hqc' : q ∣ c := by
        have : c = b + d := by dsimp only [d]; omega
        rw [this]; exact Nat.dvd_add hqb' hqd
      exact hq.ne_one (Nat.eq_one_of_dvd_one (hbc ▸ Nat.dvd_gcd hqb' hqc'))
  by_cases hpa : p ∣ a
  · have hp_not_b : ¬ p ∣ b := fun hpb => by
      have hpg : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa hpb
      rw [hab] at hpg
      exact hp.ne_one (Nat.eq_one_of_dvd_one hpg)
    have hpd : p ∣ d := by
      have hpap : p ∣ d * Phi := by rw [hprod]; exact dvd_pow hpa (by omega)
      rcases hp.dvd_mul.mp hpap with h | h
      · exact h
      · exact hPhi_iff.mp h
    have hpPhi : p ∣ Phi := hPhi_iff.mpr hpd
    obtain ⟨Q, hQ⟩ := hpPhi
    have hp_not_Q : ¬ p ∣ Q := fun ⟨Q₂, hQ₂⟩ => by
      have hp2Phi : p ^ 2 ∣ Phi := ⟨Q₂, by rw [hQ, hQ₂]; ring⟩
      have hp2_dT : p ^ 2 ∣ d * T := by
        rw [sq]; exact mul_dvd_mul hpd (hT_dvd hpd)
      have hp2_pb : p ^ 2 ∣ p * b ^ (p - 1) := by
        have : p * b ^ (p - 1) = Phi - d * T := by omega
        rw [this]; exact Nat.dvd_sub hp2Phi hp2_dT
      obtain ⟨m, hm⟩ := hp2_pb
      have hpb_pow : p ∣ b ^ (p - 1) := ⟨m, by
        have h1 : p * b ^ (p - 1) = p * (p * m) := by rw [hm]; ring
        exact Nat.eq_of_mul_eq_mul_left hp.pos h1⟩
      exact hp_not_b (hp.dvd_of_dvd_pow hpb_pow)
    obtain ⟨a₁, ha₁⟩ := hpa
    have hdQ : d * Q = p ^ (p - 1) * a₁ ^ p := by
      have hpp : p ^ p = p * p ^ (p - 1) := by
        rw [← pow_succ', show p - 1 + 1 = p by omega]
      have h1 : p * (d * Q) = p * (p ^ (p - 1) * a₁ ^ p) := by
        calc p * (d * Q) = d * (p * Q) := by ring
          _ = d * Phi := by rw [hQ]
          _ = a ^ p := hprod
          _ = (p * a₁) ^ p := by rw [ha₁]
          _ = p ^ p * a₁ ^ p := mul_pow p a₁ p
          _ = p * (p ^ (p - 1) * a₁ ^ p) := by rw [hpp]; ring
      exact Nat.eq_of_mul_eq_mul_left hp.pos h1
    have hcop_pp1_Q : (p ^ (p - 1)).Coprime Q :=
      (hp.coprime_iff_not_dvd.mpr hp_not_Q).pow_left (p - 1)
    have hpp1_d : p ^ (p - 1) ∣ d := hcop_pp1_Q.dvd_of_dvd_mul_right ⟨a₁ ^ p, hdQ⟩
    obtain ⟨P, hP⟩ := hpp1_d
    have hPQ : P * Q = a₁ ^ p := by
      have h1 : p ^ (p - 1) * (P * Q) = p ^ (p - 1) * a₁ ^ p := by
        rw [← mul_assoc, ← hP]; exact hdQ
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos (p - 1)) h1
    have hcop_PQ : P.Coprime Q := Nat.coprime_of_dvd fun q hq hqP hqQ => by
      have hqd : q ∣ d := by rw [hP]; exact dvd_mul_of_dvd_right hqP (p ^ (p - 1))
      have hqPhi : q ∣ Phi := by rw [hQ]; exact dvd_mul_of_dvd_right hqQ p
      have hqp : q = p := hprime_dvd q hq hqd hqPhi
      rw [hqp] at hqQ
      exact hp_not_Q hqQ
    obtain ⟨u, v, hu_eq, hv_eq⟩ := coprime_mul_eq_pow_both hcop_PQ hPQ
    have hu_pos : 0 < u := by
      by_contra h0; have : u = 0 := by omega
      rw [this, zero_pow (by omega)] at hu_eq; rw [hu_eq, mul_zero] at hP; omega
    have hv_pos : 0 < v := by
      by_contra h0; have : v = 0 := by omega
      rw [this, zero_pow (by omega)] at hv_eq; rw [hv_eq, mul_zero] at hQ; omega
    have hv_odd : Odd v := by
      by_contra hne
      have h1 : Even (v ^ p) := (Nat.not_odd_iff_even.mp hne).pow_of_ne_zero (by omega)
      obtain ⟨t, ht⟩ := h1
      have h2 : Even Phi := ⟨p * t, by rw [hQ, hv_eq, ht]; ring⟩
      exact not_even_and_odd h2 hPhi_odd
    have hp_not_v : ¬ p ∣ v := fun h => hp_not_Q (by rw [hv_eq]; exact dvd_pow h (by omega))
    have hcop_uv : u.Coprime v := Nat.coprime_of_dvd fun q hq hqu hqv =>
      hq.ne_one (Nat.eq_one_of_dvd_one (hcop_PQ ▸
        Nat.dvd_gcd (hu_eq ▸ dvd_pow hqu (by omega)) (hv_eq ▸ dvd_pow hqv (by omega))))
    have hprod_a : p * u * v = a := by
      have hpow : (u * v) ^ p = a₁ ^ p := by rw [mul_pow, ← hu_eq, ← hv_eq, hPQ]
      have huv_a₁ : u * v = a₁ := pow_eq_pow_imp_eq (by omega) hpow
      rw [ha₁, ← huv_a₁]; ring
    have hu_odd : Odd u := by
      by_contra hne
      obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp hne
      have hae : Even a := ⟨p * t * v, by rw [← hprod_a, ht]; ring⟩
      exact not_even_and_odd hae hao
    exact ⟨u, v, hu_pos, hv_pos, hu_odd, hv_odd, hp_not_v, hcop_uv,
      Or.inr ⟨⟨a₁, ha₁⟩, hprod_a, by rw [← hu_eq]; exact hP, by rw [← hv_eq]; exact hQ⟩⟩
  · have hcop_dPhi : d.Coprime Phi := Nat.coprime_of_dvd fun q hq hqd hqPhi => by
      have hqp : q = p := hprime_dvd q hq hqd hqPhi
      rw [hqp] at hqd
      have hpap : p ∣ a ^ p := by rw [← hprod]; exact dvd_mul_of_dvd_left hqd Phi
      exact hpa (hp.dvd_of_dvd_pow hpap)
    obtain ⟨u, v, hu_eq, hv_eq⟩ := coprime_mul_eq_pow_both hcop_dPhi hprod
    have hu_pos : 0 < u := by
      by_contra h0; have : u = 0 := by omega
      rw [this, zero_pow (by omega)] at hu_eq; omega
    have hv_pos : 0 < v := by
      by_contra h0; have : v = 0 := by omega
      rw [this, zero_pow (by omega)] at hv_eq; omega
    have hv_odd : Odd v := by
      by_contra hne
      have h1 : Even (v ^ p) := (Nat.not_odd_iff_even.mp hne).pow_of_ne_zero (by omega)
      exact not_even_and_odd (hv_eq ▸ h1) hPhi_odd
    have hp_not_v : ¬ p ∣ v := fun h => hpa (hp.dvd_of_dvd_pow
      (by rw [← hprod, hv_eq]; exact dvd_mul_of_dvd_right (dvd_pow h (by omega)) d))
    have hcop_uv : u.Coprime v := Nat.coprime_of_dvd fun q hq hqu hqv =>
      hq.ne_one (Nat.eq_one_of_dvd_one (hcop_dPhi ▸
        Nat.dvd_gcd (hu_eq ▸ dvd_pow hqu (by omega)) (hv_eq ▸ dvd_pow hqv (by omega))))
    have hprod_a : u * v = a :=
      pow_eq_pow_imp_eq (n := p) (by omega) (by rw [mul_pow, ← hu_eq, ← hv_eq, hprod])
    have hu_odd : Odd u := by
      by_contra hne
      obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp hne
      have hae : Even a := ⟨t * v, by rw [← hprod_a, ht]; ring⟩
      exact not_even_and_odd hae hao
    exact ⟨u, v, hu_pos, hv_pos, hu_odd, hv_odd, hp_not_v, hcop_uv,
      Or.inl ⟨hpa, hprod_a, hu_eq, hv_eq⟩⟩

private theorem odd_a_parity {a b c x y z : ℕ} (hao : Odd a)
    (_ : 3 ≤ x) (hy3 : 3 ≤ y) (hz3 : 3 ≤ z)
    (heq : a ^ x + b ^ y = c ^ z) :
    (Even b ∧ Odd c) ∨ (Odd b ∧ Even c) := by
  rcases Nat.even_or_odd b with hbe | hbo
  · left
    have hcz : Odd (c ^ z) := by
      rw [← heq]
      obtain ⟨k1, hk1⟩ := hao.pow (n := x)
      obtain ⟨k2, hk2⟩ := hbe.pow_of_ne_zero (by omega : y ≠ 0)
      exact ⟨k1 + k2, by omega⟩
    have hco : Odd c := by
      by_contra hne
      exact not_even_and_odd ((Nat.not_odd_iff_even.mp hne).pow_of_ne_zero (by omega)) hcz
    exact ⟨hbe, hco⟩
  · right
    have hcz : Even (c ^ z) := by
      rw [← heq]
      obtain ⟨k1, hk1⟩ := hao.pow (n := x)
      obtain ⟨k2, hk2⟩ := hbo.pow (n := y)
      exact ⟨k1 + k2 + 1, by omega⟩
    obtain ⟨kc, hkc⟩ := Nat.prime_two.dvd_of_dvd_pow hcz.two_dvd
    exact ⟨hbo, ⟨kc, by omega⟩⟩

private theorem mod_locks_odd_xyz {a b c x y z : ℕ} (hao : Odd a)
    (_ : 3 ≤ x) (hxodd : Odd x) (hy3 : 3 ≤ y) (hyodd : Odd y) (hz3 : 3 ≤ z) (hzodd : Odd z)
    (hpar : (Even b ∧ Odd c) ∨ (Odd b ∧ Even c))
    (heq : a ^ x + b ^ y = c ^ z) :
    (2 ∣ b → a % 8 = c % 8) ∧ (2 ∣ c → 8 ∣ a + b) := by
  refine ⟨fun h2b => ?_, fun h2c => ?_⟩
  · have hbe : Even b := even_of_two_dvd h2b
    have hco : Odd c := by
      rcases hpar with ⟨_, hco⟩ | ⟨hbo, _⟩
      · exact hco
      · exact False.elim (not_even_and_odd hbe hbo)
    have ha8 : a ^ x % 8 = a % 8 := odd_pow_odd_mod8 hao hxodd
    have hb8 : b ^ y % 8 = 0 := even_pow_mod8 hbe hy3
    have hc8 : c ^ z % 8 = c % 8 := odd_pow_odd_mod8 hco hzodd
    have h := congrArg (fun t => t % 8) heq
    rw [Nat.add_mod, ha8, hb8, hc8] at h; omega
  · have hce : Even c := even_of_two_dvd h2c
    have hbo : Odd b := by
      rcases hpar with ⟨_, hco⟩ | ⟨hbo, _⟩
      · exact False.elim (not_even_and_odd hce hco)
      · exact hbo
    have ha8 : a ^ x % 8 = a % 8 := odd_pow_odd_mod8 hao hxodd
    have hb8 : b ^ y % 8 = b % 8 := odd_pow_odd_mod8 hbo hyodd
    have hc8 : c ^ z % 8 = 0 := even_pow_mod8 hce hz3
    have h := congrArg (fun t => t % 8) heq
    rw [Nat.add_mod, ha8, hb8, hc8] at h
    exact Nat.dvd_of_mod_eq_zero (by omega)

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 a b c x y z ha hb hc hao hab hac hbc hx hy hz h333 h444 _hna hnb hpq h2c _h2b heq
  have hx3 : 3 ≤ x := hx.elim (by omega) (fun h => h.2)
  have hy3 : 3 ≤ y := hy.elim (by omega) (fun h => h.2)
  have hz3 : 3 ≤ z := hz.elim (by omega) (fun h => h.2)
  have hpar2 : (Even b ∧ Odd c) ∨ (Odd b ∧ Even c) := odd_a_parity hao hx3 hy3 hz3 heq
  have hpar3 : (Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨
      (Odd a ∧ Odd b ∧ Even c) :=
    hpar2.elim (fun h => Or.inr (Or.inl ⟨hao, h.1, h.2⟩))
      (fun h => Or.inr (Or.inr ⟨hao, h.1, h.2⟩))
  have hb6 : 2 ∣ b → 6 ≤ b ∧ (∃ r : ℕ, r.Prime ∧ Odd r ∧ r ∣ b) := fun h2b =>
    even_not_pow2_ge_six hb h2b hnb
  rcases hx with rfl | ⟨hxp, _⟩
  · rcases hy with rfl | ⟨hyp, _⟩
    · rcases hz with rfl | ⟨hzp, _⟩
      · exact False.elim (h444 ⟨rfl, rfl, rfl⟩)
      · have hzodd : Odd z := hzp.odd_of_ne_two (by omega)
        have h2b_d : 2 ∣ b ∧ Odd c := by
          rcases hpar2 with ⟨hbe, hco⟩ | ⟨_, hce⟩
          · exact ⟨hbe.two_dvd, hco⟩
          · exact False.elim ((h2c hce.two_dvd).1 ⟨rfl, rfl⟩)
        have hc16 : c % 16 = 1 := by
          have ha16 : a ^ 4 % 16 = 1 := odd_pow4_mod16 hao
          have hb16 : b ^ 4 % 16 = 0 := even_pow_mod16 (even_of_two_dvd h2b_d.1) (by omega)
          have h16 := congrArg (fun t => t % 16) heq
          rw [Nat.add_mod, ha16, hb16, add_zero] at h16
          have hcz16 : c ^ z % 16 = 1 := by omega
          have hc8 : c % 8 = 1 := by
            have : c ^ z % 8 = 1 := by omega
            rwa [odd_pow_odd_mod8 h2b_d.2 hzodd] at this
          have hcz16' : c ^ z % 16 = c % 16 := pow_odd_mod16_of_mod8 (Or.inl hc8) hzodd
          omega
        have hq8 : ∀ q : ℕ, q.Prime → q ∣ c → q % 8 = 1 := fun q hq hqc => by
          have hq2 : q ≠ 2 := by
            rintro rfl; obtain ⟨k, hk⟩ := h2b_d.2; obtain ⟨t, ht⟩ := hqc; omega
          have hqa : ¬ q ∣ a := fun h => hq.ne_one (Nat.eq_one_of_dvd_one (hac ▸ Nat.dvd_gcd h hqc))
          have hqb : ¬ q ∣ b := fun h => hq.ne_one (Nat.eq_one_of_dvd_one (hbc ▸ Nat.dvd_gcd h hqc))
          have hd : q ∣ a ^ 4 + b ^ 4 := by rw [heq]; exact dvd_pow hqc (by omega)
          exact prime_dvd_pow4_add_pow4_mod8 hq hq2 hqa hqb hd
        obtain ⟨p, q, hp, hq, hpq_ne, hpc, hqc⟩ := hpq
        have hc697 : 697 ≤ c :=
          composite_mod8_ge_697 (by omega) hp hq hpq_ne hpc hqc (hq8 p hp hpc) (hq8 q hq hqc)
        exact h3 a b c 4 4 z ha hb hc hao hab hac hbc ⟨p, q, hp, hq, hpq_ne, hpc, hqc⟩ hpar2 hb6
          (Or.inl ⟨rfl, rfl, hzp, hzodd, h2b_d.1, hc697, hc16, hq8⟩) heq
    · have hyodd : Odd y := hyp.odd_of_ne_two (by omega)
      rcases hz with rfl | ⟨hzp, _⟩
      · by_cases hy3_eq : y = 3
        · subst hy3_eq
          have hpar_swap : (Even b ∧ Odd a ∧ Odd c) ∨ (Odd b ∧ Even a ∧ Odd c) ∨
              (Odd b ∧ Odd a ∧ Even c) :=
            hpar2.elim (fun h => Or.inl ⟨h.1, hao, h.2⟩) (fun h => Or.inr (Or.inr ⟨h.1, hao, h.2⟩))
          exact kill_j4 hb ha hac hpar_swap (by rw [Nat.add_comm]; exact heq)
        · have hy5 : 5 ≤ y := by obtain ⟨k, hk⟩ := hyodd; omega
          rcases descent_i4 ha hb hac hy5 hpar3 heq with
            ⟨r₀, s, v, hr₀, hs, hv, hs_odd, hv_odd, hcop1, hcop2, hcop3, heq1⟩ |
            ⟨r', s, v, hr', hrs, hv, hr'_odd, hs_odd, hv_odd, hcop1, hcop2, hcop3, heq2⟩
          · exact (h1 y hyp hyodd hy5).1 r₀ s v hr₀ hs hv hs_odd hv_odd
              (mod8_of_descent_even hyodd hy5 hs_odd hv_odd heq1) hcop1 hcop2 hcop3 heq1
          · exact (h1 y hyp hyodd hy5).2 r' s v hr' hrs hv hr'_odd hs_odd hv_odd
              (mod4_of_descent_odd hyodd hr'_odd hs_odd hv_odd heq2) hcop1 hcop2 hcop3 heq2
      · have hzodd : Odd z := hzp.odd_of_ne_two (by omega)
        have hlock_b : 2 ∣ b → c % 8 = 1 ∧ (5 ≤ y → c % 16 = 1) := fun h2b => by
          have hbe : Even b := even_of_two_dvd h2b
          have hco : Odd c := by
            rcases hpar2 with ⟨_, hco⟩ | ⟨hbo, _⟩
            · exact hco
            · exact False.elim (not_even_and_odd hbe hbo)
          have hc8 : c % 8 = 1 := by
            have ha8 : a ^ 4 % 8 = 1 := by have := odd_pow4_mod16 hao; omega
            have hb8 : b ^ y % 8 = 0 := even_pow_mod8 hbe hy3
            have hc8' : c ^ z % 8 = c % 8 := odd_pow_odd_mod8 hco hzodd
            have h := congrArg (fun t => t % 8) heq
            rw [Nat.add_mod, ha8, hb8, hc8'] at h; omega
          refine ⟨hc8, fun hy5 => ?_⟩
          have ha16 : a ^ 4 % 16 = 1 := odd_pow4_mod16 hao
          have hb16 : b ^ y % 16 = 0 := even_pow_mod16 hbe (by omega)
          have hcz16 : c ^ z % 16 = c % 16 := pow_odd_mod16_of_mod8 (Or.inl hc8) hzodd
          have h := congrArg (fun t => t % 16) heq
          rw [Nat.add_mod, ha16, hb16, hcz16] at h; omega
        have hlock_c : 2 ∣ c → b % 8 = 7 ∧ (5 ≤ z → b % 16 = 15) := fun h2c_d => by
          have hce : Even c := even_of_two_dvd h2c_d
          have hbo : Odd b := by
            rcases hpar2 with ⟨_, hco⟩ | ⟨hbo, _⟩
            · exact False.elim (not_even_and_odd hce hco)
            · exact hbo
          have hb8 : b % 8 = 7 := (h2c h2c_d).2.1 rfl
          refine ⟨hb8, fun hz5 => ?_⟩
          have ha16 : a ^ 4 % 16 = 1 := odd_pow4_mod16 hao
          have hb16 : b ^ y % 16 = b % 16 := pow_odd_mod16_of_mod8 (Or.inr hb8) hyodd
          have hc16 : c ^ z % 16 = 0 := even_pow_mod16 hce (by omega)
          have h := congrArg (fun t => t % 16) heq
          rw [Nat.add_mod, ha16, hb16, hc16] at h; omega
        exact h3 a b c 4 y z ha hb hc hao hab hac hbc hpq hpar2 hb6
          (Or.inr (Or.inl ⟨rfl, hyp, hyodd, hzp, hzodd, hlock_b, hlock_c⟩)) heq
  · have hxodd : Odd x := hxp.odd_of_ne_two (by omega)
    rcases hy with rfl | ⟨hyp, _⟩
    · rcases hz with rfl | ⟨hzp, _⟩
      · by_cases hx3_eq : x = 3
        · subst hx3_eq
          exact kill_j4 ha hb hbc hpar3 heq
        · have hx5 : 5 ≤ x := by obtain ⟨k, hk⟩ := hxodd; omega
          have hpar_swap : (Even b ∧ Odd a ∧ Odd c) ∨ (Odd b ∧ Even a ∧ Odd c) ∨
              (Odd b ∧ Odd a ∧ Even c) :=
            hpar2.elim (fun h => Or.inl ⟨h.1, hao, h.2⟩) (fun h => Or.inr (Or.inr ⟨h.1, hao, h.2⟩))
          rcases descent_i4 hb ha hbc hx5 hpar_swap (by rw [Nat.add_comm]; exact heq) with
            ⟨r₀, s, v, hr₀, hs, hv, hs_odd, hv_odd, hcop1, hcop2, hcop3, heq1⟩ |
            ⟨r', s, v, hr', hrs, hv, hr'_odd, hs_odd, hv_odd, hcop1, hcop2, hcop3, heq2⟩
          · exact (h1 x hxp hxodd hx5).1 r₀ s v hr₀ hs hv hs_odd hv_odd
              (mod8_of_descent_even hxodd hx5 hs_odd hv_odd heq1) hcop1 hcop2 hcop3 heq1
          · exact (h1 x hxp hxodd hx5).2 r' s v hr' hrs hv hr'_odd hs_odd hv_odd
              (mod4_of_descent_odd hxodd hr'_odd hs_odd hv_odd heq2) hcop1 hcop2 hcop3 heq2
      · have hzodd : Odd z := hzp.odd_of_ne_two (by omega)
        have hlock_b : 2 ∣ b → a % 8 = c % 8 ∧ a ^ x % 16 = c ^ z % 16 := fun h2b => by
          have hbe : Even b := even_of_two_dvd h2b
          have hco : Odd c := by
            rcases hpar2 with ⟨_, hco⟩ | ⟨hbo, _⟩
            · exact hco
            · exact False.elim (not_even_and_odd hbe hbo)
          have hb16 : b ^ 4 % 16 = 0 := even_pow_mod16 hbe (by omega)
          have h16 := congrArg (fun t => t % 16) heq
          rw [Nat.add_mod, hb16, add_zero] at h16
          have h16' : a ^ x % 16 = c ^ z % 16 := by omega
          have h8 : a ^ x % 8 = c ^ z % 8 := by omega
          rw [odd_pow_odd_mod8 hao hxodd, odd_pow_odd_mod8 hco hzodd] at h8
          exact ⟨h8, h16'⟩
        have hlock_c : 2 ∣ c → a % 8 = 7 ∧ (5 ≤ z → a % 16 = 15) := fun h2c_d => by
          have hce : Even c := even_of_two_dvd h2c_d
          have hbo : Odd b := by
            rcases hpar2 with ⟨_, hco⟩ | ⟨hbo, _⟩
            · exact False.elim (not_even_and_odd hce hco)
            · exact hbo
          have ha8 : a % 8 = 7 := (h2c h2c_d).2.2 rfl
          refine ⟨ha8, fun hz5 => ?_⟩
          have ha16 : a ^ x % 16 = a % 16 := pow_odd_mod16_of_mod8 (Or.inr ha8) hxodd
          have hb16 : b ^ 4 % 16 = 1 := odd_pow4_mod16 hbo
          have hc16 : c ^ z % 16 = 0 := even_pow_mod16 hce (by omega)
          have h := congrArg (fun t => t % 16) heq
          rw [Nat.add_mod, ha16, hb16, hc16] at h; omega
        exact h3 a b c x 4 z ha hb hc hao hab hac hbc hpq hpar2 hb6
          (Or.inr (Or.inr (Or.inl ⟨hxp, hxodd, rfl, hzp, hzodd, hlock_b, hlock_c⟩))) heq
    · have hyodd : Odd y := hyp.odd_of_ne_two (by omega)
      rcases hz with rfl | ⟨hzp, _⟩
      · have hlock_b : 2 ∣ b → a % 8 = 1 ∧ (5 ≤ y → a % 16 = 1) := fun h2b => by
          have hbe : Even b := even_of_two_dvd h2b
          have hco : Odd c := by
            rcases hpar2 with ⟨_, hco⟩ | ⟨hbo, _⟩
            · exact hco
            · exact False.elim (not_even_and_odd hbe hbo)
          have ha8 : a % 8 = 1 := by
            have ha8' : a ^ x % 8 = a % 8 := odd_pow_odd_mod8 hao hxodd
            have hb8 : b ^ y % 8 = 0 := even_pow_mod8 hbe hy3
            have hc8 : c ^ 4 % 8 = 1 := by have := odd_pow4_mod16 hco; omega
            have h := congrArg (fun t => t % 8) heq
            rw [Nat.add_mod, ha8', hb8, hc8] at h; omega
          refine ⟨ha8, fun hy5 => ?_⟩
          have ha16 : a ^ x % 16 = a % 16 := pow_odd_mod16_of_mod8 (Or.inl ha8) hxodd
          have hb16 : b ^ y % 16 = 0 := even_pow_mod16 hbe (by omega)
          have hc16 : c ^ 4 % 16 = 1 := odd_pow4_mod16 hco
          have h := congrArg (fun t => t % 16) heq
          rw [Nat.add_mod, ha16, hb16, hc16] at h; omega
        have hlock_c : 2 ∣ c → 8 ∣ a + b := fun h2c_d => by
          have hce : Even c := even_of_two_dvd h2c_d
          have hbo : Odd b := by
            rcases hpar2 with ⟨_, hco⟩ | ⟨hbo, _⟩
            · exact False.elim (not_even_and_odd hce hco)
            · exact hbo
          have ha8 : a ^ x % 8 = a % 8 := odd_pow_odd_mod8 hao hxodd
          have hb8 : b ^ y % 8 = b % 8 := odd_pow_odd_mod8 hbo hyodd
          have hc8 : c ^ 4 % 8 = 0 := even_pow_mod8 hce (by omega)
          have h := congrArg (fun t => t % 8) heq
          rw [Nat.add_mod, ha8, hb8, hc8] at h
          exact Nat.dvd_of_mod_eq_zero (by omega)
        exact h3 a b c x y 4 ha hb hc hao hab hac hbc hpq hpar2 hb6
          (Or.inr (Or.inr (Or.inr ⟨hxp, hxodd, hyp, hyodd, rfl, hlock_b, hlock_c⟩))) heq
      · have hzodd : Odd z := hzp.odd_of_ne_two (by omega)
        obtain ⟨hmod_b, hmod_c⟩ := mod_locks_odd_xyz hao hx3 hxodd hy3 hyodd hz3 hzodd hpar2 heq
        by_cases heq_exp : x = y ∧ y = z
        · obtain ⟨rfl, rfl⟩ := heq_exp
          have hx5 : 5 ≤ x := by
            by_contra hlt
            have hx_eq3 : x = 3 := by obtain ⟨k, hk⟩ := hxodd; omega
            exact h333 ⟨hx_eq3, hx_eq3, hx_eq3⟩
          obtain ⟨hlt, u, v, hu, hv, huo, hvo, hxv, huv, hcases⟩ :=
            descent_ppp ha hao hab hbc hxp hxodd hx5 heq
          exact h2 a b c x u v ha hb hlt hc hao hab hac hbc hxp hxodd hx5 hu hv huo hvo hxv huv
            hpq hpar2 (fun h2b => ⟨(hb6 h2b).1, (hb6 h2b).2, hmod_b h2b⟩) hmod_c hcases heq
        · exact h4 a b c x y z ha hb hc hao hab hac hbc hxp hxodd hyp hyodd hzp hzodd heq_exp
            hpq hpar2 (fun h2b => ⟨(hb6 h2b).1, (hb6 h2b).2, hmod_b h2b⟩) hmod_c heq

end OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R1_H2_R1
