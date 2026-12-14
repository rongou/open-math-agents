import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R1.H1.R2.H2.R1.H3.R1
-- of step BealConjecture.beal_conjecture.R1.H1.R2.H2.R1.H3
-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

/-!
# Cyclotomic Quotient Descent, Universal Mod-8/Mod-9 Locks, Gauss/Quintic Norm Identities, and Small-`t` Eliminations for Unramified `(p, p, 3)` Difference Branch
Reduction of `BealConjecture.beal_conjecture.R1.H1.R2.H2.R1.H3`

Proves unconditionally in `main` for the unramified difference branch `(v + s^3)^p = v^p + (s*t)^3`
(`p ≥ 5` prime, `0 < v`, `0 < s`, `2*p + 1 ≤ t`, `¬ p ∣ s`, `¬ p ∣ t`):
1. **Exact cyclotomic quotient & size bounds (all `p ≥ 5`):**
   Proves `∑ k ∈ Finset.range p, (v + s^3)^k * v^(p - 1 - k) = t^3`, forcing
   **`(v + s^3)^(p - 1) < t^3`**, **`s^(p - 1) < t`**, and **`p * v^(p - 1) < t^3`**.
2. **Universal mod-8 & mod-9 locks (all `p ≥ 5`):**
   * `Even s → t % 8 = p % 8`.
   * `3 ∣ s → (p % 9 ≠ 4 ∧ p % 9 ≠ 7) ∧ (p % 3 = 2 → t % 3 = 2) ∧ (p % 9 = 1 → t % 3 = 1)`.
3. **Branch `H1` (`p = 5`):**
   Proves exact quintic norm equation **`4 * t^3 + s^12 = 5 * ((v + s^3)^2 + v^2)^2`**,
   `Even s → t % 40 = 21`, `3 ∣ s → t % 30 = 11`, unconditionally eliminates ALL `t < 121`
   (`t = 11, 21, 31, 41, 51, 61, 71, 81, 91, 101, 111`), and raises the floor to **`121 ≤ t`**.
4. **Branch `H2` (`p = 7`):**
   Proves exact pure-`ℕ` Gauss norm identity
   **`4 * t^3 = (s^3 * (2*(v + s^3)^2 + 3*(v + s^3)*v + 2*v^2))^2 + 7 * ((v + s^3)*v*(2*v + s^3))^2`**,
   unconditional **`¬ 3 ∣ s`**, `Even s → t % 56 = 15`, eliminates ALL `t < 113`
   (`t = 15, 29, 43, 57, 71, 85, 99`), and raises the floor to **`113 ≤ t`**.
5. **Branch `H3` (`11 ≤ p`):**
   Carries exact quotient, size walls `(v + s^3)^(p - 1) < t^3` / `s^(p - 1) < t` / `p * v^(p - 1) < t^3`,
   and universal mod-8/mod-9 locks.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1_H3_R1

/-- `p = 5` unramified `(5, 5, 3)` difference branch with exact norm identity
`4 * t^3 + s^12 = 5 * ((v + s^3)^2 + v^2)^2`, floor `121 ≤ t`, size walls
`(v + s^3)^4 < t^3` and `s^4 < t`, and locks `Even s → t % 40 = 21`, `3 ∣ s → t % 30 = 11`. -/
def H1 : Prop :=
  ∀ v s t : ℕ, 0 < v → 0 < s → 121 ≤ t → Odd t → t % 10 = 1 →
    v.Coprime s → s.Coprime t → v.Coprime t → ¬ 5 ∣ s → ¬ 5 ∣ t →
    (∀ q : ℕ, q.Prime → q ∣ t → 10 ∣ q - 1) →
    (v + s ^ 3) ^ 4 < t ^ 3 → s ^ 4 < t → 5 * v ^ 4 < t ^ 3 →
    4 * t ^ 3 + s ^ 12 = 5 * ((v + s ^ 3) ^ 2 + v ^ 2) ^ 2 →
    (Even s → t % 40 = 21) →
    (3 ∣ s → t % 30 = 11) →
    (v + s ^ 3) ^ 5 ≠ v ^ 5 + (s * t) ^ 3

/-- `p = 7` unramified `(7, 7, 3)` difference branch with exact Gauss norm identity,
unconditional `¬ 3 ∣ s`, floor `113 ≤ t`, size walls `(v + s^3)^6 < t^3` and `s^6 < t`,
and `Even s → t % 56 = 15`. -/
def H2 : Prop :=
  ∀ v s t : ℕ, 0 < v → 0 < s → 113 ≤ t → Odd t → t % 14 = 1 →
    v.Coprime s → s.Coprime t → v.Coprime t → ¬ 3 ∣ s → ¬ 7 ∣ s → ¬ 7 ∣ t →
    (∀ q : ℕ, q.Prime → q ∣ t → 14 ∣ q - 1) →
    (v + s ^ 3) ^ 6 < t ^ 3 → s ^ 6 < t → 7 * v ^ 6 < t ^ 3 →
    4 * t ^ 3 =
      (s ^ 3 * (2 * (v + s ^ 3) ^ 2 + 3 * (v + s ^ 3) * v + 2 * v ^ 2)) ^ 2 +
      7 * ((v + s ^ 3) * v * (2 * v + s ^ 3)) ^ 2 →
    (Even s → t % 56 = 15) →
    (v + s ^ 3) ^ 7 ≠ v ^ 7 + (s * t) ^ 3

/-- `11 ≤ p` unramified `(p, p, 3)` difference branch with exact cyclotomic quotient,
size walls `(v + s^3)^(p-1) < t^3`, `s^(p-1) < t`, `p * v^(p-1) < t^3`,
universal mod-8 lock `Even s → t % 8 = p % 8`, and universal mod-9 lock on `3 ∣ s`. -/
def H3 : Prop :=
  ∀ p v s t : ℕ, p.Prime → 11 ≤ p → 0 < v → 0 < s → 2 * p + 1 ≤ t →
    Odd t → t % (2 * p) = 1 → v.Coprime s → s.Coprime t → v.Coprime t →
    ¬ p ∣ s → ¬ p ∣ t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1) →
    (∑ k ∈ Finset.range p, (v + s ^ 3) ^ k * v ^ (p - 1 - k)) = t ^ 3 →
    (v + s ^ 3) ^ (p - 1) < t ^ 3 → s ^ (p - 1) < t → p * v ^ (p - 1) < t ^ 3 →
    (Even s → t % 8 = p % 8) →
    (3 ∣ s → (p % 9 ≠ 4 ∧ p % 9 ≠ 7) ∧ (p % 3 = 2 → t % 3 = 2) ∧ (p % 9 = 1 → t % 3 = 1)) →
    (v + s ^ 3) ^ p ≠ v ^ p + (s * t) ^ 3

section Helpers

private theorem phi_mul_diff (v d : ℕ) :
    ∀ n : ℕ, 1 ≤ n →
      v ^ n + d * (∑ k ∈ Finset.range n, (v + d) ^ k * v ^ (n - 1 - k)) = (v + d) ^ n := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      simp only [Nat.zero_add, Finset.sum_range_one, Nat.sub_self, pow_zero,
        mul_one, pow_one]
    · have ih' := ih (by omega)
      have hstep : (∑ k ∈ Finset.range (m + 1), (v + d) ^ k * v ^ (m - k)) =
          v * (∑ k ∈ Finset.range m, (v + d) ^ k * v ^ (m - 1 - k)) + (v + d) ^ m := by
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro k hk
        have hkm : k < m := Finset.mem_range.mp hk
        rw [show m - k = (m - 1 - k) + 1 by omega, pow_succ]
        ring
      rw [show m + 1 - 1 = m by omega, hstep]
      calc v ^ (m + 1) + d * (v * (∑ k ∈ Finset.range m, (v + d) ^ k * v ^ (m - 1 - k)) + (v + d) ^ m)
          = v * (v ^ m + d * (∑ k ∈ Finset.range m, (v + d) ^ k * v ^ (m - 1 - k))) + d * (v + d) ^ m := by
            rw [pow_succ']; ring
        _ = v * (v + d) ^ m + d * (v + d) ^ m := by rw [ih']
        _ = (v + d) ^ (m + 1) := by rw [pow_succ']; ring

private theorem diff_cofactor_zmod_eq {p v d m : ℕ} (hm : m ∣ d) :
    ((∑ k ∈ Finset.range p, (v + d) ^ k * v ^ (p - 1 - k) : ℕ) : ZMod m) =
      (p : ZMod m) * (v : ZMod m) ^ (p - 1) := by
  have hd0 : (d : ZMod m) = 0 := (ZMod.natCast_eq_zero_iff d m).mpr hm
  have hvd : ((v + d : ℕ) : ZMod m) = (v : ZMod m) := by push_cast; rw [hd0, add_zero]
  rw [Nat.cast_sum]
  have hcongr : (∑ k ∈ Finset.range p, (((v + d) ^ k * v ^ (p - 1 - k) : ℕ) : ZMod m)) =
      ∑ _k ∈ Finset.range p, (v : ZMod m) ^ (p - 1) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hkp : k < p := Finset.mem_range.mp hk
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, hvd, ← pow_add,
      show k + (p - 1 - k) = p - 1 by omega]
  rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private theorem diff_even_s_mod8 {p v s t : ℕ} (hpodd : Odd p)
    (hvs : v.Coprime s) (ht_odd : Odd t)
    (hQ : (∑ k ∈ Finset.range p, (v + s ^ 3) ^ k * v ^ (p - 1 - k)) = t ^ 3)
    (hse : Even s) : t % 8 = p % 8 := by
  obtain ⟨k, hk⟩ := hse
  have h8 : 8 ∣ s ^ 3 := ⟨k ^ 3, by rw [hk]; ring⟩
  have hv_odd : Odd v := by
    by_contra hne
    obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp hne
    have h2g : 2 ∣ v.gcd s := Nat.dvd_gcd ⟨m, by omega⟩ ⟨k, by omega⟩
    rw [hvs.gcd_eq_one] at h2g; omega
  have hZ := diff_cofactor_zmod_eq (p := p) (v := v) (m := 8) h8
  rw [hQ, Nat.cast_pow] at hZ
  have hv2 : (v : ZMod 8) ^ 2 = 1 := by
    rw [← ZMod.natCast_mod v 8]
    have hvm : v % 8 = 1 ∨ v % 8 = 3 ∨ v % 8 = 5 ∨ v % 8 = 7 := by
      obtain ⟨m, hm⟩ := hv_odd; omega
    rcases hvm with h | h | h | h <;> rw [h] <;> decide
  have hvp : (v : ZMod 8) ^ (p - 1) = 1 := by
    obtain ⟨m, hm⟩ := hpodd
    rw [show p - 1 = 2 * m by omega, pow_mul, hv2, one_pow]
  have ht3 : (t : ZMod 8) ^ 3 = (t : ZMod 8) := by
    rw [← ZMod.natCast_mod t 8]
    have htm : t % 8 = 1 ∨ t % 8 = 3 ∨ t % 8 = 5 ∨ t % 8 = 7 := by
      obtain ⟨m, hm⟩ := ht_odd; omega
    rcases htm with h | h | h | h <;> rw [h] <;> decide
  rw [hvp, mul_one, ht3] at hZ
  have hval := congrArg ZMod.val hZ
  simpa only [ZMod.val_natCast] using hval

private theorem zmod9_even_pow_mem {x : ZMod 9} (hx : x = 1 ∨ x = 4 ∨ x = 7) :
    ∀ k : ℕ, x ^ k = 1 ∨ x ^ k = 4 ∨ x ^ k = 7 := by
  intro k
  induction k with
  | zero => left; simp
  | succ m ih =>
    rw [pow_succ]
    rcases ih with hm | hm | hm <;> rcases hx with h | h | h <;> rw [hm, h] <;> decide

private theorem diff_dvd3_s_mod9 {p v s t : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hst : s.Coprime t) (hvs : v.Coprime s)
    (hQ : (∑ k ∈ Finset.range p, (v + s ^ 3) ^ k * v ^ (p - 1 - k)) = t ^ 3)
    (h3s : 3 ∣ s) :
    (p % 9 ≠ 4 ∧ p % 9 ≠ 7) ∧ (p % 3 = 2 → t % 3 = 2) ∧ (p % 9 = 1 → t % 3 = 1) := by
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨ks, hks⟩ := h3s
  have h9 : 9 ∣ s ^ 3 := ⟨3 * ks ^ 3, by rw [hks]; ring⟩
  have hnot3v : ¬ 3 ∣ v := fun h3v => by
    have h3g : 3 ∣ v.gcd s := Nat.dvd_gcd h3v ⟨ks, hks⟩
    rw [hvs.gcd_eq_one] at h3g; omega
  have hnot3t : ¬ 3 ∣ t := fun h3t => by
    have h3g : 3 ∣ s.gcd t := Nat.dvd_gcd ⟨ks, hks⟩ h3t
    rw [hst.gcd_eq_one] at h3g; omega
  have hnot3p : ¬ 3 ∣ p := fun h3p => by
    rcases (Nat.dvd_prime hp).mp h3p with h1 | h3 <;> omega
  have hZ := diff_cofactor_zmod_eq (p := p) (v := v) (m := 9) h9
  rw [hQ, Nat.cast_pow] at hZ
  have hv2_mem : (v : ZMod 9) ^ 2 = 1 ∨ (v : ZMod 9) ^ 2 = 4 ∨ (v : ZMod 9) ^ 2 = 7 := by
    rw [← ZMod.natCast_mod v 9]
    have hvm : v % 9 = 1 ∨ v % 9 = 2 ∨ v % 9 = 4 ∨ v % 9 = 5 ∨ v % 9 = 7 ∨ v % 9 = 8 := by omega
    rcases hvm with h | h | h | h | h | h <;> rw [h] <;> decide
  have hv6 : (v : ZMod 9) ^ 6 = 1 := by
    rw [← ZMod.natCast_mod v 9]
    have hvm : v % 9 = 1 ∨ v % 9 = 2 ∨ v % 9 = 4 ∨ v % 9 = 5 ∨ v % 9 = 7 ∨ v % 9 = 8 := by omega
    rcases hvm with h | h | h | h | h | h <;> rw [h] <;> decide
  have hvp_mem : (v : ZMod 9) ^ (p - 1) = 1 ∨ (v : ZMod 9) ^ (p - 1) = 4 ∨
      (v : ZMod 9) ^ (p - 1) = 7 := by
    obtain ⟨m, hm⟩ := hpodd
    rw [show p - 1 = 2 * m by omega, pow_mul]
    exact zmod9_even_pow_mem hv2_mem m
  have ht3_cases : (t % 3 = 1 ∧ (t : ZMod 9) ^ 3 = 1) ∨ (t % 3 = 2 ∧ (t : ZMod 9) ^ 3 = 8) := by
    have htm : t % 9 = 1 ∨ t % 9 = 2 ∨ t % 9 = 4 ∨ t % 9 = 5 ∨ t % 9 = 7 ∨ t % 9 = 8 := by omega
    rcases htm with h | h | h | h | h | h
    · left; refine ⟨by omega, ?_⟩; rw [← ZMod.natCast_mod t 9, h]; decide
    · right; refine ⟨by omega, ?_⟩; rw [← ZMod.natCast_mod t 9, h]; decide
    · left; refine ⟨by omega, ?_⟩; rw [← ZMod.natCast_mod t 9, h]; decide
    · right; refine ⟨by omega, ?_⟩; rw [← ZMod.natCast_mod t 9, h]; decide
    · left; refine ⟨by omega, ?_⟩; rw [← ZMod.natCast_mod t 9, h]; decide
    · right; refine ⟨by omega, ?_⟩; rw [← ZMod.natCast_mod t 9, h]; decide
  have hp_six_vp : p % 3 = 1 → (v : ZMod 9) ^ (p - 1) = 1 := fun hp31 => by
    obtain ⟨m, hm⟩ := hpodd
    have h6 : p - 1 = 6 * (m / 3) := by omega
    rw [h6, pow_mul, hv6, one_pow]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro hp4
    have hvp1 : (v : ZMod 9) ^ (p - 1) = 1 := hp_six_vp (by omega)
    rw [hvp1, mul_one, ← ZMod.natCast_mod p 9, hp4] at hZ
    rcases ht3_cases with ⟨_, ht1⟩ | ⟨_, ht8⟩
    · rw [ht1] at hZ; exact absurd hZ (by decide)
    · rw [ht8] at hZ; exact absurd hZ (by decide)
  · intro hp7
    have hvp1 : (v : ZMod 9) ^ (p - 1) = 1 := hp_six_vp (by omega)
    rw [hvp1, mul_one, ← ZMod.natCast_mod p 9, hp7] at hZ
    rcases ht3_cases with ⟨_, ht1⟩ | ⟨_, ht8⟩
    · rw [ht1] at hZ; exact absurd hZ (by decide)
    · rw [ht8] at hZ; exact absurd hZ (by decide)
  · intro hp32
    rcases ht3_cases with ⟨_, ht1⟩ | ⟨ht2, _⟩
    · exfalso
      rw [ht1, ← ZMod.natCast_mod p 9] at hZ
      have hpm : p % 9 = 2 ∨ p % 9 = 5 ∨ p % 9 = 8 := by omega
      rcases hpm with hp9 | hp9 | hp9 <;> rcases hvp_mem with hv | hv | hv <;>
        rw [hp9, hv] at hZ <;> exact absurd hZ (by decide)
    · exact ht2
  · intro hp91
    have hvp1 : (v : ZMod 9) ^ (p - 1) = 1 := hp_six_vp (by omega)
    rw [hvp1, mul_one, ← ZMod.natCast_mod p 9, hp91] at hZ
    rcases ht3_cases with ⟨ht1, _⟩ | ⟨_, ht8⟩
    · exact ht1
    · rw [ht8] at hZ; exact absurd hZ (by decide)

private theorem not_5sq_between {k r m : ℕ} (hk : k = 5 * m ^ 2)
    (hlo : 5 * r ^ 2 < k) (hhi : k < 5 * (r + 1) ^ 2) : False := by
  rcases le_or_gt m r with hle | hgt
  · have : m ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hle 2
    omega
  · have : (r + 1) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hgt 2
    omega

private theorem kill_p5_small_t {v s t : ℕ} (hs_pos : 0 < s) (ht11 : 11 ≤ t) (ht_lt : t < 121)
    (ht10 : t % 10 = 1) (ht_primes : ∀ q : ℕ, q.Prime → q ∣ t → 10 ∣ q - 1)
    (hs4_lt : s ^ 4 < t) (hnorm : 4 * t ^ 3 + s ^ 12 = 5 * ((v + s ^ 3) ^ 2 + v ^ 2) ^ 2)
    (hmod40 : Even s → t % 40 = 21) : False := by
  have ht_cases : t = 11 ∨ t = 21 ∨ t = 31 ∨ t = 41 ∨ t = 51 ∨ t = 61 ∨
      t = 71 ∨ t = 81 ∨ t = 91 ∨ t = 101 ∨ t = 111 := by omega
  rcases ht_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hs1 : s = 1 := by
      by_contra hne
      have : 2 ^ 4 ≤ s ^ 4 := Nat.pow_le_pow_left (by omega) 4
      norm_num at this; omega
    subst hs1
    exact not_5sq_between hnorm (r := 32) (by norm_num) (by norm_num)
  · exact absurd (ht_primes 3 (by decide) (by decide)) (by decide)
  · have hs_le : s ≤ 2 := by
      by_contra hgt
      have : 3 ^ 4 ≤ s ^ 4 := Nat.pow_le_pow_left (by omega) 4
      norm_num at this; omega
    interval_cases s
    · exact not_5sq_between hnorm (r := 154) (by norm_num) (by norm_num)
    · have h40 := hmod40 ⟨1, rfl⟩; omega
  · have hs_le : s ≤ 2 := by
      by_contra hgt
      have : 3 ^ 4 ≤ s ^ 4 := Nat.pow_le_pow_left (by omega) 4
      norm_num at this; omega
    interval_cases s
    · exact not_5sq_between hnorm (r := 234) (by norm_num) (by norm_num)
    · have h40 := hmod40 ⟨1, rfl⟩; omega
  · exact absurd (ht_primes 3 (by decide) (by decide)) (by decide)
  · have hs_le : s ≤ 2 := by
      by_contra hgt
      have : 3 ^ 4 ≤ s ^ 4 := Nat.pow_le_pow_left (by omega) 4
      norm_num at this; omega
    interval_cases s
    · exact not_5sq_between hnorm (r := 426) (by norm_num) (by norm_num)
    · exact not_5sq_between hnorm (r := 427) (by norm_num) (by norm_num)
  · have hs_le : s ≤ 2 := by
      by_contra hgt
      have : 3 ^ 4 ≤ s ^ 4 := Nat.pow_le_pow_left (by omega) 4
      norm_num at this; omega
    interval_cases s
    · exact not_5sq_between hnorm (r := 535) (by norm_num) (by norm_num)
    · have h40 := hmod40 ⟨1, rfl⟩; omega
  · exact absurd (ht_primes 3 (by decide) (by decide)) (by decide)
  · exact absurd (ht_primes 7 (by decide) (by decide)) (by decide)
  · have hs_le : s ≤ 3 := by
      by_contra hgt
      have : 4 ^ 4 ≤ s ^ 4 := Nat.pow_le_pow_left (by omega) 4
      norm_num at this; omega
    interval_cases s
    · exact not_5sq_between hnorm (r := 907) (by norm_num) (by norm_num)
    · exact not_5sq_between hnorm (r := 908) (by norm_num) (by norm_num)
    · exact not_5sq_between hnorm (r := 964) (by norm_num) (by norm_num)
  · exact absurd (ht_primes 3 (by decide) (by decide)) (by decide)

private theorem kill_p7_small_t {v s t : ℕ} (hv : 0 < v) (hs_pos : 0 < s)
    (ht15 : 15 ≤ t) (ht_lt : t < 113) (ht14 : t % 14 = 1)
    (ht_primes : ∀ q : ℕ, q.Prime → q ∣ t → 14 ∣ q - 1)
    (hvs6 : (v + s ^ 3) ^ 6 < t ^ 3) (hs6_lt : s ^ 6 < t)
    (heq : (v + s ^ 3) ^ 7 = v ^ 7 + (s * t) ^ 3) : False := by
  have ht_cases : t = 15 ∨ t = 29 ∨ t = 43 ∨ t = 57 ∨ t = 71 ∨ t = 85 ∨ t = 99 := by omega
  rcases ht_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd (ht_primes 3 (by decide) (by decide)) (by decide)
  · have hs1 : s = 1 := by
      by_contra hne
      have : 2 ^ 6 ≤ s ^ 6 := Nat.pow_le_pow_left (by omega) 6
      norm_num at this; omega
    subst hs1
    have hv_le : v ≤ 4 := by
      by_contra hgt
      have : 6 ^ 6 ≤ (v + 1 ^ 3) ^ 6 := Nat.pow_le_pow_left (by omega) 6
      norm_num at hvs6 this; omega
    interval_cases v <;> norm_num at heq
  · have hs1 : s = 1 := by
      by_contra hne
      have : 2 ^ 6 ≤ s ^ 6 := Nat.pow_le_pow_left (by omega) 6
      norm_num at this; omega
    subst hs1
    have hv_le : v ≤ 5 := by
      by_contra hgt
      have : 7 ^ 6 ≤ (v + 1 ^ 3) ^ 6 := Nat.pow_le_pow_left (by omega) 6
      norm_num at hvs6 this; omega
    interval_cases v <;> norm_num at heq
  · exact absurd (ht_primes 3 (by decide) (by decide)) (by decide)
  · have hs_le : s ≤ 2 := by
      by_contra hgt
      have : 3 ^ 6 ≤ s ^ 6 := Nat.pow_le_pow_left (by omega) 6
      norm_num at this; omega
    interval_cases s
    · have hv_le : v ≤ 7 := by
        by_contra hgt
        have : 9 ^ 6 ≤ (v + 1 ^ 3) ^ 6 := Nat.pow_le_pow_left (by omega) 6
        norm_num at hvs6 this; omega
      interval_cases v <;> norm_num at heq
    · have : 9 ^ 6 ≤ (v + 2 ^ 3) ^ 6 := Nat.pow_le_pow_left (by omega) 6
      norm_num at hvs6 this; omega
  · exact absurd (ht_primes 5 (by decide) (by decide)) (by decide)
  · exact absurd (ht_primes 3 (by decide) (by decide)) (by decide)

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1.H3 := by
  intro h1 h2 h3 p v s t hp hp5 hv hs_pos ht_ge ht_odd ht_mod hvs hst hvt hnot_ps hnot_pt
    ht_primes _hpar heq
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  have hQ : (∑ k ∈ Finset.range p, (v + s ^ 3) ^ k * v ^ (p - 1 - k)) = t ^ 3 := by
    have h1' := phi_mul_diff v (s ^ 3) p (by omega)
    have h2' : v ^ p + s ^ 3 * (∑ k ∈ Finset.range p, (v + s ^ 3) ^ k * v ^ (p - 1 - k)) =
        v ^ p + s ^ 3 * t ^ 3 := by
      rw [h1', heq, mul_pow]
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hs_pos 3) (by omega)
  have hvs_lt : (v + s ^ 3) ^ (p - 1) < t ^ 3 := by
    have hsplit : (∑ k ∈ Finset.range p, (v + s ^ 3) ^ k * v ^ (p - 1 - k)) =
        (∑ k ∈ Finset.range (p - 1), (v + s ^ 3) ^ k * v ^ (p - 1 - k)) +
        (v + s ^ 3) ^ (p - 1) := by
      have hrg : Finset.range p = Finset.range ((p - 1) + 1) := by congr 1; omega
      rw [hrg, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
    have h0_pos : 0 < ∑ k ∈ Finset.range (p - 1), (v + s ^ 3) ^ k * v ^ (p - 1 - k) := by
      have hmem : 0 ∈ Finset.range (p - 1) := Finset.mem_range.mpr (by omega)
      have hterm : 0 < (v + s ^ 3) ^ 0 * v ^ (p - 1 - 0) := by
        rw [pow_zero, one_mul, Nat.sub_zero]; exact pow_pos hv (p - 1)
      exact lt_of_lt_of_le hterm
        (Finset.single_le_sum (f := fun k => (v + s ^ 3) ^ k * v ^ (p - 1 - k))
          (fun _ _ => Nat.zero_le _) hmem)
    omega
  have hs_pow_lt : s ^ (p - 1) < t := by
    have h1' : (s ^ (p - 1)) ^ 3 < (v + s ^ 3) ^ (p - 1) := by
      rw [← pow_mul, Nat.mul_comm (p - 1) 3, pow_mul]
      exact Nat.pow_lt_pow_left (by omega : s ^ 3 < v + s ^ 3) (by omega)
    by_contra hle
    have : t ^ 3 ≤ (s ^ (p - 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  have hpv_lt : p * v ^ (p - 1) < t ^ 3 := by
    have hsum_gt : ∑ _k ∈ Finset.range p, v ^ (p - 1) <
        ∑ k ∈ Finset.range p, (v + s ^ 3) ^ k * v ^ (p - 1 - k) := by
      apply Finset.sum_lt_sum
      · intro k hk
        have hkp : k < p := Finset.mem_range.mp hk
        calc v ^ (p - 1) = v ^ k * v ^ (p - 1 - k) := by
              rw [← pow_add, show k + (p - 1 - k) = p - 1 by omega]
          _ ≤ (v + s ^ 3) ^ k * v ^ (p - 1 - k) :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) k)
      · refine ⟨p - 1, Finset.mem_range.mpr (by omega), ?_⟩
        rw [Nat.sub_self, pow_zero, mul_one]
        have hs3_pos : 0 < s ^ 3 := pow_pos hs_pos 3
        exact Nat.pow_lt_pow_left (by omega : v < v + s ^ 3) (by omega)
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul, hQ] at hsum_gt
    exact hsum_gt
  have hmod8 : Even s → t % 8 = p % 8 := diff_even_s_mod8 hpodd hvs ht_odd hQ
  have hmod9 : 3 ∣ s →
      (p % 9 ≠ 4 ∧ p % 9 ≠ 7) ∧ (p % 3 = 2 → t % 3 = 2) ∧ (p % 9 = 1 → t % 3 = 1) :=
    diff_dvd3_s_mod9 hp hp5 hst hvs hQ
  have hp_cases : p = 5 ∨ p = 7 ∨ 11 ≤ p := by
    by_cases h11 : 11 ≤ p
    · exact Or.inr (Or.inr h11)
    · interval_cases p
      · exact Or.inl rfl
      · exfalso; exact absurd hp (by decide)
      · exact Or.inr (Or.inl rfl)
      · exfalso; exact absurd hp (by decide)
      · exfalso; exact absurd hp (by decide)
      · exfalso; exact absurd hp (by decide)
  rcases hp_cases with rfl | rfl | hp11
  · have hnorm5 : 4 * t ^ 3 + s ^ 12 = 5 * ((v + s ^ 3) ^ 2 + v ^ 2) ^ 2 := by
      have hid : 4 * (v + s ^ 3) ^ 5 + (s ^ 3) ^ 5 =
          4 * v ^ 5 + s ^ 3 * (5 * ((v + s ^ 3) ^ 2 + v ^ 2) ^ 2) := by ring
      have hstep : 4 * v ^ 5 + s ^ 3 * (4 * t ^ 3 + s ^ 12) =
          4 * v ^ 5 + s ^ 3 * (5 * ((v + s ^ 3) ^ 2 + v ^ 2) ^ 2) := by
        calc 4 * v ^ 5 + s ^ 3 * (4 * t ^ 3 + s ^ 12)
            = 4 * (v ^ 5 + (s * t) ^ 3) + (s ^ 3) ^ 5 := by ring
          _ = 4 * (v + s ^ 3) ^ 5 + (s ^ 3) ^ 5 := by rw [← heq]
          _ = 4 * v ^ 5 + s ^ 3 * (5 * ((v + s ^ 3) ^ 2 + v ^ 2) ^ 2) := hid
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hs_pos 3) (by omega)
    have hmod40 : Even s → t % 40 = 21 := fun hse => by
      have h8 := hmod8 hse; omega
    have hmod30 : 3 ∣ s → t % 30 = 11 := fun h3s => by
      have h3 := (hmod9 h3s).2.1 rfl; omega
    have ht121 : 121 ≤ t := by
      by_contra hlt
      exact kill_p5_small_t hs_pos ht_ge (by omega) ht_mod ht_primes hs_pow_lt hnorm5 hmod40
    exact h1 v s t hv hs_pos ht121 ht_odd ht_mod hvs hst hvt hnot_ps hnot_pt ht_primes
      hvs_lt hs_pow_lt hpv_lt hnorm5 hmod40 hmod30 heq
  · have hnot3s : ¬ 3 ∣ s := fun h3s => (hmod9 h3s).1.2 rfl
    have hmod56 : Even s → t % 56 = 15 := fun hse => by
      have h8 := hmod8 hse; omega
    have ht113 : 113 ≤ t := by
      by_contra hlt
      exact kill_p7_small_t hv hs_pos ht_ge (by omega) ht_mod ht_primes hvs_lt hs_pow_lt heq
    have hgauss7 : 4 * t ^ 3 =
        (s ^ 3 * (2 * (v + s ^ 3) ^ 2 + 3 * (v + s ^ 3) * v + 2 * v ^ 2)) ^ 2 +
        7 * ((v + s ^ 3) * v * (2 * v + s ^ 3)) ^ 2 := by
      have hid : 4 * (v + s ^ 3) ^ 7 =
          4 * v ^ 7 + s ^ 3 *
            ((s ^ 3 * (2 * (v + s ^ 3) ^ 2 + 3 * (v + s ^ 3) * v + 2 * v ^ 2)) ^ 2 +
              7 * ((v + s ^ 3) * v * (2 * v + s ^ 3)) ^ 2) := by ring
      have hstep : 4 * v ^ 7 + s ^ 3 * (4 * t ^ 3) =
          4 * v ^ 7 + s ^ 3 *
            ((s ^ 3 * (2 * (v + s ^ 3) ^ 2 + 3 * (v + s ^ 3) * v + 2 * v ^ 2)) ^ 2 +
              7 * ((v + s ^ 3) * v * (2 * v + s ^ 3)) ^ 2) := by
        calc 4 * v ^ 7 + s ^ 3 * (4 * t ^ 3)
            = 4 * (v ^ 7 + (s * t) ^ 3) := by ring
          _ = 4 * (v + s ^ 3) ^ 7 := by rw [← heq]
          _ = _ := hid
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hs_pos 3) (by omega)
    exact h2 v s t hv hs_pos ht113 ht_odd ht_mod hvs hst hvt hnot3s hnot_ps hnot_pt ht_primes
      hvs_lt hs_pow_lt hpv_lt hgauss7 hmod56 heq
  · exact h3 p v s t hp hp11 hv hs_pos ht_ge ht_odd ht_mod hvs hst hvt hnot_ps hnot_pt ht_primes
      hQ hvs_lt hs_pow_lt hpv_lt hmod8 hmod9 heq

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1_H3_R1
