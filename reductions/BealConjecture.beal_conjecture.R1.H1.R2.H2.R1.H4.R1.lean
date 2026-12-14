import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R1.H1.R2.H2.R1.H4.R1
-- of step BealConjecture.beal_conjecture.R1.H1.R2.H2.R1.H4
-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

/-!
# Cyclotomic Quotient Descent, Universal Mod-8/Mod-9/`p^2`-Adic Locks, Gauss/Quintic Norm Identities, and Small-`t` Eliminations for Ramified `(p, p, 3)` Difference Branch
Reduction of `BealConjecture.beal_conjecture.R1.H1.R2.H2.R1.H4`

Proves unconditionally in `main` for the ramified difference branch
`(v + p^2 * s^3)^p = v^p + (p * s * t)^3` (`p ≥ 5` prime, `0 < v`, `0 < s`, `2*p + 1 ≤ t`):
1. **Exact cyclotomic quotient & size bounds (all `p ≥ 5`):**
   Proves `∑ k ∈ Finset.range p, (v + p^2*s^3)^k * v^(p - 1 - k) = p * t^3`, forcing
   **`(v + p^2*s^3)^(p - 1) < p * t^3`**, **`(p^2*s^3)^(p - 1) < p * t^3`**, and **`v^(p - 1) < t^3`**.
2. **Universal mod-8, mod-9, and `p^2`-adic locks (all `p ≥ 5`):**
   * `Even s → t % 8 = 1`.
   * `3 ∣ s → t % 3 = 1` unconditionally for EVERY prime `p ≥ 5`.
   * Pure-`ℕ` `p^2`-adic congruence **`p^2 ∣ t^3 - v^(p - 1)`** (via binomial peeling at `p^2 ∣ d`).
3. **Branch `H1` (`p = 5`):**
   Proves pure-`ℕ` quintic norm equation **`4 * t^3 + 78125 * s^12 = ((v + 25*s^3)^2 + v^2)^2`**,
   `Even s → t % 40 = 1`, `3 ∣ s → t % 30 = 1`, `25 ∣ t^3 - v^4`, unconditionally kills ALL
   `t < 121` (`43 ≤ t` from `78125 < t^3`, killing `51, 61, 71, 81, 91, 101, 111`),
   and raises the floor to **`121 ≤ t`**.
4. **Branch `H2` (`p = 7`):**
   Proves pure-`ℕ` Gauss norm identity
   **`4 * t^3 = ((v + 49*s^3)*v*(2*v + 49*s^3))^2 + 7 * (7*s^3*(2*(v + 49*s^3)^2 + 3*(v + 49*s^3)*v + 2*v^2))^2`**,
   `Even s → t % 56 = 1`, `3 ∣ s → t % 42 = 1`, `49 ∣ t^3 - v^6`, and raises the floor to **`1289 ≤ t`**.
5. **Branch `H3` (`11 ≤ p`):**
   Proves **`3939000 ≤ t`** (via `11^19 ≤ p^(2*p - 3) < t^3`) with the exact quotient, size walls,
   and universal mod-8, mod-9, and `p^2`-adic locks.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1_H4_R1

/-- `p = 5` ramified `(5, 5, 3)` difference branch with exact norm identity
`4 * t^3 + 78125 * s^12 = ((v + 25*s^3)^2 + v^2)^2`, floor `121 ≤ t`, size walls
`78125 * s^12 < t^3` and `v^4 < t^3`, and locks `Even s → t % 40 = 1`,
`3 ∣ s → t % 30 = 1`, `25 ∣ t^3 - v^4`. -/
def H1 : Prop :=
  ∀ v s t : ℕ, 0 < v → 0 < s → 121 ≤ t → Odd t → t % 10 = 1 →
    v.Coprime s → s.Coprime t → v.Coprime t → ¬ 5 ∣ v → ¬ 5 ∣ t →
    (∀ q : ℕ, q.Prime → q ∣ t → 10 ∣ q - 1) →
    (v + 25 * s ^ 3) ^ 4 < 5 * t ^ 3 → 78125 * s ^ 12 < t ^ 3 → v ^ 4 < t ^ 3 →
    4 * t ^ 3 + 78125 * s ^ 12 = ((v + 25 * s ^ 3) ^ 2 + v ^ 2) ^ 2 →
    (Even s → t % 40 = 1) →
    (3 ∣ s → t % 30 = 1) →
    25 ∣ t ^ 3 - v ^ 4 →
    (v + 25 * s ^ 3) ^ 5 ≠ v ^ 5 + (5 * s * t) ^ 3

/-- `p = 7` ramified `(7, 7, 3)` difference branch with exact Gauss norm identity,
floor `1289 ≤ t`, size walls `7^11 * s^18 < t^3` and `v^6 < t^3`, and locks
`Even s → t % 56 = 1`, `3 ∣ s → t % 42 = 1`, `49 ∣ t^3 - v^6`. -/
def H2 : Prop :=
  ∀ v s t : ℕ, 0 < v → 0 < s → 1289 ≤ t → Odd t → t % 14 = 1 →
    v.Coprime s → s.Coprime t → v.Coprime t → ¬ 7 ∣ v → ¬ 7 ∣ t →
    (∀ q : ℕ, q.Prime → q ∣ t → 14 ∣ q - 1) →
    (v + 49 * s ^ 3) ^ 6 < 7 * t ^ 3 → 7 ^ 11 * s ^ 18 < t ^ 3 → v ^ 6 < t ^ 3 →
    4 * t ^ 3 =
      ((v + 49 * s ^ 3) * v * (2 * v + 49 * s ^ 3)) ^ 2 +
      7 * (7 * s ^ 3 * (2 * (v + 49 * s ^ 3) ^ 2 + 3 * (v + 49 * s ^ 3) * v + 2 * v ^ 2)) ^ 2 →
    (Even s → t % 56 = 1) →
    (3 ∣ s → t % 42 = 1) →
    49 ∣ t ^ 3 - v ^ 6 →
    (v + 49 * s ^ 3) ^ 7 ≠ v ^ 7 + (7 * s * t) ^ 3

/-- `11 ≤ p` ramified `(p, p, 3)` difference branch with floor `3939000 ≤ t`,
exact cyclotomic quotient, size walls, universal mod-8 lock `Even s → t % 8 = 1`,
universal mod-9 lock `3 ∣ s → t % 3 = 1`, and `p^2`-adic lock `p^2 ∣ t^3 - v^(p - 1)`. -/
def H3 : Prop :=
  ∀ p v s t : ℕ, p.Prime → 11 ≤ p → 0 < v → 0 < s → 2 * p + 1 ≤ t → 3939000 ≤ t →
    Odd t → t % (2 * p) = 1 → v.Coprime s → s.Coprime t → v.Coprime t →
    ¬ p ∣ v → ¬ p ∣ t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1) →
    (∑ k ∈ Finset.range p, (v + p ^ 2 * s ^ 3) ^ k * v ^ (p - 1 - k)) = p * t ^ 3 →
    (v + p ^ 2 * s ^ 3) ^ (p - 1) < p * t ^ 3 →
    (p ^ 2 * s ^ 3) ^ (p - 1) < p * t ^ 3 →
    v ^ (p - 1) < t ^ 3 →
    (Even s → t % 8 = 1) →
    (3 ∣ s → t % 3 = 1) →
    p ^ 2 ∣ t ^ 3 - v ^ (p - 1) →
    (v + p ^ 2 * s ^ 3) ^ p ≠ v ^ p + (p * s * t) ^ 3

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

private theorem diff_cofactor_p2_dvd {p v s t : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hs_pos : 0 < s)
    (heq : (v + p ^ 2 * s ^ 3) ^ p = v ^ p + (p * s * t) ^ 3) :
    p ^ 2 ∣ t ^ 3 - v ^ (p - 1) := by
  set d : ℕ := p ^ 2 * s ^ 3
  have hd_pos : 0 < d := Nat.mul_pos (pow_pos hp.pos 2) (pow_pos hs_pos 3)
  have hbin : (d + v) ^ p = ∑ r ∈ Finset.range (p + 1), d ^ r * v ^ (p - r) * p.choose r :=
    add_pow d v p
  have hpeel1 : (d + v) ^ p =
      (∑ r ∈ Finset.range p, d ^ (r + 1) * v ^ (p - (r + 1)) * p.choose (r + 1)) + v ^ p := by
    rw [hbin, Finset.sum_range_succ', pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, mul_one]
  have hpeel2 :
      (∑ r ∈ Finset.range p, d ^ (r + 1) * v ^ (p - (r + 1)) * p.choose (r + 1)) =
      (∑ r ∈ Finset.range (p - 1), d ^ (r + 2) * v ^ (p - (r + 2)) * p.choose (r + 2)) +
      d * (p * v ^ (p - 1)) := by
    have hrg : Finset.range p = Finset.range ((p - 1) + 1) := by congr 1; omega
    rw [hrg, Finset.sum_range_succ', pow_one, Nat.choose_one_right]
    ring
  set T : ℕ := ∑ r ∈ Finset.range (p - 1), d ^ r * v ^ (p - (r + 2)) * p.choose (r + 2)
  have htail :
      (∑ r ∈ Finset.range (p - 1), d ^ (r + 2) * v ^ (p - (r + 2)) * p.choose (r + 2)) =
      d * (d * T) := by
    dsimp only [T]
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [show r + 2 = r + 1 + 1 by omega, pow_succ, pow_succ]
    ring
  have hpt3 : p * t ^ 3 = p * v ^ (p - 1) + d * T := by
    have h1 : v ^ p + d * (p * t ^ 3) = v ^ p + d * (p * v ^ (p - 1) + d * T) := by
      calc v ^ p + d * (p * t ^ 3) = v ^ p + (p * s * t) ^ 3 := by dsimp only [d]; ring
        _ = (v + d) ^ p := heq.symm
        _ = (d + v) ^ p := by rw [Nat.add_comm]
        _ = v ^ p + d * (p * v ^ (p - 1) + d * T) := by rw [hpeel1, hpeel2, htail]; ring
    exact Nat.eq_of_mul_eq_mul_left hd_pos (by omega)
  have hp_d : p ∣ d := ⟨p * s ^ 3, by dsimp only [d]; ring⟩
  have hp_T : p ∣ T := by
    apply Finset.dvd_sum
    intro r hr
    have hr_lt : r < p - 1 := Finset.mem_range.mp hr
    by_cases hlast : r + 2 < p
    · exact dvd_mul_of_dvd_right (hp.dvd_choose_self (by omega) hlast) _
    · have hr_pos : 1 ≤ r := by omega
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow hp_d (Nat.ne_of_gt hr_pos)) _) _
  obtain ⟨T₁, hT₁⟩ := hp_T
  have ht3_eq : t ^ 3 = v ^ (p - 1) + p ^ 2 * (s ^ 3 * T₁) := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    calc p * t ^ 3 = p * v ^ (p - 1) + d * T := hpt3
      _ = p * v ^ (p - 1) + (p ^ 2 * s ^ 3) * (p * T₁) := by dsimp only [d]; rw [hT₁]
      _ = p * (v ^ (p - 1) + p ^ 2 * (s ^ 3 * T₁)) := by ring
  exact ⟨s ^ 3 * T₁, by omega⟩

private theorem diff_even_s_mod8 {p v s t : ℕ} (hpodd : Odd p)
    (hvs : v.Coprime s) (ht_odd : Odd t)
    (hQ : (∑ k ∈ Finset.range p, (v + p ^ 2 * s ^ 3) ^ k * v ^ (p - 1 - k)) = p * t ^ 3)
    (hse : Even s) : t % 8 = 1 := by
  obtain ⟨k, hk⟩ := hse
  have h8 : 8 ∣ p ^ 2 * s ^ 3 := ⟨p ^ 2 * k ^ 3, by rw [hk]; ring⟩
  have hv_odd : Odd v := by
    by_contra hne
    obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp hne
    have h2g : 2 ∣ v.gcd s := Nat.dvd_gcd ⟨m, by omega⟩ ⟨k, by omega⟩
    rw [hvs.gcd_eq_one] at h2g; omega
  have hZ := diff_cofactor_zmod_eq (p := p) (v := v) (m := 8) h8
  rw [hQ, Nat.cast_mul, Nat.cast_pow] at hZ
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
  rw [hvp, mul_one, ht3, ← ZMod.natCast_mod p 8, ← ZMod.natCast_mod t 8] at hZ
  have hpm : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
    obtain ⟨m, hm⟩ := hpodd; omega
  have htm : t % 8 = 1 ∨ t % 8 = 3 ∨ t % 8 = 5 ∨ t % 8 = 7 := by
    obtain ⟨m, hm⟩ := ht_odd; omega
  rcases htm with ht1 | ht | ht | ht
  · exact ht1
  · exfalso; rcases hpm with hp8 | hp8 | hp8 | hp8 <;> rw [hp8, ht] at hZ <;> exact absurd hZ (by decide)
  · exfalso; rcases hpm with hp8 | hp8 | hp8 | hp8 <;> rw [hp8, ht] at hZ <;> exact absurd hZ (by decide)
  · exfalso; rcases hpm with hp8 | hp8 | hp8 | hp8 <;> rw [hp8, ht] at hZ <;> exact absurd hZ (by decide)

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
    (hQ : (∑ k ∈ Finset.range p, (v + p ^ 2 * s ^ 3) ^ k * v ^ (p - 1 - k)) = p * t ^ 3)
    (h3s : 3 ∣ s) : t % 3 = 1 := by
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨ks, hks⟩ := h3s
  have h9 : 9 ∣ p ^ 2 * s ^ 3 := ⟨3 * p ^ 2 * ks ^ 3, by rw [hks]; ring⟩
  have hnot3v : ¬ 3 ∣ v := fun h3v => by
    have h3g : 3 ∣ v.gcd s := Nat.dvd_gcd h3v ⟨ks, hks⟩
    rw [hvs.gcd_eq_one] at h3g; omega
  have hnot3t : ¬ 3 ∣ t := fun h3t => by
    have h3g : 3 ∣ s.gcd t := Nat.dvd_gcd ⟨ks, hks⟩ h3t
    rw [hst.gcd_eq_one] at h3g; omega
  have hnot3p : ¬ 3 ∣ p := fun h3p => by
    rcases (Nat.dvd_prime hp).mp h3p with h1 | h3 <;> omega
  have hZ := diff_cofactor_zmod_eq (p := p) (v := v) (m := 9) h9
  rw [hQ, Nat.cast_mul, Nat.cast_pow] at hZ
  have hv2_mem : (v : ZMod 9) ^ 2 = 1 ∨ (v : ZMod 9) ^ 2 = 4 ∨ (v : ZMod 9) ^ 2 = 7 := by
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
  rcases ht3_cases with ⟨ht1, _⟩ | ⟨_, ht8⟩
  · exact ht1
  · exfalso
    rw [ht8, ← ZMod.natCast_mod p 9] at hZ
    have hpm : p % 9 = 1 ∨ p % 9 = 2 ∨ p % 9 = 4 ∨ p % 9 = 5 ∨ p % 9 = 7 ∨ p % 9 = 8 := by omega
    rcases hpm with hp9 | hp9 | hp9 | hp9 | hp9 | hp9 <;>
      rcases hvp_mem with hv | hv | hv <;> rw [hp9, hv] at hZ <;> exact absurd hZ (by decide)

private theorem not_sq_between {k r m : ℕ} (hk : k = m ^ 2)
    (hlo : r ^ 2 < k) (hhi : k < (r + 1) ^ 2) : False := by
  rcases le_or_gt m r with hle | hgt
  · have : m ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hle 2
    omega
  · have : (r + 1) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hgt 2
    omega

private theorem kill_p5_small_t {v s t : ℕ} (hs_pos : 0 < s) (ht_lt : t < 121)
    (ht10 : t % 10 = 1) (ht_primes : ∀ q : ℕ, q.Prime → q ∣ t → 10 ∣ q - 1)
    (hs12_lt : 78125 * s ^ 12 < t ^ 3)
    (hnorm : 4 * t ^ 3 + 78125 * s ^ 12 = ((v + 25 * s ^ 3) ^ 2 + v ^ 2) ^ 2) : False := by
  have hs1 : s = 1 := by
    by_contra hne
    have h1 : 2 ^ 12 ≤ s ^ 12 := Nat.pow_le_pow_left (by omega) 12
    have h2 : t ^ 3 ≤ 120 ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at h1 h2; omega
  subst hs1
  have ht43 : 43 ≤ t := by
    by_contra hlt
    have : t ^ 3 ≤ 42 ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hs12_lt this; omega
  have ht_cases : t = 51 ∨ t = 61 ∨ t = 71 ∨ t = 81 ∨ t = 91 ∨ t = 101 ∨ t = 111 := by omega
  rcases ht_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd (ht_primes 3 (by decide) (by decide)) (by decide)
  · have h993 : ((v + 25) ^ 2 + v ^ 2) ^ 2 = 993 ^ 2 := by norm_num at hnorm ⊢; omega
    have hm : (v + 25) ^ 2 + v ^ 2 = 993 := by
      rcases lt_trichotomy ((v + 25) ^ 2 + v ^ 2) 993 with hlt | heq | hgt
      · exfalso; have := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0); omega
      · exact heq
      · exfalso; have := Nat.pow_lt_pow_left hgt (by decide : 2 ≠ 0); omega
    rcases le_or_gt v 5 with hle | hgt
    · nlinarith only [hle, hm]
    · nlinarith only [hgt, hm]
  · exact not_sq_between hnorm (r := 1228) (by norm_num) (by norm_num)
  · exact absurd (ht_primes 3 (by decide) (by decide)) (by decide)
  · exact absurd (ht_primes 7 (by decide) (by decide)) (by decide)
  · exact not_sq_between hnorm (r := 2049) (by norm_num) (by norm_num)
  · exact absurd (ht_primes 3 (by decide) (by decide)) (by decide)

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1.H4 := by
  intro h1 h2 h3 p v s t hp hp5 hv hs_pos ht_ge ht_odd ht_mod hvs hst hvt hnot_pv hnot_pt
    ht_primes _hpar heq
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  have hd_pos : 0 < p ^ 2 * s ^ 3 := Nat.mul_pos (pow_pos hp.pos 2) (pow_pos hs_pos 3)
  have hQ : (∑ k ∈ Finset.range p, (v + p ^ 2 * s ^ 3) ^ k * v ^ (p - 1 - k)) = p * t ^ 3 := by
    have h1' := phi_mul_diff v (p ^ 2 * s ^ 3) p (by omega)
    have h2' : v ^ p + (p ^ 2 * s ^ 3) *
        (∑ k ∈ Finset.range p, (v + p ^ 2 * s ^ 3) ^ k * v ^ (p - 1 - k)) =
        v ^ p + (p ^ 2 * s ^ 3) * (p * t ^ 3) := by
      calc v ^ p + (p ^ 2 * s ^ 3) *
            (∑ k ∈ Finset.range p, (v + p ^ 2 * s ^ 3) ^ k * v ^ (p - 1 - k))
          = (v + p ^ 2 * s ^ 3) ^ p := h1'
        _ = v ^ p + (p * s * t) ^ 3 := heq
        _ = v ^ p + (p ^ 2 * s ^ 3) * (p * t ^ 3) := by ring
    exact Nat.eq_of_mul_eq_mul_left hd_pos (by omega)
  have hvs_lt : (v + p ^ 2 * s ^ 3) ^ (p - 1) < p * t ^ 3 := by
    have hsplit : (∑ k ∈ Finset.range p, (v + p ^ 2 * s ^ 3) ^ k * v ^ (p - 1 - k)) =
        (∑ k ∈ Finset.range (p - 1), (v + p ^ 2 * s ^ 3) ^ k * v ^ (p - 1 - k)) +
        (v + p ^ 2 * s ^ 3) ^ (p - 1) := by
      have hrg : Finset.range p = Finset.range ((p - 1) + 1) := by congr 1; omega
      rw [hrg, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
    have h0_pos : 0 < ∑ k ∈ Finset.range (p - 1), (v + p ^ 2 * s ^ 3) ^ k * v ^ (p - 1 - k) := by
      have hmem : 0 ∈ Finset.range (p - 1) := Finset.mem_range.mpr (by omega)
      have hterm : 0 < (v + p ^ 2 * s ^ 3) ^ 0 * v ^ (p - 1 - 0) := by
        rw [pow_zero, one_mul, Nat.sub_zero]; exact pow_pos hv (p - 1)
      exact lt_of_lt_of_le hterm
        (Finset.single_le_sum (f := fun k => (v + p ^ 2 * s ^ 3) ^ k * v ^ (p - 1 - k))
          (fun _ _ => Nat.zero_le _) hmem)
    omega
  have hd_pow_lt : (p ^ 2 * s ^ 3) ^ (p - 1) < p * t ^ 3 :=
    lt_trans (Nat.pow_lt_pow_left (by omega : p ^ 2 * s ^ 3 < v + p ^ 2 * s ^ 3) (by omega)) hvs_lt
  have hv_pow_lt : v ^ (p - 1) < t ^ 3 := by
    have hsum_gt : ∑ _k ∈ Finset.range p, v ^ (p - 1) <
        ∑ k ∈ Finset.range p, (v + p ^ 2 * s ^ 3) ^ k * v ^ (p - 1 - k) := by
      apply Finset.sum_lt_sum
      · intro k hk
        have hkp : k < p := Finset.mem_range.mp hk
        calc v ^ (p - 1) = v ^ k * v ^ (p - 1 - k) := by
              rw [← pow_add, show k + (p - 1 - k) = p - 1 by omega]
          _ ≤ (v + p ^ 2 * s ^ 3) ^ k * v ^ (p - 1 - k) :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) k)
      · refine ⟨p - 1, Finset.mem_range.mpr (by omega), ?_⟩
        rw [Nat.sub_self, pow_zero, mul_one]
        exact Nat.pow_lt_pow_left (by omega : v < v + p ^ 2 * s ^ 3) (by omega)
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul, hQ] at hsum_gt
    exact Nat.lt_of_mul_lt_mul_left hsum_gt
  have hmod8 : Even s → t % 8 = 1 := diff_even_s_mod8 hpodd hvs ht_odd hQ
  have hmod9 : 3 ∣ s → t % 3 = 1 := diff_dvd3_s_mod9 hp hp5 hst hvs hQ
  have hp2 : p ^ 2 ∣ t ^ 3 - v ^ (p - 1) := diff_cofactor_p2_dvd hp hp5 hs_pos heq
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
  · have heq5 : (v + 25 * s ^ 3) ^ 5 = v ^ 5 + (5 * s * t) ^ 3 := by
      simpa only [show (5 : ℕ) ^ 2 = 25 by decide] using heq
    have hvs5 : (v + 25 * s ^ 3) ^ 4 < 5 * t ^ 3 := by
      simpa only [show (5 : ℕ) ^ 2 = 25 by decide] using hvs_lt
    have hs12_lt : 78125 * s ^ 12 < t ^ 3 := by
      have h1' : 5 * (78125 * s ^ 12) < 5 * t ^ 3 := by
        simpa only [show (5 ^ 2 * s ^ 3) ^ (5 - 1) = 5 * (78125 * s ^ 12) by ring] using hd_pow_lt
      exact Nat.lt_of_mul_lt_mul_left h1'
    have hnorm5 : 4 * t ^ 3 + 78125 * s ^ 12 = ((v + 25 * s ^ 3) ^ 2 + v ^ 2) ^ 2 := by
      have hid : 4 * (v + 25 * s ^ 3) ^ 5 + (25 * s ^ 3) ^ 5 =
          4 * v ^ 5 + (125 * s ^ 3) * ((v + 25 * s ^ 3) ^ 2 + v ^ 2) ^ 2 := by ring
      have hstep : 4 * v ^ 5 + (125 * s ^ 3) * (4 * t ^ 3 + 78125 * s ^ 12) =
          4 * v ^ 5 + (125 * s ^ 3) * ((v + 25 * s ^ 3) ^ 2 + v ^ 2) ^ 2 := by
        calc 4 * v ^ 5 + (125 * s ^ 3) * (4 * t ^ 3 + 78125 * s ^ 12)
            = 4 * (v ^ 5 + (5 * s * t) ^ 3) + (25 * s ^ 3) ^ 5 := by ring
          _ = 4 * (v + 25 * s ^ 3) ^ 5 + (25 * s ^ 3) ^ 5 := by rw [← heq5]
          _ = _ := hid
      exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by decide : 0 < 125) (pow_pos hs_pos 3))
        (Nat.add_left_cancel hstep)
    have hmod40 : Even s → t % 40 = 1 := fun hse => by
      have h8 := hmod8 hse; omega
    have hmod30 : 3 ∣ s → t % 30 = 1 := fun h3s => by
      have h3 := hmod9 h3s; omega
    have ht121 : 121 ≤ t := by
      by_contra hlt
      exact kill_p5_small_t hs_pos (by omega) ht_mod ht_primes hs12_lt hnorm5
    have hp2_5 : 25 ∣ t ^ 3 - v ^ 4 := by
      simpa only [show (5 : ℕ) ^ 2 = 25 by decide] using hp2
    exact h1 v s t hv hs_pos ht121 ht_odd ht_mod hvs hst hvt hnot_pv hnot_pt ht_primes
      hvs5 hs12_lt hv_pow_lt hnorm5 hmod40 hmod30 hp2_5 heq5
  · have heq7 : (v + 49 * s ^ 3) ^ 7 = v ^ 7 + (7 * s * t) ^ 3 := by
      simpa only [show (7 : ℕ) ^ 2 = 49 by decide] using heq
    have hvs7 : (v + 49 * s ^ 3) ^ 6 < 7 * t ^ 3 := by
      simpa only [show (7 : ℕ) ^ 2 = 49 by decide] using hvs_lt
    have hs18_lt : 7 ^ 11 * s ^ 18 < t ^ 3 := by
      have h1' : 7 * (7 ^ 11 * s ^ 18) < 7 * t ^ 3 := by
        simpa only [show (7 ^ 2 * s ^ 3) ^ (7 - 1) = 7 * (7 ^ 11 * s ^ 18) by ring] using hd_pow_lt
      exact Nat.lt_of_mul_lt_mul_left h1'
    have hmod56 : Even s → t % 56 = 1 := fun hse => by
      have h8 := hmod8 hse; omega
    have hmod42 : 3 ∣ s → t % 42 = 1 := fun h3s => by
      have h3 := hmod9 h3s; omega
    have ht1289 : 1289 ≤ t := by
      have hs18 : 0 < s ^ 18 := pow_pos hs_pos 18
      have h711 : 7 ^ 11 < t ^ 3 := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hs18) hs18_lt
      have ht1256 : 1256 ≤ t := by
        by_contra hlt
        have : t ^ 3 ≤ 1255 ^ 3 := Nat.pow_le_pow_left (by omega) 3
        norm_num at h711 this; omega
      have ht1261 : 1261 ≤ t := by omega
      by_cases h1261 : t = 1261
      · subst h1261; exact absurd (ht_primes 13 (by decide) (by decide)) (by decide)
      · by_cases h1275 : t = 1275
        · subst h1275; exact absurd (ht_primes 3 (by decide) (by decide)) (by decide)
        · omega
    have hgauss7 : 4 * t ^ 3 =
        ((v + 49 * s ^ 3) * v * (2 * v + 49 * s ^ 3)) ^ 2 +
        7 * (7 * s ^ 3 * (2 * (v + 49 * s ^ 3) ^ 2 + 3 * (v + 49 * s ^ 3) * v + 2 * v ^ 2)) ^ 2 := by
      have hid : 4 * (v + 49 * s ^ 3) ^ 7 =
          4 * v ^ 7 + (343 * s ^ 3) *
            (((v + 49 * s ^ 3) * v * (2 * v + 49 * s ^ 3)) ^ 2 +
              7 * (7 * s ^ 3 * (2 * (v + 49 * s ^ 3) ^ 2 + 3 * (v + 49 * s ^ 3) * v + 2 * v ^ 2)) ^ 2) := by
        ring
      have hstep : 4 * v ^ 7 + (343 * s ^ 3) * (4 * t ^ 3) =
          4 * v ^ 7 + (343 * s ^ 3) *
            (((v + 49 * s ^ 3) * v * (2 * v + 49 * s ^ 3)) ^ 2 +
              7 * (7 * s ^ 3 * (2 * (v + 49 * s ^ 3) ^ 2 + 3 * (v + 49 * s ^ 3) * v + 2 * v ^ 2)) ^ 2) := by
        calc 4 * v ^ 7 + (343 * s ^ 3) * (4 * t ^ 3)
            = 4 * (v ^ 7 + (7 * s * t) ^ 3) := by ring
          _ = 4 * (v + 49 * s ^ 3) ^ 7 := by rw [← heq7]
          _ = _ := hid
      exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by decide : 0 < 343) (pow_pos hs_pos 3))
        (Nat.add_left_cancel hstep)
    have hp2_7 : 49 ∣ t ^ 3 - v ^ 6 := by
      simpa only [show (7 : ℕ) ^ 2 = 49 by decide] using hp2
    exact h2 v s t hv hs_pos ht1289 ht_odd ht_mod hvs hst hvt hnot_pv hnot_pt ht_primes
      hvs7 hs18_lt hv_pow_lt hgauss7 hmod56 hmod42 hp2_7 heq7
  · have ht3939000 : 3939000 ≤ t := by
      have hs3_pos : 0 < s ^ 3 := pow_pos hs_pos 3
      have hp2_le : (p ^ 2) ^ (p - 1) ≤ (p ^ 2 * s ^ 3) ^ (p - 1) :=
        Nat.pow_le_pow_left (Nat.le_mul_of_pos_right (p ^ 2) hs3_pos) (p - 1)
      have hp_split : (p ^ 2) ^ (p - 1) = p * p ^ (2 * p - 3) := by
        rw [← pow_mul, ← pow_succ', show 2 * p - 3 + 1 = 2 * (p - 1) by omega]
      have hp_lt : p ^ (2 * p - 3) < t ^ 3 :=
        Nat.lt_of_mul_lt_mul_left (by rw [← hp_split]; exact lt_of_le_of_lt hp2_le hd_pow_lt)
      have h11_le : 11 ^ 19 ≤ p ^ (2 * p - 3) :=
        le_trans (Nat.pow_le_pow_right (by decide : 0 < 11) (by omega : 19 ≤ 2 * p - 3))
          (Nat.pow_le_pow_left hp11 (2 * p - 3))
      by_contra hlt
      have : t ^ 3 ≤ 3938999 ^ 3 := Nat.pow_le_pow_left (by omega) 3
      norm_num at h11_le this; omega
    exact h3 p v s t hp hp11 hv hs_pos ht_ge ht3939000 ht_odd ht_mod hvs hst hvt hnot_pv hnot_pt
      ht_primes hQ hvs_lt hd_pow_lt hv_pow_lt hmod8 hmod9 hp2 heq

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1_H4_R1
