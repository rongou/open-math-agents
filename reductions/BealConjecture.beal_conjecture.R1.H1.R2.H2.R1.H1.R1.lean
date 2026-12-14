import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R1.H1.R2.H2.R1.H1.R1
-- of step BealConjecture.beal_conjecture.R1.H1.R2.H2.R1.H1
-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

/-!
# Universal Mod-8/Mod-9 Cyclotomic Locks, Gauss/Quintic Norm Identities, and Small-`s` Eliminations for Unramified `(p, p, 3)` Sum Branch
Reduction of `BealConjecture.beal_conjecture.R1.H1.R2.H2.R1.H1`

Proves unconditionally in `main` for the unramified sum branch `u + v = s^3`,
`(u^p + v^p)/(u + v) = t^3` (`p ≥ 5` prime, `¬ p ∣ u + v`, `2 ≤ s`, `2*p + 1 ≤ t`):
1. **Universal mod-8 parity lock (all `p ≥ 5`):**
   Whenever `Even s`, `8 ∣ u + v` forces `t^3 ≡ p * v^(p-1) ≡ p (mod 8)`, hence **`t % 8 = p % 8`**.
2. **Universal mod-9 cubic-reciprocity lock (all `p ≥ 5`):**
   Whenever `3 ∣ s`, `9 ∣ u + v` forces `t^3 ≡ p * v^(p-1) (mod 9)` with `¬ 3 ∣ v`, `¬ 3 ∣ t`:
   * For `p % 9 ∈ {4, 7}` (including **`p = 7`**): **`¬ 3 ∣ s`** unconditionally!
   * For `p % 3 = 2` (including **`p = 5`**): `3 ∣ s → t % 3 = 2`.
   * For `p % 9 = 1`: `3 ∣ s → t % 3 = 1`.
3. **Branch `H1` (`p = 5`):**
   Proves exact quintic norm equation **`4 * t^3 + s^12 = 5 * (u^2 + v^2)^2`**,
   `Even s → t % 40 = 21`, `3 ∣ s → t % 30 = 11`, unconditionally kills `s = 2, 3, 4, 5, 6`,
   and raises the floors to **`7 ≤ s`** and **`961 ≤ t`**.
4. **Branch `H2` (`p = 7`):**
   Proves exact Gauss norm identity
   **`4 * t^3 = (s^3 * (2*u^2 - 3*u*v + 2*v^2))^2 + 7 * (u*v*(u - v))^2`** over `ℤ`,
   unconditional **`¬ 3 ∣ s`**, `Even s → t % 56 = 15`, kills `s = 2, 3`, and raises the floors
   to **`4 ≤ s`** and **`1051 ≤ t`**.
5. **Branch `H3` (`11 ≤ p`):**
   Raises the floor to **`102 ≤ t`** (via `4^(p-1) ≤ t^3`) with the universal mod-8 and mod-9 locks.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1_H1_R1

/-- `p = 5` unramified `(5, 5, 3)` sum branch with exact norm identity
`4 * t ^ 3 + s ^ 12 = 5 * (u ^ 2 + v ^ 2) ^ 2`, floors `7 ≤ s` and `961 ≤ t`,
and modular locks `Even s → t % 40 = 21` and `3 ∣ s → t % 30 = 11`. -/
def H1 : Prop :=
  ∀ u v s t : ℕ, 0 < v → v < u → u.Coprime v →
    7 ≤ s → 961 ≤ t → Odd t → t % 10 = 1 →
    s.Coprime t → u.Coprime s → v.Coprime s → ¬ 5 ∣ s → ¬ 5 ∣ t →
    (∀ q : ℕ, q.Prime → q ∣ t → 10 ∣ q - 1) →
    t < s ^ 4 → s ^ 12 ≤ 16 * t ^ 3 →
    u + v = s ^ 3 →
    4 * t ^ 3 + s ^ 12 = 5 * (u ^ 2 + v ^ 2) ^ 2 →
    (Even s → t % 40 = 21) →
    (3 ∣ s → t % 30 = 11) →
    (u ^ 5 + v ^ 5) / (u + v) ≠ t ^ 3

/-- `p = 7` unramified `(7, 7, 3)` sum branch with exact Gauss norm identity
`4 * t^3 = (s^3 * (2*u^2 - 3*u*v + 2*v^2))^2 + 7 * (u*v*(u - v))^2`,
unconditional `¬ 3 ∣ s`, floors `4 ≤ s` and `1051 ≤ t`, and `Even s → t % 56 = 15`. -/
def H2 : Prop :=
  ∀ u v s t : ℕ, 0 < v → v < u → u.Coprime v →
    4 ≤ s → 1051 ≤ t → Odd t → t % 14 = 1 →
    s.Coprime t → u.Coprime s → v.Coprime s → ¬ 3 ∣ s → ¬ 7 ∣ s → ¬ 7 ∣ t →
    (∀ q : ℕ, q.Prime → q ∣ t → 14 ∣ q - 1) →
    t < s ^ 6 → s ^ 18 ≤ 64 * t ^ 3 →
    u + v = s ^ 3 →
    4 * (t : ℤ) ^ 3 =
      ((s : ℤ) ^ 3 * (2 * (u : ℤ) ^ 2 - 3 * (u : ℤ) * (v : ℤ) + 2 * (v : ℤ) ^ 2)) ^ 2 +
      7 * ((u : ℤ) * (v : ℤ) * ((u : ℤ) - (v : ℤ))) ^ 2 →
    (Even s → t % 56 = 15) →
    (u ^ 7 + v ^ 7) / (u + v) ≠ t ^ 3

/-- `11 ≤ p` unramified `(p, p, 3)` sum branch with floor `102 ≤ t`,
universal mod-8 lock `Even s → t % 8 = p % 8`, and universal mod-9 lock on `3 ∣ s`. -/
def H3 : Prop :=
  ∀ p u v s t : ℕ, p.Prime → 11 ≤ p → 0 < v → v < u → u.Coprime v →
    ¬ p ∣ u + v → 2 ≤ s → 2 * p + 1 ≤ t → 102 ≤ t → Odd t → t % (2 * p) = 1 →
    s.Coprime t → u.Coprime s → v.Coprime s → ¬ p ∣ s → ¬ p ∣ t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1) →
    t < s ^ (p - 1) → (s ^ 3) ^ (p - 1) ≤ 2 ^ (p - 1) * t ^ 3 →
    u + v = s ^ 3 →
    (Even s → t % 8 = p % 8) →
    (3 ∣ s → (p % 9 ≠ 4 ∧ p % 9 ≠ 7) ∧ (p % 3 = 2 → t % 3 = 2) ∧ (p % 9 = 1 → t % 3 = 1)) →
    (u ^ p + v ^ p) / (u + v) ≠ t ^ 3

section Helpers

private theorem alt_phi_mul_add (u v : ℕ) {p : ℕ} (hpodd : Odd p) :
    ((u : ℤ) + (v : ℤ)) * (∑ k ∈ Finset.range p, (u : ℤ) ^ k * (-(v : ℤ)) ^ (p - 1 - k)) =
    (u : ℤ) ^ p + (v : ℤ) ^ p := by
  have hp1 : 1 ≤ p := by obtain ⟨m, rfl⟩ := hpodd; omega
  have hgen : ∀ n : ℕ, 1 ≤ n →
      ((u : ℤ) + (v : ℤ)) * (∑ k ∈ Finset.range n, (u : ℤ) ^ k * (-(v : ℤ)) ^ (n - 1 - k)) =
      (u : ℤ) ^ n - (-(v : ℤ)) ^ n := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        simp only [Nat.zero_add, Finset.sum_range_one, Nat.sub_self, pow_zero,
          mul_one, pow_one]
        ring
      · have ih' := ih (by omega)
        have hstep : (∑ k ∈ Finset.range (m + 1), (u : ℤ) ^ k * (-(v : ℤ)) ^ (m - k)) =
            (-(v : ℤ)) * (∑ k ∈ Finset.range m, (u : ℤ) ^ k * (-(v : ℤ)) ^ (m - 1 - k)) +
            (u : ℤ) ^ m := by
          rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro k hk
          have hkm : k < m := Finset.mem_range.mp hk
          rw [show m - k = (m - 1 - k) + 1 by omega, pow_succ]
          ring
        rw [show m + 1 - 1 = m by omega, hstep]
        linear_combination (-(v : ℤ)) * ih'
  have h1 := hgen p hp1
  rw [hpodd.neg_pow] at h1
  linear_combination h1

private theorem cofactor_zmod_eq {p u v m : ℕ} (hpodd : Odd p) (huv_pos : 0 < u + v)
    (hm : m ∣ u + v) :
    (((u ^ p + v ^ p) / (u + v) : ℕ) : ZMod m) = (p : ZMod m) * (v : ZMod m) ^ (p - 1) := by
  have hmul_nat : (u + v) * ((u ^ p + v ^ p) / (u + v)) = u ^ p + v ^ p :=
    Nat.mul_div_cancel' (hpodd.nat_add_dvd_pow_add_pow u v)
  have hQ_int : (((u ^ p + v ^ p) / (u + v) : ℕ) : ℤ) =
      ∑ k ∈ Finset.range p, (u : ℤ) ^ k * (-(v : ℤ)) ^ (p - 1 - k) := by
    apply mul_left_cancel₀ (by omega : ((u : ℤ) + (v : ℤ)) ≠ 0)
    have hmul_int : ((u : ℤ) + (v : ℤ)) * (((u ^ p + v ^ p) / (u + v) : ℕ) : ℤ) =
        (u : ℤ) ^ p + (v : ℤ) ^ p := by
      have hcast : ((u + v : ℕ) : ℤ) * (((u ^ p + v ^ p) / (u + v) : ℕ) : ℤ) =
          ((u ^ p + v ^ p : ℕ) : ℤ) := by exact_mod_cast hmul_nat
      push_cast at hcast
      exact hcast
    rw [hmul_int, alt_phi_mul_add u v hpodd]
  have hQ_Z : (((u ^ p + v ^ p) / (u + v) : ℕ) : ZMod m) =
      ∑ k ∈ Finset.range p, (u : ZMod m) ^ k * (-(v : ZMod m)) ^ (p - 1 - k) := by
    have h := congrArg (Int.castRingHom (ZMod m)) hQ_int
    simp only [map_natCast, map_sum, map_mul, map_pow, map_neg] at h
    exact h
  have huvZ : (u : ZMod m) = -(v : ZMod m) := by
    have h0 : ((u + v : ℕ) : ZMod m) = 0 := (ZMod.natCast_eq_zero_iff (u + v) m).mpr hm
    push_cast at h0
    linear_combination h0
  have hneg_even : (-(v : ZMod m)) ^ (p - 1) = (v : ZMod m) ^ (p - 1) := by
    obtain ⟨k, hk⟩ := hpodd
    rw [show p - 1 = 2 * k by omega, pow_mul, pow_mul,
      show (-(v : ZMod m)) ^ 2 = (v : ZMod m) ^ 2 by ring]
  rw [hQ_Z]
  have hcongr : (∑ k ∈ Finset.range p, (u : ZMod m) ^ k * (-(v : ZMod m)) ^ (p - 1 - k)) =
      ∑ _k ∈ Finset.range p, (v : ZMod m) ^ (p - 1) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hkp : k < p := Finset.mem_range.mp hk
    rw [huvZ, ← pow_add, show k + (p - 1 - k) = p - 1 by omega, hneg_even]
  rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private theorem even_s_mod8 {p u v s t : ℕ} (hpodd : Odd p) (hv_pos : 0 < v)
    (hvs : v.Coprime s) (ht_odd : Odd t) (hS : u + v = s ^ 3)
    (hQ : (u ^ p + v ^ p) / (u + v) = t ^ 3) (hse : Even s) : t % 8 = p % 8 := by
  obtain ⟨k, hk⟩ := hse
  have h8 : 8 ∣ u + v := ⟨k ^ 3, by rw [hS, hk]; ring⟩
  have hv_odd : Odd v := by
    by_contra hne
    obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp hne
    have h2g : 2 ∣ v.gcd s := Nat.dvd_gcd ⟨m, by omega⟩ ⟨k, by omega⟩
    rw [hvs.gcd_eq_one] at h2g; omega
  have hZ := cofactor_zmod_eq (m := 8) hpodd (by omega) h8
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

private theorem dvd3_s_mod9 {p u v s t : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hv_pos : 0 < v)
    (hst : s.Coprime t) (hvs : v.Coprime s) (hS : u + v = s ^ 3)
    (hQ : (u ^ p + v ^ p) / (u + v) = t ^ 3) (h3s : 3 ∣ s) :
    (p % 9 ≠ 4 ∧ p % 9 ≠ 7) ∧ (p % 3 = 2 → t % 3 = 2) ∧ (p % 9 = 1 → t % 3 = 1) := by
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨ks, hks⟩ := h3s
  have h9 : 9 ∣ u + v := ⟨3 * ks ^ 3, by rw [hS, hks]; ring⟩
  have hnot3v : ¬ 3 ∣ v := fun h3v => by
    have h3g : 3 ∣ v.gcd s := Nat.dvd_gcd h3v ⟨ks, hks⟩
    rw [hvs.gcd_eq_one] at h3g; omega
  have hnot3t : ¬ 3 ∣ t := fun h3t => by
    have h3g : 3 ∣ s.gcd t := Nat.dvd_gcd ⟨ks, hks⟩ h3t
    rw [hst.gcd_eq_one] at h3g; omega
  have hZ := cofactor_zmod_eq (m := 9) hpodd (by omega) h9
  rw [hQ, Nat.cast_pow] at hZ
  have hnot3p : ¬ 3 ∣ p := fun h3p => by
    rcases (Nat.dvd_prime hp).mp h3p with h1 | h3
    · omega
    · omega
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

private theorem kill_p5_small_s {u v s t : ℕ} (hs2 : 2 ≤ s) (hs_lt : s < 7)
    (hnot5s : ¬ 5 ∣ s) (ht_primes : ∀ q : ℕ, q.Prime → q ∣ t → 10 ∣ q - 1)
    (ht_lt : t < s ^ 4) (hcheb : s ^ 12 ≤ 16 * t ^ 3)
    (hnorm : 4 * t ^ 3 + s ^ 12 = 5 * (u ^ 2 + v ^ 2) ^ 2)
    (hmod40 : Even s → t % 40 = 21) (hmod30 : 3 ∣ s → t % 30 = 11) : False := by
  interval_cases s
  · have h40 : t % 40 = 21 := hmod40 ⟨1, rfl⟩
    omega
  · have h30 : t % 30 = 11 := hmod30 ⟨1, rfl⟩
    have ht33 : 33 ≤ t := by
      by_contra hlt
      have : t ^ 3 ≤ 32 ^ 3 := Nat.pow_le_pow_left (by omega) 3
      norm_num at hcheb this; omega
    have ht_cases : t = 41 ∨ t = 71 := by omega
    rcases ht_cases with rfl | rfl
    · exact not_5sq_between hnorm (r := 401) (by norm_num) (by norm_num)
    · exact not_5sq_between hnorm (r := 626) (by norm_num) (by norm_num)
  · have h40 : t % 40 = 21 := hmod40 ⟨2, rfl⟩
    have ht102 : 102 ≤ t := by
      by_contra hlt
      have : t ^ 3 ≤ 101 ^ 3 := Nat.pow_le_pow_left (by omega) 3
      norm_num at hcheb this; omega
    have ht_cases : t = 141 ∨ t = 181 ∨ t = 221 := by omega
    rcases ht_cases with rfl | rfl | rfl
    · exact absurd (ht_primes 3 (by decide) (by decide)) (by decide)
    · exact not_5sq_between hnorm (r := 2845) (by norm_num) (by norm_num)
    · exact absurd (ht_primes 13 (by decide) (by decide)) (by decide)
  · exact hnot5s ⟨1, rfl⟩
  · have h40 : t % 40 = 21 := hmod40 ⟨3, rfl⟩
    have h30 : t % 30 = 11 := hmod30 ⟨2, rfl⟩
    have ht515 : 515 ≤ t := by
      by_contra hlt
      have : t ^ 3 ≤ 514 ^ 3 := Nat.pow_le_pow_left (by omega) 3
      norm_num at hcheb this; omega
    have ht_cases : t = 581 ∨ t = 701 ∨ t = 821 ∨ t = 941 ∨ t = 1061 ∨ t = 1181 := by omega
    rcases ht_cases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (ht_primes 7 (by decide) (by decide)) (by decide)
    · exact not_5sq_between hnorm (r := 26663) (by norm_num) (by norm_num)
    · exact not_5sq_between hnorm (r := 29632) (by norm_num) (by norm_num)
    · exact not_5sq_between hnorm (r := 33195) (by norm_num) (by norm_num)
    · exact not_5sq_between hnorm (r := 37294) (by norm_num) (by norm_num)
    · exact not_5sq_between hnorm (r := 41870) (by norm_num) (by norm_num)

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1.H1 := by
  intro h1 h2 h3 p u v w s t hp hp5 hv hvu hcop hnot_pS hs2 ht_ge ht_odd ht_mod
    hst hus hvs hnot_ps hnot_pt ht_primes ht_lt3 hcheb _hpar hS _hw hQ
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  have ht_lt : t < s ^ (p - 1) := by
    by_contra hle
    have h1' : (s ^ (p - 1)) ^ 3 ≤ t ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h2' : (s ^ 3) ^ (p - 1) = (s ^ (p - 1)) ^ 3 := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    omega
  have hmod8 : Even s → t % 8 = p % 8 := even_s_mod8 hpodd hv hvs ht_odd hS hQ
  have hmod9 : 3 ∣ s →
      (p % 9 ≠ 4 ∧ p % 9 ≠ 7) ∧ (p % 3 = 2 → t % 3 = 2) ∧ (p % 9 = 1 → t % 3 = 1) :=
    dvd3_s_mod9 hp hp5 hv hst hvs hS hQ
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
  · have hcheb5 : s ^ 12 ≤ 16 * t ^ 3 := by
      simpa only [show (s ^ 3) ^ (5 - 1) = s ^ 12 by ring,
        show (2 : ℕ) ^ (5 - 1) = 16 by decide] using hcheb
    have hmul5 : (u + v) * t ^ 3 = u ^ 5 + v ^ 5 := by
      rw [← hQ]
      exact Nat.mul_div_cancel' (hpodd.nat_add_dvd_pow_add_pow u v)
    have hnorm5 : 4 * t ^ 3 + s ^ 12 = 5 * (u ^ 2 + v ^ 2) ^ 2 := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < u + v)
      calc (u + v) * (4 * t ^ 3 + s ^ 12)
          = 4 * ((u + v) * t ^ 3) + (u + v) * (s ^ 3) ^ 4 := by ring
        _ = 4 * (u ^ 5 + v ^ 5) + (u + v) * (u + v) ^ 4 := by rw [hmul5, hS]
        _ = (u + v) * (5 * (u ^ 2 + v ^ 2) ^ 2) := by ring
    have hmod40 : Even s → t % 40 = 21 := fun hse => by
      have h8 := hmod8 hse
      omega
    have hmod30 : 3 ∣ s → t % 30 = 11 := fun h3s => by
      have h3 := (hmod9 h3s).2.1 rfl
      omega
    have hs7 : 7 ≤ s := by
      by_contra hs_lt
      exact kill_p5_small_s hs2 (by omega) hnot_ps ht_primes ht_lt hcheb5 hnorm5 hmod40 hmod30
    have ht961 : 961 ≤ t := by
      have h7pow : 7 ^ 12 ≤ s ^ 12 := Nat.pow_le_pow_left hs7 12
      have ht953 : 953 ≤ t := by
        by_contra hlt
        have : t ^ 3 ≤ 952 ^ 3 := Nat.pow_le_pow_left (by omega) 3
        norm_num at h7pow this; omega
      omega
    exact h1 u v s t hv hvu hcop hs7 ht961 ht_odd ht_mod hst hus hvs hnot_ps hnot_pt ht_primes
      ht_lt hcheb5 hS hnorm5 hmod40 hmod30 hQ
  · have hcheb7 : s ^ 18 ≤ 64 * t ^ 3 := by
      simpa only [show (s ^ 3) ^ (7 - 1) = s ^ 18 by ring,
        show (2 : ℕ) ^ (7 - 1) = 64 by decide] using hcheb
    have hnot3s : ¬ 3 ∣ s := fun h3s => (hmod9 h3s).1.2 rfl
    have hmod56 : Even s → t % 56 = 15 := fun hse => by
      have h8 := hmod8 hse
      omega
    have hs4 : 4 ≤ s := by
      by_contra hlt
      interval_cases s
      · have h56 : t % 56 = 15 := hmod56 ⟨1, rfl⟩
        have ht15 : t = 15 := by omega
        subst ht15
        exact absurd (ht_primes 3 (by decide) (by decide)) (by decide)
      · exact hnot3s ⟨1, rfl⟩
    have ht1051 : 1051 ≤ t := by
      have h4pow : 4 ^ 18 ≤ s ^ 18 := Nat.pow_le_pow_left hs4 18
      have ht1024 : 1024 ≤ t := by
        by_contra hlt
        have : t ^ 3 ≤ 1023 ^ 3 := Nat.pow_le_pow_left (by omega) 3
        norm_num at h4pow this; omega
      have ht1037 : 1037 ≤ t := by omega
      by_cases h1037 : t = 1037
      · subst h1037
        exact absurd (ht_primes 17 (by decide) (by decide)) (by decide)
      · omega
    have hmul7 : (u + v) * t ^ 3 = u ^ 7 + v ^ 7 := by
      rw [← hQ]
      exact Nat.mul_div_cancel' (hpodd.nat_add_dvd_pow_add_pow u v)
    have hmul7Z : ((u : ℤ) + (v : ℤ)) * (t : ℤ) ^ 3 = (u : ℤ) ^ 7 + (v : ℤ) ^ 7 := by
      exact_mod_cast hmul7
    have hSZ : (u : ℤ) + (v : ℤ) = (s : ℤ) ^ 3 := by exact_mod_cast hS
    have hgauss7 : 4 * (t : ℤ) ^ 3 =
        ((s : ℤ) ^ 3 * (2 * (u : ℤ) ^ 2 - 3 * (u : ℤ) * (v : ℤ) + 2 * (v : ℤ) ^ 2)) ^ 2 +
        7 * ((u : ℤ) * (v : ℤ) * ((u : ℤ) - (v : ℤ))) ^ 2 := by
      apply mul_left_cancel₀ (by omega : ((u : ℤ) + (v : ℤ)) ≠ 0)
      calc ((u : ℤ) + (v : ℤ)) * (4 * (t : ℤ) ^ 3)
          = 4 * (((u : ℤ) + (v : ℤ)) * (t : ℤ) ^ 3) := by ring
        _ = 4 * ((u : ℤ) ^ 7 + (v : ℤ) ^ 7) := by rw [hmul7Z]
        _ = ((u : ℤ) + (v : ℤ)) * ((((u : ℤ) + (v : ℤ)) *
              (2 * (u : ℤ) ^ 2 - 3 * (u : ℤ) * (v : ℤ) + 2 * (v : ℤ) ^ 2)) ^ 2 +
              7 * ((u : ℤ) * (v : ℤ) * ((u : ℤ) - (v : ℤ))) ^ 2) := by ring
        _ = ((u : ℤ) + (v : ℤ)) * (((s : ℤ) ^ 3 *
              (2 * (u : ℤ) ^ 2 - 3 * (u : ℤ) * (v : ℤ) + 2 * (v : ℤ) ^ 2)) ^ 2 +
              7 * ((u : ℤ) * (v : ℤ) * ((u : ℤ) - (v : ℤ))) ^ 2) := by rw [hSZ]
    exact h2 u v s t hv hvu hcop hs4 ht1051 ht_odd ht_mod hst hus hvs hnot3s hnot_ps hnot_pt
      ht_primes ht_lt hcheb7 hS hgauss7 hmod56 hQ
  · have ht102 : 102 ≤ t := by
      have h2s : (2 ^ 3) ^ (p - 1) ≤ (s ^ 3) ^ (p - 1) :=
        Nat.pow_le_pow_left (Nat.pow_le_pow_left hs2 3) (p - 1)
      have hsplit : (2 ^ 3) ^ (p - 1) = 2 ^ (p - 1) * 4 ^ (p - 1) := by
        rw [show (2 : ℕ) ^ 3 = 2 * 4 by decide, mul_pow]
      have h4le : 4 ^ (p - 1) ≤ t ^ 3 :=
        Nat.le_of_mul_le_mul_left (by rw [← hsplit]; exact le_trans h2s hcheb)
          (pow_pos (by decide : 0 < 2) (p - 1))
      have h410 : 4 ^ 10 ≤ 4 ^ (p - 1) := Nat.pow_le_pow_right (by decide : 0 < 4) (by omega)
      by_contra hlt
      have : t ^ 3 ≤ 101 ^ 3 := Nat.pow_le_pow_left (by omega) 3
      norm_num at h410 this; omega
    exact h3 p u v s t hp hp11 hv hvu hcop hnot_pS hs2 ht_ge ht102 ht_odd ht_mod
      hst hus hvs hnot_ps hnot_pt ht_primes ht_lt hcheb hS hmod8 hmod9 hQ

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1_H1_R1
