import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R2_H2_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R3.H1.R2.H2.R1.H3.R1
-- of step BealConjecture.beal_conjecture.R3.H1.R2.H2.R1.H3
-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

/-!
# Equal-Exponent `(4, j, j)` Cyclotomic Descent + Mod-16 Kill, `(4, j, r)` Locks, and `(i, j, 4)` Eliminations
Reduction of `BealConjecture.beal_conjecture.R3.H1.R2.H2.R1.H3`

Partitions the remaining 4th-power mixed Beal signatures into four sharp walls (`H1`–`H4`):
1. **`H1` (`i = 4, j = r, 5 ≤ j`: `a^4 + b^j ≠ (u * t^(4*j))^j`):**
   Runs full Barlow–Abel cyclotomic descent on `c^j - b^j = (c - b) * Q = a^4` (`Odd Q`),
   proves `b < c`, `2*j + 1 ≤ a` (`11 ≤ a`), `Even a → 16 ∣ c - b`, `Even b → 17 ≤ c ∧ 32 ∣ b^j`,
   `Even c → b % 16 = 15 ∧ 15 ≤ b ∧ 32 ∣ a^4 + b^j`, universal mod-`2j` prime law on `y`
   (`2*j + 1 ≤ y`), AND the **unconditional mod-16 kill `¬ j ∣ a → Even a → j % 16 = 1`**
   (forcing `Odd a` in the unramified branch for all `j % 16 ≠ 1`, including `j = 5, 7, 11, 13`).
2. **`H2` (`i = 4, j ≠ r, 5 ≤ j`, odd prime `r`: `a^4 + b^j ≠ (u * t^(4*j))^r`):**
   Upgrades `Even b → 17 ≤ c ∧ 32 ∣ b^j`, proves `r = 3 → 7 ≤ c` plus exact mod-9/mod-27 locks
   (`3 ∣ b → c % 3 = 1 ∧ (a % 9 = 1 ∨ a % 9 = 8) ∧ 27 ∣ c^3 - a^4`), and upgrades `Even c` to
   `r = 3 → 26 ≤ c` and `5 ≤ r → 15 ≤ b ∧ 32 ∣ a^4 + b^j ∧ (c = 2 → 23 ≤ r)`.
3. **`H3` (`r = 4, i = 3, 5 ≤ j`: `a^3 + b^j ≠ (u * t^(3*j))^4`):**
   Unconditionally eliminates `c ∈ {2, 3, 4, 5, 6}` (**`7 ≤ u * t^(3*j)`**), proves exact
   mod-9/mod-27/mod-81 locks (`3 ∣ b → a % 3 = 1 ∧ (c % 9 = 1 ∨ c % 9 = 8) ∧ 27 ∣ c^4 - a^3`,
   `3 ∣ c → 81 ∣ a^3 + b^j`), and upgrades `Even b` (`32 ∣ b^j ∧ a^3 % 32 = c^4 % 32`) and
   `Even c` (`16 ∣ a^3 + b^j`).
4. **`H4` (`r = 4, 5 ≤ i < j`, so `7 ≤ j`: `a^i + b^j ≠ (u * t^(i*j))^4`):**
   Unconditionally eliminates `c ∈ {2, 3, 4, 5, 6, 7, 8}` (**`9 ≤ u * t^(i*j)`**), proves full
   mod-32/mod-128/mod-81 upgrades (`Even a → 32 ∣ a^i ∧ b % 32 = c^4 % 32`,
   `Even b → 128 ∣ b^j ∧ a % 32 = c^4 % 32`, `Even c → 16 ∣ a^i + b^j`, `3 ∣ c → 81 ∣ a^i + b^j`).
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R2_H2_R1_H3_R1

/-- Equal-exponent `(4, j, j)` (`5 ≤ j` odd prime) branch with full Barlow–Abel cyclotomic descent,
`2*j + 1 ≤ a`, `Even a → 16 ∣ c - b`, `Even b → 17 ≤ c ∧ 32 ∣ b^j`, universal mod-`2j` prime law
on `y`, and unconditional mod-16 kill `¬ j ∣ a → Even a → j % 16 = 1`. -/
def H1 : Prop :=
  ∀ a b u t j x y : ℕ, 0 < a → 0 < b → 0 < u → 0 < t → 0 < x → 0 < y →
    j.Prime → Odd j → 5 ≤ j →
    b < u * t ^ (4 * j) → 2 * j + 1 ≤ a →
    a.Coprime b → a.Coprime (u * t ^ (4 * j)) → b.Coprime (u * t ^ (4 * j)) →
    2 ≤ u * t ^ (4 * j) → (∀ v : ℕ, 1 < v → ¬ v ^ (4 * j) ∣ u) →
    ((Even a ∧ Odd b ∧ Odd (u * t ^ (4 * j))) ∨ (Odd a ∧ Even b ∧ Odd (u * t ^ (4 * j))) ∨
      (Odd a ∧ Odd b ∧ Even (u * t ^ (4 * j)))) →
    (Even a → 16 ∣ u * t ^ (4 * j) - b ∧ b % 16 = (u * t ^ (4 * j)) % 16) →
    (Even b → (u * t ^ (4 * j)) % 16 = 1 ∧ 17 ≤ u * t ^ (4 * j) ∧ 32 ∣ b ^ j) →
    (Even (u * t ^ (4 * j)) → b % 16 = 15 ∧ 15 ≤ b ∧ 32 ∣ a ^ 4 + b ^ j) →
    x.Coprime y → Odd y → ¬ j ∣ y → 2 * j + 1 ≤ y →
    (∀ q : ℕ, q.Prime → q ∣ y → q % (2 * j) = 1) → y % (2 * j) = 1 →
    ((¬ j ∣ a ∧ a = x * y ∧ u * t ^ (4 * j) - b = x ^ 4 ∧
        (∑ k ∈ Finset.range j, (u * t ^ (4 * j)) ^ k * b ^ (j - 1 - k)) = y ^ 4 ∧
        (Even a → j % 16 = 1)) ∨
      (j ∣ a ∧ j * (2 * j + 1) ≤ a ∧ a = j * x * y ∧
        u * t ^ (4 * j) - b = j ^ 3 * x ^ 4 ∧
        (∑ k ∈ Finset.range j, (u * t ^ (4 * j)) ^ k * b ^ (j - 1 - k)) = j * y ^ 4)) →
    a ^ 4 + b ^ j ≠ (u * t ^ (4 * j)) ^ j

/-- Distinct-exponent `(4, j, r)` (`5 ≤ j`, odd prime `r`, `j ≠ r`) branch with `r = 3 → 7 ≤ c`,
exact mod-9/mod-27 locks at `r = 3`, `Even b → 17 ≤ c ∧ 32 ∣ b^j`, and sharp even-`c` bounds
(`r = 3 → 26 ≤ c`, `5 ≤ r → 15 ≤ b ∧ 32 ∣ a^4 + b^j ∧ (c = 2 → 23 ≤ r)`). -/
def H2 : Prop :=
  ∀ a b u t j r : ℕ, 0 < a → 0 < b → 0 < u → 0 < t →
    j.Prime → Odd j → 5 ≤ j → r.Prime → Odd r → j ≠ r →
    a.Coprime b → a.Coprime (u * t ^ (4 * j)) → b.Coprime (u * t ^ (4 * j)) →
    2 ≤ u * t ^ (4 * j) → 2 ≤ max a b → (∀ v : ℕ, 1 < v → ¬ v ^ (4 * j) ∣ u) →
    ((Even a ∧ Odd b ∧ Odd (u * t ^ (4 * j))) ∨ (Odd a ∧ Even b ∧ Odd (u * t ^ (4 * j))) ∨
      (Odd a ∧ Odd b ∧ Even (u * t ^ (4 * j)))) →
    (Even a → b % 8 = (u * t ^ (4 * j)) % 8 ∧ b ^ j % 16 = (u * t ^ (4 * j)) ^ r % 16) →
    (Even b → (u * t ^ (4 * j)) % 16 = 1 ∧ 17 ≤ u * t ^ (4 * j) ∧ 32 ∣ b ^ j) →
    (Even (u * t ^ (4 * j)) → b % 8 = 7 ∧ 7 ≤ b ∧
      (r = 3 → 26 ≤ u * t ^ (4 * j)) ∧
      (5 ≤ r → b % 16 = 15 ∧ 15 ≤ b ∧ 32 ∣ a ^ 4 + b ^ j ∧
        (u * t ^ (4 * j) = 2 → 23 ≤ r))) →
    (r = 3 → 7 ≤ u * t ^ (4 * j) ∧
      (3 ∣ b → (u * t ^ (4 * j)) % 3 = 1 ∧ (a % 9 = 1 ∨ a % 9 = 8) ∧
        27 ∣ (u * t ^ (4 * j)) ^ 3 - a ^ 4) ∧
      (3 ∣ u * t ^ (4 * j) → 27 ∣ a ^ 4 + b ^ j)) →
    a ^ 4 + b ^ j ≠ (u * t ^ (4 * j)) ^ r

/-- Mixed `(3, j, 4)` (`5 ≤ j` odd prime) branch with `7 ≤ u * t^(3*j)`, exact mod-9/mod-27/mod-81
locks (`3 ∣ b → a % 3 = 1 ∧ (c % 9 = 1 ∨ c % 9 = 8)`), and mod-16/mod-32 upgrades. -/
def H3 : Prop :=
  ∀ a b u t j : ℕ, 0 < a → 0 < b → 0 < u → 0 < t →
    j.Prime → Odd j → 5 ≤ j →
    a.Coprime b → a.Coprime (u * t ^ (3 * j)) → b.Coprime (u * t ^ (3 * j)) →
    7 ≤ u * t ^ (3 * j) → 2 ≤ max a b → (∀ v : ℕ, 1 < v → ¬ v ^ (3 * j) ∣ u) →
    ((Even a ∧ Odd b ∧ Odd (u * t ^ (3 * j))) ∨ (Odd a ∧ Even b ∧ Odd (u * t ^ (3 * j))) ∨
      (Odd a ∧ Odd b ∧ Even (u * t ^ (3 * j)))) →
    (Even a → b % 8 = 1) →
    (Even b → a % 16 = 1 ∧ 32 ∣ b ^ j ∧ a ^ 3 % 32 = (u * t ^ (3 * j)) ^ 4 % 32) →
    (Even (u * t ^ (3 * j)) → 8 ∣ a + b ∧ 16 ∣ a ^ 3 + b ^ j) →
    (3 ∣ b → a % 3 = 1 ∧ ((u * t ^ (3 * j)) % 9 = 1 ∨ (u * t ^ (3 * j)) % 9 = 8) ∧
      27 ∣ (u * t ^ (3 * j)) ^ 4 - a ^ 3) →
    (3 ∣ a → 27 ∣ a ^ 3 ∧ b ^ j % 27 = (u * t ^ (3 * j)) ^ 4 % 27) →
    (3 ∣ u * t ^ (3 * j) → 81 ∣ a ^ 3 + b ^ j) →
    a ^ 3 + b ^ j ≠ (u * t ^ (3 * j)) ^ 4

/-- Mixed `(i, j, 4)` (`5 ≤ i < j` odd primes, `7 ≤ j`) branch with `9 ≤ u * t^(i*j)`, full
mod-32/mod-128 upgrades (`Even a → 32 ∣ a^i ∧ b % 32 = c^4 % 32`,
`Even b → 128 ∣ b^j ∧ a % 32 = c^4 % 32`), `Even c → 16 ∣ a^i + b^j`, and `3 ∣ c → 81 ∣ a^i + b^j`. -/
def H4 : Prop :=
  ∀ a b u t i j : ℕ, 0 < a → 0 < b → 0 < u → 0 < t →
    i.Prime → Odd i → 5 ≤ i → j.Prime → Odd j → i < j → 7 ≤ j →
    a.Coprime b → a.Coprime (u * t ^ (i * j)) → b.Coprime (u * t ^ (i * j)) →
    9 ≤ u * t ^ (i * j) → 2 ≤ max a b → (∀ v : ℕ, 1 < v → ¬ v ^ (i * j) ∣ u) →
    ((Even a ∧ Odd b ∧ Odd (u * t ^ (i * j))) ∨ (Odd a ∧ Even b ∧ Odd (u * t ^ (i * j))) ∨
      (Odd a ∧ Odd b ∧ Even (u * t ^ (i * j)))) →
    (Even a → b % 16 = 1 ∧ 32 ∣ a ^ i ∧ b % 32 = (u * t ^ (i * j)) ^ 4 % 32) →
    (Even b → a % 16 = 1 ∧ 128 ∣ b ^ j ∧ a % 32 = (u * t ^ (i * j)) ^ 4 % 32) →
    (Even (u * t ^ (i * j)) → 8 ∣ a + b ∧ 16 ∣ a ^ i + b ^ j) →
    (3 ∣ u * t ^ (i * j) → 81 ∣ a ^ i + b ^ j) →
    a ^ i + b ^ j ≠ (u * t ^ (i * j)) ^ 4

section Helpers

private theorem coprime_mul_eq_pow4 {a b c : ℕ} (hcop : a.Coprime b)
    (hmul : a * b = c ^ 4) : ∃ x y : ℕ, a = x ^ 4 ∧ b = y ^ 4 := by
  obtain ⟨x, hx⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.gcd_eq_one) hmul
  obtain ⟨y, hy⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.symm.gcd_eq_one)
    ((Nat.mul_comm b a).trans hmul)
  exact ⟨x, y, hx, hy⟩

private theorem mod_eq_one_of_prime_dvd_mod_eq_one {m : ℕ} (hm : 2 ≤ m) :
    ∀ v : ℕ, 0 < v → (∀ q : ℕ, q.Prime → q ∣ v → q % m = 1) → v % m = 1 := by
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro hv hpr
    by_cases hv1 : v = 1
    · rw [hv1]; exact Nat.mod_eq_of_lt (by omega)
    · set q := v.minFac
      have hqp : q.Prime := Nat.minFac_prime hv1
      have hqv : q ∣ v := Nat.minFac_dvd v
      obtain ⟨d, hd⟩ := hqv
      have hd_pos : 0 < d := by
        by_contra h0; have : d = 0 := by omega
        rw [this, mul_zero] at hd; omega
      have hd_lt : d < v := by
        have hq2 : 2 ≤ q := hqp.two_le
        nlinarith only [hd, hd_pos, hq2]
      have hq1 : q % m = 1 := hpr q hqp ⟨d, hd⟩
      have hd1 : d % m = 1 :=
        ih d hd_lt hd_pos (fun l hl hld => hpr l hl (dvd_trans hld ⟨q, by rw [hd, mul_comm]⟩))
      rw [hd, Nat.mul_mod, hq1, hd1, mul_one]
      exact Nat.mod_eq_of_lt (by omega)

private theorem lb_of_gt_one_mod {m v : ℕ} (_hm : 2 ≤ m) (hv1 : 1 < v) (hvmod : v % m = 1) :
    m + 1 ≤ v := by
  have hdiv : m * (v / m) + v % m = v := Nat.div_add_mod v m
  rw [hvmod] at hdiv
  have hq : 1 ≤ v / m := by
    by_contra h0
    have hz : v / m = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp h0)
    rw [hz, mul_zero, zero_add] at hdiv
    omega
  nlinarith only [hdiv, hq]

private theorem pow_odd_mod32_of_mod16_one {x n : ℕ} (hx : x % 16 = 1) (hn : Odd n) :
    x ^ n % 32 = x % 32 := by
  have hx2 : (x : ZMod 32) ^ 2 = 1 :=
    (by decide : ∀ a : ZMod 32, a.val % 16 = 1 → a ^ 2 = 1) x (by rw [ZMod.val_natCast]; omega)
  obtain ⟨m, rfl⟩ := hn
  have hZ : (x : ZMod 32) ^ (2 * m + 1) = (x : ZMod 32) := by
    rw [pow_succ, pow_mul, hx2, one_pow, one_mul]
  have hv := congrArg ZMod.val hZ
  rw [← Nat.cast_pow, ZMod.val_natCast, ZMod.val_natCast] at hv
  exact hv

private theorem sub_phi_mul (a b : ℕ) {n : ℕ} (hn : 1 ≤ n) (hba : b ≤ a) :
    (a - b) * (∑ k ∈ Finset.range n, a ^ k * b ^ (n - 1 - k)) = a ^ n - b ^ n := by
  have hZ : ∀ m : ℕ, 1 ≤ m →
      ((a : ℤ) - (b : ℤ)) * (∑ k ∈ Finset.range m, (a : ℤ) ^ k * (b : ℤ) ^ (m - 1 - k)) =
      (a : ℤ) ^ m - (b : ℤ) ^ m := by
    intro m hm
    induction m with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        simp only [Nat.zero_add, Finset.sum_range_one, Nat.sub_self, pow_zero, mul_one, pow_one]
      · have ih' := ih (by omega)
        have hstep : (∑ i ∈ Finset.range (k + 1), (a : ℤ) ^ i * (b : ℤ) ^ (k - i)) =
            (b : ℤ) * (∑ i ∈ Finset.range k, (a : ℤ) ^ i * (b : ℤ) ^ (k - 1 - i)) +
            (a : ℤ) ^ k := by
          rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro i hi
          have hik : i < k := Finset.mem_range.mp hi
          rw [show k - i = (k - 1 - i) + 1 by omega, pow_succ]
          ring
        rw [show k + 1 - 1 = k by omega, hstep]
        linear_combination (b : ℤ) * ih'
  have h1 := hZ n hn
  have hbn : b ^ n ≤ a ^ n := Nat.pow_le_pow_left hba n
  have hcast : (((a - b) * (∑ k ∈ Finset.range n, a ^ k * b ^ (n - 1 - k)) : ℕ) : ℤ) =
      (((a ^ n - b ^ n : ℕ) : ℤ)) := by
    rw [Nat.cast_mul, Nat.cast_sub hba, Nat.cast_sub hbn, Nat.cast_sum]
    simp only [Nat.cast_mul, Nat.cast_pow]
    exact h1
  exact_mod_cast hcast

private theorem sub_phi_odd_of_coprime {a b n : ℕ} (hab : a.Coprime b) (hn : Odd n) :
    Odd (∑ k ∈ Finset.range n, a ^ k * b ^ (n - 1 - k)) := by
  have hstep : ∀ m : ℕ,
      (∑ k ∈ Finset.range (m + 1), a ^ k * b ^ (m - k)) =
      b * (∑ k ∈ Finset.range m, a ^ k * b ^ (m - 1 - k)) + a ^ m := by
    intro m
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    have hkm : k < m := Finset.mem_range.mp hk
    rw [show m - k = (m - 1 - k) + 1 by omega, pow_succ]
    ring
  have hn1 : 1 ≤ n := by obtain ⟨m, rfl⟩ := hn; omega
  have hnot_both : ¬ (a % 2 = 0 ∧ b % 2 = 0) := fun ⟨ha2, hb2⟩ => by
    have h2g : 2 ∣ Nat.gcd a b := Nat.dvd_gcd ⟨a / 2, by omega⟩ ⟨b / 2, by omega⟩
    rw [hab] at h2g; omega
  rw [Nat.odd_iff]
  rcases (by omega : a % 2 = 0 ∨ a % 2 = 1) with ha2 | ha2 <;>
    rcases (by omega : b % 2 = 0 ∨ b % 2 = 1) with hb2 | hb2
  · omega
  · have haux : ∀ m : ℕ, 1 ≤ m → (∑ k ∈ Finset.range m, a ^ k * b ^ (m - 1 - k)) % 2 = 1 := by
      intro m hm
      induction m with
      | zero => omega
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0; simp
        · have hak : a ^ k % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow ⟨a / 2, by omega⟩ hk0)
          have hih := ih (by omega)
          rw [show k + 1 - 1 = k by omega, hstep k, Nat.add_mod, Nat.mul_mod, hb2, hih, hak]
    exact haux n hn1
  · have haux : ∀ m : ℕ, 1 ≤ m → (∑ k ∈ Finset.range m, a ^ k * b ^ (m - 1 - k)) % 2 = 1 := by
      intro m hm
      induction m with
      | zero => omega
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0; simp
        · have hak : a ^ k % 2 = 1 := Nat.odd_iff.mp ((Nat.odd_iff.mpr ha2).pow (n := k))
          rw [show k + 1 - 1 = k by omega, hstep k, Nat.add_mod, Nat.mul_mod, hb2, hak]
          simp
    exact haux n hn1
  · have haux : ∀ m : ℕ, (∑ k ∈ Finset.range m, a ^ k * b ^ (m - 1 - k)) % 2 = m % 2 := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0; simp
        · have hak : a ^ k % 2 = 1 := Nat.odd_iff.mp ((Nat.odd_iff.mpr ha2).pow (n := k))
          rw [show k + 1 - 1 = k by omega, hstep k, Nat.add_mod, Nat.mul_mod, hb2, ih, hak]
          omega
    rw [haux n, Nat.odd_iff.mp hn]

private theorem sub_phi_binom {a b p : ℕ} (hba : b < a) (hp : p.Prime) (hp3 : 3 ≤ p) :
    ∃ T : ℕ,
      (∑ k ∈ Finset.range p, a ^ k * b ^ (p - 1 - k)) = p * b ^ (p - 1) + (a - b) * T ∧
      (p ∣ a - b → p ∣ T) ∧
      (p ∣ (∑ k ∈ Finset.range p, a ^ k * b ^ (p - 1 - k)) ↔ p ∣ a - b) ∧
      0 < T := by
  set d : ℕ := a - b
  set Q : ℕ := ∑ k ∈ Finset.range p, a ^ k * b ^ (p - 1 - k)
  have hd_pos : 0 < d := by dsimp only [d]; omega
  have ha_eq : a = d + b := by dsimp only [d]; omega
  have hbin : a ^ p = ∑ r ∈ Finset.range (p + 1), d ^ r * b ^ (p - r) * p.choose r := by
    rw [ha_eq]; exact add_pow d b p
  have hpeel1 : a ^ p - b ^ p =
      ∑ r ∈ Finset.range p, d ^ (r + 1) * b ^ (p - (r + 1)) * p.choose (r + 1) := by
    rw [hbin, Finset.sum_range_succ', pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right,
      mul_one, Nat.add_sub_cancel]
  have hpeel2 :
      (∑ r ∈ Finset.range p, d ^ (r + 1) * b ^ (p - (r + 1)) * p.choose (r + 1)) =
      (∑ r ∈ Finset.range (p - 1), d ^ (r + 2) * b ^ (p - (r + 2)) * p.choose (r + 2)) +
      d * (p * b ^ (p - 1)) := by
    have hrg : Finset.range p = Finset.range ((p - 1) + 1) := by congr 1; omega
    rw [hrg, Finset.sum_range_succ', pow_one, Nat.choose_one_right]
    ring
  set T : ℕ := ∑ r ∈ Finset.range (p - 1), d ^ r * b ^ (p - (r + 2)) * p.choose (r + 2)
  have htail :
      (∑ r ∈ Finset.range (p - 1), d ^ (r + 2) * b ^ (p - (r + 2)) * p.choose (r + 2)) =
      d * (d * T) := by
    dsimp only [T]
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [show r + 2 = r + 1 + 1 by omega, pow_succ, pow_succ]
    ring
  have hQ_mul : d * Q = a ^ p - b ^ p := sub_phi_mul a b (by omega) (by omega)
  have hQ_eq : Q = p * b ^ (p - 1) + d * T := by
    apply Nat.eq_of_mul_eq_mul_left hd_pos
    rw [hQ_mul, hpeel1, hpeel2, htail]
    ring
  have hT_dvd : p ∣ d → p ∣ T := fun hpd => by
    apply Finset.dvd_sum
    intro r hr
    have hr_lt : r < p - 1 := Finset.mem_range.mp hr
    by_cases hlast : r + 2 < p
    · exact dvd_mul_of_dvd_right (hp.dvd_choose_self (by omega) hlast) _
    · have hr_pos : 1 ≤ r := by omega
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow hpd (by omega)) _) _
  set Smid : ℕ := ∑ r ∈ Finset.range (p - 2), d ^ r * b ^ (p - (r + 2)) * p.choose (r + 2)
  have hSmid_dvd : p ∣ Smid := by
    apply Finset.dvd_sum
    intro r hr
    have hr_lt : r < p - 2 := Finset.mem_range.mp hr
    exact dvd_mul_of_dvd_right (hp.dvd_choose_self (by omega) (by omega)) _
  have hT_peel : T = Smid + d ^ (p - 2) := by
    dsimp only [T, Smid]
    have hrg : Finset.range (p - 1) = Finset.range ((p - 2) + 1) := by congr 1; omega
    rw [hrg, Finset.sum_range_succ, show p - 2 + 2 = p by omega, Nat.sub_self, pow_zero,
      mul_one, Nat.choose_self, mul_one]
  have hT_pos : 0 < T := by
    have hpow : 1 ≤ d ^ (p - 2) := Nat.one_le_pow _ _ hd_pos
    omega
  have hQ_split : Q = (p * b ^ (p - 1) + d * Smid) + d ^ (p - 1) := by
    have hd_pow : d * d ^ (p - 2) = d ^ (p - 1) := by
      rw [mul_comm, ← pow_succ, show p - 2 + 1 = p - 1 by omega]
    rw [hQ_eq, hT_peel, mul_add, hd_pow, add_assoc]
  have hpref_dvd : p ∣ p * b ^ (p - 1) + d * Smid :=
    dvd_add (dvd_mul_right p _) (dvd_mul_of_dvd_right hSmid_dvd d)
  have hQ_iff : p ∣ Q ↔ p ∣ d := by
    constructor
    · intro hpQ
      rw [hQ_split] at hpQ
      exact hp.dvd_of_dvd_pow ((Nat.dvd_add_right hpref_dvd).mp hpQ)
    · intro hpd
      rw [hQ_split]
      exact dvd_add hpref_dvd (dvd_pow hpd (by omega))
  exact ⟨T, hQ_eq, hT_dvd, hQ_iff, hT_pos⟩

private theorem prime_dvd_sub_phi_mod2p {a b p q : ℕ} (hba : b < a) (hp : p.Prime) (hpodd : Odd p)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqa : ¬ q ∣ a) (hqb : ¬ q ∣ b) (hqab : ¬ q ∣ a - b)
    (hd : q ∣ a ^ p - b ^ p) : q % (2 * p) = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have ha0 : (a : ZMod q) ≠ 0 := fun h0 => hqa ((ZMod.natCast_eq_zero_iff a q).mp h0)
  have hb0 : (b : ZMod q) ≠ 0 := fun h0 => hqb ((ZMod.natCast_eq_zero_iff b q).mp h0)
  have hpow_eq : (a : ZMod q) ^ p = (b : ZMod q) ^ p := by
    have h0 := (ZMod.natCast_eq_zero_iff (a ^ p - b ^ p) q).mpr hd
    have hbn : b ^ p ≤ a ^ p := Nat.pow_le_pow_left (by omega) p
    have hnat : (a ^ p - b ^ p) + b ^ p = a ^ p := Nat.sub_add_cancel hbn
    have hc := congrArg (Nat.cast : ℕ → ZMod q) hnat
    rw [Nat.cast_add, h0, zero_add, Nat.cast_pow, Nat.cast_pow] at hc
    exact hc.symm
  set w : ZMod q := (a : ZMod q) / (b : ZMod q)
  have hw0 : w ≠ 0 := div_ne_zero ha0 hb0
  have hw1 : w ≠ 1 := fun h1 => by
    have habZ : (a : ZMod q) = (b : ZMod q) := (div_eq_one_iff_eq hb0).mp h1
    have hnat : (a - b) + b = a := Nat.sub_add_cancel (by omega)
    have hc := congrArg (Nat.cast : ℕ → ZMod q) hnat
    rw [Nat.cast_add, habZ] at hc
    have h0 : ((a - b : ℕ) : ZMod q) = 0 := by linear_combination hc
    exact hqab ((ZMod.natCast_eq_zero_iff (a - b) q).mp h0)
  have hwp : w ^ p = 1 := by
    dsimp only [w]
    rw [div_pow, hpow_eq]
    exact div_self (pow_ne_zero p hb0)
  have hord : orderOf w = p := by
    rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hwp) with h | h
    · exact absurd (orderOf_eq_one_iff.mp h) hw1
    · exact h
  have hp_dvd : p ∣ q - 1 := hord ▸ ZMod.orderOf_dvd_card_sub_one hw0
  have h2_dvd : 2 ∣ q - 1 := by
    obtain ⟨k, hk⟩ := hq.odd_of_ne_two hq2
    exact ⟨k, by omega⟩
  have h2p_dvd : 2 * p ∣ q - 1 :=
    (Nat.coprime_two_left.mpr hpodd).mul_dvd_of_dvd_of_dvd h2_dvd hp_dvd
  obtain ⟨k, hk⟩ := h2p_dvd
  have hq2_le : 2 ≤ q := hq.two_le
  have hp2_le : 2 ≤ p := hp.two_le
  have hq_eq : q = 2 * p * k + 1 := by omega
  rw [hq_eq, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (by omega)

private theorem unram_mod16_kill {b c j y : ℕ} (hbc_lt : b < c) (hjodd : Odd j)
    (hb_odd : Odd b) (hy_odd : Odd y) (h16 : 16 ∣ c - b)
    (hQ : (∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k)) = y ^ 4) : j % 16 = 1 := by
  have hcZ : (c : ZMod 16) = (b : ZMod 16) := by
    have hnat : (c - b) + b = c := Nat.sub_add_cancel hbc_lt.le
    have hcast := congrArg (Nat.cast : ℕ → ZMod 16) hnat
    have h0 : ((c - b : ℕ) : ZMod 16) = 0 := (ZMod.natCast_eq_zero_iff (c - b) 16).mpr h16
    rw [Nat.cast_add, h0, zero_add] at hcast
    exact hcast.symm
  have hQ_Z : (j : ZMod 16) * (b : ZMod 16) ^ (j - 1) = 1 := by
    have hcast := congrArg (Nat.cast : ℕ → ZMod 16) hQ
    rw [Nat.cast_sum, Nat.cast_pow] at hcast
    have hy4 : (y : ZMod 16) ^ 4 = 1 :=
      (by decide : ∀ x : ZMod 16, x.val % 2 = 1 → x ^ 4 = 1) y
        (by rw [ZMod.val_natCast]; have := Nat.odd_iff.mp hy_odd; omega)
    rw [hy4] at hcast
    have hsum : (∑ k ∈ Finset.range j, ((c ^ k * b ^ (j - 1 - k) : ℕ) : ZMod 16)) =
        (j : ZMod 16) * (b : ZMod 16) ^ (j - 1) := by
      calc (∑ k ∈ Finset.range j, ((c ^ k * b ^ (j - 1 - k) : ℕ) : ZMod 16))
          = ∑ k ∈ Finset.range j, (b : ZMod 16) ^ (j - 1) := by
            apply Finset.sum_congr rfl
            intro k hk
            have hkj : k < j := Finset.mem_range.mp hk
            rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, hcZ, ← pow_add,
              show k + (j - 1 - k) = j - 1 by omega]
        _ = (j : ZMod 16) * (b : ZMod 16) ^ (j - 1) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← hsum]
    exact hcast
  have hb4 : (b : ZMod 16) ^ 4 = 1 :=
    (by decide : ∀ x : ZMod 16, x.val % 2 = 1 → x ^ 4 = 1) b
      (by rw [ZMod.val_natCast]; have := Nat.odd_iff.mp hb_odd; omega)
  have hj1_even : (j - 1) % 2 = 0 := by obtain ⟨m, rfl⟩ := hjodd; omega
  have hdiv : j - 1 = 4 * ((j - 1) / 4) + (j - 1) % 4 := (Nat.div_add_mod (j - 1) 4).symm
  rw [hdiv, pow_add, pow_mul, hb4, one_pow, one_mul] at hQ_Z
  rcases (by omega : (j - 1) % 4 = 0 ∨ (j - 1) % 4 = 2) with h0 | h2
  · rw [h0, pow_zero, mul_one] at hQ_Z
    have hv := congrArg ZMod.val hQ_Z
    rw [ZMod.val_natCast] at hv
    exact hv.trans (by decide)
  · exfalso
    rw [h2] at hQ_Z
    have hfail := (by decide : ∀ x y : ZMod 16, y.val % 2 = 1 → x * y ^ 2 = 1 →
        x.val % 4 = 1) j b
      (by rw [ZMod.val_natCast]; have := Nat.odd_iff.mp hb_odd; omega) hQ_Z
    rw [ZMod.val_natCast] at hfail
    obtain ⟨m, rfl⟩ := hjodd
    omega

private theorem mod9_eq_pow3_pow4 {x z : ℕ} (h3x : ¬ 3 ∣ x) (h3z : ¬ 3 ∣ z)
    (h9 : (x : ZMod 9) ^ 4 = (z : ZMod 9) ^ 3) : z % 3 = 1 ∧ (x % 9 = 1 ∨ x % 9 = 8) := by
  have hlock := (by decide : ∀ a c : ZMod 9, a.val % 3 ≠ 0 → c.val % 3 ≠ 0 →
      a ^ 4 = c ^ 3 → c.val % 3 = 1 ∧ (a.val = 1 ∨ a.val = 8)) x z
    (by rw [ZMod.val_natCast]; omega) (by rw [ZMod.val_natCast]; omega) h9
  rw [ZMod.val_natCast, ZMod.val_natCast] at hlock
  exact ⟨by omega, hlock.2⟩

private theorem solve_4jj (h1 : H1) {a b u t j : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (ht : 0 < t)
    (hj : j.Prime) (hjodd : Odd j) (hj5 : 5 ≤ j)
    (hab : a.Coprime b) (hac : a.Coprime (u * t ^ (4 * j))) (hbc : b.Coprime (u * t ^ (4 * j)))
    (hc2 : 2 ≤ u * t ^ (4 * j)) (hu_pf : ∀ v : ℕ, 1 < v → ¬ v ^ (4 * j) ∣ u)
    (hpar : (Even a ∧ Odd b ∧ Odd (u * t ^ (4 * j))) ∨ (Odd a ∧ Even b ∧ Odd (u * t ^ (4 * j))) ∨
      (Odd a ∧ Odd b ∧ Even (u * t ^ (4 * j))))
    (hi4 : (Even a → b % 8 = (u * t ^ (4 * j)) % 8 ∧ b ^ j % 16 = (u * t ^ (4 * j)) ^ j % 16) ∧
      (Even b → (u * t ^ (4 * j)) % 16 = 1) ∧
      (Even (u * t ^ (4 * j)) → b % 8 = 7 ∧ (5 ≤ j → b % 16 = 15)))
    (heq : a ^ 4 + b ^ j = (u * t ^ (4 * j)) ^ j) : False := by
  set c : ℕ := u * t ^ (4 * j)
  have ha4_pos : 0 < a ^ 4 := by positivity
  have hbc_lt : b < c := by
    by_contra hle
    have : c ^ j ≤ b ^ j := Nat.pow_le_pow_left (by omega) j
    omega
  set d : ℕ := c - b
  set Q : ℕ := ∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k)
  have hd_pos : 0 < d := by dsimp only [d]; omega
  have hmul : d * Q = a ^ 4 := by
    have h1a := sub_phi_mul c b (Nat.le_trans (by decide : 1 ≤ 5) hj5) hbc_lt.le
    have hsub : c ^ j - b ^ j = a ^ 4 := by omega
    rw [hsub] at h1a
    exact h1a
  have hQ_odd : Odd Q := sub_phi_odd_of_coprime hbc.symm hjodd
  obtain ⟨T, hQ_eq, hT_dvd, hQ_iff, hT_pos⟩ := sub_phi_binom hbc_lt hj (by omega)
  have hQ_gt_j : j < Q := by
    have hb_ge : 1 ≤ b ^ (j - 1) := Nat.one_le_pow _ _ hb
    have h1j : j ≤ j * b ^ (j - 1) := Nat.le_mul_of_pos_right j hb_ge
    have h2j : 0 < d * T := Nat.mul_pos hd_pos hT_pos
    exact Nat.lt_of_le_of_lt h1j (by dsimp only [Q]; rw [hQ_eq]; exact Nat.lt_add_of_pos_right h2j)
  have hgcd_dvd : ∀ q : ℕ, q.Prime → q ∣ d → q ∣ Q → q = j := by
    intro q hq hqd hqQ
    have hq_j : q ∣ j * b ^ (j - 1) :=
      (Nat.dvd_add_left (dvd_mul_of_dvd_left hqd T)).mp (hQ_eq ▸ hqQ)
    rcases hq.dvd_mul.mp hq_j with hqj | hqb
    · exact ((hj.dvd_iff_eq hq.ne_one).mp hqj).symm
    · have hqb1 : q ∣ b := hq.dvd_of_dvd_pow hqb
      have hqc : q ∣ c := by
        have hsum : d + b = c := Nat.sub_add_cancel hbc_lt.le
        rw [← hsum]; exact dvd_add hqd hqb1
      exact absurd (hbc.gcd_eq_one ▸ Nat.dvd_gcd hqb1 hqc) hq.not_dvd_one
  have hQ_pr : ∀ q : ℕ, q.Prime → q ∣ Q → q ≠ j → q % (2 * j) = 1 := by
    intro q hq hqQ hqj
    have hq2 : q ≠ 2 := fun h2 => by
      subst h2; obtain ⟨k, hk⟩ := hQ_odd; obtain ⟨m, hm⟩ := hqQ; omega
    have hqd_n : ¬ q ∣ d := fun hqd => hqj (hgcd_dvd q hq hqd hqQ)
    have hq_sub : q ∣ c ^ j - b ^ j := by
      rw [← sub_phi_mul c b (by omega) hbc_lt.le]
      exact dvd_mul_of_dvd_right hqQ d
    have hqa : q ∣ a := hq.dvd_of_dvd_pow (hmul ▸ dvd_mul_of_dvd_right hqQ d)
    have hqb_n : ¬ q ∣ b := fun hqb => hq.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd hqa hqb)
    have hqc_n : ¬ q ∣ c := fun hqc => hq.not_dvd_one (hac.gcd_eq_one ▸ Nat.dvd_gcd hqa hqc)
    exact prime_dvd_sub_phi_mod2p hbc_lt hj hjodd hq hq2 hqc_n hqb_n hqd_n hq_sub
  have hev_a_up : Even a → 16 ∣ c - b ∧ b % 16 = c % 16 := fun heva => by
    have h2a : 2 ∣ a := by obtain ⟨k, hk⟩ := heva; exact ⟨k, by omega⟩
    have h16_a4 : 16 ∣ d * Q := by
      rw [hmul]; exact dvd_trans (by decide : 16 ∣ 2 ^ 4) (pow_dvd_pow_of_dvd h2a 4)
    have hcop16 : (16 : ℕ).Coprime Q := by
      simpa only [show (2 : ℕ) ^ 4 = 16 by decide] using (Nat.coprime_two_left.mpr hQ_odd).pow_left 4
    have h16d : 16 ∣ d := hcop16.dvd_of_dvd_mul_right h16_a4
    obtain ⟨k, hk⟩ := h16d
    have hc_eq : c = b + 16 * k := by dsimp only [d] at hk; omega
    exact ⟨⟨k, hk⟩, by omega⟩
  have hev_b_up : Even b → c % 16 = 1 ∧ 17 ≤ c ∧ 32 ∣ b ^ j := fun hevb => by
    have hc16 : c % 16 = 1 := hi4.2.1 hevb
    have h2b : 2 ∣ b := by obtain ⟨k, hk⟩ := hevb; exact ⟨k, by omega⟩
    have h32 : 32 ∣ b ^ j := dvd_trans (pow_dvd_pow 2 hj5) (pow_dvd_pow_of_dvd h2b j)
    exact ⟨hc16, by omega, h32⟩
  have hev_c_up : Even c → b % 16 = 15 ∧ 15 ≤ b ∧ 32 ∣ a ^ 4 + b ^ j := fun hevc => by
    have hb16 : b % 16 = 15 := (hi4.2.2 hevc).2 hj5
    have h2c : 2 ∣ c := by obtain ⟨k, hk⟩ := hevc; exact ⟨k, by omega⟩
    have h32 : 32 ∣ a ^ 4 + b ^ j := by
      rw [heq]; exact dvd_trans (pow_dvd_pow 2 hj5) (pow_dvd_pow_of_dvd h2c j)
    exact ⟨hb16, by omega, h32⟩
  by_cases hja : j ∣ a
  · have hj_dQ : j ∣ d * Q := hmul ▸ dvd_pow hja (by decide)
    have hjd : j ∣ d := by
      rcases hj.dvd_mul.mp hj_dQ with h | h
      · exact h
      · exact hQ_iff.mp h
    have hjQ : j ∣ Q := hQ_iff.mpr hjd
    have hjb_n : ¬ j ∣ b := fun hjb => hj.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd hja hjb)
    have hj2Q_n : ¬ j ^ 2 ∣ Q := fun hj2Q => by
      have hj2_dT : j ^ 2 ∣ d * T := by
        have ⟨a1, ha1⟩ := hjd
        obtain ⟨a2, ha2⟩ := hT_dvd hjd
        exact ⟨a1 * a2, by rw [ha1, ha2]; ring⟩
      have hj2_term : j ^ 2 ∣ j * b ^ (j - 1) := (Nat.dvd_add_left hj2_dT).mp (hQ_eq ▸ hj2Q)
      have hj_b : j ∣ b ^ (j - 1) := by
        obtain ⟨k, hk⟩ := hj2_term
        exact ⟨k, by apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < j); rw [hk]; ring⟩
      exact hjb_n (hj.dvd_of_dvd_pow hj_b)
    obtain ⟨Q1, hQ1⟩ := hjQ
    have hjQ1_n : ¬ j ∣ Q1 := fun h => hj2Q_n (by obtain ⟨k, hk⟩ := h; exact ⟨k, by rw [hQ1, hk]; ring⟩)
    obtain ⟨a1, ha1⟩ := hja
    have ha1_pos : 0 < a1 := by
      by_contra h0; have : a1 = 0 := by omega
      rw [this, mul_zero] at ha1; omega
    have hmul1 : d * Q1 = j ^ 3 * a1 ^ 4 := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < j)
      have h1a : j * (d * Q1) = d * Q := by rw [hQ1]; ring
      have h2a : j * (j ^ 3 * a1 ^ 4) = (j * a1) ^ 4 := by ring
      rw [h1a, h2a, ← ha1, hmul]
    have hj3_cop : (j ^ 3).Coprime Q1 := (hj.coprime_iff_not_dvd.mpr hjQ1_n).pow_left 3
    have hj3_dvd : j ^ 3 ∣ d := hj3_cop.dvd_of_dvd_mul_right ⟨a1 ^ 4, hmul1⟩
    obtain ⟨d1, hd1⟩ := hj3_dvd
    have hmul2 : d1 * Q1 = a1 ^ 4 := by
      apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < j ^ 3)
      have h1a : j ^ 3 * (d1 * Q1) = d * Q1 := by rw [hd1]; ring
      rw [h1a, hmul1]
    have hcop2 : d1.Coprime Q1 := by
      refine Nat.coprime_of_dvd fun q hq hqd1 hqQ1 => ?_
      have hqd : q ∣ d := dvd_trans hqd1 ⟨j ^ 3, by rw [hd1, mul_comm]⟩
      have hqQ : q ∣ Q := dvd_trans hqQ1 ⟨j, by rw [hQ1, mul_comm]⟩
      exact hjQ1_n ((hgcd_dvd q hq hqd hqQ) ▸ hqQ1)
    obtain ⟨x, y, hx, hy⟩ := coprime_mul_eq_pow4 hcop2 hmul2
    have hxy_pow : (x * y) ^ 4 = a1 ^ 4 := by rw [mul_pow, ← hx, ← hy, hmul2]
    have hxy_eq : x * y = a1 := Nat.pow_left_injective (by decide : 4 ≠ 0) hxy_pow
    have hx_pos : 0 < x := by
      by_contra h0; have : x = 0 := by omega
      rw [this, zero_mul] at hxy_eq; omega
    have hy_pos : 0 < y := by
      by_contra h0; have : y = 0 := by omega
      rw [this, mul_zero] at hxy_eq; omega
    have hcop_xy : x.Coprime y := by
      refine Nat.coprime_of_dvd fun q hq hqx hqy => ?_
      exact hq.not_dvd_one (hcop2.gcd_eq_one ▸
        Nat.dvd_gcd (hx ▸ dvd_pow hqx (by decide)) (hy ▸ dvd_pow hqy (by decide)))
    have hy_odd : Odd y := by
      by_contra hne
      have h2y : 2 ∣ y := ⟨y / 2, by rw [Nat.odd_iff] at hne; omega⟩
      have h2Q : 2 ∣ Q := by rw [hQ1, hy]; exact dvd_mul_of_dvd_right (dvd_pow h2y (by decide)) j
      obtain ⟨k, hk⟩ := hQ_odd; obtain ⟨m, hm⟩ := h2Q; omega
    have hjy_n : ¬ j ∣ y := fun hjy => hjQ1_n (hy ▸ dvd_pow hjy (by decide))
    have hy_pr : ∀ q : ℕ, q.Prime → q ∣ y → q % (2 * j) = 1 := fun q hq hqy => by
      have hqQ : q ∣ Q := by rw [hQ1, hy]; exact dvd_mul_of_dvd_right (dvd_pow hqy (by decide)) j
      have hqj : q ≠ j := fun h => hjy_n (h ▸ hqy)
      exact hQ_pr q hq hqQ hqj
    have hy_mod : y % (2 * j) = 1 := mod_eq_one_of_prime_dvd_mod_eq_one (by omega) y hy_pos hy_pr
    have hy_gt1 : 1 < y := by
      by_contra hle
      have hy1 : y = 1 := by omega
      rw [hy1, one_pow] at hy
      rw [hy, mul_one] at hQ1
      omega
    have hy_lb : 2 * j + 1 ≤ y := lb_of_gt_one_mod (by omega) hy_gt1 hy_mod
    have ha_eq : a = j * x * y := by rw [ha1, ← hxy_eq]; ring
    have ha_ram_lb : j * (2 * j + 1) ≤ a := by
      have h1a : j * (2 * j + 1) ≤ j * y := Nat.mul_le_mul_left j hy_lb
      have h2a : j * y ≤ j * y * x := Nat.le_mul_of_pos_right _ hx_pos
      have h3a : j * y * x = a := by rw [ha_eq]; ring
      omega
    have ha_lb : 2 * j + 1 ≤ a := by
      have : 2 * j + 1 ≤ j * (2 * j + 1) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hd_eq : c - b = j ^ 3 * x ^ 4 := by dsimp only [d] at hd1; rw [hd1, hx]
    have hQ_ram : Q = j * y ^ 4 := by rw [hQ1, hy]
    exact h1 a b u t j x y ha hb hu ht hx_pos hy_pos hj hjodd hj5 hbc_lt ha_lb
      hab hac hbc hc2 hu_pf hpar hev_a_up hev_b_up hev_c_up hcop_xy hy_odd hjy_n hy_lb
      hy_pr hy_mod (Or.inr ⟨⟨a1, ha1⟩, ha_ram_lb, ha_eq, hd_eq, hQ_ram⟩) heq
  · have hjd_n : ¬ j ∣ d := fun hjd =>
      hja (hj.dvd_of_dvd_pow (hmul ▸ dvd_mul_of_dvd_left hjd Q))
    have hcop0 : d.Coprime Q := by
      refine Nat.coprime_of_dvd fun q hq hqd hqQ => ?_
      exact hjd_n ((hgcd_dvd q hq hqd hqQ) ▸ hqd)
    obtain ⟨x, y, hx, hy⟩ := coprime_mul_eq_pow4 hcop0 hmul
    have hxy_pow : (x * y) ^ 4 = a ^ 4 := by rw [mul_pow, ← hx, ← hy, hmul]
    have hxy_eq : x * y = a := Nat.pow_left_injective (by decide : 4 ≠ 0) hxy_pow
    have hx_pos : 0 < x := by
      by_contra h0; have : x = 0 := by omega
      rw [this, zero_mul] at hxy_eq; omega
    have hy_pos : 0 < y := by
      by_contra h0; have : y = 0 := by omega
      rw [this, mul_zero] at hxy_eq; omega
    have hcop_xy : x.Coprime y := by
      refine Nat.coprime_of_dvd fun q hq hqx hqy => ?_
      exact hq.not_dvd_one (hcop0.gcd_eq_one ▸
        Nat.dvd_gcd (hx ▸ dvd_pow hqx (by decide)) (hy ▸ dvd_pow hqy (by decide)))
    have hy_odd : Odd y := by
      by_contra hne
      have h2y : 2 ∣ y := ⟨y / 2, by rw [Nat.odd_iff] at hne; omega⟩
      have h2Q : 2 ∣ Q := hy ▸ dvd_pow h2y (by decide)
      obtain ⟨k, hk⟩ := hQ_odd; obtain ⟨m, hm⟩ := h2Q; omega
    have hjy_n : ¬ j ∣ y := fun hjy => hja (hxy_eq ▸ dvd_mul_of_dvd_right hjy x)
    have hy_pr : ∀ q : ℕ, q.Prime → q ∣ y → q % (2 * j) = 1 := fun q hq hqy => by
      have hqQ : q ∣ Q := hy ▸ dvd_pow hqy (by decide)
      have hqj : q ≠ j := fun h => hjy_n (h ▸ hqy)
      exact hQ_pr q hq hqQ hqj
    have hy_mod : y % (2 * j) = 1 := mod_eq_one_of_prime_dvd_mod_eq_one (by omega) y hy_pos hy_pr
    have hy_gt1 : 1 < y := by
      by_contra hle
      have hy1 : y = 1 := by omega
      rw [hy1, one_pow] at hy
      omega
    have hy_lb : 2 * j + 1 ≤ y := lb_of_gt_one_mod (by omega) hy_gt1 hy_mod
    have ha_lb : 2 * j + 1 ≤ a := by nlinarith only [hxy_eq, hx_pos, hy_lb]
    have hmod16_kill : Even a → j % 16 = 1 := fun heva => by
      have hb_odd : Odd b := by
        rcases hpar with ⟨_, hbo, _⟩ | ⟨hao, _, _⟩ | ⟨hao, _, _⟩
        · exact hbo
        · obtain ⟨k, hk⟩ := heva; obtain ⟨m, hm⟩ := hao; omega
        · obtain ⟨k, hk⟩ := heva; obtain ⟨m, hm⟩ := hao; omega
      exact unram_mod16_kill hbc_lt hjodd hb_odd hy_odd (hev_a_up heva).1 hy
    exact h1 a b u t j x y ha hb hu ht hx_pos hy_pos hj hjodd hj5 hbc_lt ha_lb
      hab hac hbc hc2 hu_pf hpar hev_a_up hev_b_up hev_c_up hcop_xy hy_odd hjy_n hy_lb
      hy_pr hy_mod (Or.inl ⟨hja, hxy_eq.symm, hx, hy, hmod16_kill⟩) heq

private theorem solve_4jr_ne (h2 : H2) {a b u t j r : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (ht : 0 < t)
    (hj : j.Prime) (hjodd : Odd j) (hj5 : 5 ≤ j) (hr : r.Prime) (hrodd : Odd r) (hne : j ≠ r)
    (hab : a.Coprime b) (hac : a.Coprime (u * t ^ (4 * j))) (hbc : b.Coprime (u * t ^ (4 * j)))
    (hc2 : 2 ≤ u * t ^ (4 * j)) (hmax : 2 ≤ max a b) (hu_pf : ∀ v : ℕ, 1 < v → ¬ v ^ (4 * j) ∣ u)
    (hpar : (Even a ∧ Odd b ∧ Odd (u * t ^ (4 * j))) ∨ (Odd a ∧ Even b ∧ Odd (u * t ^ (4 * j))) ∨
      (Odd a ∧ Odd b ∧ Even (u * t ^ (4 * j))))
    (hi4 : (Even a → b % 8 = (u * t ^ (4 * j)) % 8 ∧ b ^ j % 16 = (u * t ^ (4 * j)) ^ r % 16) ∧
      (Even b → (u * t ^ (4 * j)) % 16 = 1) ∧
      (Even (u * t ^ (4 * j)) → b % 8 = 7 ∧ (5 ≤ r → b % 16 = 15)))
    (heq : a ^ 4 + b ^ j = (u * t ^ (4 * j)) ^ r) : False := by
  set c : ℕ := u * t ^ (4 * j)
  have hev_b_up : Even b → c % 16 = 1 ∧ 17 ≤ c ∧ 32 ∣ b ^ j := fun hevb => by
    have hc16 : c % 16 = 1 := hi4.2.1 hevb
    have h2b : 2 ∣ b := by obtain ⟨k, hk⟩ := hevb; exact ⟨k, by omega⟩
    have h32 : 32 ∣ b ^ j := dvd_trans (pow_dvd_pow 2 hj5) (pow_dvd_pow_of_dvd h2b j)
    exact ⟨hc16, by omega, h32⟩
  have hev_c_up : Even c → b % 8 = 7 ∧ 7 ≤ b ∧ (r = 3 → 26 ≤ c) ∧
      (5 ≤ r → b % 16 = 15 ∧ 15 ≤ b ∧ 32 ∣ a ^ 4 + b ^ j ∧ (c = 2 → 23 ≤ r)) := fun hevc => by
    have hb8 : b % 8 = 7 := (hi4.2.2 hevc).1
    have hb7 : 7 ≤ b := by omega
    have hr3_c : r = 3 → 26 ≤ c := fun hr3 => by
      rw [hr3] at heq
      by_contra hlt
      have hc_pow : c ^ 3 ≤ 25 ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have hb_pow1 : 7 ^ 5 ≤ 7 ^ j := Nat.pow_le_pow_right (by decide) hj5
      have hb_pow2 : 7 ^ j ≤ b ^ j := Nat.pow_le_pow_left hb7 j
      omega
    have hr5_c : 5 ≤ r → b % 16 = 15 ∧ 15 ≤ b ∧ 32 ∣ a ^ 4 + b ^ j ∧ (c = 2 → 23 ≤ r) := fun hr5 => by
      have hb16 : b % 16 = 15 := (hi4.2.2 hevc).2 hr5
      have hb15 : 15 ≤ b := by omega
      have h2c : 2 ∣ c := by obtain ⟨k, hk⟩ := hevc; exact ⟨k, by omega⟩
      have h32 : 32 ∣ a ^ 4 + b ^ j := by
        rw [heq]; exact dvd_trans (pow_dvd_pow 2 hr5) (pow_dvd_pow_of_dvd h2c r)
      have hc2_r : c = 2 → 23 ≤ r := fun hc2eq => by
        rw [hc2eq] at heq
        have hb_pow1 : 15 ^ 5 ≤ 15 ^ j := Nat.pow_le_pow_right (by decide) hj5
        have hb_pow2 : 15 ^ j ≤ b ^ j := Nat.pow_le_pow_left hb15 j
        by_contra hlt
        have hr_le19 : r ≤ 19 := by
          obtain ⟨k, hk⟩ := hrodd
          by_contra hgt
          have : r = 21 := by omega
          rw [this] at hr
          exact absurd hr (by decide)
        have h2r : 2 ^ r ≤ 2 ^ 19 := Nat.pow_le_pow_right (by decide) hr_le19
        omega
      exact ⟨hb16, hb15, h32, hc2_r⟩
    exact ⟨hb8, hb7, hr3_c, hr5_c⟩
  have hr3_locks : r = 3 → 7 ≤ c ∧
      (3 ∣ b → c % 3 = 1 ∧ (a % 9 = 1 ∨ a % 9 = 8) ∧ 27 ∣ c ^ 3 - a ^ 4) ∧
      (3 ∣ c → 27 ∣ a ^ 4 + b ^ j) := fun hr3 => by
    have heq3 : a ^ 4 + b ^ j = c ^ 3 := by rw [← hr3]; exact heq
    have hc7 : 7 ≤ c := by
      by_contra hlt
      rcases (by omega : c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6) with hc | hc | hc | hc | hc
      · have := (hev_c_up ⟨1, by omega⟩).2.2.1 hr3; omega
      · rw [hc] at heq3
        have hb1 : b = 1 := by
          by_contra hne1
          have hb2 : 2 ≤ b := by omega
          have h1a : 2 ^ 5 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj5
          have h2a : 2 ^ j ≤ b ^ j := Nat.pow_le_pow_left hb2 j
          omega
        rw [hb1, one_pow] at heq3
        have ha_lt : a < 3 := by
          by_contra h; have : 3 ^ 4 ≤ a ^ 4 := Nat.pow_le_pow_left (by omega) 4; omega
        have : a = 1 ∨ a = 2 := by omega
        rcases this with rfl | rfl <;> omega
      · have := (hev_c_up ⟨2, by omega⟩).2.2.1 hr3; omega
      · rw [hc] at heq3
        have hb_le2 : b ≤ 2 := by
          by_contra hgt
          have h1a : 3 ^ 5 ≤ 3 ^ j := Nat.pow_le_pow_right (by decide) hj5
          have h2a : 3 ^ j ≤ b ^ j := Nat.pow_le_pow_left (by omega) j
          omega
        rcases (by omega : b = 1 ∨ b = 2) with hb1 | hb2
        · rw [hb1, one_pow] at heq3
          have ha_lt : a < 4 := by
            by_contra h; have : 4 ^ 4 ≤ a ^ 4 := Nat.pow_le_pow_left (by omega) 4; omega
          rcases (by omega : a = 1 ∨ a = 2 ∨ a = 3) with rfl | rfl | rfl <;> omega
        · rw [hb2] at heq3
          have hj5_eq : j = 5 := by
            by_contra hne5
            have hj7 : 7 ≤ j := by obtain ⟨k, hk⟩ := hjodd; omega
            have : 2 ^ 7 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj7
            omega
          rw [hj5_eq] at heq3
          have ha_lt : a < 4 := by
            by_contra h; have : 4 ^ 4 ≤ a ^ 4 := Nat.pow_le_pow_left (by omega) 4; omega
          rcases (by omega : a = 1 ∨ a = 2 ∨ a = 3) with rfl | rfl | rfl <;> omega
      · have := (hev_c_up ⟨3, by omega⟩).2.2.1 hr3; omega
    have h3b_lock : 3 ∣ b → c % 3 = 1 ∧ (a % 9 = 1 ∨ a % 9 = 8) ∧ 27 ∣ c ^ 3 - a ^ 4 := fun h3b => by
      have h27b : 27 ∣ b ^ j := dvd_trans (pow_dvd_pow 3 (by omega : 3 ≤ j)) (pow_dvd_pow_of_dvd h3b j)
      have h27sub : 27 ∣ c ^ 3 - a ^ 4 := by
        have hsub : c ^ 3 - a ^ 4 = b ^ j := by omega
        rw [hsub]; exact h27b
      have h3na : ¬ 3 ∣ a := fun h => Nat.prime_three.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd h h3b)
      have h3nc : ¬ 3 ∣ c := fun h => Nat.prime_three.not_dvd_one (hbc.gcd_eq_one ▸ Nat.dvd_gcd h3b h)
      have hZ : (a : ZMod 9) ^ 4 = (c : ZMod 9) ^ 3 := by
        have hZ0 := congrArg (Nat.cast : ℕ → ZMod 9) heq3
        have hb9 : ((b ^ j : ℕ) : ZMod 9) = 0 :=
          (ZMod.natCast_eq_zero_iff (b ^ j) 9).mpr (dvd_trans (by decide : 9 ∣ 27) h27b)
        rw [Nat.cast_add, hb9, add_zero, Nat.cast_pow, Nat.cast_pow] at hZ0
        exact hZ0
      obtain ⟨hc3, ha9⟩ := mod9_eq_pow3_pow4 h3na h3nc hZ
      exact ⟨hc3, ha9, h27sub⟩
    have h3c_lock : 3 ∣ c → 27 ∣ a ^ 4 + b ^ j := fun h3c => by
      rw [heq3]; exact dvd_trans (by decide : 27 ∣ 3 ^ 3) (pow_dvd_pow_of_dvd h3c 3)
    exact ⟨hc7, h3b_lock, h3c_lock⟩
  exact h2 a b u t j r ha hb hu ht hj hjodd hj5 hr hrodd hne hab hac hbc hc2 hmax hu_pf hpar
    hi4.1 hev_b_up hev_c_up hr3_locks heq

private theorem solve_3j4 (h3 : H3) {a b u t j : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (ht : 0 < t)
    (hj : j.Prime) (hjodd : Odd j) (hj5 : 5 ≤ j)
    (hab : a.Coprime b) (hac : a.Coprime (u * t ^ (3 * j))) (hbc : b.Coprime (u * t ^ (3 * j)))
    (hc2 : 2 ≤ u * t ^ (3 * j)) (hmax : 2 ≤ max a b) (hu_pf : ∀ v : ℕ, 1 < v → ¬ v ^ (3 * j) ∣ u)
    (hpar : (Even a ∧ Odd b ∧ Odd (u * t ^ (3 * j))) ∨ (Odd a ∧ Even b ∧ Odd (u * t ^ (3 * j))) ∨
      (Odd a ∧ Odd b ∧ Even (u * t ^ (3 * j))))
    (hr4 : (Even a → b % 8 = 1 ∧ (5 ≤ 3 → b % 16 = 1)) ∧ (Even b → a % 16 = 1) ∧
      (Even (u * t ^ (3 * j)) → 8 ∣ a + b))
    (heq : a ^ 3 + b ^ j = (u * t ^ (3 * j)) ^ 4) : False := by
  set c : ℕ := u * t ^ (3 * j)
  have hc7 : 7 ≤ c := by
    by_contra hlt
    by_cases hc6 : c = 6
    · have h2c : Even c := ⟨3, by omega⟩
      have hb_odd : Odd b := by
        rcases hpar with ⟨_, _, hco⟩ | ⟨_, _, hco⟩ | ⟨_, hbo, _⟩
        · obtain ⟨k, hk⟩ := h2c; obtain ⟨m, hm⟩ := hco; omega
        · obtain ⟨k, hk⟩ := h2c; obtain ⟨m, hm⟩ := hco; omega
        · exact hbo
      have h3nb : ¬ 3 ∣ b := fun h3b =>
        Nat.prime_three.not_dvd_one (hbc.gcd_eq_one ▸ Nat.dvd_gcd h3b ⟨2, by omega⟩)
      rw [hc6] at heq
      have hb1 : b = 1 := by
        by_contra hne1
        have hb5 : 5 ≤ b := by obtain ⟨k, hk⟩ := hb_odd; omega
        have h1a : 5 ^ 5 ≤ 5 ^ j := Nat.pow_le_pow_right (by decide) hj5
        have h2a : 5 ^ j ≤ b ^ j := Nat.pow_le_pow_left hb5 j
        omega
      rw [hb1, one_pow] at heq
      have ha_le10 : a ≤ 10 := by
        by_contra hgt; have : 11 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3; omega
      have ha_pow : a ^ 3 ≤ 10 ^ 3 := Nat.pow_le_pow_left ha_le10 3
      omega
    · have hc_le5 : c ≤ 5 := by omega
      have hc4_le : c ^ 4 ≤ 625 := by
        have : c ^ 4 ≤ 5 ^ 4 := Nat.pow_le_pow_left hc_le5 4
        omega
      have ha_lt : a < 9 := by
        by_contra h; have : 9 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3; omega
      have hb_lt : b < 4 := by
        by_contra h
        have h1a : 4 ^ 5 ≤ 4 ^ j := Nat.pow_le_pow_right (by decide) hj5
        have h2a : 4 ^ j ≤ b ^ j := Nat.pow_le_pow_left (by omega) j
        omega
      have hc4_mem : c ^ 4 = 16 ∨ c ^ 4 = 81 ∨ c ^ 4 = 256 ∨ c ^ 4 = 625 := by
        rcases (by omega : c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5) with h | h | h | h <;> rw [h] <;> decide
      by_cases hb1 : b = 1
      · rw [hb1, one_pow] at heq
        have hdec := (by decide : ∀ x : Fin 9, 1 ≤ x.1 →
            x.1 ^ 3 + 1 ≠ 16 ∧ x.1 ^ 3 + 1 ≠ 81 ∧ x.1 ^ 3 + 1 ≠ 256 ∧ x.1 ^ 3 + 1 ≠ 625)
          ⟨a, ha_lt⟩ ha
        dsimp only at hdec
        rcases hc4_mem with h | h | h | h <;> omega
      · have hb2 : 2 ≤ b := by omega
        have hj_lt : j < 10 := by
          by_contra h
          have h1a : 2 ^ 10 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
          have h2a : 2 ^ j ≤ b ^ j := Nat.pow_le_pow_left hb2 j
          omega
        have hdec := (by decide : ∀ x : Fin 9, ∀ y : Fin 4, ∀ e : Fin 10,
            1 ≤ x.1 → 1 ≤ y.1 → 5 ≤ e.1 →
            x.1 ^ 3 + y.1 ^ e.1 ≠ 16 ∧ x.1 ^ 3 + y.1 ^ e.1 ≠ 81 ∧
            x.1 ^ 3 + y.1 ^ e.1 ≠ 256 ∧ x.1 ^ 3 + y.1 ^ e.1 ≠ 625)
          ⟨a, ha_lt⟩ ⟨b, hb_lt⟩ ⟨j, hj_lt⟩ ha hb hj5
        dsimp only at hdec
        rcases hc4_mem with h | h | h | h <;> omega
  have hev_b_up : Even b → a % 16 = 1 ∧ 32 ∣ b ^ j ∧ a ^ 3 % 32 = c ^ 4 % 32 := fun hevb => by
    have ha16 : a % 16 = 1 := hr4.2.1 hevb
    have h2b : 2 ∣ b := by obtain ⟨k, hk⟩ := hevb; exact ⟨k, by omega⟩
    have h32 : 32 ∣ b ^ j := dvd_trans (pow_dvd_pow 2 hj5) (pow_dvd_pow_of_dvd h2b j)
    have hmod32 : a ^ 3 % 32 = c ^ 4 % 32 := by
      have h := congrArg (· % 32) heq
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h32, add_zero, Nat.mod_mod] at h
      exact h
    exact ⟨ha16, h32, hmod32⟩
  have hev_c_up : Even c → 8 ∣ a + b ∧ 16 ∣ a ^ 3 + b ^ j := fun hevc => by
    have h2c : 2 ∣ c := by obtain ⟨k, hk⟩ := hevc; exact ⟨k, by omega⟩
    have h16 : 16 ∣ a ^ 3 + b ^ j := by
      rw [heq]; exact dvd_trans (by decide : 16 ∣ 2 ^ 4) (pow_dvd_pow_of_dvd h2c 4)
    exact ⟨hr4.2.2 hevc, h16⟩
  have h3b_lock : 3 ∣ b → a % 3 = 1 ∧ (c % 9 = 1 ∨ c % 9 = 8) ∧ 27 ∣ c ^ 4 - a ^ 3 := fun h3b => by
    have h27b : 27 ∣ b ^ j := dvd_trans (pow_dvd_pow 3 (by omega : 3 ≤ j)) (pow_dvd_pow_of_dvd h3b j)
    have h27sub : 27 ∣ c ^ 4 - a ^ 3 := by
      have hsub : c ^ 4 - a ^ 3 = b ^ j := by omega
      rw [hsub]; exact h27b
    have h3na : ¬ 3 ∣ a := fun h => Nat.prime_three.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd h h3b)
    have h3nc : ¬ 3 ∣ c := fun h => Nat.prime_three.not_dvd_one (hbc.gcd_eq_one ▸ Nat.dvd_gcd h3b h)
    have hZ : (c : ZMod 9) ^ 4 = (a : ZMod 9) ^ 3 := by
      have hZ0 := congrArg (Nat.cast : ℕ → ZMod 9) heq
      have hb9 : ((b ^ j : ℕ) : ZMod 9) = 0 :=
        (ZMod.natCast_eq_zero_iff (b ^ j) 9).mpr (dvd_trans (by decide : 9 ∣ 27) h27b)
      rw [Nat.cast_add, hb9, add_zero, Nat.cast_pow, Nat.cast_pow] at hZ0
      exact hZ0.symm
    obtain ⟨ha3, hc9⟩ := mod9_eq_pow3_pow4 h3nc h3na hZ
    exact ⟨ha3, hc9, h27sub⟩
  have h3a_lock : 3 ∣ a → 27 ∣ a ^ 3 ∧ b ^ j % 27 = c ^ 4 % 27 := fun h3a => by
    have h27 : 27 ∣ a ^ 3 := dvd_trans (by decide : 27 ∣ 3 ^ 3) (pow_dvd_pow_of_dvd h3a 3)
    have hmod : b ^ j % 27 = c ^ 4 % 27 := by
      have h := congrArg (· % 27) heq
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h27, zero_add, Nat.mod_mod] at h
      exact h
    exact ⟨h27, hmod⟩
  have h3c_lock : 3 ∣ c → 81 ∣ a ^ 3 + b ^ j := fun h3c => by
    rw [heq]; exact dvd_trans (by decide : 81 ∣ 3 ^ 4) (pow_dvd_pow_of_dvd h3c 4)
  exact h3 a b u t j ha hb hu ht hj hjodd hj5 hab hac hbc hc7 hmax hu_pf hpar
    (fun h => (hr4.1 h).1) hev_b_up hev_c_up h3b_lock h3a_lock h3c_lock heq

private theorem pow_not_80_624_2400 {a e : ℕ} (ha2 : 2 ≤ a) (he5 : 5 ≤ e)
    (hmem : a ^ e = 80 ∨ a ^ e = 624 ∨ a ^ e = 2400) : False := by
  have ha_lt : a < 5 := by
    by_contra h
    have h1a : 5 ^ 5 ≤ 5 ^ e := Nat.pow_le_pow_right (by decide) he5
    have h2a : 5 ^ e ≤ a ^ e := Nat.pow_le_pow_left (by omega) e
    omega
  have he_lt : e < 12 := by
    by_contra h
    have h1a : 2 ^ 12 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h2a : 2 ^ e ≤ a ^ e := Nat.pow_le_pow_left ha2 e
    omega
  have hdec := (by decide : ∀ x : Fin 5, ∀ n : Fin 12, 2 ≤ x.1 → 5 ≤ n.1 →
      x.1 ^ n.1 ≠ 80 ∧ x.1 ^ n.1 ≠ 624 ∧ x.1 ^ n.1 ≠ 2400) ⟨a, ha_lt⟩ ⟨e, he_lt⟩ ha2 he5
  dsimp only at hdec
  rcases hmem with h | h | h <;> omega

private theorem solve_ij4 (h4 : H4) {a b u t i j : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (ht : 0 < t)
    (hi : i.Prime) (hiodd : Odd i) (hi5 : 5 ≤ i)
    (hj : j.Prime) (hjodd : Odd j) (hij : i < j) (hj7 : 7 ≤ j)
    (hab : a.Coprime b) (hac : a.Coprime (u * t ^ (i * j))) (hbc : b.Coprime (u * t ^ (i * j)))
    (hc2 : 2 ≤ u * t ^ (i * j)) (hmax : 2 ≤ max a b) (hu_pf : ∀ v : ℕ, 1 < v → ¬ v ^ (i * j) ∣ u)
    (hpar : (Even a ∧ Odd b ∧ Odd (u * t ^ (i * j))) ∨ (Odd a ∧ Even b ∧ Odd (u * t ^ (i * j))) ∨
      (Odd a ∧ Odd b ∧ Even (u * t ^ (i * j))))
    (hr4 : (Even a → b % 8 = 1 ∧ (5 ≤ i → b % 16 = 1)) ∧ (Even b → a % 16 = 1) ∧
      (Even (u * t ^ (i * j)) → 8 ∣ a + b))
    (heq : a ^ i + b ^ j = (u * t ^ (i * j)) ^ 4) : False := by
  set c : ℕ := u * t ^ (i * j)
  have hc9 : 9 ≤ c := by
    by_contra hlt
    have hc4_le : c ^ 4 ≤ 4096 := by
      have : c ^ 4 ≤ 8 ^ 4 := Nat.pow_le_pow_left (by omega) 4
      omega
    rcases hpar with ⟨heva, _, hco⟩ | ⟨_, hevb, hco⟩ | ⟨hao, hbo, hevc⟩
    · have hb16 : b % 16 = 1 := (hr4.1 heva).2 hi5
      have hb1 : b = 1 := by
        by_contra hne1
        have hb17 : 17 ≤ b := by omega
        have h1a : 17 ^ 7 ≤ 17 ^ j := Nat.pow_le_pow_right (by decide) hj7
        have h2a : 17 ^ j ≤ b ^ j := Nat.pow_le_pow_left hb17 j
        omega
      have ha2 : 2 ≤ a := by obtain ⟨k, hk⟩ := heva; omega
      rw [hb1, one_pow] at heq
      have hmem : a ^ i = 80 ∨ a ^ i = 624 ∨ a ^ i = 2400 := by
        have hc_odd : c % 2 = 1 := Nat.odd_iff.mp hco
        rcases (by omega : c = 3 ∨ c = 5 ∨ c = 7) with h | h | h <;> rw [h] at heq <;> omega
      exact pow_not_80_624_2400 ha2 hi5 hmem
    · have ha16 : a % 16 = 1 := hr4.2.1 hevb
      have ha1 : a = 1 := by
        by_contra hne1
        have ha17 : 17 ≤ a := by omega
        have h1a : 17 ^ 5 ≤ 17 ^ i := Nat.pow_le_pow_right (by decide) hi5
        have h2a : 17 ^ i ≤ a ^ i := Nat.pow_le_pow_left ha17 i
        omega
      have hb2 : 2 ≤ b := by obtain ⟨k, hk⟩ := hevb; omega
      rw [ha1, one_pow] at heq
      have hmem : b ^ j = 80 ∨ b ^ j = 624 ∨ b ^ j = 2400 := by
        have hc_odd : c % 2 = 1 := Nat.odd_iff.mp hco
        rcases (by omega : c = 3 ∨ c = 5 ∨ c = 7) with h | h | h <;> rw [h] at heq <;> omega
      exact pow_not_80_624_2400 hb2 (by omega) hmem
    · have h8 : 8 ∣ a + b := hr4.2.2 hevc
      have hb_odd : b % 2 = 1 := Nat.odd_iff.mp hbo
      have ha_odd : a % 2 = 1 := Nat.odd_iff.mp hao
      have hb_le3 : b ≤ 3 := by
        by_contra hgt
        have hb5 : 5 ≤ b := by omega
        have h1a : 5 ^ 7 ≤ 5 ^ j := Nat.pow_le_pow_right (by decide) hj7
        have h2a : 5 ^ j ≤ b ^ j := Nat.pow_le_pow_left hb5 j
        omega
      rcases (by omega : b = 1 ∨ b = 3) with hb1 | hb3
      · have ha7 : 7 ≤ a := by obtain ⟨k, hk⟩ := h8; omega
        have h1a : 7 ^ 5 ≤ 7 ^ i := Nat.pow_le_pow_right (by decide) hi5
        have h2a : 7 ^ i ≤ a ^ i := Nat.pow_le_pow_left ha7 i
        omega
      · have ha5 : 5 ≤ a := by obtain ⟨k, hk⟩ := h8; omega
        have h1a : 5 ^ 5 ≤ 5 ^ i := Nat.pow_le_pow_right (by decide) hi5
        have h2a : 5 ^ i ≤ a ^ i := Nat.pow_le_pow_left ha5 i
        have h1b : 3 ^ 7 ≤ 3 ^ j := Nat.pow_le_pow_right (by decide) hj7
        have h2b : 3 ^ j ≤ b ^ j := Nat.pow_le_pow_left (by omega : 3 ≤ b) j
        omega
  have hev_a_up : Even a → b % 16 = 1 ∧ 32 ∣ a ^ i ∧ b % 32 = c ^ 4 % 32 := fun heva => by
    have hb16 : b % 16 = 1 := (hr4.1 heva).2 hi5
    have h2a : 2 ∣ a := by obtain ⟨k, hk⟩ := heva; exact ⟨k, by omega⟩
    have h32 : 32 ∣ a ^ i := dvd_trans (pow_dvd_pow 2 hi5) (pow_dvd_pow_of_dvd h2a i)
    have hmod32 : b % 32 = c ^ 4 % 32 := by
      have h := congrArg (· % 32) heq
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h32, zero_add, Nat.mod_mod,
        pow_odd_mod32_of_mod16_one hb16 hjodd] at h
      exact h
    exact ⟨hb16, h32, hmod32⟩
  have hev_b_up : Even b → a % 16 = 1 ∧ 128 ∣ b ^ j ∧ a % 32 = c ^ 4 % 32 := fun hevb => by
    have ha16 : a % 16 = 1 := hr4.2.1 hevb
    have h2b : 2 ∣ b := by obtain ⟨k, hk⟩ := hevb; exact ⟨k, by omega⟩
    have h128 : 128 ∣ b ^ j := dvd_trans (pow_dvd_pow 2 hj7) (pow_dvd_pow_of_dvd h2b j)
    have h32 : 32 ∣ b ^ j := dvd_trans (by decide : 32 ∣ 128) h128
    have hmod32 : a % 32 = c ^ 4 % 32 := by
      have h := congrArg (· % 32) heq
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h32, add_zero, Nat.mod_mod,
        pow_odd_mod32_of_mod16_one ha16 hiodd] at h
      exact h
    exact ⟨ha16, h128, hmod32⟩
  have hev_c_up : Even c → 8 ∣ a + b ∧ 16 ∣ a ^ i + b ^ j := fun hevc => by
    have h2c : 2 ∣ c := by obtain ⟨k, hk⟩ := hevc; exact ⟨k, by omega⟩
    have h16 : 16 ∣ a ^ i + b ^ j := by
      rw [heq]; exact dvd_trans (by decide : 16 ∣ 2 ^ 4) (pow_dvd_pow_of_dvd h2c 4)
    exact ⟨hr4.2.2 hevc, h16⟩
  have h3c_lock : 3 ∣ c → 81 ∣ a ^ i + b ^ j := fun h3c => by
    rw [heq]; exact dvd_trans (by decide : 81 ∣ 3 ^ 4) (pow_dvd_pow_of_dvd h3c 4)
  exact h4 a b u t i j ha hb hu ht hi hiodd hi5 hj hjodd hij hj7 hab hac hbc hc9 hmax hu_pf
    hpar hev_a_up hev_b_up hev_c_up h3c_lock heq

end Helpers

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_BealConjecture_beal_conjecture_R3_H1_R2_H2_R1.H3 := by
  intro h1 h2 h3 h4 a b u t i j r ha hb hu ht hab hac hbc hc2 hmax hu_pf hsig hpar hi4 hr4 heq
  rcases hsig with ⟨rfl, hj, hjodd, hj5, hr, hrodd⟩ | ⟨hi, hiodd, hj, hjodd, hij, rfl⟩
  · by_cases hjr : j = r
    · subst hjr
      exact solve_4jj h1 ha hb hu ht hj hjodd hj5 hab hac hbc hc2 hu_pf hpar (hi4 rfl) heq
    · exact solve_4jr_ne h2 ha hb hu ht hj hjodd hj5 hr hrodd hjr hab hac hbc hc2 hmax hu_pf
        hpar (hi4 rfl) heq
  · have hi3 : 3 ≤ i := by
      have := hi.two_le; obtain ⟨k, hk⟩ := hiodd; omega
    have hj5 : 5 ≤ j := by
      obtain ⟨k, hk⟩ := hiodd; obtain ⟨m, hm⟩ := hjodd; omega
    by_cases hi3eq : i = 3
    · subst hi3eq
      exact solve_3j4 h3 ha hb hu ht hj hjodd hj5 hab hac hbc hc2 hmax hu_pf hpar (hr4 rfl) heq
    · have hi5 : 5 ≤ i := by obtain ⟨k, hk⟩ := hiodd; omega
      have hj7 : 7 ≤ j := by obtain ⟨k, hk⟩ := hiodd; obtain ⟨m, hm⟩ := hjodd; omega
      exact solve_ij4 h4 ha hb hu ht hi hiodd hi5 hj hjodd hij hj7 hab hac hbc hc2 hmax hu_pf
        hpar (hr4 rfl) heq

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R2_H2_R1_H3_R1
