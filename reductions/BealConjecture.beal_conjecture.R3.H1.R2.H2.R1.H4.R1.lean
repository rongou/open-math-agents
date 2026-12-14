import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R2_H2_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R3.H1.R2.H2.R1.H4.R1
-- of step BealConjecture.beal_conjecture.R3.H1.R2.H2.R1.H4
-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

/-!
# Equal-Exponent Barlow–Abel Descents, Cubic Small-Base Eliminations, and `2`-Adic/Mod-27 Locks for Pure Odd-Prime `(i, j, r)`
Reduction of `BealConjecture.beal_conjecture.R3.H1.R2.H2.R1.H4`

Partitions the pure odd-prime mixed Beal signature (`3 ≤ i < j`, `r` odd prime, preserving
`(3, 5, 11, u = 2) → 1705 ∣ t`) into four sharp walls (`H1`–`H4`):
1. **`H1` (`r = i`: `a^i + b^j ≠ (u * t^(i*j))^i`, `3 ≤ i < j`, `5 ≤ j`):**
   Runs full Barlow–Abel cyclotomic descent on `c^i - a^i = (c - a) * Q = b^j` (`Odd Q`),
   proves `a < c`, `2*i + 1 ≤ b` (`7 ≤ b`), `16808 ≤ c^i`, `Even b → 2^j ∣ c - a ∧ 32 ∣ c - a`,
   universal mod-`2i` prime law on `y` (`2*i + 1 ≤ y`), and exact unramified (`c - a = x^j`) vs
   ramified (`i ∣ b ∧ i * (2*i + 1) ≤ b ∧ c - a = i^(j-1) * x^j`) descent.
2. **`H2` (`r = j`: `a^i + b^j ≠ (u * t^(i*j))^j`, `3 ≤ i < j`, `5 ≤ j`):**
   Runs full Barlow–Abel cyclotomic descent on `c^j - b^j = (c - b) * Q = a^i` (`Odd Q`),
   proves `b < c`, `2*j + 1 ≤ a` (`11 ≤ a`), `1332 ≤ c^j`, `Even a → 2^i ∣ c - b ∧ (5 ≤ i → 32 ∣ c - b)`,
   universal mod-`2j` prime law on `y` (`2*j + 1 ≤ y`), and exact unramified (`c - b = x^i`) vs
   ramified (`j ∣ a ∧ j * (2*j + 1) ≤ a ∧ c - b = j^(i-1) * x^i`) descent.
3. **`H3` (`r = 3, 5 ≤ i < j, 7 ≤ j`: `a^i + b^j ≠ (u * t^(i*j))^3`):**
   Unconditionally eliminates `c ∈ {2, 3, 4, 5, 6}` (**`7 ≤ u * t^(i*j)`**), upgrades `Even c` to
   **`14 ≤ u * t^(i*j)`**, proves `Even a → 32 ∣ c^3 - b^j`, `Even b → 128 ∣ c^3 - a^i`, and
   exact mod-9/mod-27 locks (`3 ∣ a → b^j % 9 ∈ {1, 8}`, `3 ∣ b → a^i % 9 ∈ {1, 8}`, `3 ∣ c → 27 ∣ a^i + b^j`).
4. **`H4` (`5 ≤ r, r ≠ i, r ≠ j, 3 ≤ i < j`: distinct odd primes):**
   Preserves `(i = 3 → j = 5 → r = 11 → u = 2 → 1705 ∣ t)`, upgrades all three parity cases to
   exact `2`-adic bounds (`Even a → 2^i ∣ c^r - b^j`, `Even b → 2^j ∣ c^r - a^i ∧ 32 ∣ c^r - a^i`,
   `Even c → 2^r ∣ a^i + b^j ∧ 32 ∣ a^i + b^j ∧ 244 ≤ c^r ∧ (c = 2 → 11 ≤ r)`), and proves
   exact mod-9/mod-27 locks when `i = 3`.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R2_H2_R1_H4_R1

/-- Equal-exponent `r = i` (`a^i + b^j ≠ (u * t^(i*j))^i`, `3 ≤ i < j`) with full Barlow–Abel
cyclotomic descent on `c^i - a^i = b^j`, `2*i + 1 ≤ b`, `16808 ≤ c^i`, `Even b → 2^j ∣ c - a`,
and universal mod-`2i` prime-factor law on `y`. -/
def H1 : Prop :=
  ∀ a b u t i j x y : ℕ, 0 < a → 0 < b → 0 < u → 0 < t → 0 < x → 0 < y →
    a.Coprime b → a.Coprime (u * t ^ (i * j)) → b.Coprime (u * t ^ (i * j)) →
    i.Prime → Odd i → 3 ≤ i → j.Prime → Odd j → i < j → 5 ≤ j →
    a < u * t ^ (i * j) → 2 * i + 1 ≤ b → 16808 ≤ (u * t ^ (i * j)) ^ i →
    2 ≤ u * t ^ (i * j) → (∀ v : ℕ, 1 < v → ¬ v ^ (i * j) ∣ u) →
    ((Even a ∧ Odd b ∧ Odd (u * t ^ (i * j))) ∨ (Odd a ∧ Even b ∧ Odd (u * t ^ (i * j))) ∨
      (Odd a ∧ Odd b ∧ Even (u * t ^ (i * j)))) →
    (Even a → b % 8 = (u * t ^ (i * j)) % 8 ∧ 2 ^ i ∣ (u * t ^ (i * j)) ^ i - b ^ j) →
    (Even b → 2 ^ j ∣ u * t ^ (i * j) - a ∧ 32 ∣ u * t ^ (i * j) - a) →
    (Even (u * t ^ (i * j)) → 8 ∣ a + b ∧ 2 ^ i ∣ a ^ i + b ^ j) →
    x.Coprime y → Odd y → ¬ i ∣ y → 2 * i + 1 ≤ y →
    (∀ q : ℕ, q.Prime → q ∣ y → q % (2 * i) = 1) → y % (2 * i) = 1 →
    ((¬ i ∣ b ∧ b = x * y ∧ u * t ^ (i * j) - a = x ^ j ∧
        (∑ k ∈ Finset.range i, (u * t ^ (i * j)) ^ k * a ^ (i - 1 - k)) = y ^ j) ∨
      (i ∣ b ∧ i * (2 * i + 1) ≤ b ∧ b = i * x * y ∧
        u * t ^ (i * j) - a = i ^ (j - 1) * x ^ j ∧
        (∑ k ∈ Finset.range i, (u * t ^ (i * j)) ^ k * a ^ (i - 1 - k)) = i * y ^ j)) →
    a ^ i + b ^ j ≠ (u * t ^ (i * j)) ^ i

/-- Equal-exponent `r = j` (`a^i + b^j ≠ (u * t^(i*j))^j`, `3 ≤ i < j`) with full Barlow–Abel
cyclotomic descent on `c^j - b^j = a^i`, `2*j + 1 ≤ a`, `1332 ≤ c^j`, `Even a → 2^i ∣ c - b`,
and universal mod-`2j` prime-factor law on `y`. -/
def H2 : Prop :=
  ∀ a b u t i j x y : ℕ, 0 < a → 0 < b → 0 < u → 0 < t → 0 < x → 0 < y →
    a.Coprime b → a.Coprime (u * t ^ (i * j)) → b.Coprime (u * t ^ (i * j)) →
    i.Prime → Odd i → 3 ≤ i → j.Prime → Odd j → i < j → 5 ≤ j →
    b < u * t ^ (i * j) → 2 * j + 1 ≤ a → 1332 ≤ (u * t ^ (i * j)) ^ j →
    2 ≤ u * t ^ (i * j) → (∀ v : ℕ, 1 < v → ¬ v ^ (i * j) ∣ u) →
    ((Even a ∧ Odd b ∧ Odd (u * t ^ (i * j))) ∨ (Odd a ∧ Even b ∧ Odd (u * t ^ (i * j))) ∨
      (Odd a ∧ Odd b ∧ Even (u * t ^ (i * j)))) →
    (Even a → 2 ^ i ∣ u * t ^ (i * j) - b ∧ 8 ∣ u * t ^ (i * j) - b ∧
      (5 ≤ i → 32 ∣ u * t ^ (i * j) - b)) →
    (Even b → a % 8 = (u * t ^ (i * j)) % 8 ∧ 2 ^ j ∣ (u * t ^ (i * j)) ^ j - a ^ i) →
    (Even (u * t ^ (i * j)) → 8 ∣ a + b ∧ 2 ^ j ∣ a ^ i + b ^ j) →
    x.Coprime y → Odd y → ¬ j ∣ y → 2 * j + 1 ≤ y →
    (∀ q : ℕ, q.Prime → q ∣ y → q % (2 * j) = 1) → y % (2 * j) = 1 →
    ((¬ j ∣ a ∧ a = x * y ∧ u * t ^ (i * j) - b = x ^ i ∧
        (∑ k ∈ Finset.range j, (u * t ^ (i * j)) ^ k * b ^ (j - 1 - k)) = y ^ i) ∨
      (j ∣ a ∧ j * (2 * j + 1) ≤ a ∧ a = j * x * y ∧
        u * t ^ (i * j) - b = j ^ (i - 1) * x ^ i ∧
        (∑ k ∈ Finset.range j, (u * t ^ (i * j)) ^ k * b ^ (j - 1 - k)) = j * y ^ i)) →
    a ^ i + b ^ j ≠ (u * t ^ (i * j)) ^ j

/-- Cubic-RHS distinct odd-prime branch `r = 3, 5 ≤ i < j, 7 ≤ j` with `7 ≤ u * t^(i*j)`,
`Even c → 14 ≤ u * t^(i*j)`, `2`-adic upgrades, and mod-9/mod-27 locks. -/
def H3 : Prop :=
  ∀ a b u t i j : ℕ, 0 < a → 0 < b → 0 < u → 0 < t →
    a.Coprime b → a.Coprime (u * t ^ (i * j)) → b.Coprime (u * t ^ (i * j)) →
    i.Prime → Odd i → 5 ≤ i → j.Prime → Odd j → i < j → 7 ≤ j →
    7 ≤ u * t ^ (i * j) → 2 ≤ max a b → (∀ v : ℕ, 1 < v → ¬ v ^ (i * j) ∣ u) →
    ((Even a ∧ Odd b ∧ Odd (u * t ^ (i * j))) ∨ (Odd a ∧ Even b ∧ Odd (u * t ^ (i * j))) ∨
      (Odd a ∧ Odd b ∧ Even (u * t ^ (i * j)))) →
    (Even a → b % 8 = (u * t ^ (i * j)) % 8 ∧ 32 ∣ (u * t ^ (i * j)) ^ 3 - b ^ j) →
    (Even b → a % 8 = (u * t ^ (i * j)) % 8 ∧ 128 ∣ (u * t ^ (i * j)) ^ 3 - a ^ i) →
    (Even (u * t ^ (i * j)) → 8 ∣ a + b ∧ 8 ∣ a ^ i + b ^ j ∧ 14 ≤ u * t ^ (i * j)) →
    (3 ∣ a → 27 ∣ (u * t ^ (i * j)) ^ 3 - b ^ j ∧ (b ^ j % 9 = 1 ∨ b ^ j % 9 = 8)) →
    (3 ∣ b → 27 ∣ (u * t ^ (i * j)) ^ 3 - a ^ i ∧ (a ^ i % 9 = 1 ∨ a ^ i % 9 = 8)) →
    (3 ∣ u * t ^ (i * j) → 27 ∣ a ^ i + b ^ j) →
    a ^ i + b ^ j ≠ (u * t ^ (i * j)) ^ 3

/-- Distinct odd-prime branch `3 ≤ i < j`, `5 ≤ r`, `r ≠ i`, `r ≠ j` preserving
`(3, 5, 11, u = 2) → 1705 ∣ t`, with exact `2`-adic upgrades, `Even c → 244 ≤ c^r ∧ (c = 2 → 11 ≤ r)`,
and mod-9/mod-27 locks at `i = 3`. -/
def H4 : Prop :=
  ∀ a b u t i j r : ℕ, 0 < a → 0 < b → 0 < u → 0 < t →
    a.Coprime b → a.Coprime (u * t ^ (i * j)) → b.Coprime (u * t ^ (i * j)) →
    i.Prime → Odd i → 3 ≤ i → j.Prime → Odd j → i < j → 5 ≤ j →
    r.Prime → Odd r → 5 ≤ r → r ≠ i → r ≠ j →
    2 ≤ u * t ^ (i * j) → 2 ≤ max a b → (∀ v : ℕ, 1 < v → ¬ v ^ (i * j) ∣ u) →
    (i = 3 → j = 5 → r = 11 → u = 2 → 1705 ∣ t) →
    ((Even a ∧ Odd b ∧ Odd (u * t ^ (i * j))) ∨ (Odd a ∧ Even b ∧ Odd (u * t ^ (i * j))) ∨
      (Odd a ∧ Odd b ∧ Even (u * t ^ (i * j)))) →
    (Even a → b % 8 = (u * t ^ (i * j)) % 8 ∧ 2 ^ i ∣ (u * t ^ (i * j)) ^ r - b ^ j ∧
      (5 ≤ i → 32 ∣ (u * t ^ (i * j)) ^ r - b ^ j)) →
    (Even b → a % 8 = (u * t ^ (i * j)) % 8 ∧ 2 ^ j ∣ (u * t ^ (i * j)) ^ r - a ^ i ∧
      32 ∣ (u * t ^ (i * j)) ^ r - a ^ i) →
    (Even (u * t ^ (i * j)) → 8 ∣ a + b ∧ 2 ^ r ∣ a ^ i + b ^ j ∧ 32 ∣ a ^ i + b ^ j ∧
      244 ≤ (u * t ^ (i * j)) ^ r ∧ (u * t ^ (i * j) = 2 → 11 ≤ r)) →
    (i = 3 →
      (3 ∣ b → 27 ∣ (u * t ^ (i * j)) ^ r - a ^ 3 ∧
        ((u * t ^ (i * j)) ^ r % 9 = 1 ∨ (u * t ^ (i * j)) ^ r % 9 = 8)) ∧
      (3 ∣ u * t ^ (i * j) → 27 ∣ a ^ 3 + b ^ j)) →
    a ^ i + b ^ j ≠ (u * t ^ (i * j)) ^ r

section Helpers

private theorem coprime_mul_eq_pow_both {a b c e : ℕ} (hcop : a.Coprime b)
    (hmul : a * b = c ^ e) : ∃ x y : ℕ, a = x ^ e ∧ b = y ^ e := by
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

private theorem diff_pow_descent {w z c p q : ℕ}
    (hw : 0 < w) (hz : 0 < z) (_hc : 0 < c)
    (hp : p.Prime) (hpodd : Odd p) (hp3 : 3 ≤ p) (hq3 : 3 ≤ q)
    (hwc : w.Coprime c) (hzw : z.Coprime w) (hzc : z.Coprime c)
    (heq : w ^ p + z ^ q = c ^ p) :
    w < c ∧ 2 * p + 1 ≤ z ∧ (Even z → 2 ^ q ∣ c - w) ∧
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x.Coprime y ∧ Odd y ∧ ¬ p ∣ y ∧ 2 * p + 1 ≤ y ∧
      (∀ l : ℕ, l.Prime → l ∣ y → l % (2 * p) = 1) ∧ y % (2 * p) = 1 ∧
      ((¬ p ∣ z ∧ z = x * y ∧ c - w = x ^ q ∧
          (∑ k ∈ Finset.range p, c ^ k * w ^ (p - 1 - k)) = y ^ q) ∨
        (p ∣ z ∧ p * (2 * p + 1) ≤ z ∧ z = p * x * y ∧
          c - w = p ^ (q - 1) * x ^ q ∧
          (∑ k ∈ Finset.range p, c ^ k * w ^ (p - 1 - k)) = p * y ^ q)) := by
  have hz_pow_pos : 0 < z ^ q := by positivity
  have hwc_lt : w < c := by
    by_contra hle
    have : c ^ p ≤ w ^ p := Nat.pow_le_pow_left (by omega) p
    omega
  set d : ℕ := c - w
  set Q : ℕ := ∑ k ∈ Finset.range p, c ^ k * w ^ (p - 1 - k)
  have hd_pos : 0 < d := by dsimp only [d]; omega
  have hmul : d * Q = z ^ q := by
    have h1a := sub_phi_mul c w (Nat.le_trans (by decide : 1 ≤ 3) hp3) hwc_lt.le
    have hsub : c ^ p - w ^ p = z ^ q := by omega
    rw [hsub] at h1a
    exact h1a
  have hQ_odd : Odd Q := sub_phi_odd_of_coprime hwc.symm hpodd
  have hev_z_dvd : Even z → 2 ^ q ∣ d := fun hevz => by
    have h2z : 2 ∣ z := by obtain ⟨k, hk⟩ := hevz; exact ⟨k, by omega⟩
    have h2q_dvd : 2 ^ q ∣ d * Q := hmul ▸ pow_dvd_pow_of_dvd h2z q
    have hcop2q : (2 ^ q).Coprime Q := (Nat.coprime_two_left.mpr hQ_odd).pow_left q
    exact hcop2q.dvd_of_dvd_mul_right h2q_dvd
  obtain ⟨T, hQ_eq, hT_dvd, hQ_iff, hT_pos⟩ := sub_phi_binom hwc_lt hp hp3
  have hQ_gt_p : p < Q := by
    have hw_ge : 1 ≤ w ^ (p - 1) := Nat.one_le_pow _ _ hw
    have h1p : p ≤ p * w ^ (p - 1) := Nat.le_mul_of_pos_right p hw_ge
    have h2p : 0 < d * T := Nat.mul_pos hd_pos hT_pos
    exact Nat.lt_of_le_of_lt h1p (by dsimp only [Q]; rw [hQ_eq]; exact Nat.lt_add_of_pos_right h2p)
  have hgcd_dvd : ∀ l : ℕ, l.Prime → l ∣ d → l ∣ Q → l = p := by
    intro l hl hld hlQ
    have hl_p : l ∣ p * w ^ (p - 1) :=
      (Nat.dvd_add_left (dvd_mul_of_dvd_left hld T)).mp (hQ_eq ▸ hlQ)
    rcases hl.dvd_mul.mp hl_p with hlp | hlw
    · exact ((hp.dvd_iff_eq hl.ne_one).mp hlp).symm
    · have hlw1 : l ∣ w := hl.dvd_of_dvd_pow hlw
      have hlc : l ∣ c := by
        have hsum : d + w = c := Nat.sub_add_cancel hwc_lt.le
        rw [← hsum]; exact dvd_add hld hlw1
      exact absurd (hwc.gcd_eq_one ▸ Nat.dvd_gcd hlw1 hlc) hl.not_dvd_one
  have hQ_pr : ∀ l : ℕ, l.Prime → l ∣ Q → l ≠ p → l % (2 * p) = 1 := by
    intro l hl hlQ hlp
    have hl2 : l ≠ 2 := fun h2 => by
      subst h2; obtain ⟨k, hk⟩ := hQ_odd; obtain ⟨m, hm⟩ := hlQ; omega
    have hld_n : ¬ l ∣ d := fun hld => hlp (hgcd_dvd l hl hld hlQ)
    have hl_sub : l ∣ c ^ p - w ^ p := by
      rw [← sub_phi_mul c w (by omega) hwc_lt.le]
      exact dvd_mul_of_dvd_right hlQ d
    have hlz : l ∣ z := hl.dvd_of_dvd_pow (hmul ▸ dvd_mul_of_dvd_right hlQ d)
    have hlw_n : ¬ l ∣ w := fun hlw => hl.not_dvd_one (hzw.gcd_eq_one ▸ Nat.dvd_gcd hlz hlw)
    have hlc_n : ¬ l ∣ c := fun hlc => hl.not_dvd_one (hzc.gcd_eq_one ▸ Nat.dvd_gcd hlz hlc)
    exact prime_dvd_sub_phi_mod2p hwc_lt hp hpodd hl hl2 hlc_n hlw_n hld_n hl_sub
  by_cases hpz : p ∣ z
  · have hp_dQ : p ∣ d * Q := hmul ▸ dvd_pow hpz (by omega)
    have hpd : p ∣ d := by
      rcases hp.dvd_mul.mp hp_dQ with h | h
      · exact h
      · exact hQ_iff.mp h
    have hpQ : p ∣ Q := hQ_iff.mpr hpd
    have hpw_n : ¬ p ∣ w := fun hpw => hp.not_dvd_one (hzw.gcd_eq_one ▸ Nat.dvd_gcd hpz hpw)
    have hp2Q_n : ¬ p ^ 2 ∣ Q := fun hp2Q => by
      have hp2_dT : p ^ 2 ∣ d * T := by
        have ⟨a1, ha1⟩ := hpd
        obtain ⟨a2, ha2⟩ := hT_dvd hpd
        exact ⟨a1 * a2, by rw [ha1, ha2]; ring⟩
      have hp2_term : p ^ 2 ∣ p * w ^ (p - 1) := (Nat.dvd_add_left hp2_dT).mp (hQ_eq ▸ hp2Q)
      have hp_w : p ∣ w ^ (p - 1) := by
        obtain ⟨k, hk⟩ := hp2_term
        exact ⟨k, by apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < p); rw [hk]; ring⟩
      exact hpw_n (hp.dvd_of_dvd_pow hp_w)
    obtain ⟨Q1, hQ1⟩ := hpQ
    have hpQ1_n : ¬ p ∣ Q1 := fun h => hp2Q_n (by obtain ⟨k, hk⟩ := h; exact ⟨k, by rw [hQ1, hk]; ring⟩)
    obtain ⟨z1, hz1⟩ := hpz
    have hz1_pos : 0 < z1 := by
      by_contra h0; have : z1 = 0 := by omega
      rw [this, mul_zero] at hz1; omega
    have hmul1 : d * Q1 = p ^ (q - 1) * z1 ^ q := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < p)
      have h1a : p * (d * Q1) = d * Q := by rw [hQ1]; ring
      have h2a : p * (p ^ (q - 1) * z1 ^ q) = (p * z1) ^ q := by
        rw [mul_pow, ← mul_assoc, ← pow_succ', show (q - 1) + 1 = q by omega]
      rw [h1a, h2a, ← hz1, hmul]
    have hpq_cop : (p ^ (q - 1)).Coprime Q1 := (hp.coprime_iff_not_dvd.mpr hpQ1_n).pow_left _
    have hpq_dvd : p ^ (q - 1) ∣ d := hpq_cop.dvd_of_dvd_mul_right ⟨z1 ^ q, hmul1⟩
    obtain ⟨d1, hd1⟩ := hpq_dvd
    have hmul2 : d1 * Q1 = z1 ^ q := by
      apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < p ^ (q - 1))
      have h1a : p ^ (q - 1) * (d1 * Q1) = d * Q1 := by rw [hd1]; ring
      rw [h1a, hmul1]
    have hcop2 : d1.Coprime Q1 := by
      refine Nat.coprime_of_dvd fun l hl hld1 hlQ1 => ?_
      have hld : l ∣ d := dvd_trans hld1 ⟨p ^ (q - 1), by rw [hd1, mul_comm]⟩
      have hlQ : l ∣ Q := dvd_trans hlQ1 ⟨p, by rw [hQ1, mul_comm]⟩
      exact hpQ1_n ((hgcd_dvd l hl hld hlQ) ▸ hlQ1)
    obtain ⟨x, y, hx, hy⟩ := coprime_mul_eq_pow_both hcop2 hmul2
    have hxy_pow : (x * y) ^ q = z1 ^ q := by rw [mul_pow, ← hx, ← hy, hmul2]
    have hxy_eq : x * y = z1 := Nat.pow_left_injective (by omega : q ≠ 0) hxy_pow
    have hx_pos : 0 < x := by
      by_contra h0; have : x = 0 := by omega
      rw [this, zero_mul] at hxy_eq; omega
    have hy_pos : 0 < y := by
      by_contra h0; have : y = 0 := by omega
      rw [this, mul_zero] at hxy_eq; omega
    have hcop_xy : x.Coprime y := by
      refine Nat.coprime_of_dvd fun l hl hlx hly => ?_
      exact hl.not_dvd_one (hcop2.gcd_eq_one ▸
        Nat.dvd_gcd (hx ▸ dvd_pow hlx (by omega)) (hy ▸ dvd_pow hly (by omega)))
    have hy_odd : Odd y := by
      by_contra hne
      have h2y : 2 ∣ y := ⟨y / 2, by rw [Nat.odd_iff] at hne; omega⟩
      have h2Q : 2 ∣ Q := by rw [hQ1, hy]; exact dvd_mul_of_dvd_right (dvd_pow h2y (by omega)) p
      obtain ⟨k, hk⟩ := hQ_odd; obtain ⟨m, hm⟩ := h2Q; omega
    have hpy_n : ¬ p ∣ y := fun hpy => hpQ1_n (hy ▸ dvd_pow hpy (by omega))
    have hy_pr : ∀ l : ℕ, l.Prime → l ∣ y → l % (2 * p) = 1 := fun l hl hly => by
      have hlQ : l ∣ Q := by rw [hQ1, hy]; exact dvd_mul_of_dvd_right (dvd_pow hly (by omega)) p
      have hlp : l ≠ p := fun h => hpy_n (h ▸ hly)
      exact hQ_pr l hl hlQ hlp
    have hy_mod : y % (2 * p) = 1 := mod_eq_one_of_prime_dvd_mod_eq_one (by omega) y hy_pos hy_pr
    have hy_gt1 : 1 < y := by
      by_contra hle
      have hy1 : y = 1 := by omega
      rw [hy1, one_pow] at hy
      rw [hy, mul_one] at hQ1
      omega
    have hy_lb : 2 * p + 1 ≤ y := lb_of_gt_one_mod (by omega) hy_gt1 hy_mod
    have hz_eq : z = p * x * y := by rw [hz1, ← hxy_eq]; ring
    have hz_ram_lb : p * (2 * p + 1) ≤ z := by
      have h1a : p * (2 * p + 1) ≤ p * y := Nat.mul_le_mul_left p hy_lb
      have h2a : p * y ≤ p * y * x := Nat.le_mul_of_pos_right _ hx_pos
      have h3a : p * y * x = z := by rw [hz_eq]; ring
      omega
    have hz_lb : 2 * p + 1 ≤ z := by
      have : 2 * p + 1 ≤ p * (2 * p + 1) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hd_eq : c - w = p ^ (q - 1) * x ^ q := by dsimp only [d] at hd1; rw [hd1, hx]
    have hQ_ram : Q = p * y ^ q := by rw [hQ1, hy]
    exact ⟨hwc_lt, hz_lb, hev_z_dvd, x, y, hx_pos, hy_pos, hcop_xy, hy_odd, hpy_n, hy_lb,
      hy_pr, hy_mod, Or.inr ⟨⟨z1, hz1⟩, hz_ram_lb, hz_eq, hd_eq, hQ_ram⟩⟩
  · have hpd_n : ¬ p ∣ d := fun hpd =>
      hpz (hp.dvd_of_dvd_pow (hmul ▸ dvd_mul_of_dvd_left hpd Q))
    have hcop0 : d.Coprime Q := by
      refine Nat.coprime_of_dvd fun l hl hld hlQ => ?_
      exact hpd_n ((hgcd_dvd l hl hld hlQ) ▸ hld)
    obtain ⟨x, y, hx, hy⟩ := coprime_mul_eq_pow_both hcop0 hmul
    have hxy_pow : (x * y) ^ q = z ^ q := by rw [mul_pow, ← hx, ← hy, hmul]
    have hxy_eq : x * y = z := Nat.pow_left_injective (by omega : q ≠ 0) hxy_pow
    have hx_pos : 0 < x := by
      by_contra h0; have : x = 0 := by omega
      rw [this, zero_mul] at hxy_eq; omega
    have hy_pos : 0 < y := by
      by_contra h0; have : y = 0 := by omega
      rw [this, mul_zero] at hxy_eq; omega
    have hcop_xy : x.Coprime y := by
      refine Nat.coprime_of_dvd fun l hl hlx hly => ?_
      exact hl.not_dvd_one (hcop0.gcd_eq_one ▸
        Nat.dvd_gcd (hx ▸ dvd_pow hlx (by omega)) (hy ▸ dvd_pow hly (by omega)))
    have hy_odd : Odd y := by
      by_contra hne
      have h2y : 2 ∣ y := ⟨y / 2, by rw [Nat.odd_iff] at hne; omega⟩
      have h2Q : 2 ∣ Q := hy ▸ dvd_pow h2y (by omega)
      obtain ⟨k, hk⟩ := hQ_odd; obtain ⟨m, hm⟩ := h2Q; omega
    have hpy_n : ¬ p ∣ y := fun hpy => hpz (hxy_eq ▸ dvd_mul_of_dvd_right hpy x)
    have hy_pr : ∀ l : ℕ, l.Prime → l ∣ y → l % (2 * p) = 1 := fun l hl hly => by
      have hlQ : l ∣ Q := hy ▸ dvd_pow hly (by omega)
      have hlp : l ≠ p := fun h => hpy_n (h ▸ hly)
      exact hQ_pr l hl hlQ hlp
    have hy_mod : y % (2 * p) = 1 := mod_eq_one_of_prime_dvd_mod_eq_one (by omega) y hy_pos hy_pr
    have hy_gt1 : 1 < y := by
      by_contra hle
      have hy1 : y = 1 := by omega
      rw [hy1, one_pow] at hy
      omega
    have hy_lb : 2 * p + 1 ≤ y := lb_of_gt_one_mod (by omega) hy_gt1 hy_mod
    have hz_lb : 2 * p + 1 ≤ z := by nlinarith only [hxy_eq, hx_pos, hy_lb]
    exact ⟨hwc_lt, hz_lb, hev_z_dvd, x, y, hx_pos, hy_pos, hcop_xy, hy_odd, hpy_n, hy_lb,
      hy_pr, hy_mod, Or.inl ⟨hpz, hxy_eq.symm, hx, hy⟩⟩

private theorem cube_mod9_one_or_eight {x : ℕ} (h3x : ¬ 3 ∣ x) : x ^ 3 % 9 = 1 ∨ x ^ 3 % 9 = 8 := by
  have hZ : (x : ZMod 9) ^ 3 = 1 ∨ (x : ZMod 9) ^ 3 = 8 :=
    (by decide : ∀ a : ZMod 9, a.val % 3 ≠ 0 → a ^ 3 = 1 ∨ a ^ 3 = 8) x
      (by rw [ZMod.val_natCast]; omega)
  rcases hZ with h | h
  · left
    have hv := congrArg ZMod.val h
    rw [← Nat.cast_pow, ZMod.val_natCast] at hv
    exact hv.trans (by decide)
  · right
    have hv := congrArg ZMod.val h
    rw [← Nat.cast_pow, ZMod.val_natCast] at hv
    exact hv.trans (by decide)

private theorem solve_r3 (h3 : H3) {a b u t i j : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (ht : 0 < t)
    (hab : a.Coprime b) (hac : a.Coprime (u * t ^ (i * j))) (hbc : b.Coprime (u * t ^ (i * j)))
    (hi : i.Prime) (hiodd : Odd i) (hi5 : 5 ≤ i) (hj : j.Prime) (hjodd : Odd j) (hij : i < j) (hj7 : 7 ≤ j)
    (hc2 : 2 ≤ u * t ^ (i * j)) (hmax : 2 ≤ max a b) (hu_pf : ∀ v : ℕ, 1 < v → ¬ v ^ (i * j) ∣ u)
    (hpar : (Even a ∧ Odd b ∧ Odd (u * t ^ (i * j))) ∨ (Odd a ∧ Even b ∧ Odd (u * t ^ (i * j))) ∨
      (Odd a ∧ Odd b ∧ Even (u * t ^ (i * j))))
    (hev_a : Even a → b % 8 = (u * t ^ (i * j)) % 8)
    (hev_b : Even b → a % 8 = (u * t ^ (i * j)) % 8)
    (hev_c : Even (u * t ^ (i * j)) → 8 ∣ a + b)
    (heq : a ^ i + b ^ j = (u * t ^ (i * j)) ^ 3) : False := by
  set c : ℕ := u * t ^ (i * j)
  have hev_c_lb : Even c → 14 ≤ c := fun hevc => by
    have h8 : 8 ∣ a + b := hev_c hevc
    have hpar_ab : Odd a ∧ Odd b := by
      rcases hpar with ⟨_, _, hco⟩ | ⟨_, _, hco⟩ | ⟨hao, hbo, _⟩
      · obtain ⟨k, hk⟩ := hevc; obtain ⟨m, hm⟩ := hco; omega
      · obtain ⟨k, hk⟩ := hevc; obtain ⟨m, hm⟩ := hco; omega
      · exact ⟨hao, hbo⟩
    have hc3_ge : 2188 ≤ c ^ 3 := by
      by_cases hb1 : b = 1
      · have ha7 : 7 ≤ a := by obtain ⟨k, hk⟩ := h8; obtain ⟨m, hm⟩ := hpar_ab.1; omega
        have h1a : 7 ^ 5 ≤ 7 ^ i := Nat.pow_le_pow_right (by decide) hi5
        have h2a : 7 ^ i ≤ a ^ i := Nat.pow_le_pow_left ha7 i
        have hb_ge : 1 ≤ b ^ j := Nat.one_le_pow j b hb
        omega
      · have hb3 : 3 ≤ b := by obtain ⟨m, hm⟩ := hpar_ab.2; omega
        have h1b : 3 ^ 7 ≤ 3 ^ j := Nat.pow_le_pow_right (by decide) hj7
        have h2b : 3 ^ j ≤ b ^ j := Nat.pow_le_pow_left hb3 j
        have ha_ge : 1 ≤ a ^ i := Nat.one_le_pow i a ha
        omega
    by_contra hlt
    have hc_le12 : c ≤ 12 := by obtain ⟨k, hk⟩ := hevc; omega
    have hc3_le : c ^ 3 ≤ 12 ^ 3 := Nat.pow_le_pow_left hc_le12 3
    omega
  have hc7 : 7 ≤ c := by
    by_contra hlt
    rcases (by omega : c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6) with hc | hc | hc | hc | hc
    · have := hev_c_lb ⟨1, by omega⟩; omega
    · rw [hc] at heq
      rcases le_max_iff.mp hmax with ha2 | hb2
      · have h1a : 2 ^ 5 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi5
        have h2a : 2 ^ i ≤ a ^ i := Nat.pow_le_pow_left ha2 i
        have hb_ge : 1 ≤ b ^ j := Nat.one_le_pow j b hb
        omega
      · have h1b : 2 ^ 7 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj7
        have h2b : 2 ^ j ≤ b ^ j := Nat.pow_le_pow_left hb2 j
        omega
    · have := hev_c_lb ⟨2, by omega⟩; omega
    · rw [hc] at heq
      have hb1 : b = 1 := by
        by_contra hne1
        have h1b : 2 ^ 7 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj7
        have h2b : 2 ^ j ≤ b ^ j := Nat.pow_le_pow_left (by omega : 2 ≤ b) j
        omega
      rw [hb1, one_pow] at heq
      have ha2 : 2 ≤ a := by rw [hb1] at hmax; omega
      have ha_eq2 : a = 2 := by
        by_contra hne2
        have h1a : 3 ^ 5 ≤ 3 ^ i := Nat.pow_le_pow_right (by decide) hi5
        have h2a : 3 ^ i ≤ a ^ i := Nat.pow_le_pow_left (by omega : 3 ≤ a) i
        omega
      rw [ha_eq2] at heq
      by_cases hi5eq : i = 5
      · rw [hi5eq] at heq; omega
      · have hi7 : 7 ≤ i := by obtain ⟨k, hk⟩ := hiodd; omega
        have : 2 ^ 7 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi7
        omega
    · have := hev_c_lb ⟨3, by omega⟩; omega
  have hev_a_up : Even a → b % 8 = c % 8 ∧ 32 ∣ c ^ 3 - b ^ j := fun heva => by
    have h2a : 2 ∣ a := by obtain ⟨k, hk⟩ := heva; exact ⟨k, by omega⟩
    have h32 : 32 ∣ c ^ 3 - b ^ j := by
      have hsub : c ^ 3 - b ^ j = a ^ i := by omega
      rw [hsub]; exact dvd_trans (pow_dvd_pow 2 hi5) (pow_dvd_pow_of_dvd h2a i)
    exact ⟨hev_a heva, h32⟩
  have hev_b_up : Even b → a % 8 = c % 8 ∧ 128 ∣ c ^ 3 - a ^ i := fun hevb => by
    have h2b : 2 ∣ b := by obtain ⟨k, hk⟩ := hevb; exact ⟨k, by omega⟩
    have h128 : 128 ∣ c ^ 3 - a ^ i := by
      have hsub : c ^ 3 - a ^ i = b ^ j := by omega
      rw [hsub]; exact dvd_trans (pow_dvd_pow 2 hj7) (pow_dvd_pow_of_dvd h2b j)
    exact ⟨hev_b hevb, h128⟩
  have hev_c_up : Even c → 8 ∣ a + b ∧ 8 ∣ a ^ i + b ^ j ∧ 14 ≤ c := fun hevc => by
    have h2c : 2 ∣ c := by obtain ⟨k, hk⟩ := hevc; exact ⟨k, by omega⟩
    have h8_pow : 8 ∣ a ^ i + b ^ j := by
      rw [heq]; exact dvd_trans (by decide : 8 ∣ 2 ^ 3) (pow_dvd_pow_of_dvd h2c 3)
    exact ⟨hev_c hevc, h8_pow, hev_c_lb hevc⟩
  have h3a_lock : 3 ∣ a → 27 ∣ c ^ 3 - b ^ j ∧ (b ^ j % 9 = 1 ∨ b ^ j % 9 = 8) := fun h3a => by
    have h27 : 27 ∣ a ^ i := dvd_trans (pow_dvd_pow 3 (by omega : 3 ≤ i)) (pow_dvd_pow_of_dvd h3a i)
    have hsub : c ^ 3 - b ^ j = a ^ i := by omega
    have h3nc : ¬ 3 ∣ c := fun h => Nat.prime_three.not_dvd_one (hac.gcd_eq_one ▸ Nat.dvd_gcd h3a h)
    have hmod9 : b ^ j % 9 = c ^ 3 % 9 := by
      have h := congrArg (· % 9) heq
      have h9a : 9 ∣ a ^ i := dvd_trans (by decide : 9 ∣ 27) h27
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h9a, zero_add, Nat.mod_mod] at h
      exact h
    exact ⟨hsub ▸ h27, hmod9 ▸ cube_mod9_one_or_eight h3nc⟩
  have h3b_lock : 3 ∣ b → 27 ∣ c ^ 3 - a ^ i ∧ (a ^ i % 9 = 1 ∨ a ^ i % 9 = 8) := fun h3b => by
    have h27 : 27 ∣ b ^ j := dvd_trans (pow_dvd_pow 3 (by omega : 3 ≤ j)) (pow_dvd_pow_of_dvd h3b j)
    have hsub : c ^ 3 - a ^ i = b ^ j := by omega
    have h3nc : ¬ 3 ∣ c := fun h => Nat.prime_three.not_dvd_one (hbc.gcd_eq_one ▸ Nat.dvd_gcd h3b h)
    have hmod9 : a ^ i % 9 = c ^ 3 % 9 := by
      have h := congrArg (· % 9) heq
      have h9b : 9 ∣ b ^ j := dvd_trans (by decide : 9 ∣ 27) h27
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h9b, add_zero, Nat.mod_mod] at h
      exact h
    exact ⟨hsub ▸ h27, hmod9 ▸ cube_mod9_one_or_eight h3nc⟩
  have h3c_lock : 3 ∣ c → 27 ∣ a ^ i + b ^ j := fun h3c => by
    rw [heq]; exact dvd_trans (by decide : 27 ∣ 3 ^ 3) (pow_dvd_pow_of_dvd h3c 3)
  exact h3 a b u t i j ha hb hu ht hab hac hbc hi hiodd hi5 hj hjodd hij hj7 hc7 hmax hu_pf
    hpar hev_a_up hev_b_up hev_c_up h3a_lock h3b_lock h3c_lock heq

end Helpers

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_BealConjecture_beal_conjecture_R3_H1_R2_H2_R1.H4 := by
  intro h1 h2 h3 h4 a b u t i j r ha hb hu ht hab hac hbc hi hiodd hj hjodd hr hrodd hij
    hc2 hmax hu_pf h1705 hpar hev_a hev_b hev_c heq
  have hi3 : 3 ≤ i := by have := hi.two_le; obtain ⟨k, hk⟩ := hiodd; omega
  have hj5 : 5 ≤ j := by obtain ⟨k, hk⟩ := hiodd; obtain ⟨m, hm⟩ := hjodd; omega
  have hr3 : 3 ≤ r := by have := hr.two_le; obtain ⟨k, hk⟩ := hrodd; omega
  have hc_pos : 0 < u * t ^ (i * j) := by omega
  by_cases hri : r = i
  · subst r
    obtain ⟨hac_lt, hb_lb, hev_b_2j, x, y, hx, hy, hxy, hy_odd, hiy, hy_lb, hy_pr, hy_mod, hdes⟩ :=
      diff_pow_descent ha hb hc_pos hi hiodd hi3 (by omega) hac hab.symm hbc heq
    have hci_lb : 16808 ≤ (u * t ^ (i * j)) ^ i := by
      have hb7 : 7 ≤ b := by omega
      have h1a : 7 ^ 5 ≤ 7 ^ j := Nat.pow_le_pow_right (by decide) hj5
      have h2a : 7 ^ j ≤ b ^ j := Nat.pow_le_pow_left hb7 j
      have ha_ge : 1 ≤ a ^ i := Nat.one_le_pow i a ha
      omega
    have hev_a_up : Even a → b % 8 = (u * t ^ (i * j)) % 8 ∧
        2 ^ i ∣ (u * t ^ (i * j)) ^ i - b ^ j := fun heva => by
      have h2a : 2 ∣ a := by obtain ⟨k, hk⟩ := heva; exact ⟨k, by omega⟩
      have hsub : (u * t ^ (i * j)) ^ i - b ^ j = a ^ i := by omega
      exact ⟨hev_a heva, hsub ▸ pow_dvd_pow_of_dvd h2a i⟩
    have hev_b_up : Even b → 2 ^ j ∣ u * t ^ (i * j) - a ∧ 32 ∣ u * t ^ (i * j) - a := fun hevb =>
      ⟨hev_b_2j hevb, dvd_trans (pow_dvd_pow 2 hj5) (hev_b_2j hevb)⟩
    have hev_c_up : Even (u * t ^ (i * j)) → 8 ∣ a + b ∧ 2 ^ i ∣ a ^ i + b ^ j := fun hevc => by
      have h2c : 2 ∣ u * t ^ (i * j) := by obtain ⟨k, hk⟩ := hevc; exact ⟨k, by omega⟩
      exact ⟨hev_c hevc, heq ▸ pow_dvd_pow_of_dvd h2c i⟩
    exact h1 a b u t i j x y ha hb hu ht hx hy hab hac hbc hi hiodd hi3 hj hjodd hij hj5
      hac_lt hb_lb hci_lb hc2 hu_pf hpar hev_a_up hev_b_up hev_c_up hxy hy_odd hiy hy_lb
      hy_pr hy_mod hdes heq
  · by_cases hrj : r = j
    · subst r
      have heq_comm : b ^ j + a ^ i = (u * t ^ (i * j)) ^ j := by omega
      obtain ⟨hbc_lt, ha_lb, hev_a_2i, x, y, hx, hy, hxy, hy_odd, hjy, hy_lb, hy_pr, hy_mod, hdes⟩ :=
        diff_pow_descent hb ha hc_pos hj hjodd (by omega) hi3 hbc hab hac heq_comm
      have hcj_lb : 1332 ≤ (u * t ^ (i * j)) ^ j := by
        have ha11 : 11 ≤ a := by omega
        have h1a : 11 ^ 3 ≤ 11 ^ i := Nat.pow_le_pow_right (by decide) hi3
        have h2a : 11 ^ i ≤ a ^ i := Nat.pow_le_pow_left ha11 i
        have hb_ge : 1 ≤ b ^ j := Nat.one_le_pow j b hb
        omega
      have hev_a_up : Even a → 2 ^ i ∣ u * t ^ (i * j) - b ∧ 8 ∣ u * t ^ (i * j) - b ∧
          (5 ≤ i → 32 ∣ u * t ^ (i * j) - b) := fun heva =>
        ⟨hev_a_2i heva, dvd_trans (pow_dvd_pow 2 hi3) (hev_a_2i heva),
          fun hi5 => dvd_trans (pow_dvd_pow 2 hi5) (hev_a_2i heva)⟩
      have hev_b_up : Even b → a % 8 = (u * t ^ (i * j)) % 8 ∧
          2 ^ j ∣ (u * t ^ (i * j)) ^ j - a ^ i := fun hevb => by
        have h2b : 2 ∣ b := by obtain ⟨k, hk⟩ := hevb; exact ⟨k, by omega⟩
        have hsub : (u * t ^ (i * j)) ^ j - a ^ i = b ^ j := by omega
        exact ⟨hev_b hevb, hsub ▸ pow_dvd_pow_of_dvd h2b j⟩
      have hev_c_up : Even (u * t ^ (i * j)) → 8 ∣ a + b ∧ 2 ^ j ∣ a ^ i + b ^ j := fun hevc => by
        have h2c : 2 ∣ u * t ^ (i * j) := by obtain ⟨k, hk⟩ := hevc; exact ⟨k, by omega⟩
        exact ⟨hev_c hevc, heq ▸ pow_dvd_pow_of_dvd h2c j⟩
      exact h2 a b u t i j x y ha hb hu ht hx hy hab hac hbc hi hiodd hi3 hj hjodd hij hj5
        hbc_lt ha_lb hcj_lb hc2 hu_pf hpar hev_a_up hev_b_up hev_c_up hxy hy_odd hjy hy_lb
        hy_pr hy_mod hdes heq
    · by_cases hr3eq : r = 3
      · subst hr3eq
        have hi5 : 5 ≤ i := by obtain ⟨k, hk⟩ := hiodd; omega
        have hj7 : 7 ≤ j := by obtain ⟨k, hk⟩ := hiodd; obtain ⟨m, hm⟩ := hjodd; omega
        exact solve_r3 h3 ha hb hu ht hab hac hbc hi hiodd hi5 hj hjodd hij hj7 hc2 hmax hu_pf
          hpar hev_a hev_b hev_c heq
      · have hr5 : 5 ≤ r := by obtain ⟨k, hk⟩ := hrodd; omega
        have hev_a_up : Even a → b % 8 = (u * t ^ (i * j)) % 8 ∧
            2 ^ i ∣ (u * t ^ (i * j)) ^ r - b ^ j ∧
            (5 ≤ i → 32 ∣ (u * t ^ (i * j)) ^ r - b ^ j) := fun heva => by
          have h2a : 2 ∣ a := by obtain ⟨k, hk⟩ := heva; exact ⟨k, by omega⟩
          have hsub : (u * t ^ (i * j)) ^ r - b ^ j = a ^ i := by omega
          have h2i : 2 ^ i ∣ (u * t ^ (i * j)) ^ r - b ^ j := hsub ▸ pow_dvd_pow_of_dvd h2a i
          exact ⟨hev_a heva, h2i, fun hi5 => dvd_trans (pow_dvd_pow 2 hi5) h2i⟩
        have hev_b_up : Even b → a % 8 = (u * t ^ (i * j)) % 8 ∧
            2 ^ j ∣ (u * t ^ (i * j)) ^ r - a ^ i ∧
            32 ∣ (u * t ^ (i * j)) ^ r - a ^ i := fun hevb => by
          have h2b : 2 ∣ b := by obtain ⟨k, hk⟩ := hevb; exact ⟨k, by omega⟩
          have hsub : (u * t ^ (i * j)) ^ r - a ^ i = b ^ j := by omega
          have h2j : 2 ^ j ∣ (u * t ^ (i * j)) ^ r - a ^ i := hsub ▸ pow_dvd_pow_of_dvd h2b j
          exact ⟨hev_b hevb, h2j, dvd_trans (pow_dvd_pow 2 hj5) h2j⟩
        have hev_c_up : Even (u * t ^ (i * j)) → 8 ∣ a + b ∧ 2 ^ r ∣ a ^ i + b ^ j ∧
            32 ∣ a ^ i + b ^ j ∧ 244 ≤ (u * t ^ (i * j)) ^ r ∧
            (u * t ^ (i * j) = 2 → 11 ≤ r) := fun hevc => by
          have h8 : 8 ∣ a + b := hev_c hevc
          have h2c : 2 ∣ u * t ^ (i * j) := by obtain ⟨k, hk⟩ := hevc; exact ⟨k, by omega⟩
          have h2r : 2 ^ r ∣ a ^ i + b ^ j := heq ▸ pow_dvd_pow_of_dvd h2c r
          have h32 : 32 ∣ a ^ i + b ^ j := dvd_trans (pow_dvd_pow 2 hr5) h2r
          have hpar_ab : Odd a ∧ Odd b := by
            rcases hpar with ⟨_, _, hco⟩ | ⟨_, _, hco⟩ | ⟨hao, hbo, _⟩
            · obtain ⟨k, hk⟩ := hevc; obtain ⟨m, hm⟩ := hco; omega
            · obtain ⟨k, hk⟩ := hevc; obtain ⟨m, hm⟩ := hco; omega
            · exact ⟨hao, hbo⟩
          have h244 : 244 ≤ (u * t ^ (i * j)) ^ r := by
            by_cases hb1 : b = 1
            · have ha7 : 7 ≤ a := by obtain ⟨k, hk⟩ := h8; obtain ⟨m, hm⟩ := hpar_ab.1; omega
              have h1a : 7 ^ 3 ≤ 7 ^ i := Nat.pow_le_pow_right (by decide) hi3
              have h2a : 7 ^ i ≤ a ^ i := Nat.pow_le_pow_left ha7 i
              have hb_ge : 1 ≤ b ^ j := Nat.one_le_pow j b hb
              omega
            · have hb3 : 3 ≤ b := by obtain ⟨m, hm⟩ := hpar_ab.2; omega
              have h1b : 3 ^ 5 ≤ 3 ^ j := Nat.pow_le_pow_right (by decide) hj5
              have h2b : 3 ^ j ≤ b ^ j := Nat.pow_le_pow_left hb3 j
              have ha_ge : 1 ≤ a ^ i := Nat.one_le_pow i a ha
              omega
          have hc2_r11 : u * t ^ (i * j) = 2 → 11 ≤ r := fun hc2eq => by
            rw [hc2eq] at h244
            by_contra hlt
            have hr_le7 : r ≤ 7 := by
              obtain ⟨k, hk⟩ := hrodd
              by_contra hgt
              have : r = 9 := by omega
              rw [this] at hr
              exact absurd hr (by decide)
            have hpow : 2 ^ r ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) hr_le7
            omega
          exact ⟨h8, h2r, h32, h244, hc2_r11⟩
        have hi3_locks : i = 3 →
            (3 ∣ b → 27 ∣ (u * t ^ (i * j)) ^ r - a ^ 3 ∧
              ((u * t ^ (i * j)) ^ r % 9 = 1 ∨ (u * t ^ (i * j)) ^ r % 9 = 8)) ∧
            (3 ∣ u * t ^ (i * j) → 27 ∣ a ^ 3 + b ^ j) := fun hi3eq => by
          have heq3 : a ^ 3 + b ^ j = (u * t ^ (i * j)) ^ r := by rw [← hi3eq]; exact heq
          refine ⟨fun h3b => ?_, fun h3c => ?_⟩
          · have h27 : 27 ∣ b ^ j :=
              dvd_trans (pow_dvd_pow 3 (by omega : 3 ≤ j)) (pow_dvd_pow_of_dvd h3b j)
            have hsub : (u * t ^ (i * j)) ^ r - a ^ 3 = b ^ j := by omega
            have h3na : ¬ 3 ∣ a := fun h =>
              Nat.prime_three.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd h h3b)
            have hmod9 : (u * t ^ (i * j)) ^ r % 9 = a ^ 3 % 9 := by
              have h := congrArg (· % 9) heq3
              have h9b : 9 ∣ b ^ j := dvd_trans (by decide : 9 ∣ 27) h27
              rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h9b, add_zero, Nat.mod_mod] at h
              exact h.symm
            exact ⟨hsub ▸ h27, hmod9 ▸ cube_mod9_one_or_eight h3na⟩
          · rw [heq3]
            exact dvd_trans (pow_dvd_pow 3 hr3) (pow_dvd_pow_of_dvd h3c r)
        exact h4 a b u t i j r ha hb hu ht hab hac hbc hi hiodd hi3 hj hjodd hij hj5
          hr hrodd hr5 hri hrj hc2 hmax hu_pf h1705 hpar hev_a_up hev_b_up hev_c_up hi3_locks heq

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R2_H2_R1_H4_R1
