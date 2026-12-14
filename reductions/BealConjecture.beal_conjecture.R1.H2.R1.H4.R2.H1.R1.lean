import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R2
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R1.H2.R1.H4.R2.H1.R1
-- of step BealConjecture.beal_conjecture.R1.H2.R1.H4.R2.H1
-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

/-!
# Barlow-Abel Cyclotomic Descent, `16 ∣ A + B`, Mod-`2p` Prime Law, and `p = 3` Bruin Quartic Split for `A^p + B^p ≠ C^4`
Reduction of `BealConjecture.beal_conjecture.R1.H2.R1.H4.R2.H1`

For the equal-exponent odd-prime wall `A^p + B^p = C^4` (`A ≠ 0`, `B ≠ 0`, `2 ≤ C`, `A ≠ B`,
pairwise coprime, `p` odd prime):
1. **Symmetry normalization:** Normalizes `0 < A < B` unconditionally in `main`.
2. **Exact alternating cyclotomic factorization (`(A + B) * Q = C^4`):**
   With `Q = (∑_{k < p} A^k * (-B)^(p - 1 - k)).toNat`, proves `0 < Q`, `Odd Q`,
   `(A + B) * Q = C^4`, `Q = p * B^(p - 1) + (A + B) * T` (`p ∣ A + B → p ∣ T`),
   and exact `p`-adic valuation `p ∥ Q` whenever `p ∣ C`.
3. **Exact 2-adic lock & strict `v` lower bound:**
   When `2 ∣ C`, `Odd Q` upgrades `8 ∣ A + B` to **`16 ∣ A + B`** and **`2 ∣ u`**.
   Proves **`1 < v`** in both unramified (`Q = v^4`) and ramified (`Q = p * v^4`) cases,
   forcing **`2 * p + 1 ≤ v`** from the universal mod-`2p` cyclotomic prime law
   `∀ r.Prime ∣ v → r % (2 * p) = 1` (via `orderOf ((A : ZMod r) / -(B : ZMod r)) = p`)
   and `v % (2 * p) = 1`.
4. **4-way disjoint split (`H1`–`H4`):**
   * `H1` (`p = 3`, unramified `¬ 3 ∣ C`): Bruin quartic `4 * v^4 = u^8 + 3 * (B - A)^2`,
     `2 ≤ u`, `7 ≤ v`, `v % 6 = 1`, `14 ≤ C`.
   * `H2` (`p = 3`, ramified `3 ∣ C`): Bruin twisted quartic `4 * v^4 = 243 * u^8 + (B - A)^2`,
     `1 ≤ u`, `7 ≤ v`, `v % 6 = 1`, `21 ≤ C`.
   * `H3` (`5 ≤ p`, unramified `¬ p ∣ C`): `A + B = u^4`, `Φ_p(A, -B) = v^4`, `u * v = C`,
     `2 ≤ u`, `2 * p + 1 ≤ v`, `v % (2 * p) = 1`.
   * `H4` (`5 ≤ p`, ramified `p ∣ C`): `A + B = p^3 * u^4`, `Φ_p(A, -B) = p * v^4`, `p * u * v = C`,
     `1 ≤ u`, `2 * p + 1 ≤ v`, `v % (2 * p) = 1`.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R2_H1_R1

/-- Unramified `p = 3` (`¬ 3 ∣ C`) Bruin quartic wall `A^3 + B^3 ≠ C^4` with `0 < A < B`,
`A + B = u^4`, `A^2 - A*B + B^2 = v^4`, `4*v^4 = u^8 + 3*(B - A)^2`, `2 ≤ u`, `7 ≤ v`, `v % 6 = 1`. -/
def H1 : Prop :=
  ∀ A B C u v : ℕ, 0 < A → A < B → 14 ≤ C →
    A.Coprime B → A.Coprime C → B.Coprime C →
    ¬ 3 ∣ C → (A + B) % 3 = 1 →
    2 ≤ u → 7 ≤ v → u * v = C → u.Coprime v →
    Odd v → ¬ 3 ∣ v → (∀ r : ℕ, r.Prime → r ∣ v → r % 6 = 1) → v % 6 = 1 →
    A + B = u ^ 4 →
    (A : ℤ) ^ 2 - (A : ℤ) * (B : ℤ) + (B : ℤ) ^ 2 = (v : ℤ) ^ 4 →
    4 * (v : ℤ) ^ 4 = (u : ℤ) ^ 8 + 3 * ((B : ℤ) - (A : ℤ)) ^ 2 →
    (2 ∣ C → 16 ∣ A + B ∧ 2 ∣ u) →
    (¬ 2 ∣ C → Odd u) →
    A ^ 3 + B ^ 3 ≠ C ^ 4

/-- Ramified `p = 3` (`3 ∣ C`) Bruin twisted quartic wall `A^3 + B^3 ≠ C^4` with `0 < A < B`,
`A + B = 27*u^4`, `A^2 - A*B + B^2 = 3*v^4`, `4*v^4 = 243*u^8 + (B - A)^2`, `1 ≤ u`, `7 ≤ v`, `v % 6 = 1`. -/
def H2 : Prop :=
  ∀ A B C u v : ℕ, 0 < A → A < B → 21 ≤ C →
    A.Coprime B → A.Coprime C → B.Coprime C →
    3 ∣ C → (A + B) % 3 = 0 →
    1 ≤ u → 7 ≤ v → 3 * u * v = C → u.Coprime v →
    Odd v → ¬ 3 ∣ v → (∀ r : ℕ, r.Prime → r ∣ v → r % 6 = 1) → v % 6 = 1 →
    A + B = 27 * u ^ 4 →
    (A : ℤ) ^ 2 - (A : ℤ) * (B : ℤ) + (B : ℤ) ^ 2 = 3 * (v : ℤ) ^ 4 →
    4 * (v : ℤ) ^ 4 = 243 * (u : ℤ) ^ 8 + ((B : ℤ) - (A : ℤ)) ^ 2 →
    (2 ∣ C → 16 ∣ A + B ∧ 2 ∣ u) →
    (¬ 2 ∣ C → Odd u) →
    A ^ 3 + B ^ 3 ≠ C ^ 4

/-- Unramified `5 ≤ p` (`¬ p ∣ C`) equal-exponent wall `A^p + B^p ≠ C^4` with `0 < A < B`,
`A + B = u^4`, `Φ_p(A, -B) = v^4`, `u * v = C`, `2 ≤ u`, `2*p + 1 ≤ v`, `v % (2*p) = 1`. -/
def H3 : Prop :=
  ∀ A B C p u v : ℕ, 0 < A → A < B → 2 ≤ C →
    p.Prime → 5 ≤ p →
    A.Coprime B → A.Coprime C → B.Coprime C →
    ¬ p ∣ C → 2 ≤ u → 2 * p + 1 ≤ v → u * v = C → u.Coprime v →
    Odd v → ¬ p ∣ v → (∀ r : ℕ, r.Prime → r ∣ v → r % (2 * p) = 1) → v % (2 * p) = 1 →
    ((3 ∣ C ∧ (A + B) % 3 = 0) ∨ (¬ 3 ∣ C ∧ (A + B) % 3 = 1)) →
    A + B = u ^ 4 →
    (∑ k ∈ Finset.range p, (A : ℤ) ^ k * (-(B : ℤ)) ^ (p - 1 - k)) = (v : ℤ) ^ 4 →
    (2 ∣ C → 16 ∣ A + B ∧ 2 ∣ u) →
    (¬ 2 ∣ C → Odd u) →
    A ^ p + B ^ p ≠ C ^ 4

/-- Ramified `5 ≤ p` (`p ∣ C`) equal-exponent wall `A^p + B^p ≠ C^4` with `0 < A < B`,
`A + B = p^3 * u^4`, `Φ_p(A, -B) = p * v^4`, `p * u * v = C`, `1 ≤ u`, `2*p + 1 ≤ v`, `v % (2*p) = 1`. -/
def H4 : Prop :=
  ∀ A B C p u v : ℕ, 0 < A → A < B → 2 ≤ C →
    p.Prime → 5 ≤ p →
    A.Coprime B → A.Coprime C → B.Coprime C →
    p ∣ C → 1 ≤ u → 2 * p + 1 ≤ v → p * u * v = C → u.Coprime v →
    Odd v → ¬ p ∣ v → (∀ r : ℕ, r.Prime → r ∣ v → r % (2 * p) = 1) → v % (2 * p) = 1 →
    ((3 ∣ C ∧ (A + B) % 3 = 0) ∨ (¬ 3 ∣ C ∧ (A + B) % 3 = 1)) →
    A + B = p ^ 3 * u ^ 4 →
    (∑ k ∈ Finset.range p, (A : ℤ) ^ k * (-(B : ℤ)) ^ (p - 1 - k)) = (p : ℤ) * (v : ℤ) ^ 4 →
    (2 ∣ C → 16 ∣ A + B ∧ 2 ∣ u) →
    (¬ 2 ∣ C → Odd u) →
    A ^ p + B ^ p ≠ C ^ 4

section Helpers

private theorem coprime_mul_eq_pow4 {a b c : ℕ} (hcop : a.Coprime b)
    (hmul : a * b = c ^ 4) : ∃ u v : ℕ, a = u ^ 4 ∧ b = v ^ 4 := by
  obtain ⟨u, hu⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.gcd_eq_one) hmul
  obtain ⟨v, hv⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.symm.gcd_eq_one)
    ((Nat.mul_comm b a).trans hmul)
  exact ⟨u, v, hu, hv⟩

private theorem not_even_and_odd {n : ℕ} (he : Even n) (ho : Odd n) : False := by
  obtain ⟨k, hk⟩ := he; obtain ⟨m, hm⟩ := ho; omega

private theorem alt_phi_mul_add (a b : ℕ) {p : ℕ} (hpodd : Odd p) :
    ((a : ℤ) + (b : ℤ)) * (∑ k ∈ Finset.range p, (a : ℤ) ^ k * (-(b : ℤ)) ^ (p - 1 - k)) =
    (a : ℤ) ^ p + (b : ℤ) ^ p := by
  have hp1 : 1 ≤ p := by obtain ⟨m, rfl⟩ := hpodd; omega
  have hgen : ∀ n : ℕ, 1 ≤ n →
      ((a : ℤ) + (b : ℤ)) * (∑ k ∈ Finset.range n, (a : ℤ) ^ k * (-(b : ℤ)) ^ (n - 1 - k)) =
      (a : ℤ) ^ n - (-(b : ℤ)) ^ n := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        simp only [Nat.zero_add, Finset.sum_range_one, Nat.sub_self, pow_zero, mul_one, pow_one]
        ring
      · have ih' := ih (by omega)
        have hstep : (∑ k ∈ Finset.range (m + 1), (a : ℤ) ^ k * (-(b : ℤ)) ^ (m - k)) =
            (-(b : ℤ)) * (∑ k ∈ Finset.range m, (a : ℤ) ^ k * (-(b : ℤ)) ^ (m - 1 - k)) +
            (a : ℤ) ^ m := by
          rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro k hk
          have hkm : k < m := Finset.mem_range.mp hk
          rw [show m - k = (m - 1 - k) + 1 by omega, pow_succ]
          ring
        rw [show m + 1 - 1 = m by omega, hstep]
        linear_combination (-(b : ℤ)) * ih'
  have h1 := hgen p hp1
  rw [hpodd.neg_pow] at h1
  linear_combination h1

private theorem alt_phi_odd {a b p : ℕ} (hab : a.Coprime b) (hpodd : Odd p) :
    (∑ k ∈ Finset.range p, (a : ℤ) ^ k * (-(b : ℤ)) ^ (p - 1 - k)) % 2 = 1 := by
  have hstep : ∀ m : ℕ,
      (∑ k ∈ Finset.range (m + 1), (a : ℤ) ^ k * (-(b : ℤ)) ^ (m - k)) =
      (-(b : ℤ)) * (∑ k ∈ Finset.range m, (a : ℤ) ^ k * (-(b : ℤ)) ^ (m - 1 - k)) +
      (a : ℤ) ^ m := by
    intro m
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    have hkm : k < m := Finset.mem_range.mp hk
    rw [show m - k = (m - 1 - k) + 1 by omega, pow_succ]
    ring
  have hp1 : 1 ≤ p := by obtain ⟨m, rfl⟩ := hpodd; omega
  have hp2 : (p : ℤ) % 2 = 1 := by exact_mod_cast Nat.odd_iff.mp hpodd
  have hnot_both : ¬ (a % 2 = 0 ∧ b % 2 = 0) := fun ⟨ha2, hb2⟩ => by
    have h2g : 2 ∣ Nat.gcd a b := Nat.dvd_gcd ⟨a / 2, by omega⟩ ⟨b / 2, by omega⟩
    rw [hab] at h2g; omega
  rcases (by omega : a % 2 = 0 ∨ a % 2 = 1) with ha2 | ha2 <;>
    rcases (by omega : b % 2 = 0 ∨ b % 2 = 1) with hb2 | hb2
  · omega
  · have hbZ : (-(b : ℤ)) % 2 = 1 := by omega
    have haux : ∀ n : ℕ, 1 ≤ n →
        (∑ k ∈ Finset.range n, (a : ℤ) ^ k * (-(b : ℤ)) ^ (n - 1 - k)) % 2 = 1 := by
      intro n hn
      induction n with
      | zero => omega
      | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0
          simp only [Nat.zero_add, Finset.sum_range_one, Nat.sub_self, pow_zero, mul_one]
          norm_num
        · have ham : ((a : ℤ) ^ m) % 2 = 0 := by
            obtain ⟨q, hq⟩ : ∃ q : ℕ, a = 2 * q := ⟨a / 2, by omega⟩
            obtain ⟨t, ht⟩ : 2 ∣ a ^ m := dvd_pow ⟨q, hq⟩ hm0
            have : (a : ℤ) ^ m = 2 * (t : ℤ) := by exact_mod_cast ht
            omega
          have hih := ih (by omega)
          have hmul : ((-(b : ℤ)) *
              (∑ k ∈ Finset.range m, (a : ℤ) ^ k * (-(b : ℤ)) ^ (m - 1 - k))) % 2 = 1 := by
            have h1 := Int.mul_emod (-(b : ℤ))
              (∑ k ∈ Finset.range m, (a : ℤ) ^ k * (-(b : ℤ)) ^ (m - 1 - k)) 2
            rw [hbZ, hih] at h1
            omega
          rw [show m + 1 - 1 = m by omega, hstep m]
          have h2 := Int.add_emod ((-(b : ℤ)) *
            (∑ k ∈ Finset.range m, (a : ℤ) ^ k * (-(b : ℤ)) ^ (m - 1 - k))) ((a : ℤ) ^ m) 2
          rw [hmul, ham] at h2
          omega
    exact haux p hp1
  · have hbZ : (-(b : ℤ)) % 2 = 0 := by omega
    have haux : ∀ n : ℕ, 1 ≤ n →
        (∑ k ∈ Finset.range n, (a : ℤ) ^ k * (-(b : ℤ)) ^ (n - 1 - k)) % 2 = 1 := by
      intro n hn
      induction n with
      | zero => omega
      | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0
          simp only [Nat.zero_add, Finset.sum_range_one, Nat.sub_self, pow_zero, mul_one]
          norm_num
        · have ham : ((a : ℤ) ^ m) % 2 = 1 := by
            have : (a ^ m) % 2 = 1 := Nat.odd_iff.mp ((Nat.odd_iff.mpr ha2).pow (n := m))
            exact_mod_cast this
          have hmul : ((-(b : ℤ)) *
              (∑ k ∈ Finset.range m, (a : ℤ) ^ k * (-(b : ℤ)) ^ (m - 1 - k))) % 2 = 0 := by
            have h1 := Int.mul_emod (-(b : ℤ))
              (∑ k ∈ Finset.range m, (a : ℤ) ^ k * (-(b : ℤ)) ^ (m - 1 - k)) 2
            rw [hbZ, zero_mul] at h1
            omega
          rw [show m + 1 - 1 = m by omega, hstep m]
          have h2 := Int.add_emod ((-(b : ℤ)) *
            (∑ k ∈ Finset.range m, (a : ℤ) ^ k * (-(b : ℤ)) ^ (m - 1 - k))) ((a : ℤ) ^ m) 2
          rw [hmul, ham] at h2
          omega
    exact haux p hp1
  · have hbZ : (-(b : ℤ)) % 2 = 1 := by omega
    have haux : ∀ n : ℕ,
        (∑ k ∈ Finset.range n, (a : ℤ) ^ k * (-(b : ℤ)) ^ (n - 1 - k)) % 2 = (n : ℤ) % 2 := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0; simp
        · have ham : ((a : ℤ) ^ m) % 2 = 1 := by
            have : (a ^ m) % 2 = 1 := Nat.odd_iff.mp ((Nat.odd_iff.mpr ha2).pow (n := m))
            exact_mod_cast this
          have hmul : ((-(b : ℤ)) *
              (∑ k ∈ Finset.range m, (a : ℤ) ^ k * (-(b : ℤ)) ^ (m - 1 - k))) % 2 = (m : ℤ) % 2 := by
            have h1 := Int.mul_emod (-(b : ℤ))
              (∑ k ∈ Finset.range m, (a : ℤ) ^ k * (-(b : ℤ)) ^ (m - 1 - k)) 2
            rw [hbZ, ih] at h1
            omega
          rw [show m + 1 - 1 = m by omega, hstep m]
          have h2 := Int.add_emod ((-(b : ℤ)) *
            (∑ k ∈ Finset.range m, (a : ℤ) ^ k * (-(b : ℤ)) ^ (m - 1 - k))) ((a : ℤ) ^ m) 2
          rw [hmul, ham] at h2
          push_cast; omega
    rw [haux p, hp2]

private theorem alt_phi_binom {a b p : ℕ} (ha : 0 < a) (hp : p.Prime) (hpodd : Odd p) (hp3 : 3 ≤ p) :
    ∃ T : ℤ,
      (∑ k ∈ Finset.range p, (a : ℤ) ^ k * (-(b : ℤ)) ^ (p - 1 - k)) =
        (p : ℤ) * (b : ℤ) ^ (p - 1) + ((a : ℤ) + (b : ℤ)) * T ∧
      ((p : ℤ) ∣ (a : ℤ) + (b : ℤ) → (p : ℤ) ∣ T) ∧
      ((p : ℤ) ∣ (∑ k ∈ Finset.range p, (a : ℤ) ^ k * (-(b : ℤ)) ^ (p - 1 - k)) ↔
        (p : ℤ) ∣ (a : ℤ) + (b : ℤ)) := by
  set d : ℤ := (a : ℤ) + (b : ℤ)
  set Phi : ℤ := ∑ k ∈ Finset.range p, (a : ℤ) ^ k * (-(b : ℤ)) ^ (p - 1 - k)
  have hd_ne : d ≠ 0 := by dsimp only [d]; omega
  have ha_eq : (a : ℤ) = d + (-(b : ℤ)) := by dsimp only [d]; ring
  have hbin : (a : ℤ) ^ p =
      ∑ r ∈ Finset.range (p + 1), d ^ r * (-(b : ℤ)) ^ (p - r) * (p.choose r : ℤ) := by
    rw [ha_eq]; exact add_pow d (-(b : ℤ)) p
  have hpeel1 : (a : ℤ) ^ p + (b : ℤ) ^ p =
      ∑ r ∈ Finset.range p, d ^ (r + 1) * (-(b : ℤ)) ^ (p - (r + 1)) * (p.choose (r + 1) : ℤ) := by
    rw [hbin, Finset.sum_range_succ', pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right,
      Nat.cast_one, mul_one, hpodd.neg_pow]
    ring
  have hp1_even : Even (p - 1) := by obtain ⟨k, rfl⟩ := hpodd; exact ⟨k, by omega⟩
  have hnb_even : (-(b : ℤ)) ^ (p - 1) = (b : ℤ) ^ (p - 1) := by
    obtain ⟨k, hk⟩ := hp1_even
    rw [hk, show k + k = 2 * k by omega, pow_mul, pow_mul, show (-(b : ℤ)) ^ 2 = (b : ℤ) ^ 2 by ring]
  have hpeel2 :
      (∑ r ∈ Finset.range p, d ^ (r + 1) * (-(b : ℤ)) ^ (p - (r + 1)) * (p.choose (r + 1) : ℤ)) =
      (∑ r ∈ Finset.range (p - 1), d ^ (r + 2) * (-(b : ℤ)) ^ (p - (r + 2)) * (p.choose (r + 2) : ℤ)) +
      d * ((p : ℤ) * (b : ℤ) ^ (p - 1)) := by
    have hrg : Finset.range p = Finset.range ((p - 1) + 1) := by congr 1; omega
    rw [hrg, Finset.sum_range_succ', pow_one, Nat.choose_one_right, hnb_even]
    ring
  set T : ℤ := ∑ r ∈ Finset.range (p - 1), d ^ r * (-(b : ℤ)) ^ (p - (r + 2)) * (p.choose (r + 2) : ℤ)
  have htail :
      (∑ r ∈ Finset.range (p - 1), d ^ (r + 2) * (-(b : ℤ)) ^ (p - (r + 2)) * (p.choose (r + 2) : ℤ)) =
      d * (d * T) := by
    dsimp only [T]
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [show r + 2 = r + 1 + 1 by omega, pow_succ, pow_succ]
    ring
  have hPhi_mul : d * Phi = (a : ℤ) ^ p + (b : ℤ) ^ p := alt_phi_mul_add a b hpodd
  have hPhi_eq : Phi = (p : ℤ) * (b : ℤ) ^ (p - 1) + d * T := by
    apply mul_left_cancel₀ hd_ne
    rw [hPhi_mul, hpeel1, hpeel2, htail]
    ring
  have hT_dvd : (p : ℤ) ∣ d → (p : ℤ) ∣ T := fun hpd => by
    apply Finset.dvd_sum
    intro r hr
    have hr_lt : r < p - 1 := Finset.mem_range.mp hr
    by_cases hlast : r + 2 < p
    · exact dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr (hp.dvd_choose_self (by omega) hlast)) _
    · have hr_pos : 1 ≤ r := by omega
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow hpd (Nat.ne_of_gt hr_pos)) _) _
  have hPhi_iff : (p : ℤ) ∣ Phi ↔ (p : ℤ) ∣ d := by
    set Smid : ℤ :=
      ∑ r ∈ Finset.range (p - 2), d ^ r * (-(b : ℤ)) ^ (p - (r + 2)) * (p.choose (r + 2) : ℤ)
    have hSmid_dvd : (p : ℤ) ∣ Smid := by
      apply Finset.dvd_sum
      intro r hr
      have hr_lt : r < p - 2 := Finset.mem_range.mp hr
      exact dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr (hp.dvd_choose_self (by omega) (by omega))) _
    have hT_peel : T = Smid + d ^ (p - 2) := by
      dsimp only [T, Smid]
      have hrg : Finset.range (p - 1) = Finset.range ((p - 2) + 1) := by congr 1; omega
      rw [hrg, Finset.sum_range_succ, show p - 2 + 2 = p by omega, Nat.sub_self, pow_zero,
        mul_one, Nat.choose_self, Nat.cast_one, mul_one]
    have hPhi_split : Phi = (p : ℤ) * (b : ℤ) ^ (p - 1) + d * Smid + d ^ (p - 1) := by
      have hd_pow : d * d ^ (p - 2) = d ^ (p - 1) := by
        rw [mul_comm, ← pow_succ, show p - 2 + 1 = p - 1 by omega]
      rw [hPhi_eq, hT_peel, mul_add, hd_pow, add_assoc]
    have hpref_dvd : (p : ℤ) ∣ (p : ℤ) * (b : ℤ) ^ (p - 1) + d * Smid :=
      dvd_add (dvd_mul_right (p : ℤ) _) (dvd_mul_of_dvd_right hSmid_dvd d)
    have hpZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    constructor
    · intro hpPhi
      have hpd_pow : (p : ℤ) ∣ d ^ (p - 1) := by
        have hsub : d ^ (p - 1) = Phi - ((p : ℤ) * (b : ℤ) ^ (p - 1) + d * Smid) := by
          linear_combination -hPhi_split
        rw [hsub]; exact dvd_sub hpPhi hpref_dvd
      exact hpZ.dvd_of_dvd_pow hpd_pow
    · intro hpd
      rw [hPhi_split]
      exact dvd_add hpref_dvd (dvd_pow hpd (by omega))
  exact ⟨T, hPhi_eq, hT_dvd, hPhi_iff⟩

private theorem prime_dvd_alt_phi_mod2p {a b p r : ℕ} (hp : p.Prime) (hpodd : Odd p)
    (hr : r.Prime) (hr2 : r ≠ 2) (hra : ¬ r ∣ a) (hrb : ¬ r ∣ b) (hrab : ¬ r ∣ a + b)
    (hd : r ∣ a ^ p + b ^ p) : r % (2 * p) = 1 := by
  have : Fact r.Prime := ⟨hr⟩
  have ha0 : (a : ZMod r) ≠ 0 := fun h0 => hra ((ZMod.natCast_eq_zero_iff a r).mp h0)
  have hb0 : (b : ZMod r) ≠ 0 := fun h0 => hrb ((ZMod.natCast_eq_zero_iff b r).mp h0)
  have hnb0 : -(b : ZMod r) ≠ 0 := neg_ne_zero.mpr hb0
  have hsum : (a : ZMod r) ^ p + (b : ZMod r) ^ p = 0 := by
    have h0 := (ZMod.natCast_eq_zero_iff (a ^ p + b ^ p) r).mpr hd
    simpa only [Nat.cast_add, Nat.cast_pow] using h0
  set w : ZMod r := (a : ZMod r) / (-(b : ZMod r))
  have hw0 : w ≠ 0 := div_ne_zero ha0 hnb0
  have hw1 : w ≠ 1 := fun h1 => by
    have habZ : (a : ZMod r) = -(b : ZMod r) := (div_eq_one_iff_eq hnb0).mp h1
    have h0 : ((a + b : ℕ) : ZMod r) = 0 := by push_cast; linear_combination habZ
    exact hrab ((ZMod.natCast_eq_zero_iff (a + b) r).mp h0)
  have hwp : w ^ p = 1 := by
    dsimp only [w]
    rw [div_pow, hpodd.neg_pow]
    have ha_eq : (a : ZMod r) ^ p = -((b : ZMod r) ^ p) := by linear_combination hsum
    rw [ha_eq]
    exact div_self (neg_ne_zero.mpr (pow_ne_zero p hb0))
  have hord : orderOf w = p := by
    rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hwp) with h | h
    · exact absurd (orderOf_eq_one_iff.mp h) hw1
    · exact h
  have hp_dvd : p ∣ r - 1 := hord ▸ ZMod.orderOf_dvd_card_sub_one hw0
  have h2_dvd : 2 ∣ r - 1 := by
    obtain ⟨k, hk⟩ := hr.odd_of_ne_two hr2
    exact ⟨k, by omega⟩
  have h2p_dvd : 2 * p ∣ r - 1 :=
    (Nat.coprime_two_left.mpr hpodd).mul_dvd_of_dvd_of_dvd h2_dvd hp_dvd
  obtain ⟨k, hk⟩ := h2p_dvd
  have hr2_le : 2 ≤ r := hr.two_le
  have hp2_le : 2 ≤ p := hp.two_le
  have hr_eq : r = 2 * p * k + 1 := by omega
  rw [hr_eq, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (by omega)

private theorem mod_eq_one_of_prime_dvd_mod_eq_one {m : ℕ} (hm : 2 ≤ m) :
    ∀ v : ℕ, 0 < v → (∀ r : ℕ, r.Prime → r ∣ v → r % m = 1) → v % m = 1 := by
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro hv hpr
    by_cases hv1 : v = 1
    · rw [hv1]; exact Nat.mod_eq_of_lt (by omega)
    · set r := v.minFac
      have hrp : r.Prime := Nat.minFac_prime hv1
      have hrv : r ∣ v := Nat.minFac_dvd v
      obtain ⟨d, hd⟩ := hrv
      have hd_pos : 0 < d := by
        by_contra h0; have : d = 0 := by omega
        rw [this, mul_zero] at hd; omega
      have hd_lt : d < v := by
        have hr2 : 2 ≤ r := hrp.two_le
        nlinarith only [hd, hd_pos, hr2]
      have hr1 : r % m = 1 := hpr r hrp ⟨d, hd⟩
      have hd1 : d % m = 1 :=
        ih d hd_lt hd_pos (fun l hl hld => hpr l hl (dvd_trans hld ⟨r, by rw [hd, mul_comm]⟩))
      rw [hd, Nat.mul_mod, hr1, hd1, mul_one]
      exact Nat.mod_eq_of_lt (by omega)

private theorem v_gt_one_ramified {a b p Q : ℕ} (hab_lt : a < b) (hp3 : 3 ≤ p)
    (hp3_ab : p ^ 3 ∣ a + b) (hQ_mul : (a + b) * Q = a ^ p + b ^ p) : p < Q := by
  have hab_pos : 0 < a + b := by omega
  have hp3_le : p ^ 3 ≤ a + b := Nat.le_of_dvd hab_pos hp3_ab
  have h2b : p ^ 3 < 2 * b := by omega
  have hp2 : 9 ≤ p ^ 2 := by nlinarith only [hp3]
  have hp3_ge : 9 * p ≤ p ^ 3 := by nlinarith only [hp2, hp3]
  have hb_ge : 4 * p ≤ b := by omega
  have hb2 : 2 * p < b ^ 2 := by nlinarith only [hp3, hb_ge]
  have hb3_le : b ^ 3 ≤ b ^ p := Nat.pow_le_pow_right (by omega) hp3
  have hb3_gt : p * (a + b) < b ^ 3 := by
    have h1 : p * (a + b) < p * (2 * b) := by nlinarith only [hp3, hab_lt]
    have h2 : p * (2 * b) = (2 * p) * b := by ring
    have h3 : (2 * p) * b < b ^ 2 * b := Nat.mul_lt_mul_of_pos_right hb2 (by omega)
    have h4 : b ^ 2 * b = b ^ 3 := by ring
    omega
  have hQ_gt : (a + b) * p < (a + b) * Q := by
    rw [hQ_mul, mul_comm]; omega
  exact Nat.lt_of_mul_lt_mul_left hQ_gt

private theorem v_gt_one_unramified {a b p Q : ℕ} (ha : 0 < a) (hab_lt : a < b) (hp3 : 3 ≤ p)
    (hQ_mul : (a + b) * Q = a ^ p + b ^ p) : 1 < Q := by
  have hb2 : 2 ≤ b := by omega
  have hb2_sq : 4 ≤ b ^ 2 := by nlinarith only [hb2]
  have hb3_gt : b < b ^ 3 := by nlinarith only [hb2, hb2_sq]
  have hb3_le : b ^ 3 ≤ b ^ p := Nat.pow_le_pow_right (by omega) hp3
  have ha1_le : a ≤ a ^ p := Nat.le_self_pow (by omega) a
  have hgt : a + b < a ^ p + b ^ p := by omega
  have hQ_gt : (a + b) * 1 < (a + b) * Q := by rw [mul_one, hQ_mul]; exact hgt
  exact Nat.lt_of_mul_lt_mul_left hQ_gt

private theorem lb_of_gt_one_mod {p v : ℕ} (_hp3 : 3 ≤ p) (hv1 : 1 < v)
    (hv_mod : v % (2 * p) = 1) : 2 * p + 1 ≤ v := by
  have hdiv := Nat.div_add_mod v (2 * p)
  rw [hv_mod] at hdiv
  have hq1 : 1 ≤ v / (2 * p) := by
    by_contra h0
    have h0' : v / (2 * p) = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp h0)
    rw [h0', mul_zero, zero_add] at hdiv; omega
  nlinarith only [hdiv, hq1]

private theorem solve_ordered (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4)
    {A B C p : ℕ} (hA : 0 < A) (hAB_lt : A < B) (hC2 : 2 ≤ C)
    (hp : p.Prime) (hp3 : 3 ≤ p) (hp35 : p = 3 ∨ 5 ≤ p)
    (hAB : A.Coprime B) (hAC : A.Coprime C) (hBC : B.Coprime C)
    (hmod3 : (3 ∣ C ∧ (A + B) % 3 = 0) ∨ (¬ 3 ∣ C ∧ (A + B) % 3 = 1))
    (heq : A ^ p + B ^ p = C ^ 4) : False := by
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  set PhiZ : ℤ := ∑ k ∈ Finset.range p, (A : ℤ) ^ k * (-(B : ℤ)) ^ (p - 1 - k)
  have hmulZ : ((A : ℤ) + (B : ℤ)) * PhiZ = (C : ℤ) ^ 4 := by
    rw [alt_phi_mul_add A B hpodd]; exact_mod_cast heq
  have hPhi_pos : 0 < PhiZ := by
    have hc4_pos : (0 : ℤ) < (C : ℤ) ^ 4 := pow_pos (by omega) 4
    have hab_pos : (0 : ℤ) < (A : ℤ) + (B : ℤ) := by omega
    nlinarith only [hmulZ, hc4_pos, hab_pos]
  set Q : ℕ := PhiZ.toNat
  have hQZ : (Q : ℤ) = PhiZ := Int.toNat_of_nonneg hPhi_pos.le
  have hQ_pos : 0 < Q := by omega
  have hprod : (A + B) * Q = C ^ 4 := by
    have hZ : (((A + B) * Q : ℕ) : ℤ) = ((C ^ 4 : ℕ) : ℤ) := by
      push_cast; rw [hQZ]; exact hmulZ
    exact_mod_cast hZ
  have hQ_odd : Odd Q := by
    have hPhi_mod : PhiZ % 2 = 1 := alt_phi_odd hAB hpodd
    apply Nat.odd_iff.mpr
    omega
  obtain ⟨T, hPhi_eq, hT_dvd, hPhi_iff⟩ := alt_phi_binom hA hp hpodd hp3
  change PhiZ = (p : ℤ) * (B : ℤ) ^ (p - 1) + ((A : ℤ) + (B : ℤ)) * T at hPhi_eq
  change (p : ℤ) ∣ (A : ℤ) + (B : ℤ) → (p : ℤ) ∣ T at hT_dvd
  change (p : ℤ) ∣ PhiZ ↔ (p : ℤ) ∣ (A : ℤ) + (B : ℤ) at hPhi_iff
  have hprime_dvd : ∀ r : ℕ, r.Prime → r ∣ A + B → r ∣ Q → r = p := by
    intro r hr hrab hrQ
    have hrabZ : (r : ℤ) ∣ (A : ℤ) + (B : ℤ) := by exact_mod_cast hrab
    have hrPhiZ : (r : ℤ) ∣ PhiZ := by rw [← hQZ]; exact_mod_cast hrQ
    have hr_pbZ : (r : ℤ) ∣ (p : ℤ) * (B : ℤ) ^ (p - 1) := by
      have : (p : ℤ) * (B : ℤ) ^ (p - 1) = PhiZ - ((A : ℤ) + (B : ℤ)) * T := by
        linear_combination -hPhi_eq
      rw [this]; exact dvd_sub hrPhiZ (dvd_mul_of_dvd_left hrabZ T)
    have hr_pb : r ∣ p * B ^ (p - 1) := by exact_mod_cast hr_pbZ
    rcases hr.dvd_mul.mp hr_pb with hrp | hrb
    · exact (Nat.prime_dvd_prime_iff_eq hr hp).mp hrp
    · exfalso
      have hrb' : r ∣ B := hr.dvd_of_dvd_pow hrb
      have hra' : r ∣ A := by
        have : A = (A + B) - B := by omega
        rw [this]; exact Nat.dvd_sub hrab hrb'
      exact hr.ne_one (Nat.eq_one_of_dvd_one (hAB ▸ Nat.dvd_gcd hra' hrb'))
  have h2c_ab : 2 ∣ C → 16 ∣ A + B := fun h2c => by
    have h16_dvd : 16 ∣ (A + B) * Q := by
      rw [hprod, show (16 : ℕ) = 2 ^ 4 by decide]; exact pow_dvd_pow_of_dvd h2c 4
    have hcop16 : (16 : ℕ).Coprime Q := by
      rw [show (16 : ℕ) = 2 ^ 4 by decide]
      exact (Nat.coprime_two_left.mpr hQ_odd).pow_left 4
    exact hcop16.dvd_of_dvd_mul_right h16_dvd
  have hprime_v_mod : ∀ {v : ℕ}, v ∣ Q → Odd v → ¬ p ∣ v →
      (∀ r : ℕ, r.Prime → r ∣ v → r % (2 * p) = 1) ∧ v % (2 * p) = 1 := by
    intro v hvQ hv_odd hp_nv
    have hv_pos : 0 < v := Nat.pos_of_dvd_of_pos hvQ hQ_pos
    have hpr : ∀ r : ℕ, r.Prime → r ∣ v → r % (2 * p) = 1 := fun r hr hrv => by
      have hrQ : r ∣ Q := dvd_trans hrv hvQ
      have hr2 : r ≠ 2 := by rintro rfl; obtain ⟨k, hk⟩ := hv_odd; obtain ⟨t, ht⟩ := hrv; omega
      have hrp : r ≠ p := by rintro rfl; exact hp_nv hrv
      have hrab : ¬ r ∣ A + B := fun h => hrp (hprime_dvd r hr h hrQ)
      have hrc : r ∣ C := hr.dvd_of_dvd_pow (by rw [← hprod]; exact dvd_mul_of_dvd_right hrQ (A + B))
      have hra : ¬ r ∣ A := fun h => hr.ne_one (Nat.eq_one_of_dvd_one (hAC ▸ Nat.dvd_gcd h hrc))
      have hrb : ¬ r ∣ B := fun h => hr.ne_one (Nat.eq_one_of_dvd_one (hBC ▸ Nat.dvd_gcd h hrc))
      have hd : r ∣ A ^ p + B ^ p := by rw [heq]; exact dvd_pow hrc (by decide)
      exact prime_dvd_alt_phi_mod2p hp hpodd hr hr2 hra hrb hrab hd
    exact ⟨hpr, mod_eq_one_of_prime_dvd_mod_eq_one (by omega) v hv_pos hpr⟩
  by_cases hpc : p ∣ C
  · have hp_not_b : ¬ p ∣ B := fun hpb =>
      hp.ne_one (Nat.eq_one_of_dvd_one (hBC ▸ Nat.dvd_gcd hpb hpc))
    have hpab : p ∣ A + B := by
      have hpc4 : p ∣ (A + B) * Q := by rw [hprod]; exact dvd_pow hpc (by decide)
      rcases hp.dvd_mul.mp hpc4 with h | h
      · exact h
      · have hZ : (p : ℤ) ∣ PhiZ := by rw [← hQZ]; exact_mod_cast h
        exact_mod_cast hPhi_iff.mp hZ
    have hpQ : p ∣ Q := by
      have hZ : (p : ℤ) ∣ PhiZ := hPhi_iff.mpr (by exact_mod_cast hpab)
      rw [← hQZ] at hZ; exact_mod_cast hZ
    obtain ⟨Q₁, hQ₁⟩ := hpQ
    have hp_not_Q₁ : ¬ p ∣ Q₁ := fun ⟨Q₂, hQ₂⟩ => by
      have hp2Phi : (p : ℤ) ^ 2 ∣ PhiZ := ⟨(Q₂ : ℤ), by rw [← hQZ, hQ₁, hQ₂]; push_cast; ring⟩
      have hpabZ : (p : ℤ) ∣ (A : ℤ) + (B : ℤ) := by exact_mod_cast hpab
      have hp2_dT : (p : ℤ) ^ 2 ∣ ((A : ℤ) + (B : ℤ)) * T := by
        rw [sq]; exact mul_dvd_mul hpabZ (hT_dvd hpabZ)
      have hp2_pbZ : (p : ℤ) ^ 2 ∣ (p : ℤ) * (B : ℤ) ^ (p - 1) := by
        have : (p : ℤ) * (B : ℤ) ^ (p - 1) = PhiZ - ((A : ℤ) + (B : ℤ)) * T := by
          linear_combination -hPhi_eq
        rw [this]; exact dvd_sub hp2Phi hp2_dT
      have hp2_pb : p ^ 2 ∣ p * B ^ (p - 1) := by exact_mod_cast hp2_pbZ
      obtain ⟨m, hm⟩ := hp2_pb
      have hpb_pow : p ∣ B ^ (p - 1) := ⟨m, by
        have h1 : p * B ^ (p - 1) = p * (p * m) := by rw [hm]; ring
        exact Nat.eq_of_mul_eq_mul_left hp.pos h1⟩
      exact hp_not_b (hp.dvd_of_dvd_pow hpb_pow)
    obtain ⟨c₁, hc₁⟩ := hpc
    have hdQ₁ : (A + B) * Q₁ = p ^ 3 * c₁ ^ 4 := by
      have h1 : p * ((A + B) * Q₁) = p * (p ^ 3 * c₁ ^ 4) := by
        calc p * ((A + B) * Q₁) = (A + B) * (p * Q₁) := by ring
          _ = (A + B) * Q := by rw [hQ₁]
          _ = C ^ 4 := hprod
          _ = (p * c₁) ^ 4 := by rw [hc₁]
          _ = p * (p ^ 3 * c₁ ^ 4) := by ring
      exact Nat.eq_of_mul_eq_mul_left hp.pos h1
    have hcop_p3_Q₁ : (p ^ 3).Coprime Q₁ :=
      (hp.coprime_iff_not_dvd.mpr hp_not_Q₁).pow_left 3
    have hp3_ab : p ^ 3 ∣ A + B := hcop_p3_Q₁.dvd_of_dvd_mul_right ⟨c₁ ^ 4, hdQ₁⟩
    obtain ⟨P, hP⟩ := hp3_ab
    have hPQ₁ : P * Q₁ = c₁ ^ 4 := by
      have h1 : p ^ 3 * (P * Q₁) = p ^ 3 * c₁ ^ 4 := by
        rw [← mul_assoc, ← hP]; exact hdQ₁
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 3) h1
    have hcop_PQ₁ : P.Coprime Q₁ := Nat.coprime_of_dvd fun r hr hrP hrQ₁ => by
      have hrab : r ∣ A + B := by rw [hP]; exact dvd_mul_of_dvd_right hrP (p ^ 3)
      have hrQ : r ∣ Q := by rw [hQ₁]; exact dvd_mul_of_dvd_right hrQ₁ p
      have hrp : r = p := hprime_dvd r hr hrab hrQ
      rw [hrp] at hrQ₁
      exact hp_not_Q₁ hrQ₁
    obtain ⟨u, v, hu_eq, hv_eq⟩ := coprime_mul_eq_pow4 hcop_PQ₁ hPQ₁
    have hu_pos : 1 ≤ u := by
      by_contra h0; have : u = 0 := by omega
      rw [this, zero_pow (by decide)] at hu_eq; rw [hu_eq, mul_zero] at hP; omega
    have hv_gt1 : 1 < v := by
      have hQp : p < Q := v_gt_one_ramified hAB_lt hp3 ⟨P, hP⟩ (hprod.trans heq.symm)
      have hv4_gt1 : 1 < v ^ 4 := by
        rw [hQ₁, hv_eq] at hQp
        by_contra hle
        have : p * v ^ 4 ≤ p * 1 := Nat.mul_le_mul_left p (by omega)
        omega
      by_contra hle; rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> norm_num at hv4_gt1
    have hv_odd : Odd v := by
      by_contra hne
      obtain ⟨t, ht⟩ := (Nat.not_odd_iff_even.mp hne).pow_of_ne_zero (by decide : 4 ≠ 0)
      exact not_even_and_odd ⟨p * t, by rw [hQ₁, hv_eq, ht]; ring⟩ hQ_odd
    have hp_not_v : ¬ p ∣ v := fun h => hp_not_Q₁ (by rw [hv_eq]; exact dvd_pow h (by decide))
    have hcop_uv : u.Coprime v := Nat.coprime_of_dvd fun r hr hru hrv =>
      hr.ne_one (Nat.eq_one_of_dvd_one (hcop_PQ₁ ▸
        Nat.dvd_gcd (hu_eq.symm ▸ dvd_pow hru (by decide)) (hv_eq.symm ▸ dvd_pow hrv (by decide))))
    have hprod_c : p * u * v = C := by
      have hpow : (u * v) ^ 4 = c₁ ^ 4 := by rw [mul_pow, ← hu_eq, ← hv_eq, hPQ₁]
      have huv_c₁ : u * v = c₁ := (Nat.pow_left_inj (by decide : 4 ≠ 0)).mp hpow
      rw [hc₁, ← huv_c₁]; ring
    have hv_dvd_Q : v ∣ Q := by
      rw [hQ₁, hv_eq]; exact dvd_mul_of_dvd_right (dvd_pow_self v (by decide)) p
    obtain ⟨hpr_v, hv_mod⟩ := hprime_v_mod hv_dvd_Q hv_odd hp_not_v
    have hv_lb : 2 * p + 1 ≤ v := lb_of_gt_one_mod hp3 hv_gt1 hv_mod
    have h2c_lock : 2 ∣ C → 16 ∣ A + B ∧ 2 ∣ u := fun h2c => by
      refine ⟨h2c_ab h2c, ?_⟩
      have h2_puv : 2 ∣ p * u * v := by rw [hprod_c]; exact h2c
      have h2_pu : 2 ∣ p * u := (Nat.coprime_two_left.mpr hv_odd).dvd_of_dvd_mul_right h2_puv
      exact (Nat.coprime_two_left.mpr hpodd).dvd_of_dvd_mul_left h2_pu
    have hnc_lock : ¬ 2 ∣ C → Odd u := fun hnc => by
      by_contra hne
      obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp hne
      exact hnc ⟨p * t * v, by rw [← hprod_c, ht]; ring⟩
    have hPhi_v : PhiZ = (p : ℤ) * (v : ℤ) ^ 4 := by
      rw [← hQZ, hQ₁, hv_eq]; push_cast; rfl
    rcases hp35 with rfl | hp5
    · have hPhi3 : PhiZ = (A : ℤ) ^ 2 - (A : ℤ) * (B : ℤ) + (B : ℤ) ^ 2 := by
        dsimp only [PhiZ]
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
        norm_num; ring
      have hQ3 : (A : ℤ) ^ 2 - (A : ℤ) * (B : ℤ) + (B : ℤ) ^ 2 = 3 * (v : ℤ) ^ 4 := by
        rw [← hPhi3]; simpa using hPhi_v
      have hA3 : A + B = 27 * u ^ 4 := by rw [hP, hu_eq]; ring
      have hA3Z : (A : ℤ) + (B : ℤ) = 27 * (u : ℤ) ^ 4 := by exact_mod_cast hA3
      have hbruin : 4 * (v : ℤ) ^ 4 = 243 * (u : ℤ) ^ 8 + ((B : ℤ) - (A : ℤ)) ^ 2 := by
        have h12 : 3 * (4 * (v : ℤ) ^ 4) = 3 * (243 * (u : ℤ) ^ 8 + ((B : ℤ) - (A : ℤ)) ^ 2) := by
          linear_combination -4 * hQ3 + ((A : ℤ) + (B : ℤ) + 27 * (u : ℤ) ^ 4) * hA3Z
        omega
      have hmod3_ram : (A + B) % 3 = 0 := by omega
      have hC21 : 21 ≤ C := by nlinarith only [hprod_c, hu_pos, hv_lb]
      exact h2 A B C u v hA hAB_lt hC21 hAB hAC hBC ⟨c₁, hc₁⟩ hmod3_ram hu_pos hv_lb hprod_c
        hcop_uv hv_odd hp_not_v hpr_v hv_mod hA3 hQ3 hbruin h2c_lock hnc_lock heq
    · exact h4 A B C p u v hA hAB_lt hC2 hp hp5 hAB hAC hBC ⟨c₁, hc₁⟩ hu_pos hv_lb hprod_c
        hcop_uv hv_odd hp_not_v hpr_v hv_mod hmod3 (by rw [← hu_eq]; exact hP) hPhi_v
        h2c_lock hnc_lock heq
  · have hcop_abQ : (A + B).Coprime Q := Nat.coprime_of_dvd fun r hr hrab hrQ => by
      have hrp : r = p := hprime_dvd r hr hrab hrQ
      rw [hrp] at hrab
      exact hpc (hp.dvd_of_dvd_pow (by rw [← hprod]; exact dvd_mul_of_dvd_left hrab Q))
    obtain ⟨u, v, hu_eq, hv_eq⟩ := coprime_mul_eq_pow4 hcop_abQ hprod
    have hu_ge2 : 2 ≤ u := by
      by_contra hle; rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> norm_num at hu_eq <;> omega
    have hv_gt1 : 1 < v := by
      have hQ1 : 1 < Q := v_gt_one_unramified hA hAB_lt hp3 (hprod.trans heq.symm)
      rw [hv_eq] at hQ1
      by_contra hle; rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> norm_num at hQ1
    have hv_odd : Odd v := by
      by_contra hne
      exact not_even_and_odd
        (hv_eq.symm ▸ (Nat.not_odd_iff_even.mp hne).pow_of_ne_zero (by decide)) hQ_odd
    have hp_not_v : ¬ p ∣ v := fun h => hpc (hp.dvd_of_dvd_pow
      (by rw [← hprod, hv_eq]; exact dvd_mul_of_dvd_right (dvd_pow h (by decide)) (A + B)))
    have hcop_uv : u.Coprime v := Nat.coprime_of_dvd fun r hr hru hrv =>
      hr.ne_one (Nat.eq_one_of_dvd_one (hcop_abQ ▸
        Nat.dvd_gcd (hu_eq.symm ▸ dvd_pow hru (by decide)) (hv_eq.symm ▸ dvd_pow hrv (by decide))))
    have hprod_c : u * v = C :=
      (Nat.pow_left_inj (by decide : 4 ≠ 0)).mp (by rw [mul_pow, ← hu_eq, ← hv_eq, hprod])
    have hv_dvd_Q : v ∣ Q := by rw [hv_eq]; exact dvd_pow_self v (by decide)
    obtain ⟨hpr_v, hv_mod⟩ := hprime_v_mod hv_dvd_Q hv_odd hp_not_v
    have hv_lb : 2 * p + 1 ≤ v := lb_of_gt_one_mod hp3 hv_gt1 hv_mod
    have h2c_lock : 2 ∣ C → 16 ∣ A + B ∧ 2 ∣ u := fun h2c => by
      refine ⟨h2c_ab h2c, ?_⟩
      have h2_uv : 2 ∣ u * v := by rw [hprod_c]; exact h2c
      exact (Nat.coprime_two_left.mpr hv_odd).dvd_of_dvd_mul_right h2_uv
    have hnc_lock : ¬ 2 ∣ C → Odd u := fun hnc => by
      by_contra hne
      obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp hne
      exact hnc ⟨t * v, by rw [← hprod_c, ht]; ring⟩
    have hPhi_v : PhiZ = (v : ℤ) ^ 4 := by
      rw [← hQZ, hv_eq]; push_cast; rfl
    rcases hp35 with rfl | hp5
    · have hPhi3 : PhiZ = (A : ℤ) ^ 2 - (A : ℤ) * (B : ℤ) + (B : ℤ) ^ 2 := by
        dsimp only [PhiZ]
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
        norm_num; ring
      have hQ3 : (A : ℤ) ^ 2 - (A : ℤ) * (B : ℤ) + (B : ℤ) ^ 2 = (v : ℤ) ^ 4 := by
        rw [← hPhi3]; exact hPhi_v
      have hA3Z : (A : ℤ) + (B : ℤ) = (u : ℤ) ^ 4 := by exact_mod_cast hu_eq
      have hbruin : 4 * (v : ℤ) ^ 4 = (u : ℤ) ^ 8 + 3 * ((B : ℤ) - (A : ℤ)) ^ 2 := by
        linear_combination -4 * hQ3 + ((A : ℤ) + (B : ℤ) + (u : ℤ) ^ 4) * hA3Z
      have hmod3_unram : (A + B) % 3 = 1 := by
        rcases hmod3 with ⟨h3c, _⟩ | ⟨_, h1⟩
        · exact absurd h3c hpc
        · exact h1
      have hC14 : 14 ≤ C := by nlinarith only [hprod_c, hu_ge2, hv_lb]
      exact h1 A B C u v hA hAB_lt hC14 hAB hAC hBC hpc hmod3_unram hu_ge2 hv_lb hprod_c
        hcop_uv hv_odd hp_not_v hpr_v hv_mod hu_eq hQ3 hbruin h2c_lock hnc_lock heq
    · exact h3 A B C p u v hA hAB_lt hC2 hp hp5 hAB hAC hBC hpc hu_ge2 hv_lb hprod_c
        hcop_uv hv_odd hp_not_v hpr_v hv_mod hmod3 hu_eq hPhi_v h2c_lock hnc_lock heq

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R2.H1 := by
  intro h1 h2 h3 h4 A B C p hA hB hC2 hp hp3 hp35 hAB hAC hBC hAneB hmod3 _hpar heq
  rcases lt_or_gt_of_ne hAneB with hlt | hgt
  · exact solve_ordered h1 h2 h3 h4 (by omega) hlt hC2 hp hp3 hp35 hAB hAC hBC hmod3 heq
  · exact solve_ordered h1 h2 h3 h4 (by omega) hgt hC2 hp hp3 hp35 hAB.symm hBC hAC
      (by rwa [add_comm B A]) (by rw [add_comm]; exact heq)

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R2_H1_R1
