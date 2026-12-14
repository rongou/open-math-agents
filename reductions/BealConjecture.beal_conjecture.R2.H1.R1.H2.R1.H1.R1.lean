import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R2.H1.R1.H2.R1.H1.R1
-- of step BealConjecture.beal_conjecture.R2.H1.R1.H2.R1.H1
-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

/-!
# Full LTE Elimination of `Even x ∧ Even k`, 2-Adic Barlow-Abel Descent, and Modular Splitting
Reduction of `BealConjecture.beal_conjecture.R2.H1.R1.H2.R1.H1`

Proves unconditionally in `main` for `a^x + b^y = p^k` (`Even a`, `Odd b`, `Nat.Coprime a b`,
`Nat.Coprime x y`, `2 < x, y, k`, `2 < p` prime):
1. **Complete elimination of `Even x ∧ Even k` (zero hypothesis needed):**
   Writing `x = 2*i`, `k = 2*l`, odd coprime factoring of `b^y = (p^l - a^i)(p^l + a^i)` yields
   `u^y + v^y = 2*p^l` with `0 < u < v`, `Odd u`, `Odd v`, `p ∤ u`. Evaluating the alternating
   cofactor `altSum u v` modulo `p` forces `p ∣ y`; setting `y = p*y₁`, `U = u^y₁`, `V = v^y₁`
   with `U + V = 2*p^s`, exact binomial expansion of `(2*p^s - U)^p + U^p` proves
   `p^(s+2) ∤ U^p + V^p`, forcing `l = s + 1` and contradicting `V^(p-1) < 2*p < (p+1)^2`.
2. **`H1` (`Even x ∧ Odd y ∧ Odd k`):** Enriched with `b % 8 = p % 8` and
   `Nat.ModEq (2 ^ (2 * i)) (b ^ y) (p ^ k)`.
3. **`H2` (`Odd x ∧ Even y ∧ Even k`):** Full 2-adic Barlow-Abel `x`-th power descent on
   `a^x = (p^l - b^j)(p^l + b^j)`, halving `2*l → l` into `v^x + 2^(x-2)*u₀^x = p^l` with
   `2*u₀*v = a`, `Odd v`, `Nat.Coprime (2*u₀) v`, and
   `b^j + 2^(x-2)*u₀^x = v^x ∨ v^x + b^j = 2^(x-2)*u₀^x`.
4. **`H3` (`Odd x ∧ Even y ∧ Odd k`):** Enriched with `p % 8 = 1` and the full `2^(s+2)`
   congruence tower via `prime_modEq_of_even_odd`.
5. **`H4` (`Odd x ∧ Odd y`):** Enriched with `Nat.ModEq (2 ^ x) (b ^ y) (p ^ k)`,
   `Odd k → b % 8 = p % 8`, and `Even k → b % 8 = 1`.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1_H1_R1

/-- Even `x`, odd `y`, odd `k` branch (since `Even x ∧ Even k` is eliminated unconditionally),
enriched with `b % 8 = p % 8` and `Nat.ModEq (2 ^ (2 * i)) (b ^ y) (p ^ k)`. -/
def H1 : Prop :=
  ∀ {a b i y p k : ℕ}, 0 < a → 0 < b → 2 ≤ i → 3 ≤ y → 3 ≤ k →
    Nat.Coprime a b → Even a → Odd b →
    (¬ ∃ s : ℕ, 0 < s ∧ a = 2 ^ s) → (¬ ∃ s : ℕ, 0 < s ∧ b = 2 ^ s) →
    2 < p → p.Prime → Odd y → Odd k → Nat.Coprime (2 * i) y →
    b % 8 = p % 8 → Nat.ModEq (2 ^ (2 * i)) (b ^ y) (p ^ k) →
    a ^ (2 * i) + b ^ y ≠ p ^ k

/-- Odd `x`, even `y = 2 * j`, even `k = 2 * l` branch after 2-adic Barlow-Abel `x`-th power
descent: `a = 2 * u₀ * v`, `Odd v`, `Nat.Coprime (2 * u₀) v`, `v^x + 2^(x-2)*u₀^x = p^l`,
and `b^j + 2^(x-2)*u₀^x = v^x ∨ v^x + b^j = 2^(x-2)*u₀^x`. -/
def H2 : Prop :=
  ∀ {u₀ v x b j p l : ℕ}, 0 < u₀ → 0 < v → Odd v → Nat.Coprime (2 * u₀) v →
    3 ≤ x → Odd x → 0 < b → Odd b → 2 ≤ j → Nat.Coprime x (2 * j) →
    Nat.Coprime (2 * u₀ * v) b →
    (¬ ∃ s : ℕ, 0 < s ∧ 2 * u₀ * v = 2 ^ s) → (¬ ∃ s : ℕ, 0 < s ∧ b = 2 ^ s) →
    2 < p → p.Prime → 2 ≤ l →
    (b ^ j + 2 ^ (x - 2) * u₀ ^ x = v ^ x ∨ v ^ x + b ^ j = 2 ^ (x - 2) * u₀ ^ x) →
    v ^ x + 2 ^ (x - 2) * u₀ ^ x ≠ p ^ l

/-- Odd `x`, even `y`, odd `k` branch, enriched with `p % 8 = 1` and the full `2^(s+2)`
congruence tower. -/
def H3 : Prop :=
  ∀ {a b x y p k : ℕ}, 0 < a → 0 < b → 3 ≤ x → 4 ≤ y → 3 ≤ k →
    Nat.Coprime a b → Even a → Odd b →
    (¬ ∃ s : ℕ, 0 < s ∧ a = 2 ^ s) → (¬ ∃ s : ℕ, 0 < s ∧ b = 2 ^ s) →
    2 < p → p.Prime → Odd x → Even y → Odd k → Nat.Coprime x y →
    p % 8 = 1 →
    (∀ s : ℕ, 1 ≤ s → s + 2 ≤ x → 2 ^ s ∣ y → Nat.ModEq (2 ^ (s + 2)) p 1) →
    a ^ x + b ^ y ≠ p ^ k

/-- Odd `x`, odd `y` branch, enriched with `Nat.ModEq (2 ^ x) (b ^ y) (p ^ k)` and the
`Odd k` / `Even k` mod-8 obstructions. -/
def H4 : Prop :=
  ∀ {a b x y p k : ℕ}, 0 < a → 0 < b → 3 ≤ x → 3 ≤ y → 3 ≤ k →
    Nat.Coprime a b → Even a → Odd b →
    (¬ ∃ s : ℕ, 0 < s ∧ a = 2 ^ s) → (¬ ∃ s : ℕ, 0 < s ∧ b = 2 ^ s) →
    2 < p → p.Prime → Odd x → Odd y → Nat.Coprime x y →
    Nat.ModEq (2 ^ x) (b ^ y) (p ^ k) →
    (Odd k → b % 8 = p % 8) →
    (Even k → b % 8 = 1) →
    a ^ x + b ^ y ≠ p ^ k

section Helpers

private theorem coprime_mul_eq_pow_both {a b c e : ℕ} (hcop : a.Coprime b)
    (hmul : a * b = c ^ e) : ∃ u v : ℕ, a = u ^ e ∧ b = v ^ e := by
  obtain ⟨u, hu⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.gcd_eq_one) hmul
  obtain ⟨v, hv⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.symm.gcd_eq_one)
    ((Nat.mul_comm b a).trans hmul)
  exact ⟨u, v, hu, hv⟩

private theorem odd_sq_mod8 {n : ℕ} (hn : Odd n) : n ^ 2 % 8 = 1 := by
  obtain ⟨k, rfl⟩ := hn
  rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with h0 | h1
  · obtain ⟨t, ht⟩ : ∃ t, k = 2 * t := ⟨k / 2, by omega⟩
    have : (2 * k + 1) ^ 2 = 8 * (2 * t ^ 2 + t) + 1 := by rw [ht]; ring
    omega
  · obtain ⟨t, ht⟩ : ∃ t, k = 2 * t + 1 := ⟨k / 2, by omega⟩
    have : (2 * k + 1) ^ 2 = 8 * (2 * t ^ 2 + 3 * t + 1) + 1 := by rw [ht]; ring
    omega

private theorem odd_pow_odd_mod8 {n e : ℕ} (hn : Odd n) (he : Odd e) :
    n ^ e % 8 = n % 8 := by
  obtain ⟨m, rfl⟩ := he
  have hsq : n ^ 2 % 8 = 1 := odd_sq_mod8 hn
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add, Nat.mul_mod, ih, hsq, mul_one]
    omega

private theorem odd_pow_even_mod8 {n e : ℕ} (hn : Odd n) (he : Even e) :
    n ^ e % 8 = 1 := by
  obtain ⟨m, rfl⟩ := he.two_dvd
  rw [Nat.mul_comm, pow_mul]
  exact odd_sq_mod8 (hn.pow (n := m))

private theorem even_pow_modEq {a b x y p k : ℕ} (ha : Even a)
    (heq : a ^ x + b ^ y = p ^ k) : Nat.ModEq (2 ^ x) (b ^ y) (p ^ k) := by
  have h2a : 2 ^ x ∣ a ^ x := pow_dvd_pow_of_dvd ha.two_dvd x
  have h0 := h2a.modEq_zero_nat.add (Nat.ModEq.refl (b ^ y))
  rw [heq, zero_add] at h0
  exact h0.symm

private theorem mod8_of_even_left {a b x y p k : ℕ} (ha : Even a) (hx3 : 3 ≤ x)
    (heq : a ^ x + b ^ y = p ^ k) : b ^ y % 8 = p ^ k % 8 := by
  have h8 : 8 ∣ a ^ x :=
    (show 8 ∣ 2 ^ x from (show 8 = 2 ^ 3 by decide) ▸ Nat.pow_dvd_pow 2 hx3).trans
      (pow_dvd_pow_of_dvd ha.two_dvd x)
  obtain ⟨q, hq⟩ := h8
  have := congrArg (fun t => t % 8) heq
  rw [hq] at this
  omega

private def altSum (u v : ℤ) : ℕ → ℤ
  | 0 => 1
  | m + 1 => u ^ (2 * m + 2) - u ^ (2 * m + 1) * v + v ^ 2 * altSum u v m

private theorem altSum_mul (u v : ℤ) : ∀ m : ℕ,
    (u + v) * altSum u v m = u ^ (2 * m + 1) + v ^ (2 * m + 1)
  | 0 => by simp [altSum]
  | m + 1 => by
    have ih := altSum_mul u v m
    simp only [altSum]
    linear_combination v ^ 2 * ih

private theorem altSum_zmod {p : ℕ} {u v : ℤ} (hvu : (v : ZMod p) = -(u : ZMod p)) :
    ∀ m : ℕ, ((altSum u v m : ℤ) : ZMod p) = ((2 * m + 1 : ℕ) : ZMod p) * (u : ZMod p) ^ (2 * m)
  | 0 => by simp [altSum]
  | m + 1 => by
    have ih := altSum_zmod hvu m
    simp only [altSum]
    push_cast at ih ⊢
    rw [hvu, ih]
    ring

private theorem prime_pow_add_two_not_dvd {U V p s : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (hp_odd : Odd p) (hs : 1 ≤ s)
    (hpu : ¬ p ∣ U) (hsum : U + V = 2 * p ^ s) :
    ¬ p ^ (s + 2) ∣ U ^ p + V ^ p := by
  intro hdvd_nat
  set M : ℤ := 2 * (p : ℤ) ^ s
  have hVZ : (V : ℤ) = M + (-(U : ℤ)) := by
    have hZ : (U : ℤ) + (V : ℤ) = M := by dsimp only [M]; exact_mod_cast hsum
    linarith
  have hbin : (V : ℤ) ^ p =
      ∑ r ∈ Finset.range (p + 1), M ^ r * (-(U : ℤ)) ^ (p - r) * (p.choose r : ℤ) := by
    rw [hVZ]
    exact add_pow M (-(U : ℤ)) p
  have hpeel1 : (V : ℤ) ^ p =
      (∑ r ∈ Finset.range p, M ^ (r + 1) * (-(U : ℤ)) ^ (p - (r + 1)) * (p.choose (r + 1) : ℤ)) +
      M ^ 0 * (-(U : ℤ)) ^ (p - 0) * (p.choose 0 : ℤ) := by
    rw [hbin, Finset.sum_range_succ']
  have hneg_odd : (-(U : ℤ)) ^ p = -(U : ℤ) ^ p := by
    obtain ⟨k, hk⟩ := hp_odd
    rw [hk, pow_succ, pow_mul]
    ring
  have hneg_even : (-(U : ℤ)) ^ (p - 1) = (U : ℤ) ^ (p - 1) := by
    obtain ⟨k, hk⟩ := hp_odd
    rw [show p - 1 = 2 * k by omega, pow_mul]
    ring
  have hr0 : M ^ 0 * (-(U : ℤ)) ^ (p - 0) * (p.choose 0 : ℤ) = -(U : ℤ) ^ p := by
    rw [pow_zero, one_mul, Nat.sub_zero, hneg_odd, Nat.choose_zero_right, Nat.cast_one, mul_one]
  have hpeel2 :
      (∑ r ∈ Finset.range p, M ^ (r + 1) * (-(U : ℤ)) ^ (p - (r + 1)) * (p.choose (r + 1) : ℤ)) =
      (∑ r ∈ Finset.range (p - 1), M ^ (r + 2) * (-(U : ℤ)) ^ (p - (r + 2)) * (p.choose (r + 2) : ℤ)) +
      M ^ 1 * (-(U : ℤ)) ^ (p - 1) * (p.choose 1 : ℤ) := by
    have hrg : Finset.range p = Finset.range ((p - 1) + 1) := by congr 1; omega
    rw [hrg, Finset.sum_range_succ']
  have hr1 : M ^ 1 * (-(U : ℤ)) ^ (p - 1) * (p.choose 1 : ℤ) =
      2 * (p : ℤ) ^ (s + 1) * (U : ℤ) ^ (p - 1) := by
    rw [pow_one, hneg_even, Nat.choose_one_right]
    dsimp only [M]
    ring
  set S : ℤ := ∑ r ∈ Finset.range (p - 1),
      M ^ (r + 2) * (-(U : ℤ)) ^ (p - (r + 2)) * (p.choose (r + 2) : ℤ)
  have hUV : (U : ℤ) ^ p + (V : ℤ) ^ p = 2 * (p : ℤ) ^ (s + 1) * (U : ℤ) ^ (p - 1) + S := by
    have h1 : (V : ℤ) ^ p = S + 2 * (p : ℤ) ^ (s + 1) * (U : ℤ) ^ (p - 1) + (-(U : ℤ) ^ p) := by
      rw [hpeel1, hpeel2, hr0, hr1]
    linarith
  have hS_dvd : (p : ℤ) ^ (s + 2) ∣ S := by
    apply Finset.dvd_sum
    intro r hr
    have hr_lt : r < p - 1 := Finset.mem_range.mp hr
    have hps_M : (p : ℤ) ^ s ∣ M := ⟨2, by dsimp only [M]; ring⟩
    by_cases hlast : r + 2 < p
    · have hc : (p : ℤ) ∣ (p.choose (r + 2) : ℤ) :=
        Int.natCast_dvd_natCast.mpr (hp.dvd_choose_self (by omega) hlast)
      have hM2 : (p : ℤ) ^ (2 * s) ∣ M ^ (r + 2) := by
        have h1 : ((p : ℤ) ^ s) ^ 2 ∣ M ^ 2 := pow_dvd_pow_of_dvd hps_M 2
        have h2 : M ^ 2 ∣ M ^ (r + 2) := pow_dvd_pow M (by omega)
        rw [← pow_mul, Nat.mul_comm s 2] at h1
        exact h1.trans h2
      have hmul : (p : ℤ) ^ (2 * s + 1) ∣ M ^ (r + 2) * (p.choose (r + 2) : ℤ) := by
        rw [pow_succ]
        exact mul_dvd_mul hM2 hc
      have hle : (p : ℤ) ^ (s + 2) ∣ (p : ℤ) ^ (2 * s + 1) := pow_dvd_pow (p : ℤ) (by omega)
      have hterm : (p : ℤ) ^ (s + 2) ∣ M ^ (r + 2) * (p.choose (r + 2) : ℤ) * (-(U : ℤ)) ^ (p - (r + 2)) :=
        dvd_mul_of_dvd_left (hle.trans hmul) _
      simpa only [mul_assoc, mul_comm ((-(U : ℤ)) ^ (p - (r + 2)))] using hterm
    · have hrp : r + 2 = p := by omega
      have hMp : (p : ℤ) ^ (p * s) ∣ M ^ (r + 2) := by
        rw [hrp]
        have h1 : ((p : ℤ) ^ s) ^ p ∣ M ^ p := pow_dvd_pow_of_dvd hps_M p
        rwa [← pow_mul, Nat.mul_comm s p] at h1
      have hle : (p : ℤ) ^ (s + 2) ∣ (p : ℤ) ^ (p * s) :=
        pow_dvd_pow (p : ℤ) (by nlinarith)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hle.trans hMp) _) _
  have hdvd_Z : (p : ℤ) ^ (s + 2) ∣ (U : ℤ) ^ p + (V : ℤ) ^ p := by
    exact_mod_cast hdvd_nat
  have hmid_Z : (p : ℤ) ^ (s + 2) ∣ 2 * (p : ℤ) ^ (s + 1) * (U : ℤ) ^ (p - 1) := by
    have hsub := dvd_sub hdvd_Z hS_dvd
    rwa [hUV, add_sub_cancel_right] at hsub
  have hmid_nat : p ^ (s + 2) ∣ 2 * p ^ (s + 1) * U ^ (p - 1) := by
    exact_mod_cast hmid_Z
  obtain ⟨c, hc⟩ := hmid_nat
  have hmul_eq : p ^ (s + 1) * (2 * U ^ (p - 1)) = p ^ (s + 1) * (p * c) := by
    have h1 : p ^ (s + 2) = p ^ (s + 1) * p := pow_succ p (s + 1)
    rw [h1] at hc
    rw [show p ^ (s + 1) * (2 * U ^ (p - 1)) = 2 * p ^ (s + 1) * U ^ (p - 1) by ring, hc]
    ring
  have hpdvd : p ∣ 2 * U ^ (p - 1) :=
    ⟨c, Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos (s + 1)) hmul_eq⟩
  rcases hp.dvd_mul.mp hpdvd with hp2 | hpU
  · have := Nat.le_of_dvd (by decide) hp2
    omega
  · exact hpu (hp.dvd_of_dvd_pow hpU)

private theorem no_pow_add_pow_eq_two_mul_prime_pow {u v y p l : ℕ}
    (hu : 0 < u) (huv : u < v) (hu_odd : Odd u) (hv_odd : Odd v)
    (hy3 : 3 ≤ y) (hy_odd : Odd y) (hp : p.Prime) (hp3 : 3 ≤ p)
    (hpu : ¬ p ∣ u) (heq : u ^ y + v ^ y = 2 * p ^ l) : False := by
  have hp_odd : Odd p := hp.eq_two_or_odd'.resolve_left (by omega)
  have hpy : p ∣ y := by
    obtain ⟨m, rfl⟩ := hy_odd
    set Q : ℤ := altSum (u : ℤ) (v : ℤ) m
    have hmulZ : ((u : ℤ) + (v : ℤ)) * Q = 2 * (p : ℤ) ^ l := by
      have h1 := altSum_mul (u : ℤ) (v : ℤ) m
      have h2 : (u : ℤ) ^ (2 * m + 1) + (v : ℤ) ^ (2 * m + 1) = 2 * (p : ℤ) ^ l := by
        exact_mod_cast heq
      dsimp only [Q]; linarith
    obtain ⟨D, hD⟩ : ∃ D : ℕ, u + v = 2 * D := (hu_odd.add_odd hv_odd).two_dvd
    have hv3 : 3 ≤ v := by
      obtain ⟨ku, rfl⟩ := hu_odd; obtain ⟨kv, rfl⟩ := hv_odd; omega
    have hD2 : 2 ≤ D := by omega
    have hDQ_Z : (D : ℤ) * Q = (p : ℤ) ^ l := by
      have hDZ : (u : ℤ) + (v : ℤ) = 2 * (D : ℤ) := by exact_mod_cast hD
      rw [hDZ] at hmulZ
      linarith
    have hQ_pos : 0 < Q := by
      by_contra hle
      have hpl : (0 : ℤ) < (p : ℤ) ^ l := pow_pos (by omega) l
      have hDn : (0 : ℤ) < (D : ℤ) := by omega
      nlinarith
    have hDQ : D * Q.natAbs = p ^ l := by
      have hQa : (Q.natAbs : ℤ) = Q := Int.natAbs_of_nonneg hQ_pos.le
      rw [← hQa] at hDQ_Z
      exact_mod_cast hDQ_Z
    have hQ2 : 2 ≤ Q.natAbs := by
      have hu_le : u ≤ u ^ (2 * m + 1) := Nat.le_self_pow (by omega) u
      have hv_lt : v < v ^ (2 * m + 1) := by
        have h1 : v ^ 3 ≤ v ^ (2 * m + 1) := Nat.pow_le_pow_right (by omega) hy3
        have h2 : v < v ^ 3 := by
          have : v * v ≥ 3 * v := Nat.mul_le_mul_right v hv3
          have : v ^ 3 = v * v * v := by ring
          nlinarith
        omega
      have hmul_nat : (u + v) * Q.natAbs = u ^ (2 * m + 1) + v ^ (2 * m + 1) := by
        rw [hD, heq, mul_assoc, hDQ]
      by_contra hle
      have hQ1 : Q.natAbs ≤ 1 := by omega
      have hle2 : (u + v) * Q.natAbs ≤ u + v := by nlinarith
      omega
    have hpD : p ∣ D := by
      obtain ⟨t, _, ht⟩ := (Nat.dvd_prime_pow hp).mp ⟨Q.natAbs, hDQ.symm⟩
      have ht_ne0 : t ≠ 0 := by rintro rfl; rw [pow_zero] at ht; omega
      rw [ht]; exact dvd_pow_self p ht_ne0
    have hpQ_nat : p ∣ Q.natAbs := by
      obtain ⟨t, _, ht⟩ := (Nat.dvd_prime_pow hp).mp ⟨D, by rw [Nat.mul_comm]; exact hDQ.symm⟩
      have ht_ne0 : t ≠ 0 := by rintro rfl; rw [pow_zero] at ht; omega
      rw [ht]; exact dvd_pow_self p ht_ne0
    have hpQ : (p : ℤ) ∣ Q := Int.natCast_dvd.mpr hpQ_nat
    have hpuv : (p : ℤ) ∣ (u : ℤ) + (v : ℤ) := by
      have h1 : p ∣ u + v := by rw [hD]; exact dvd_mul_of_dvd_right hpD 2
      exact_mod_cast h1
    have huvZ : ((u : ℤ) : ZMod p) + ((v : ℤ) : ZMod p) = 0 := by
      simpa only [Int.cast_add] using (ZMod.intCast_zmod_eq_zero_iff_dvd ((u : ℤ) + (v : ℤ)) p).mpr hpuv
    have hvu : ((v : ℤ) : ZMod p) = -((u : ℤ) : ZMod p) := eq_neg_of_add_eq_zero_right huvZ
    have hQZ : (Q : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd Q p).mpr hpQ
    have hprodZ : ((2 * m + 1 : ℕ) : ZMod p) * ((u : ℤ) : ZMod p) ^ (2 * m) = 0 :=
      (altSum_zmod hvu m).symm.trans hQZ
    have hprod_cast : ((((2 * m + 1) * u ^ (2 * m) : ℕ) : ℤ) : ZMod p) = 0 := by
      rw [Int.cast_natCast, Nat.cast_mul, Nat.cast_pow]
      simpa only [Int.cast_natCast] using hprodZ
    have hp_prod : p ∣ (2 * m + 1) * u ^ (2 * m) :=
      Int.natCast_dvd_natCast.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hprod_cast)
    rcases hp.dvd_mul.mp hp_prod with h1 | h2
    · exact h1
    · exact False.elim (hpu (hp.dvd_of_dvd_pow h2))
  obtain ⟨y₁, hy₁⟩ := hpy
  have hy₁_pos : 0 < y₁ := by
    by_contra h0; have : y₁ = 0 := by omega
    rw [this, mul_zero] at hy₁; omega
  set U : ℕ := u ^ y₁
  set V : ℕ := v ^ y₁
  have hU_pos : 0 < U := pow_pos hu y₁
  have hUV_lt : U < V := Nat.pow_lt_pow_left huv hy₁_pos.ne'
  have hU_odd : Odd U := hu_odd.pow
  have hV_odd : Odd V := hv_odd.pow
  have hpU : ¬ p ∣ U := fun h => hpu (hp.dvd_of_dvd_pow h)
  have hUV_eq : U ^ p + V ^ p = 2 * p ^ l := by
    dsimp only [U, V]
    rw [← pow_mul, ← pow_mul, Nat.mul_comm y₁ p, ← hy₁]
    exact heq
  have hUV_dvd : U + V ∣ U ^ p + V ^ p := hp_odd.nat_add_dvd_pow_add_pow U V
  obtain ⟨D₁, hD₁⟩ : ∃ D₁ : ℕ, U + V = 2 * D₁ := (hU_odd.add_odd hV_odd).two_dvd
  have hV3 : 3 ≤ V := by
    obtain ⟨ku, hku⟩ := hU_odd; obtain ⟨kv, hkv⟩ := hV_odd; omega
  have hD₁2 : 2 ≤ D₁ := by omega
  have hD₁_dvd : D₁ ∣ p ^ l := by
    obtain ⟨c, hc⟩ := hUV_dvd
    rw [hUV_eq, hD₁] at hc
    exact ⟨c, by linarith⟩
  obtain ⟨s, _, hs_eq⟩ := (Nat.dvd_prime_pow hp).mp hD₁_dvd
  have hs1 : 1 ≤ s := by
    by_contra h0; have : s = 0 := by omega
    rw [this, pow_zero] at hs_eq; omega
  have hsum : U + V = 2 * p ^ s := by rw [hD₁, hs_eq]
  have hs_lt_l : s < l := by
    have hU_le : U ≤ U ^ p := Nat.le_self_pow (by omega) U
    have hV_lt : V < V ^ p := by
      have h1 : V ^ 3 ≤ V ^ p := Nat.pow_le_pow_right (by omega) hp3
      have h2 : V < V ^ 3 := by
        have : V * V ≥ 3 * V := Nat.mul_le_mul_right V hV3
        have : V ^ 3 = V * V * V := by ring
        nlinarith
      omega
    have h2 : 2 * p ^ s < 2 * p ^ l := by omega
    have h3 : p ^ s < p ^ l := by omega
    by_contra hge
    have : p ^ l ≤ p ^ s := Nat.pow_le_pow_right hp.pos (by omega)
    omega
  have hl_not_ge : ¬ s + 2 ≤ l := fun hge =>
    prime_pow_add_two_not_dvd hp hp3 hp_odd hs1 hpU hsum
      (by rw [hUV_eq]; exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow p hge) 2)
  have hl_eq : l = s + 1 := by omega
  have hUV_mul : U ^ p + V ^ p = p * (U + V) := by
    rw [hUV_eq, hl_eq, pow_succ, hsum]; ring
  have hVp_lt : V ^ p < (2 * p) * V := by
    have hUp_pos : 0 < U ^ p := pow_pos hU_pos p
    have h1 : V ^ p < p * (U + V) := by omega
    have h2 : p * (U + V) < p * (2 * V) := Nat.mul_lt_mul_of_pos_left (by omega) hp.pos
    have h3 : p * (2 * V) = (2 * p) * V := by ring
    omega
  have hVp_eq : V ^ p = V ^ (p - 1) * V := by
    rw [← pow_succ, show p - 1 + 1 = p by omega]
  have hV_pow_lt : V ^ (p - 1) < 2 * p :=
    Nat.lt_of_mul_lt_mul_right (hVp_eq ▸ hVp_lt)
  have hp_le_ps : p ≤ p ^ s := Nat.le_self_pow (by omega) p
  have hV_ge : p + 1 ≤ V := by omega
  have hsq_le : (p + 1) ^ 2 ≤ V ^ (p - 1) :=
    (Nat.pow_le_pow_left hV_ge 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
  nlinarith

private theorem pow_eq_pow_imp_eq {a b n : ℕ} (hn : n ≠ 0) (h : a ^ n = b ^ n) : a = b := by
  rcases lt_trichotomy a b with hlt | heq | hgt
  · exact False.elim ((Nat.pow_lt_pow_left hlt hn).ne h)
  · exact heq
  · exact False.elim ((Nat.pow_lt_pow_left hgt hn).ne h.symm)

private theorem kill_even_x_even_k {a b i y p l : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hi : 2 ≤ i) (hy3 : 3 ≤ y) (hy_odd : Odd y) (hl : 2 ≤ l)
    (hab : Nat.Coprime a b) (ha_even : Even a) (hp2 : 2 < p) (hp : p.Prime)
    (heq : a ^ (2 * i) + b ^ y = p ^ (2 * l)) : False := by
  have hp_odd : Odd p := hp.eq_two_or_odd'.resolve_left (by omega)
  have hsq_eq : (a ^ i) ^ 2 + b ^ y = (p ^ l) ^ 2 := by
    simpa only [← pow_mul, Nat.mul_comm i 2, Nat.mul_comm l 2] using heq
  have hlt : a ^ i < p ^ l := by
    by_contra hge
    have h1 : (p ^ l) ^ 2 ≤ (a ^ i) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : 0 < b ^ y := pow_pos hb y
    omega
  have hprod : (p ^ l - a ^ i) * (p ^ l + a ^ i) = b ^ y := by
    have hZ : ((p ^ l : ℤ) - (a ^ i : ℤ)) * ((p ^ l : ℤ) + (a ^ i : ℤ)) = (b : ℤ) ^ y := by
      have hsqZ : ((a : ℤ) ^ i) ^ 2 + (b : ℤ) ^ y = ((p : ℤ) ^ l) ^ 2 := by exact_mod_cast hsq_eq
      linear_combination -hsqZ
    have hsub : ((p ^ l - a ^ i : ℕ) : ℤ) = (p ^ l : ℤ) - (a ^ i : ℤ) :=
      Nat.cast_sub hlt.le
    rw [← hsub] at hZ
    exact_mod_cast hZ
  have hai_even : Even (a ^ i) := ha_even.pow_of_ne_zero (by omega)
  have hpl_odd : Odd (p ^ l) := hp_odd.pow
  have hsum_odd : Odd (p ^ l + a ^ i) := by
    obtain ⟨k1, hk1⟩ := hpl_odd; obtain ⟨k2, hk2⟩ := hai_even
    exact ⟨k1 + k2, by omega⟩
  have hcop_fac : (p ^ l - a ^ i).Coprime (p ^ l + a ^ i) :=
    Nat.coprime_of_dvd fun q hq hqm hqp => by
      have hq_ne2 : q ≠ 2 := by
        rintro rfl
        obtain ⟨k, hk⟩ := hsum_odd
        obtain ⟨t, ht⟩ := hqp
        omega
      have hq_sum : q ∣ 2 * p ^ l := by
        have h1 : (p ^ l - a ^ i) + (p ^ l + a ^ i) = 2 * p ^ l := by omega
        rw [← h1]; exact Nat.dvd_add hqm hqp
      have hq_diff : q ∣ 2 * a ^ i := by
        have h1 : (p ^ l + a ^ i) - (p ^ l - a ^ i) = 2 * a ^ i := by omega
        rw [← h1]; exact Nat.dvd_sub hqp hqm
      have hq_p : q ∣ p :=
        hq.dvd_of_dvd_pow ((hq.dvd_mul.mp hq_sum).resolve_left fun h2 =>
          hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2))
      have hq_a : q ∣ a :=
        hq.dvd_of_dvd_pow ((hq.dvd_mul.mp hq_diff).resolve_left fun h2 =>
          hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2))
      have hq_b : q ∣ b := by
        have hq_by : q ∣ b ^ y := by
          have h1 : q ∣ a ^ (2 * i) := dvd_pow hq_a (by omega)
          have h2 : q ∣ p ^ (2 * l) := dvd_pow hq_p (by omega)
          have h3 : p ^ (2 * l) - a ^ (2 * i) = b ^ y := by omega
          rw [← h3]; exact Nat.dvd_sub h2 h1
        exact hq.dvd_of_dvd_pow hq_by
      exact hq.ne_one (Nat.eq_one_of_dvd_one (hab ▸ Nat.dvd_gcd hq_a hq_b))
  obtain ⟨u, v, hu_eq, hv_eq⟩ := coprime_mul_eq_pow_both hcop_fac hprod
  have hu_pos : 0 < u := by
    by_contra h0; have : u = 0 := by omega
    rw [this, zero_pow (by omega)] at hu_eq; omega
  have huv : u < v := by
    by_contra hge
    have h1 : v ^ y ≤ u ^ y := Nat.pow_le_pow_left (by omega) y
    have h2 : 0 < a ^ i := pow_pos ha i
    omega
  have hu_odd : Odd u := by
    by_contra hne
    have hue : Even u := Nat.not_odd_iff_even.mp hne
    have h1 : Even (u ^ y) := hue.pow_of_ne_zero (by omega)
    have h2 : Odd (p ^ l - a ^ i) := by
      obtain ⟨k1, hk1⟩ := hpl_odd; obtain ⟨k2, hk2⟩ := hai_even
      exact ⟨k1 - k2, by omega⟩
    rw [hu_eq] at h2
    obtain ⟨t1, ht1⟩ := h1; obtain ⟨t2, ht2⟩ := h2; omega
  have hv_odd : Odd v := by
    by_contra hne
    have hve : Even v := Nat.not_odd_iff_even.mp hne
    have h1 : Even (v ^ y) := hve.pow_of_ne_zero (by omega)
    have h2 : Odd (v ^ y) := hv_eq ▸ hsum_odd
    obtain ⟨t1, ht1⟩ := h1; obtain ⟨t2, ht2⟩ := h2; omega
  have hpu : ¬ p ∣ u := fun hpu' => by
    have hp_m : p ∣ p ^ l - a ^ i := by rw [hu_eq]; exact dvd_pow hpu' (by omega)
    have hp_pl : p ∣ p ^ l := dvd_pow_self p (by omega)
    have hp_ai : p ∣ a ^ i := by
      have h1 : p ^ l - (p ^ l - a ^ i) = a ^ i := by omega
      rw [← h1]; exact Nat.dvd_sub hp_pl hp_m
    have hp_a : p ∣ a := hp.dvd_of_dvd_pow hp_ai
    have hp_by : p ∣ b ^ y := by
      have h1 : p ∣ a ^ (2 * i) := dvd_pow hp_a (by omega)
      have h2 : p ∣ p ^ (2 * l) := dvd_pow_self p (by omega)
      have h3 : p ^ (2 * l) - a ^ (2 * i) = b ^ y := by omega
      rw [← h3]; exact Nat.dvd_sub h2 h1
    have hp_b : p ∣ b := hp.dvd_of_dvd_pow hp_by
    exact hp.ne_one (Nat.eq_one_of_dvd_one (hab ▸ Nat.dvd_gcd hp_a hp_b))
  have hsum_uv : u ^ y + v ^ y = 2 * p ^ l := by omega
  exact no_pow_add_pow_eq_two_mul_prime_pow hu_pos huv hu_odd hv_odd hy3 hy_odd hp (by omega) hpu hsum_uv

private theorem odd_even_even_descent {a b x j p l : ℕ} (ha : 0 < a) (_hb : 0 < b)
    (hx3 : 3 ≤ x) (hj : 2 ≤ j) (hl : 2 ≤ l)
    (hab : Nat.Coprime a b) (hb_odd : Odd b) (hp2 : 2 < p) (hp : p.Prime)
    (heq : a ^ x + b ^ (2 * j) = p ^ (2 * l)) :
    ∃ u₀ v : ℕ, 0 < u₀ ∧ 0 < v ∧ Odd v ∧ Nat.Coprime (2 * u₀) v ∧ 2 * u₀ * v = a ∧
      v ^ x + 2 ^ (x - 2) * u₀ ^ x = p ^ l ∧
      (b ^ j + 2 ^ (x - 2) * u₀ ^ x = v ^ x ∨ v ^ x + b ^ j = 2 ^ (x - 2) * u₀ ^ x) := by
  have hp_odd : Odd p := hp.eq_two_or_odd'.resolve_left (by omega)
  have hsq_eq : a ^ x + (b ^ j) ^ 2 = (p ^ l) ^ 2 := by
    simpa only [← pow_mul, Nat.mul_comm j 2, Nat.mul_comm l 2] using heq
  have hlt : b ^ j < p ^ l := by
    by_contra hge
    have h1 : (p ^ l) ^ 2 ≤ (b ^ j) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : 0 < a ^ x := pow_pos ha x
    omega
  have hpl_odd : Odd (p ^ l) := hp_odd.pow
  have hbj_odd : Odd (b ^ j) := hb_odd.pow
  obtain ⟨A, hA⟩ : ∃ A : ℕ, p ^ l - b ^ j = 2 * A := by
    obtain ⟨k1, hk1⟩ := hpl_odd; obtain ⟨k2, hk2⟩ := hbj_odd
    exact ⟨k1 - k2, by omega⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, p ^ l + b ^ j = 2 * B := (hpl_odd.add_odd hbj_odd).two_dvd
  have hAB_sum : A + B = p ^ l := by omega
  have hAB_diff : A + b ^ j = B := by omega
  have hA_pos : 0 < A := by omega
  have hB_pos : 0 < B := by omega
  have h4AB : 4 * A * B = a ^ x := by
    have hZ : (4 : ℤ) * (A : ℤ) * (B : ℤ) = (a : ℤ) ^ x := by
      have h1 : (A : ℤ) + (B : ℤ) = (p : ℤ) ^ l := by exact_mod_cast hAB_sum
      have h2 : (A : ℤ) + (b : ℤ) ^ j = (B : ℤ) := by exact_mod_cast hAB_diff
      have h3 : (a : ℤ) ^ x + ((b : ℤ) ^ j) ^ 2 = ((p : ℤ) ^ l) ^ 2 := by exact_mod_cast hsq_eq
      linear_combination -h3 + ((A : ℤ) + (B : ℤ) + (p : ℤ) ^ l) * h1 +
        ((B : ℤ) - (A : ℤ) + (b : ℤ) ^ j) * h2
    exact_mod_cast hZ
  have hcop_AB : A.Coprime B := Nat.coprime_of_dvd fun q hq hqA hqB => by
    have hq_pl : q ∣ p ^ l := by rw [← hAB_sum]; exact Nat.dvd_add hqA hqB
    have hq_bj : q ∣ b ^ j := by
      have h1 : B - A = b ^ j := by omega
      rw [← h1]; exact Nat.dvd_sub hqB hqA
    have hq_p : q ∣ p := hq.dvd_of_dvd_pow hq_pl
    have hq_b : q ∣ b := hq.dvd_of_dvd_pow hq_bj
    have hq_a : q ∣ a := by
      have hq_ax : q ∣ a ^ x := by
        have h1 : q ∣ p ^ (2 * l) := dvd_pow hq_p (by omega)
        have h2 : q ∣ b ^ (2 * j) := dvd_pow hq_b (by omega)
        have h3 : p ^ (2 * l) - b ^ (2 * j) = a ^ x := by omega
        rw [← h3]; exact Nat.dvd_sub h1 h2
      exact hq.dvd_of_dvd_pow hq_ax
    exact hq.ne_one (Nat.eq_one_of_dvd_one (hab ▸ Nat.dvd_gcd hq_a hq_b))
  have hx_split : x = 2 + (x - 2) := by omega
  rcases Nat.even_or_odd A with hAe | hAo
  · have hBo : Odd B := by
      obtain ⟨k1, hk1⟩ := hAe; obtain ⟨k2, hk2⟩ := hpl_odd
      exact ⟨k2 - k1, by omega⟩
    have hcop_4A_B : (4 * A).Coprime B :=
      Nat.Coprime.mul_left (show (4 : ℕ).Coprime B from (Nat.coprime_two_left.mpr hBo).pow_left 2) hcop_AB
    obtain ⟨u, v, hu_eq, hv_eq⟩ := coprime_mul_eq_pow_both hcop_4A_B h4AB
    have hu_even : 2 ∣ u := Nat.prime_two.dvd_of_dvd_pow
      (by rw [← hu_eq]; exact ⟨2 * A, by ring⟩)
    obtain ⟨u₀, rfl⟩ := hu_even
    have hu₀_pos : 0 < u₀ := by
      by_contra h0; have : u₀ = 0 := by omega
      rw [this, mul_zero, zero_pow (by omega)] at hu_eq; omega
    have hv_pos : 0 < v := by
      by_contra h0; have : v = 0 := by omega
      rw [this, zero_pow (by omega)] at hv_eq; omega
    have hv_odd : Odd v := by
      by_contra hne
      have hve := Nat.not_odd_iff_even.mp hne
      have h1 : Even (v ^ x) := hve.pow_of_ne_zero (by omega)
      rw [← hv_eq] at h1
      obtain ⟨t1, ht1⟩ := h1; obtain ⟨t2, ht2⟩ := hBo; omega
    have hA_val : A = 2 ^ (x - 2) * u₀ ^ x := by
      have h1 : 4 * A = 4 * (2 ^ (x - 2) * u₀ ^ x) := by
        calc 4 * A = (2 * u₀) ^ x := hu_eq
          _ = 2 ^ x * u₀ ^ x := mul_pow 2 u₀ x
          _ = (2 ^ 2 * 2 ^ (x - 2)) * u₀ ^ x := by rw [← pow_add, ← hx_split]
          _ = 4 * (2 ^ (x - 2) * u₀ ^ x) := by ring
      omega
    have hprod_a : 2 * u₀ * v = a := by
      have hpow : (2 * u₀ * v) ^ x = a ^ x := by
        rw [mul_pow, ← hu_eq, ← hv_eq, h4AB]
      exact pow_eq_pow_imp_eq (by omega) hpow
    have hcop_uv : Nat.Coprime (2 * u₀) v := Nat.coprime_of_dvd fun q hq hqu hqv =>
      hq.ne_one (Nat.eq_one_of_dvd_one (hcop_4A_B ▸
        Nat.dvd_gcd (hu_eq ▸ dvd_pow hqu (by omega)) (hv_eq ▸ dvd_pow hqv (by omega))))
    exact ⟨u₀, v, hu₀_pos, hv_pos, hv_odd, hcop_uv, hprod_a,
      by rw [← hv_eq, ← hA_val, Nat.add_comm]; exact hAB_sum,
      Or.inl (by rw [← hv_eq, ← hA_val, Nat.add_comm]; exact hAB_diff)⟩
  · have hcop_A_4B : A.Coprime (4 * B) :=
      Nat.Coprime.mul_right (show A.Coprime 4 from ((Nat.coprime_two_left.mpr hAo).pow_left 2).symm) hcop_AB
    have hA4B : A * (4 * B) = a ^ x := by rw [← h4AB]; ring
    obtain ⟨v, u, hv_eq, hu_eq⟩ := coprime_mul_eq_pow_both hcop_A_4B hA4B
    have hu_even : 2 ∣ u := Nat.prime_two.dvd_of_dvd_pow
      (by rw [← hu_eq]; exact ⟨2 * B, by ring⟩)
    obtain ⟨u₀, rfl⟩ := hu_even
    have hu₀_pos : 0 < u₀ := by
      by_contra h0; have : u₀ = 0 := by omega
      rw [this, mul_zero, zero_pow (by omega)] at hu_eq; omega
    have hv_pos : 0 < v := by
      by_contra h0; have : v = 0 := by omega
      rw [this, zero_pow (by omega)] at hv_eq; omega
    have hv_odd : Odd v := by
      by_contra hne
      have hve := Nat.not_odd_iff_even.mp hne
      have h1 : Even (v ^ x) := hve.pow_of_ne_zero (by omega)
      rw [← hv_eq] at h1
      obtain ⟨t1, ht1⟩ := h1; obtain ⟨t2, ht2⟩ := hAo; omega
    have hB_val : B = 2 ^ (x - 2) * u₀ ^ x := by
      have h1 : 4 * B = 4 * (2 ^ (x - 2) * u₀ ^ x) := by
        calc 4 * B = (2 * u₀) ^ x := hu_eq
          _ = 2 ^ x * u₀ ^ x := mul_pow 2 u₀ x
          _ = (2 ^ 2 * 2 ^ (x - 2)) * u₀ ^ x := by rw [← pow_add, ← hx_split]
          _ = 4 * (2 ^ (x - 2) * u₀ ^ x) := by ring
      omega
    have hprod_a : 2 * u₀ * v = a := by
      have hpow : (2 * u₀ * v) ^ x = a ^ x := by
        rw [mul_pow, ← hu_eq, ← hv_eq, Nat.mul_comm, hA4B]
      exact pow_eq_pow_imp_eq (by omega) hpow
    have hcop_uv : Nat.Coprime (2 * u₀) v := Nat.coprime_of_dvd fun q hq hqu hqv =>
      hq.ne_one (Nat.eq_one_of_dvd_one (hcop_A_4B ▸
        Nat.dvd_gcd (hv_eq ▸ dvd_pow hqv (by omega)) (hu_eq ▸ dvd_pow hqu (by omega))))
    exact ⟨u₀, v, hu₀_pos, hv_pos, hv_odd, hcop_uv, hprod_a,
      by rw [← hv_eq, ← hB_val]; exact hAB_sum,
      Or.inr (by rw [← hv_eq, ← hB_val]; exact hAB_diff)⟩

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 a b x y p k ha hb hx hy hk hab ha_even hb_odd hna hnb hp2 hp hxy heq
  have hp_odd : Odd p := hp.eq_two_or_odd'.resolve_left (by omega)
  rcases Nat.even_or_odd x with hx_even | hx_odd
  · have hy_odd : Odd y := by
      by_contra hne
      have hy_even := Nat.not_odd_iff_even.mp hne
      have h2g : 2 ∣ Nat.gcd x y := Nat.dvd_gcd hx_even.two_dvd hy_even.two_dvd
      rw [hxy] at h2g; omega
    obtain ⟨i, rfl⟩ := hx_even.two_dvd
    have hi2 : 2 ≤ i := by omega
    rcases Nat.even_or_odd k with hk_even | hk_odd
    · obtain ⟨l, rfl⟩ := hk_even.two_dvd
      exact kill_even_x_even_k ha hb hi2 (by omega) hy_odd (by omega) hab ha_even hp2 hp heq
    · have hmod8 : b % 8 = p % 8 := by
        have h1' := mod8_of_even_left ha_even (by omega) heq
        rw [odd_pow_odd_mod8 hb_odd hy_odd, odd_pow_odd_mod8 hp_odd hk_odd] at h1'
        exact h1'
      have hmod2 : Nat.ModEq (2 ^ (2 * i)) (b ^ y) (p ^ k) := even_pow_modEq ha_even heq
      exact h1 ha hb hi2 (by omega) (by omega) hab ha_even hb_odd hna hnb hp2 hp hy_odd hk_odd
        hxy hmod8 hmod2 heq
  · rcases Nat.even_or_odd y with hy_even | hy_odd
    · rcases Nat.even_or_odd k with hk_even | hk_odd
      · obtain ⟨j, rfl⟩ := hy_even.two_dvd
        obtain ⟨l, rfl⟩ := hk_even.two_dvd
        obtain ⟨u₀, v, hu₀, hv, hv_odd, hcop_uv, hprod_a, hpl, hbj⟩ :=
          odd_even_even_descent ha hb (by omega) (by omega) (by omega) hab hb_odd hp2 hp heq
        rw [← hprod_a] at hab hna
        exact h2 hu₀ hv hv_odd hcop_uv (by omega) hx_odd hb hb_odd (by omega) hxy hab hna hnb
          hp2 hp (by omega) hbj hpl
      · have htower : ∀ s : ℕ, 1 ≤ s → s + 2 ≤ x → 2 ^ s ∣ y → Nat.ModEq (2 ^ (s + 2)) p 1 :=
          fun s hs hxs hys =>
            OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1.prime_modEq_of_even_odd
              ha_even hb_odd hp_odd hk_odd hs hxs hys heq
        have hp8 : p % 8 = 1 := by
          have h1' := htower 1 (le_refl 1) (by omega) (by simpa using hy_even.two_dvd)
          exact h1'
        have hy4 : 4 ≤ y := by obtain ⟨j, rfl⟩ := hy_even.two_dvd; omega
        exact h3 ha hb (by omega) hy4 (by omega) hab ha_even hb_odd hna hnb hp2 hp hx_odd
          hy_even hk_odd hxy hp8 htower heq
    · have hmod2 : Nat.ModEq (2 ^ x) (b ^ y) (p ^ k) := even_pow_modEq ha_even heq
      have hmod_odd : Odd k → b % 8 = p % 8 := fun hk_odd => by
        have h1' := mod8_of_even_left ha_even (by omega) heq
        rw [odd_pow_odd_mod8 hb_odd hy_odd, odd_pow_odd_mod8 hp_odd hk_odd] at h1'
        exact h1'
      have hmod_even : Even k → b % 8 = 1 := fun hk_even => by
        have h1' := mod8_of_even_left ha_even (by omega) heq
        rw [odd_pow_odd_mod8 hb_odd hy_odd, odd_pow_even_mod8 hp_odd hk_even] at h1'
        exact h1'
      exact h4 ha hb (by omega) (by omega) (by omega) hab ha_even hb_odd hna hnb hp2 hp
        hx_odd hy_odd hxy hmod2 hmod_odd hmod_even heq

end OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1_H1_R1
