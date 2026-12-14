import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R2_H4_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R1.H1.R2.H4.R1.H1.R1
-- of step BealConjecture.beal_conjecture.R1.H1.R2.H4.R1.H1
-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

/-!
# Barlow-Abel Cyclotomic Descent, `2^q ∣ a + b`, and Mod-`2p` Prime-Factor Law for `a^p + b^p ≠ c^q`
Reduction of `BealConjecture.beal_conjecture.R1.H1.R2.H4.R1.H1`

Proves unconditionally in `main` for the equal-LHS odd-prime Beal wall `a^p + b^p = c^q`
(`0 < a < b`, `2 ≤ c`, pairwise coprime, `5 ≤ p, q` distinct odd primes):
1. **Exact alternating cyclotomic factorization (`(a + b) * Q = c^q`):**
   With `Q = (∑_{k < p} a^k * (-b)^(p - 1 - k)).toNat`, proves `0 < Q`, `Odd Q`,
   `(a + b) * Q = c^q`, `Q = p*b^(p-1) + (a+b)*T` (`p ∣ a+b → p ∣ T`), and exact `p`-adic
   valuation `p ∥ Q` whenever `p ∣ c`.
2. **Exact 2-adic lock:**
   When `2 ∣ c`, `Odd Q` forces **`2^q ∣ a + b`** (`32 ∣ a + b`) and **`2 ∣ u`**.
   When `¬ 2 ∣ c`, proves **`Odd u`** and **`Odd v`**.
3. **Universal mod-`2p` cyclotomic prime-divisor law:**
   Every prime `r ∣ v` satisfies `r ≠ 2`, `r ≠ p`, `r ∣ a^p + b^p`, `¬ r ∣ a + b`, forcing
   `orderOf ((a : ZMod r) / -(b : ZMod r)) = p`, hence **`r % (2 * p) = 1`** and **`v % (2 * p) = 1`**.
4. **Clean 2-way ramification split:**
   * `H1` (unramified `¬ p ∣ c`): `a + b = u^q`, `Q = v^q`, `u * v = c`, `u.Coprime v`.
   * `H2` (ramified `p ∣ c`): `a + b = p^(q - 1) * u^q`, `Q = p * v^q`, `p * u * v = c`, `u.Coprime v`.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H4_R1_H1_R1

/-- Unramified (`¬ p ∣ c`) equal-LHS branch `a^p + b^p ≠ c^q` (`5 ≤ p, q` distinct odd primes)
after Barlow-Abel cyclotomic descent (`a + b = u^q`, `Φ_p(a, -b) = v^q`, `u * v = c`), with
`∀ r.Prime ∣ v → r % (2*p) = 1`, `v % (2*p) = 1`, and `2 ∣ c → 2^q ∣ a + b ∧ 2 ∣ u`. -/
def H1 : Prop :=
  ∀ a b c p q u v : ℕ, 0 < a → a < b → 2 ≤ c →
    a.Coprime b → a.Coprime c → b.Coprime c →
    p.Prime → q.Prime → 5 ≤ p → 5 ≤ q → p ≠ q →
    ¬ p ∣ c → 0 < u → 0 < v → u * v = c → u.Coprime v →
    Odd v → ¬ p ∣ v → (∀ r : ℕ, r.Prime → r ∣ v → r % (2 * p) = 1) → v % (2 * p) = 1 →
    (a + b) % 3 = c % 3 →
    a + b = u ^ q →
    (∑ k ∈ Finset.range p, (a : ℤ) ^ k * (-(b : ℤ)) ^ (p - 1 - k)) = (v : ℤ) ^ q →
    (2 ∣ c → 2 ^ q ∣ a + b ∧ 2 ∣ u) →
    (¬ 2 ∣ c → Odd u) →
    a ^ p + b ^ p ≠ c ^ q

/-- Ramified (`p ∣ c`) equal-LHS branch `a^p + b^p ≠ c^q` (`5 ≤ p, q` distinct odd primes)
after Barlow-Abel cyclotomic descent (`a + b = p^(q-1)*u^q`, `Φ_p(a, -b) = p*v^q`, `p*u*v = c`),
with `∀ r.Prime ∣ v → r % (2*p) = 1`, `v % (2*p) = 1`, and `2 ∣ c → 2^q ∣ a + b ∧ 2 ∣ u`. -/
def H2 : Prop :=
  ∀ a b c p q u v : ℕ, 0 < a → a < b → 2 ≤ c →
    a.Coprime b → a.Coprime c → b.Coprime c →
    p.Prime → q.Prime → 5 ≤ p → 5 ≤ q → p ≠ q →
    p ∣ c → 0 < u → 0 < v → p * u * v = c → u.Coprime v →
    Odd v → ¬ p ∣ v → (∀ r : ℕ, r.Prime → r ∣ v → r % (2 * p) = 1) → v % (2 * p) = 1 →
    (a + b) % 3 = c % 3 →
    a + b = p ^ (q - 1) * u ^ q →
    (∑ k ∈ Finset.range p, (a : ℤ) ^ k * (-(b : ℤ)) ^ (p - 1 - k)) = (p : ℤ) * (v : ℤ) ^ q →
    (2 ∣ c → 2 ^ q ∣ a + b ∧ 2 ∣ u) →
    (¬ 2 ∣ c → Odd u) →
    a ^ p + b ^ p ≠ c ^ q

section Helpers

private theorem coprime_mul_eq_pow_both {a b c e : ℕ} (hcop : a.Coprime b)
    (hmul : a * b = c ^ e) : ∃ u v : ℕ, a = u ^ e ∧ b = v ^ e := by
  obtain ⟨u, hu⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.gcd_eq_one) hmul
  obtain ⟨v, hv⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.symm.gcd_eq_one)
    ((Nat.mul_comm b a).trans hmul)
  exact ⟨u, v, hu, hv⟩

private theorem pow_eq_pow_imp_eq {a b n : ℕ} (hn : n ≠ 0) (h : a ^ n = b ^ n) : a = b := by
  rcases lt_trichotomy a b with hlt | heq | hgt
  · exact False.elim ((Nat.pow_lt_pow_left hlt hn).ne h)
  · exact heq
  · exact False.elim ((Nat.pow_lt_pow_left hgt hn).ne h.symm)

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
        simp only [Nat.zero_add, Finset.sum_range_one, Nat.sub_self,  pow_zero,
          mul_one, pow_one]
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
          simp only [Nat.zero_add, Finset.sum_range_one, Nat.sub_self,  pow_zero,
            mul_one]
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
          simp only [Nat.zero_add, Finset.sum_range_one, Nat.sub_self,  pow_zero,
            mul_one]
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

private theorem alt_phi_binom {a b p : ℕ} (ha : 0 < a) (hp : p.Prime) (hpodd : Odd p) (hp5 : 5 ≤ p) :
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

end Helpers

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H4_R1.H1 := by
  intro h1 h2 a b c p q ha hab_lt hc2 hab hac hbc hp hq hp5 hq5 hpq _h2abc hmod3 _hwall heq
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  set PhiZ : ℤ := ∑ k ∈ Finset.range p, (a : ℤ) ^ k * (-(b : ℤ)) ^ (p - 1 - k)
  have hmulZ : ((a : ℤ) + (b : ℤ)) * PhiZ = (c : ℤ) ^ q := by
    rw [alt_phi_mul_add a b hpodd]; exact_mod_cast heq
  have hPhi_pos : 0 < PhiZ := by
    have hcq_pos : (0 : ℤ) < (c : ℤ) ^ q := pow_pos (by omega) q
    have hab_pos : (0 : ℤ) < (a : ℤ) + (b : ℤ) := by omega
    nlinarith only [hmulZ, hcq_pos, hab_pos]
  set Q : ℕ := PhiZ.toNat
  have hQZ : (Q : ℤ) = PhiZ := Int.toNat_of_nonneg hPhi_pos.le
  have hQ_pos : 0 < Q := by omega
  have hprod : (a + b) * Q = c ^ q := by
    have hZ : (((a + b) * Q : ℕ) : ℤ) = ((c ^ q : ℕ) : ℤ) := by
      push_cast; rw [hQZ]; exact hmulZ
    exact_mod_cast hZ
  have hQ_odd : Odd Q := by
    have hPhi_mod : PhiZ % 2 = 1 := alt_phi_odd hab hpodd
    apply Nat.odd_iff.mpr
    omega
  obtain ⟨T, hPhi_eq, hT_dvd, hPhi_iff⟩ := alt_phi_binom ha hp hpodd hp5
  change PhiZ = (p : ℤ) * (b : ℤ) ^ (p - 1) + ((a : ℤ) + (b : ℤ)) * T at hPhi_eq
  change (p : ℤ) ∣ (a : ℤ) + (b : ℤ) → (p : ℤ) ∣ T at hT_dvd
  change (p : ℤ) ∣ PhiZ ↔ (p : ℤ) ∣ (a : ℤ) + (b : ℤ) at hPhi_iff
  have hprime_dvd : ∀ r : ℕ, r.Prime → r ∣ a + b → r ∣ Q → r = p := by
    intro r hr hrab hrQ
    have hrabZ : (r : ℤ) ∣ (a : ℤ) + (b : ℤ) := by exact_mod_cast hrab
    have hrPhiZ : (r : ℤ) ∣ PhiZ := by rw [← hQZ]; exact_mod_cast hrQ
    have hr_pbZ : (r : ℤ) ∣ (p : ℤ) * (b : ℤ) ^ (p - 1) := by
      have : (p : ℤ) * (b : ℤ) ^ (p - 1) = PhiZ - ((a : ℤ) + (b : ℤ)) * T := by
        linear_combination -hPhi_eq
      rw [this]; exact dvd_sub hrPhiZ (dvd_mul_of_dvd_left hrabZ T)
    have hr_pb : r ∣ p * b ^ (p - 1) := by exact_mod_cast hr_pbZ
    rcases hr.dvd_mul.mp hr_pb with hrp | hrb
    · exact (Nat.prime_dvd_prime_iff_eq hr hp).mp hrp
    · exfalso
      have hrb' : r ∣ b := hr.dvd_of_dvd_pow hrb
      have hra' : r ∣ a := by
        have : a = (a + b) - b := by omega
        rw [this]; exact Nat.dvd_sub hrab hrb'
      exact hr.ne_one (Nat.eq_one_of_dvd_one (hab ▸ Nat.dvd_gcd hra' hrb'))
  have h2c_ab : 2 ∣ c → 2 ^ q ∣ a + b := fun h2c => by
    have h2q_dvd : 2 ^ q ∣ (a + b) * Q := by rw [hprod]; exact pow_dvd_pow_of_dvd h2c q
    exact ((Nat.coprime_two_left.mpr hQ_odd).pow_left q).dvd_of_dvd_mul_right h2q_dvd
  have hprime_v_mod : ∀ {v : ℕ}, v ∣ Q → Odd v → ¬ p ∣ v →
      (∀ r : ℕ, r.Prime → r ∣ v → r % (2 * p) = 1) ∧ v % (2 * p) = 1 := by
    intro v hvQ hv_odd hp_nv
    have hv_pos : 0 < v := Nat.pos_of_dvd_of_pos hvQ hQ_pos
    have hpr : ∀ r : ℕ, r.Prime → r ∣ v → r % (2 * p) = 1 := fun r hr hrv => by
      have hrQ : r ∣ Q := dvd_trans hrv hvQ
      have hr2 : r ≠ 2 := by rintro rfl; obtain ⟨k, hk⟩ := hv_odd; obtain ⟨t, ht⟩ := hrv; omega
      have hrp : r ≠ p := by rintro rfl; exact hp_nv hrv
      have hrab : ¬ r ∣ a + b := fun h => hrp (hprime_dvd r hr h hrQ)
      have hrc : r ∣ c := hr.dvd_of_dvd_pow (by rw [← hprod]; exact dvd_mul_of_dvd_right hrQ (a + b))
      have hra : ¬ r ∣ a := fun h => hr.ne_one (Nat.eq_one_of_dvd_one (hac ▸ Nat.dvd_gcd h hrc))
      have hrb : ¬ r ∣ b := fun h => hr.ne_one (Nat.eq_one_of_dvd_one (hbc ▸ Nat.dvd_gcd h hrc))
      have hd : r ∣ a ^ p + b ^ p := by rw [heq]; exact dvd_pow hrc (by omega)
      exact prime_dvd_alt_phi_mod2p hp hpodd hr hr2 hra hrb hrab hd
    exact ⟨hpr, mod_eq_one_of_prime_dvd_mod_eq_one (by omega) v hv_pos hpr⟩
  by_cases hpc : p ∣ c
  · have hp_not_b : ¬ p ∣ b := fun hpb =>
      hp.ne_one (Nat.eq_one_of_dvd_one (hbc ▸ Nat.dvd_gcd hpb hpc))
    have hpab : p ∣ a + b := by
      have hpcq : p ∣ (a + b) * Q := by rw [hprod]; exact dvd_pow hpc (by omega)
      rcases hp.dvd_mul.mp hpcq with h | h
      · exact h
      · have hZ : (p : ℤ) ∣ PhiZ := by rw [← hQZ]; exact_mod_cast h
        exact_mod_cast hPhi_iff.mp hZ
    have hpQ : p ∣ Q := by
      have hZ : (p : ℤ) ∣ PhiZ := hPhi_iff.mpr (by exact_mod_cast hpab)
      rw [← hQZ] at hZ; exact_mod_cast hZ
    obtain ⟨Q₁, hQ₁⟩ := hpQ
    have hp_not_Q₁ : ¬ p ∣ Q₁ := fun ⟨Q₂, hQ₂⟩ => by
      have hp2Phi : (p : ℤ) ^ 2 ∣ PhiZ := ⟨(Q₂ : ℤ), by rw [← hQZ, hQ₁, hQ₂]; push_cast; ring⟩
      have hpabZ : (p : ℤ) ∣ (a : ℤ) + (b : ℤ) := by exact_mod_cast hpab
      have hp2_dT : (p : ℤ) ^ 2 ∣ ((a : ℤ) + (b : ℤ)) * T := by
        rw [sq]; exact mul_dvd_mul hpabZ (hT_dvd hpabZ)
      have hp2_pbZ : (p : ℤ) ^ 2 ∣ (p : ℤ) * (b : ℤ) ^ (p - 1) := by
        have : (p : ℤ) * (b : ℤ) ^ (p - 1) = PhiZ - ((a : ℤ) + (b : ℤ)) * T := by
          linear_combination -hPhi_eq
        rw [this]; exact dvd_sub hp2Phi hp2_dT
      have hp2_pb : p ^ 2 ∣ p * b ^ (p - 1) := by exact_mod_cast hp2_pbZ
      obtain ⟨m, hm⟩ := hp2_pb
      have hpb_pow : p ∣ b ^ (p - 1) := ⟨m, by
        have h1 : p * b ^ (p - 1) = p * (p * m) := by rw [hm]; ring
        exact Nat.eq_of_mul_eq_mul_left hp.pos h1⟩
      exact hp_not_b (hp.dvd_of_dvd_pow hpb_pow)
    obtain ⟨c₁, hc₁⟩ := hpc
    have hdQ₁ : (a + b) * Q₁ = p ^ (q - 1) * c₁ ^ q := by
      have hpq_eq : p ^ q = p * p ^ (q - 1) := by rw [← pow_succ', show q - 1 + 1 = q by omega]
      have h1 : p * ((a + b) * Q₁) = p * (p ^ (q - 1) * c₁ ^ q) := by
        calc p * ((a + b) * Q₁) = (a + b) * (p * Q₁) := by ring
          _ = (a + b) * Q := by rw [hQ₁]
          _ = c ^ q := hprod
          _ = (p * c₁) ^ q := by rw [hc₁]
          _ = p ^ q * c₁ ^ q := mul_pow p c₁ q
          _ = p * (p ^ (q - 1) * c₁ ^ q) := by rw [hpq_eq]; ring
      exact Nat.eq_of_mul_eq_mul_left hp.pos h1
    have hcop_pq1_Q₁ : (p ^ (q - 1)).Coprime Q₁ :=
      (hp.coprime_iff_not_dvd.mpr hp_not_Q₁).pow_left (q - 1)
    have hpq1_ab : p ^ (q - 1) ∣ a + b := hcop_pq1_Q₁.dvd_of_dvd_mul_right ⟨c₁ ^ q, hdQ₁⟩
    obtain ⟨P, hP⟩ := hpq1_ab
    have hPQ₁ : P * Q₁ = c₁ ^ q := by
      have h1 : p ^ (q - 1) * (P * Q₁) = p ^ (q - 1) * c₁ ^ q := by
        rw [← mul_assoc, ← hP]; exact hdQ₁
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos (q - 1)) h1
    have hcop_PQ₁ : P.Coprime Q₁ := Nat.coprime_of_dvd fun r hr hrP hrQ₁ => by
      have hrab : r ∣ a + b := by rw [hP]; exact dvd_mul_of_dvd_right hrP (p ^ (q - 1))
      have hrQ : r ∣ Q := by rw [hQ₁]; exact dvd_mul_of_dvd_right hrQ₁ p
      have hrp : r = p := hprime_dvd r hr hrab hrQ
      rw [hrp] at hrQ₁
      exact hp_not_Q₁ hrQ₁
    obtain ⟨u, v, hu_eq, hv_eq⟩ := coprime_mul_eq_pow_both hcop_PQ₁ hPQ₁
    have hu_pos : 0 < u := by
      by_contra h0; have : u = 0 := by omega
      rw [this, zero_pow (by omega)] at hu_eq; rw [hu_eq, mul_zero] at hP; omega
    have hv_pos : 0 < v := by
      by_contra h0; have : v = 0 := by omega
      rw [this, zero_pow (by omega)] at hv_eq; rw [hv_eq, mul_zero] at hQ₁; omega
    have hv_odd : Odd v := by
      by_contra hne
      obtain ⟨t, ht⟩ := (Nat.not_odd_iff_even.mp hne).pow_of_ne_zero (by omega : q ≠ 0)
      exact not_even_and_odd ⟨p * t, by rw [hQ₁, hv_eq, ht]; ring⟩ hQ_odd
    have hp_not_v : ¬ p ∣ v := fun h => hp_not_Q₁ (by rw [hv_eq]; exact dvd_pow h (by omega))
    have hcop_uv : u.Coprime v := Nat.coprime_of_dvd fun r hr hru hrv =>
      hr.ne_one (Nat.eq_one_of_dvd_one (hcop_PQ₁ ▸
        Nat.dvd_gcd (hu_eq.symm ▸ dvd_pow hru (by omega)) (hv_eq.symm ▸ dvd_pow hrv (by omega))))
    have hprod_c : p * u * v = c := by
      have hpow : (u * v) ^ q = c₁ ^ q := by rw [mul_pow, ← hu_eq, ← hv_eq, hPQ₁]
      have huv_c₁ : u * v = c₁ := pow_eq_pow_imp_eq (by omega) hpow
      rw [hc₁, ← huv_c₁]; ring
    have hv_dvd_Q : v ∣ Q := by
      rw [hQ₁, hv_eq]; exact dvd_mul_of_dvd_right (dvd_pow_self v (by omega)) p
    obtain ⟨hpr_v, hv_mod⟩ := hprime_v_mod hv_dvd_Q hv_odd hp_not_v
    have h2c_lock : 2 ∣ c → 2 ^ q ∣ a + b ∧ 2 ∣ u := fun h2c => by
      refine ⟨h2c_ab h2c, ?_⟩
      have h2_puv : 2 ∣ p * u * v := by rw [hprod_c]; exact h2c
      have h2_pu : 2 ∣ p * u := (Nat.coprime_two_left.mpr hv_odd).dvd_of_dvd_mul_right h2_puv
      exact (Nat.coprime_two_left.mpr hpodd).dvd_of_dvd_mul_left h2_pu
    have hnc_lock : ¬ 2 ∣ c → Odd u := fun hnc => by
      by_contra hne
      obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp hne
      exact hnc ⟨p * t * v, by rw [← hprod_c, ht]; ring⟩
    have hPhi_v : PhiZ = (p : ℤ) * (v : ℤ) ^ q := by
      rw [← hQZ, hQ₁, hv_eq]; push_cast; rfl
    exact h2 a b c p q u v ha hab_lt hc2 hab hac hbc hp hq hp5 hq5 hpq ⟨c₁, hc₁⟩ hu_pos hv_pos
      hprod_c hcop_uv hv_odd hp_not_v hpr_v hv_mod hmod3 (by rw [← hu_eq]; exact hP) hPhi_v
      h2c_lock hnc_lock heq
  · have hcop_abQ : (a + b).Coprime Q := Nat.coprime_of_dvd fun r hr hrab hrQ => by
      have hrp : r = p := hprime_dvd r hr hrab hrQ
      rw [hrp] at hrab
      exact hpc (hp.dvd_of_dvd_pow (by rw [← hprod]; exact dvd_mul_of_dvd_left hrab Q))
    obtain ⟨u, v, hu_eq, hv_eq⟩ := coprime_mul_eq_pow_both hcop_abQ hprod
    have hu_pos : 0 < u := by
      by_contra h0; have : u = 0 := by omega
      rw [this, zero_pow (by omega)] at hu_eq; omega
    have hv_pos : 0 < v := by
      by_contra h0; have : v = 0 := by omega
      rw [this, zero_pow (by omega)] at hv_eq; omega
    have hv_odd : Odd v := by
      by_contra hne
      exact not_even_and_odd
        (hv_eq.symm ▸ (Nat.not_odd_iff_even.mp hne).pow_of_ne_zero (by omega)) hQ_odd
    have hp_not_v : ¬ p ∣ v := fun h => hpc (hp.dvd_of_dvd_pow
      (by rw [← hprod, hv_eq]; exact dvd_mul_of_dvd_right (dvd_pow h (by omega)) (a + b)))
    have hcop_uv : u.Coprime v := Nat.coprime_of_dvd fun r hr hru hrv =>
      hr.ne_one (Nat.eq_one_of_dvd_one (hcop_abQ ▸
        Nat.dvd_gcd (hu_eq.symm ▸ dvd_pow hru (by omega)) (hv_eq.symm ▸ dvd_pow hrv (by omega))))
    have hprod_c : u * v = c :=
      pow_eq_pow_imp_eq (n := q) (by omega) (by rw [mul_pow, ← hu_eq, ← hv_eq, hprod])
    have hv_dvd_Q : v ∣ Q := by rw [hv_eq]; exact dvd_pow_self v (by omega)
    obtain ⟨hpr_v, hv_mod⟩ := hprime_v_mod hv_dvd_Q hv_odd hp_not_v
    have h2c_lock : 2 ∣ c → 2 ^ q ∣ a + b ∧ 2 ∣ u := fun h2c => by
      refine ⟨h2c_ab h2c, ?_⟩
      have h2_uv : 2 ∣ u * v := by rw [hprod_c]; exact h2c
      exact (Nat.coprime_two_left.mpr hv_odd).dvd_of_dvd_mul_right h2_uv
    have hnc_lock : ¬ 2 ∣ c → Odd u := fun hnc => by
      by_contra hne
      obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp hne
      exact hnc ⟨t * v, by rw [← hprod_c, ht]; ring⟩
    have hPhi_v : PhiZ = (v : ℤ) ^ q := by
      rw [← hQZ, hv_eq]; push_cast; rfl
    exact h1 a b c p q u v ha hab_lt hc2 hab hac hbc hp hq hp5 hq5 hpq hpc hu_pos hv_pos
      hprod_c hcop_uv hv_odd hp_not_v hpr_v hv_mod hmod3 hu_eq hPhi_v h2c_lock hnc_lock heq

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H4_R1_H1_R1
