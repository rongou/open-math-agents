import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R1_H2_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R1.H1.R1.H2.R1.H2.R1 of step BealConjecture.beal_conjecture.R1.H1.R1.H2.R1.H2
-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Refines the modular (5, p, 3) level-lowering target (a^5 + b^p = c^3 -> (11 | c or 19 | a) and 29 | a * c)
-- with 109 < p prime, b odd coprime to 15, and not 3 | c:
-- proves 113 <= p (eliminating composite 110, 111, 112), 2 <= c, full pairwise coprimality
-- (a.Coprime c, b.Coprime c, not 3 | b, not 5 | b), exact 2-adic dichotomy (2 | a with 32 | a^5 and
-- b % 8 = c % 8 vs 2 | c with 8 | c^3 and (a + b) % 8 = 0), and exact 3-adic dichotomy
-- (3 | a with 243 | a^5 and b % 3 = c % 3 vs not 3 | a with a % 3 = b % 3 and c % 3 != b % 3),
-- splitting into the four disjoint 6-adic conductor branches (H1: 6 | a, H2: 2 | a and not 3 | a,
-- H3: 2 | c and 3 | a, H4: 2 | c and not 3 | a).

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H2_R1_H2_R1

private theorem prime_ge113_of_gt109 {p : ℕ} (hp : p.Prime) (h109 : 109 < p) : 113 ≤ p := by
  by_contra hlt
  have hcases : p = 110 ∨ p = 111 ∨ p = 112 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact absurd (hp.eq_one_or_self_of_dvd 2 ⟨55, by decide⟩) (by decide)
  · exact absurd (hp.eq_one_or_self_of_dvd 3 ⟨37, by decide⟩) (by decide)
  · exact absurd (hp.eq_one_or_self_of_dvd 2 ⟨56, by decide⟩) (by decide)

private theorem odd_sq_mod8 {u : ℕ} (hu : u % 2 = 1) : u ^ 2 % 8 = 1 := by
  have h8 : u % 8 = 1 ∨ u % 8 = 3 ∨ u % 8 = 5 ∨ u % 8 = 7 := by omega
  rcases h8 with h | h | h | h <;> rw [Nat.pow_mod, h]

private theorem odd_pow_odd_mod8 {u k : ℕ} (hu : u % 2 = 1) (hk : k % 2 = 1) :
    u ^ k % 8 = u % 8 := by
  obtain ⟨m, hm⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
  have hsq : u ^ 2 % 8 = 1 := odd_sq_mod8 hu
  have h2m : ∀ n : ℕ, u ^ (2 * n) % 8 = 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep : u ^ (2 * (n + 1)) = u ^ (2 * n) * u ^ 2 := by ring
      rw [hstep, Nat.mul_mod, ih, hsq]
  rw [hm, pow_succ, Nat.mul_mod, h2m m, one_mul, Nat.mod_mod]

private theorem pow_odd_mod3 (u : ℕ) {k : ℕ} (hk : k % 2 = 1) : u ^ k % 3 = u % 3 := by
  obtain ⟨m, hm⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
  have h3 : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2 := by omega
  rcases h3 with h0 | h1 | h2
  · rw [Nat.pow_mod, h0, hm, zero_pow (by omega)]; rfl
  · rw [Nat.pow_mod, h1, one_pow]; rfl
  · have h2sq : (2 ^ 2) % 3 = 1 := by decide
    have h2m : ∀ n : ℕ, 2 ^ (2 * n + 1) % 3 = 2 := by
      intro n
      induction n with
      | zero => decide
      | succ n ih =>
        have hstep : 2 ^ (2 * (n + 1) + 1) = 2 ^ (2 * n + 1) * 2 ^ 2 := by ring
        rw [hstep, Nat.mul_mod, ih, h2sq]
    rw [Nat.pow_mod, h2, hm, h2m m]

def H1 : Prop :=
  ∀ {a b c p : ℕ}, 0 < a → 0 < b → 2 ≤ c →
    a.Coprime b → a.Coprime c → b.Coprime c →
    p.Prime → 113 ≤ p →
    b % 2 = 1 → c % 2 = 1 → b.Coprime 15 → ¬ 3 ∣ b → ¬ 5 ∣ b → ¬ 3 ∣ c →
    6 ∣ a → 32 ∣ a ^ 5 → 243 ∣ a ^ 5 → b % 8 = c % 8 → b % 3 = c % 3 →
    a ^ 5 + b ^ p = c ^ 3 →
    (11 ∣ c ∨ 19 ∣ a) ∧ 29 ∣ a * c

def H2 : Prop :=
  ∀ {a b c p : ℕ}, 0 < a → 0 < b → 2 ≤ c →
    a.Coprime b → a.Coprime c → b.Coprime c →
    p.Prime → 113 ≤ p →
    b % 2 = 1 → c % 2 = 1 → b.Coprime 15 → ¬ 3 ∣ b → ¬ 5 ∣ b → ¬ 3 ∣ c →
    2 ∣ a → ¬ 3 ∣ a → 32 ∣ a ^ 5 → b % 8 = c % 8 → a % 3 = b % 3 → c % 3 ≠ b % 3 →
    a ^ 5 + b ^ p = c ^ 3 →
    (11 ∣ c ∨ 19 ∣ a) ∧ 29 ∣ a * c

def H3 : Prop :=
  ∀ {a b c p : ℕ}, 0 < a → 0 < b → 2 ≤ c →
    a.Coprime b → a.Coprime c → b.Coprime c →
    p.Prime → 113 ≤ p →
    a % 2 = 1 → b % 2 = 1 → b.Coprime 15 → ¬ 3 ∣ b → ¬ 5 ∣ b → ¬ 3 ∣ c →
    2 ∣ c → 3 ∣ a → 8 ∣ c ^ 3 → 243 ∣ a ^ 5 → (a + b) % 8 = 0 → b % 3 = c % 3 →
    a ^ 5 + b ^ p = c ^ 3 →
    (11 ∣ c ∨ 19 ∣ a) ∧ 29 ∣ a * c

def H4 : Prop :=
  ∀ {a b c p : ℕ}, 0 < a → 0 < b → 2 ≤ c →
    a.Coprime b → a.Coprime c → b.Coprime c →
    p.Prime → 113 ≤ p →
    a % 2 = 1 → b % 2 = 1 → b.Coprime 15 → ¬ 3 ∣ b → ¬ 5 ∣ b → ¬ 3 ∣ c →
    2 ∣ c → ¬ 3 ∣ a → 8 ∣ c ^ 3 → (a + b) % 8 = 0 → a % 3 = b % 3 → c % 3 ≠ b % 3 →
    a ^ 5 + b ^ p = c ^ 3 →
    (11 ∣ c ∨ 19 ∣ a) ∧ 29 ∣ a * c

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 a b c p ha hb _hc hab hp hp109 hbodd hb15 h3c heq
  have hp113 : 113 ≤ p := prime_ge113_of_gt109 hp hp109
  have hpodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hc2 : 2 ≤ c := by
    by_contra hlt
    have ha1 : 1 ≤ a ^ 5 := pow_pos ha 5
    have hb1 : 1 ≤ b ^ p := pow_pos hb p
    have h01 : c = 0 ∨ c = 1 := by omega
    rcases h01 with rfl | rfl
    · rw [zero_pow (by decide : 3 ≠ 0)] at heq; omega
    · rw [one_pow] at heq; omega
  have hac : a.Coprime c := by
    refine Nat.coprime_of_dvd ?_
    intro q hq hqa hqc
    have hqbp : q ∣ b ^ p := by
      have hsum : q ∣ a ^ 5 + b ^ p := by rw [heq]; exact dvd_pow hqc (by decide : 3 ≠ 0)
      exact (Nat.dvd_add_right (dvd_pow hqa (by decide : 5 ≠ 0))).mp hsum
    have hqb : q ∣ b := hq.dvd_of_dvd_pow hqbp
    have hqg : q ∣ a.gcd b := Nat.dvd_gcd hqa hqb
    rw [hab.gcd_eq_one] at hqg
    exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)
  have hbc : b.Coprime c := by
    refine Nat.coprime_of_dvd ?_
    intro q hq hqb hqc
    have hqa5 : q ∣ a ^ 5 := by
      have hsum : q ∣ a ^ 5 + b ^ p := by rw [heq]; exact dvd_pow hqc (by decide : 3 ≠ 0)
      exact (Nat.dvd_add_left (dvd_pow hqb (by omega))).mp hsum
    have hqa : q ∣ a := hq.dvd_of_dvd_pow hqa5
    have hqg : q ∣ a.gcd b := Nat.dvd_gcd hqa hqb
    rw [hab.gcd_eq_one] at hqg
    exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)
  have h3b : ¬ 3 ∣ b := by
    intro h
    have hg : 3 ∣ b.gcd 15 := Nat.dvd_gcd h (by decide : 3 ∣ 15)
    rw [hb15.gcd_eq_one] at hg
    exact (by decide : ¬ 3 ∣ 1) hg
  have h5b : ¬ 5 ∣ b := by
    intro h
    have hg : 5 ∣ b.gcd 15 := Nat.dvd_gcd h (by decide : 5 ∣ 15)
    rw [hb15.gcd_eq_one] at hg
    exact (by decide : ¬ 5 ∣ 1) hg
  have hmod3 : (a + b) % 3 = c % 3 := by
    have h3 := congrArg (· % 3) heq
    rw [Nat.add_mod, pow_odd_mod3 a (by decide : 5 % 2 = 1), pow_odd_mod3 b hpodd,
      pow_odd_mod3 c (by decide : 3 % 2 = 1)] at h3
    omega
  have hb3ne0 : b % 3 ≠ 0 := fun h => h3b (Nat.dvd_of_mod_eq_zero h)
  have hc3ne0 : c % 3 ≠ 0 := fun h => h3c (Nat.dvd_of_mod_eq_zero h)
  by_cases ha2 : a % 2 = 0
  · have h2a : 2 ∣ a := Nat.dvd_of_mod_eq_zero ha2
    have hcodd : c % 2 = 1 := by
      by_contra hce
      have h2c : 2 ∣ c := Nat.dvd_of_mod_eq_zero (by omega)
      have h2g : 2 ∣ a.gcd c := Nat.dvd_gcd h2a h2c
      rw [hac.gcd_eq_one] at h2g
      exact (by decide : ¬ 2 ∣ 1) h2g
    have h32a : 32 ∣ a ^ 5 := by
      rw [show (32 : ℕ) = 2 ^ 5 by decide]
      exact pow_dvd_pow_of_dvd h2a 5
    have hbc8 : b % 8 = c % 8 := by
      have h8a : 8 ∣ a ^ 5 := dvd_trans (by decide : 8 ∣ 32) h32a
      have h8 := congrArg (· % 8) heq
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h8a, odd_pow_odd_mod8 hbodd hpodd,
        odd_pow_odd_mod8 hcodd (by decide : 3 % 2 = 1)] at h8
      omega
    by_cases ha3 : 3 ∣ a
    · have hcop23 : (2 : ℕ).Coprime 3 := by decide
      have h6a : 6 ∣ a := hcop23.mul_dvd_of_dvd_of_dvd h2a ha3
      have h243a : 243 ∣ a ^ 5 := by
        rw [show (243 : ℕ) = 3 ^ 5 by decide]
        exact pow_dvd_pow_of_dvd ha3 5
      have ha30 : a % 3 = 0 := Nat.mod_eq_zero_of_dvd ha3
      have hbc3 : b % 3 = c % 3 := by omega
      exact h1 ha hb hc2 hab hac hbc hp hp113 hbodd hcodd hb15 h3b h5b h3c h6a h32a h243a hbc8 hbc3 heq
    · have ha3ne0 : a % 3 ≠ 0 := fun h => ha3 (Nat.dvd_of_mod_eq_zero h)
      have ha3c : a % 3 = 1 ∨ a % 3 = 2 := by omega
      have hb3c : b % 3 = 1 ∨ b % 3 = 2 := by omega
      have h3ab : (a % 3 + b % 3) % 3 = c % 3 := by rw [← Nat.add_mod]; exact hmod3
      have hab3 : a % 3 = b % 3 := by
        rcases ha3c with h | h <;> rcases hb3c with h' | h' <;> (rw [h, h'] at h3ab; omega)
      have hcb3 : c % 3 ≠ b % 3 := by
        rcases ha3c with h | h <;> rcases hb3c with h' | h' <;> (rw [h, h'] at h3ab; omega)
      exact h2 ha hb hc2 hab hac hbc hp hp113 hbodd hcodd hb15 h3b h5b h3c h2a ha3 h32a hbc8 hab3 hcb3 heq
  · have haodd : a % 2 = 1 := by omega
    have h2c : 2 ∣ c := by
      have ha5_2 : a ^ 5 % 2 = 1 := by rw [Nat.pow_mod, haodd]
      have hbp_2 : b ^ p % 2 = 1 := by rw [Nat.pow_mod, hbodd, one_pow]; rfl
      have h2 := congrArg (· % 2) heq
      rw [Nat.add_mod, ha5_2, hbp_2] at h2
      by_contra hnc
      have hco : c % 2 = 1 := by
        have : c % 2 ≠ 0 := fun h => hnc (Nat.dvd_of_mod_eq_zero h)
        omega
      have hc3_2 : c ^ 3 % 2 = 1 := by rw [Nat.pow_mod, hco]
      omega
    have h8c : 8 ∣ c ^ 3 := by
      rw [show (8 : ℕ) = 2 ^ 3 by decide]
      exact pow_dvd_pow_of_dvd h2c 3
    have hab8 : (a + b) % 8 = 0 := by
      have h8 := congrArg (· % 8) heq
      rw [Nat.add_mod, odd_pow_odd_mod8 haodd (by decide : 5 % 2 = 1),
        odd_pow_odd_mod8 hbodd hpodd, Nat.mod_eq_zero_of_dvd h8c] at h8
      omega
    by_cases ha3 : 3 ∣ a
    · have h243a : 243 ∣ a ^ 5 := by
        rw [show (243 : ℕ) = 3 ^ 5 by decide]
        exact pow_dvd_pow_of_dvd ha3 5
      have ha30 : a % 3 = 0 := Nat.mod_eq_zero_of_dvd ha3
      have hbc3 : b % 3 = c % 3 := by omega
      exact h3 ha hb hc2 hab hac hbc hp hp113 haodd hbodd hb15 h3b h5b h3c h2c ha3 h8c h243a hab8 hbc3 heq
    · have ha3ne0 : a % 3 ≠ 0 := fun h => ha3 (Nat.dvd_of_mod_eq_zero h)
      have ha3c : a % 3 = 1 ∨ a % 3 = 2 := by omega
      have hb3c : b % 3 = 1 ∨ b % 3 = 2 := by omega
      have h3ab : (a % 3 + b % 3) % 3 = c % 3 := by rw [← Nat.add_mod]; exact hmod3
      have hab3 : a % 3 = b % 3 := by
        rcases ha3c with h | h <;> rcases hb3c with h' | h' <;> (rw [h, h'] at h3ab; omega)
      have hcb3 : c % 3 ≠ b % 3 := by
        rcases ha3c with h | h <;> rcases hb3c with h' | h' <;> (rw [h, h'] at h3ab; omega)
      exact h4 ha hb hc2 hab hac hbc hp hp113 haodd hbodd hb15 h3b h5b h3c h2c ha3 h8c hab8 hab3 hcb3 heq

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H2_R1_H2_R1
