import OMAReductions.R_oeis_a230667_R1_H2_R1
import Mathlib

/-!
Five further multiplicative-order obstructions for the A230667 remainder.
Source: https://oeis.org/A230667
-/
namespace OMA.R_oeis_a230667_R1_H2_R1_H2_R1
open OMA.S_oeis_a230667

-- Credit: @GearoidDC
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0b255468236cc12885629528c3dc5ada1aa75e68/proofs/oeis-a230667.R1.H2.R1.H1.lean (via LTS Wiki)
private theorem forced_order {x : ℕ} (hg : Good x)
    (q d : ℕ) (hq : 1 < q) (hx : q < x) (hd : 0 < d) (hqx : q ∣ x)
    (period : 2 ^ d % q = 1)
    (cert : ∀ r : Fin d, 2 ^ r.val % q = 1 → r.val = 0) :
    d ∣ x - 1 := by
  have hm : 2 ^ (x - 1) % q = 1 := by
    rcases hg with hp | ⟨_, h⟩
    · rcases (Nat.dvd_prime hp).mp hqx with h | h <;> omega
    · rw [← Nat.mod_mod_of_dvd _ hqx, h, Nat.mod_eq_of_lt hq]
  have reduce (e : ℕ) : 2 ^ e % q = 2 ^ (e % d) % q := by
    conv_lhs => rw [← Nat.div_add_mod e d, pow_add, pow_mul]
    rw [Nat.mul_mod, Nat.pow_mod, period, one_pow, Nat.mod_eq_of_lt hq,
        one_mul, Nat.mod_mod]
  rw [reduce] at hm
  exact Nat.dvd_of_mod_eq_zero (cert ⟨_, Nat.mod_lt (x - 1) hd⟩ hm)

private theorem order17 (x : ℕ) (hx : 17 < x) (hg : Good x) (hd : 17 ∣ x) :
    8 ∣ x - 1 :=
  forced_order hg 17 8 (by decide) hx (by decide) hd (by decide) (by decide)

private theorem order19 (x : ℕ) (hx : 19 < x) (hg : Good x) (hd : 19 ∣ x) :
    18 ∣ x - 1 :=
  forced_order hg 19 18 (by decide) hx (by decide) hd (by decide) (by decide)

private theorem order23 (x : ℕ) (hx : 23 < x) (hg : Good x) (hd : 23 ∣ x) :
    11 ∣ x - 1 :=
  forced_order hg 23 11 (by decide) hx (by decide) hd (by decide) (by decide)

private theorem order29 (x : ℕ) (hx : 29 < x) (hg : Good x) (hd : 29 ∣ x) :
    28 ∣ x - 1 :=
  forced_order hg 29 28 (by decide) hx (by decide) hd (by decide) (by decide)

private theorem order31 (x : ℕ) (hx : 31 < x) (hg : Good x) (hd : 31 ∣ x) :
    5 ∣ x - 1 :=
  forced_order hg 31 5 (by decide) hx (by decide) hd (by decide) (by decide)

def H1 : Prop := ∀ m : ℕ, 17 ≤ m → m % 20 = 3 →
  ¬ (∃ i < 6, 9 ∣ m + 2*i ∨ 25 ∣ m + 2*i ∨
    (7 ∣ m + 2*i ∧ ¬ 3 ∣ m + 2*i - 1) ∨
    (11 ∣ m + 2*i ∧ ¬ 10 ∣ m + 2*i - 1) ∨
    (13 ∣ m + 2*i ∧ ¬ 12 ∣ m + 2*i - 1)) →
  ¬ (∃ i < 6, 17 < m + 2*i ∧ 17 ∣ m + 2*i ∧ ¬ 8 ∣ m + 2*i - 1) →
  ¬ (∃ i < 6, 19 < m + 2*i ∧ 19 ∣ m + 2*i ∧ ¬ 18 ∣ m + 2*i - 1) →
  ¬ (∃ i < 6, 23 < m + 2*i ∧ 23 ∣ m + 2*i ∧ ¬ 11 ∣ m + 2*i - 1) →
  ¬ (∃ i < 6, 29 < m + 2*i ∧ 29 ∣ m + 2*i ∧ ¬ 28 ∣ m + 2*i - 1) →
  ¬ (∃ i < 6, 31 < m + 2*i ∧ 31 ∣ m + 2*i ∧ ¬ 5 ∣ m + 2*i - 1) →
  ¬ ∀ i : ℕ, i < 6 → Good (m + 2*i)

def H2 : Prop := ∀ m : ℕ, 17 ≤ m → m % 20 = 17 →
  ¬ (∃ i < 6, 9 ∣ m + 2*i ∨ 25 ∣ m + 2*i ∨
    (7 ∣ m + 2*i ∧ ¬ 3 ∣ m + 2*i - 1) ∨
    (11 ∣ m + 2*i ∧ ¬ 10 ∣ m + 2*i - 1) ∨
    (13 ∣ m + 2*i ∧ ¬ 12 ∣ m + 2*i - 1)) →
  ¬ (∃ i < 6, 17 < m + 2*i ∧ 17 ∣ m + 2*i ∧ ¬ 8 ∣ m + 2*i - 1) →
  ¬ (∃ i < 6, 19 < m + 2*i ∧ 19 ∣ m + 2*i ∧ ¬ 18 ∣ m + 2*i - 1) →
  ¬ (∃ i < 6, 23 < m + 2*i ∧ 23 ∣ m + 2*i ∧ ¬ 11 ∣ m + 2*i - 1) →
  ¬ (∃ i < 6, 29 < m + 2*i ∧ 29 ∣ m + 2*i ∧ ¬ 28 ∣ m + 2*i - 1) →
  ¬ (∃ i < 6, 31 < m + 2*i ∧ 31 ∣ m + 2*i ∧ ¬ 5 ∣ m + 2*i - 1) →
  ¬ ∀ i : ℕ, i < 6 → Good (m + 2*i)

theorem main : H1 → H2 → OMA.R_oeis_a230667_R1_H2_R1.H2 := by
  intro firstClass secondClass m hm hr hold
  by_cases h17 : (∃ i < 6, 17 < m + 2*i ∧ 17 ∣ m + 2*i ∧ ¬ 8 ∣ m + 2*i - 1)
  · intro allGood
    obtain ⟨i,hi,hgt,hdiv,hnot⟩ := h17
    exact hnot (order17 (m+2*i) hgt (allGood i hi) hdiv)
  · by_cases h19 : (∃ i < 6, 19 < m + 2*i ∧ 19 ∣ m + 2*i ∧ ¬ 18 ∣ m + 2*i - 1)
    · intro allGood
      obtain ⟨i,hi,hgt,hdiv,hnot⟩ := h19
      exact hnot (order19 (m+2*i) hgt (allGood i hi) hdiv)
    · by_cases h23 : (∃ i < 6, 23 < m + 2*i ∧ 23 ∣ m + 2*i ∧ ¬ 11 ∣ m + 2*i - 1)
      · intro allGood
        obtain ⟨i,hi,hgt,hdiv,hnot⟩ := h23
        exact hnot (order23 (m+2*i) hgt (allGood i hi) hdiv)
      · by_cases h29 : (∃ i < 6, 29 < m + 2*i ∧ 29 ∣ m + 2*i ∧ ¬ 28 ∣ m + 2*i - 1)
        · intro allGood
          obtain ⟨i,hi,hgt,hdiv,hnot⟩ := h29
          exact hnot (order29 (m+2*i) hgt (allGood i hi) hdiv)
        · by_cases h31 : (∃ i < 6, 31 < m + 2*i ∧ 31 ∣ m + 2*i ∧ ¬ 5 ∣ m + 2*i - 1)
          · intro allGood
            obtain ⟨i,hi,hgt,hdiv,hnot⟩ := h31
            exact hnot (order31 (m+2*i) hgt (allGood i hi) hdiv)
          · rcases hr with h3 | h17mod
            · exact firstClass m hm h3 hold h17 h19 h23 h29 h31
            · exact secondClass m hm h17mod hold h17 h19 h23 h29 h31

end OMA.R_oeis_a230667_R1_H2_R1_H2_R1
