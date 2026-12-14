import OMAReductions.R_oeis_a002145_R1_H2_R1
import Mathlib
/-! Reduce to binary representations with a fixed first prime. -/

-- Source: reductions/oeis-a002145.R1.H2.R1.lean

namespace OMA.R_oeis_a002145_R1_H2_R1_H4_R1

private theorem three_of_two {p q r : ℕ} (h5 : 5 < p) (hq : q.Prime) (hr : r.Prime)
    (hq4 : q % 4 = 1) (hr4 : r % 4 = 1) (h : p - 5 = q + r) :
    OMA.S_oeis_a002145.SumOfThreePrimesOneModFour p := by
  show ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a % 4 = 1 ∧ b % 4 = 1 ∧ c % 4 = 1 ∧
    p = a + b + c
  exact ⟨5, q, r, by norm_num, hq, hr, by norm_num, hq4, hr4, by omega⟩

private theorem witness_of_card_pos {n : ℕ}
    (h : 0 < ((Finset.range n).filter
      (fun q => q.Prime ∧ q % 4 = 1 ∧ (n - q).Prime ∧ (n - q) % 4 = 1)).card) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 4 = 1 ∧ r % 4 = 1 ∧ n = q + r := by
  obtain ⟨q, hq⟩ := Finset.card_pos.mp h
  rw [Finset.mem_filter, Finset.mem_range] at hq
  obtain ⟨hlt, hqp, hq4, hrp, hr4⟩ := hq
  exact ⟨q, n - q, hqp, hrp, hq4, hr4, by omega⟩

/-- Finite range: binary representation by two primes ≡ 1 (mod 4). -/
def H1 : Prop :=
  ∀ n : ℕ, 99999990 < n → n ≤ 1000000000000 → n % 24 = 18 →
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 4 = 1 ∧ r % 4 = 1 ∧ n = q + r

/-- Asymptotic range: positivity of the two-prime (≡ 1 mod 4) convolution count. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000000000000 < n → n % 24 = 18 →
    0 < ((Finset.range n).filter
      (fun q => q.Prime ∧ q % 4 = 1 ∧ (n - q).Prime ∧ (n - q) % 4 = 1)).card

theorem main : H1 → H2 → OMA.R_oeis_a002145_R1_H2_R1.H4 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  unfold OMA.R_oeis_a002145_R1_H2_R1.H4
  intro p _hp hbig hmod
  intro _ _ _ _ _ _ _ _ _ _ _ _
  have hn4 : (p - 5) % 24 = 18 := by omega
  have hrep : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 4 = 1 ∧ r % 4 = 1 ∧ p - 5 = q + r := by
    by_cases hle : p - 5 ≤ 1000000000000
    · exact h1 (p - 5) (by omega) hle hn4
    · exact witness_of_card_pos (h2 (p - 5) (by omega) hn4)
  obtain ⟨q, r, hq, hr, hq4, hr4, h⟩ := hrep
  exact three_of_two (by omega) hq hr hq4 hr4 h

end OMA.R_oeis_a002145_R1_H2_R1_H4_R1
