import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R3_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R6_H3_R3_H1_R2_H2_R2

open scoped BigOperators

-- Bound the number of distinct residual primes in a solution.
def H1 : Prop :=
  ∃ K : ℕ, ∀ (S : Finset ℕ) (e : ℕ → ℕ) (a b : ℕ),
    50 ≤ a → a % 4 = 2 → 0 < b → Even b →
    (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5 ∧ 0 < e p ∧ p ^ e p % 3 = 1) →
    (1 + 2 ^ a) * (1 + 5 ^ b) * (∏ p ∈ S, (1 + p ^ e p)) =
      2 * 2 ^ a * 5 ^ b * (∏ p ∈ S, p ^ e p) → S.card ≤ K

-- Products of boundedly many factors (1 + 1/x) have a gap below two.
-- In any convergent sequence, pass to a subsequence in each coordinate
-- which is constant or tends to infinity. The latter factors approach
-- one from above, so the products cannot approach two from below.
def H2 : Prop :=
  ∀ K : ℕ, ∃ B : ℕ, ∀ (S : Finset ℕ) (f : ℕ → ℕ) (t : ℕ),
    S.card ≤ K → 0 < t → (∀ p ∈ S, 0 < f p) →
    let N := (1 + t) * ∏ p ∈ S, (1 + f p)
    let D := t * ∏ p ∈ S, f p
    N < 2 * D → N ≤ 2 ^ B * (2 * D - N)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H3_R3_H1_R2.H2 := by
  rintro ⟨K, hK⟩ hgap
  obtain ⟨B, hB⟩ := hgap K
  refine ⟨B, ?_⟩
  intro S e a b ha hm hb he hp hid
  have hc := hK S e a b ha hm hb he hp hid
  let N := (1 + 5 ^ b) * ∏ p ∈ S, (1 + p ^ e p)
  let D := 5 ^ b * ∏ p ∈ S, p ^ e p
  have h : (1 + 2 ^ a) * N = 2 ^ a * (2 * D) := by
    dsimp [N, D]
    linear_combination hid
  have hn : 0 < N := by
    dsimp [N]
    positivity
  have hlt : N < 2 * D := by
    by_contra! hle
    have := Nat.mul_le_mul_left (2 ^ a) hle
    nlinarith only [this, hn, h]
  have hg : N ≤ 2 ^ B * (2 * D - N) :=
    hB S (fun p => p ^ e p) (5 ^ b) hc (by positivity)
      (fun p hmem => pow_pos (hp p hmem).1.pos _) hlt
  have hd : 2 ^ a * (2 * D - N) = N := by
    rw [Nat.mul_sub]
    rw [← h, add_mul, one_mul]
    omega
  by_contra! hab
  have hpow : (2 : ℕ) ^ B < 2 ^ a := Nat.pow_lt_pow_right (by decide) hab
  have := Nat.mul_lt_mul_of_pos_right hpow (Nat.sub_pos_of_lt hlt)
  omega

end OMA.R_Erdos1052_erdos_1052_R6_H3_R3_H1_R2_H2_R2
