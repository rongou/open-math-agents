import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R3_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R6_H3_R3_H1_R2_H2_R1

open scoped BigOperators

-- Bound the number of residual prime components in the arithmetic branch.
def H1 : Prop :=
  ∃ K : ℕ, ∀ (S : Finset ℕ) (e : ℕ → ℕ) (a b : ℕ),
    50 ≤ a → a % 4 = 2 → 0 < b → Even b →
    (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5 ∧ 0 < e p ∧ p ^ e p % 3 = 1) →
    (1 + 2 ^ a) * (1 + 5 ^ b) * (∏ p ∈ S, (1 + p ^ e p)) =
      2 * 2 ^ a * 5 ^ b * (∏ p ∈ S, p ^ e p) → S.card ≤ K

-- For bounded support the odd products have a uniform gap below twice
-- their denominator. Clearing the even component turns this into a bound
-- on its size. The residual bases need only be odd integers above one.
def H2 : Prop :=
  ∀ K : ℕ, ∃ B : ℕ, ∀ (S : Finset ℕ) (e : ℕ → ℕ) (b : ℕ),
    S.card ≤ K → 0 < b →
    (∀ p ∈ S, Odd p ∧ 1 < p ∧ 0 < e p) →
    let D := 5 ^ b * (∏ p ∈ S, p ^ e p)
    let N := (1 + 5 ^ b) * (∏ p ∈ S, (1 + p ^ e p))
    N < 2 * D → N ≤ B * (2 * D - N)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H3_R3_H1_R2.H2 := by
  rintro ⟨K, hk⟩ hgap
  obtain ⟨B, hB⟩ := hgap K
  refine ⟨B, ?_⟩
  intro S e a b ha ham hb hbe hp heq
  have hc := hk S e a b ha ham hb hbe hp heq
  let D := 5 ^ b * (∏ p ∈ S, p ^ e p)
  let N := (1 + 5 ^ b) * (∏ p ∈ S, (1 + p ^ e p))
  have hid : (1 + 2 ^ a) * N = 2 ^ a * (2 * D) := by
    simpa [N, D, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using heq
  have hpos : 0 < N := by
    dsimp [N]
    exact Nat.mul_pos (by positivity) (Finset.prod_pos fun i hi => by positivity)
  have hlt : N < 2 * D := by
    by_contra! h
    have := Nat.mul_le_mul_left (2 ^ a) h
    rw [Nat.add_mul, one_mul] at hid
    omega
  have hbound := hB S e b hc hb (fun p h => by
    obtain ⟨hpr, htwo, _, _, he, _⟩ := hp p h
    exact ⟨hpr.odd_of_ne_two htwo, hpr.one_lt, he⟩) hlt
  change N ≤ B * (2 * D - N) at hbound
  have hdiff : 2 ^ a * (2 * D - N) = N := by
    rw [Nat.mul_sub, ← hid, Nat.add_mul, one_mul]
    omega
  exact (Nat.lt_two_pow_self : a < 2 ^ a).le.trans
    ((Nat.mul_le_mul_right_iff (by omega : 0 < 2 * D - N)).mp (hdiff.le.trans hbound))

end OMA.R_Erdos1052_erdos_1052_R6_H3_R3_H1_R2_H2_R1
