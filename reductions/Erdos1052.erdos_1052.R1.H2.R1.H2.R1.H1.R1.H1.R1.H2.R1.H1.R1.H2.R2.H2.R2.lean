import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2

/-! The unique window prime has one of two direct shapes, as in PR #44867.
The first step restricts the least prime factor of the binary
seed in the fourfold shape and the possible supplier at Fermat level 12.
The remaining step asks for a uniform exponent bound with these restrictions. -/
-- Credit: @betaww
-- uses note #415339
-- uses note #415341
-- uses note #415345
-- uses note #415347

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H2_R2

/-- Arithmetic restrictions on the direct window pair. -/
def H1 : Prop :=
  ∀ (n : ℕ) (S : Finset ℕ) (q z : ℕ), Erdos1052.IsUnitaryPerfect n →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) → (∀ p ∈ S, 25000 ≤ p) →
    ∏ p ∈ S, (1 + 5/(p : ℚ)) ≤ 5001/5000 → 5 ∣ n →
    let a := padicValNat 2 n
    0 < a → (∀ p : ℕ, p.Prime → p ∣ n → ¬ p^2 ∣ n → p < 41348 →
      p ∈ ({2,3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ)) →
    (∀ r : ℕ, (19423 < r ∧ r.Prime ∧ r ∣ n ∧ ¬ r^2 ∣ n) ∧ r < 126943 → r = q) →
    q.Prime → q < 126943 → z ∈ S → z ≤ 63472 →
    ((q+1 = 2*z ∧ z%3 = 1) ∨ (q+1 = 4*z ∧ z%3 = 2)) →
    (q+1 = 4*z → 64 ∣ a → 117818 ≤ (2^a+1).minFac) ∧
    (∀ b : ℕ, Odd b → a = 4096*b → 32026 ≤ z ∧ q+1 = 2*z ∧
      ({114689,26017793,63766529,190274191361} : Finset ℕ) ⊆ S)

/-- The uniform bound in the unique window with a direct supplier. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2^a) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ))) ≤ 2101/2097 →
    4 ∣ a → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ)+1)/((z : ℚ)-2-(N.card : ℚ))) ≤ 2101/2097 →
      (∃ z ∈ N, z ∣ 2^a+1 ∧ z%3 = 2) ∧ ∀ z ∈ N, z%3 = 2 → Even (n.factorization z)) →
    16 ∣ a → a%64 ≠ 32 → 31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ a →
    ∏ z ∈ S, (1 + 5/(z : ℚ)) ≤ 5001/5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ r : ℕ, r.Prime → r ∣ n → ¬ r^2 ∣ n → r < 41348 →
      r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨
      r = 3967 ∨ r = 8191 ∨ r = 19423) →
    let window := fun r : ℕ => (19423 < r ∧ r.Prime ∧ r ∣ n ∧ ¬ r^2 ∣ n) ∧ r < 126943
    (∃ q, window q ∧ 50000 < q ∧ (∀ r, window r → r = q) ∧ ∃ z ∈ S, z ≤ 63472 ∧
      ((q+1 = 2*z ∧ z%3 = 1) ∨ (q+1 = 4*z ∧ z%3 = 2)) ∧
      (q+1 = 4*z → 64 ∣ a → 117818 ≤ (2^a+1).minFac) ∧
      (∀ b : ℕ, Odd b → a = 4096*b → 32026 ≤ z ∧ q+1 = 2*z ∧
        ({114689,26017793,63766529,190274191361} : Finset ℕ) ⊆ S)) → a ≤ A

/-- The third shape gives a second prime in the same window (PR #44867). -/
private theorem direct_pair {q z : ℕ} {extra : ℕ → Prop} (hi : q < 126943) (floor : 25000 ≤ z)
    (unique : ∀ r, extra r ∧ r < 126943 → r = q)
    (shape : (q+1 = 2*z ∧ z%3 = 1) ∨ (q+1 = 4*z ∧ z%3 = 2) ∨
      (q+3 = 4*z ∧ z%3 = 1 ∧ extra (2*z-1))) :
    (q+1 = 2*z ∧ z%3 = 1) ∨ (q+1 = 4*z ∧ z%3 = 2) := by
  rcases shape with two | four | ⟨link, _, child⟩
  · exact Or.inl two
  · exact Or.inr four
  · have same := unique (2*z-1) ⟨child, by omega⟩
    omega

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2.H2 := by
  rintro h₁ ⟨A, bound⟩
  refine ⟨A, ?_⟩
  intro n perfect nonsq S rep sizes large a4 n3 n5 n7 n19 admissible a16 a32 n31 n223 n607
    n3967 a48 thin floor n8191 n7933 n16381 n19423 gap
  dsimp only
  rintro ⟨q, ⟨⟨extra, hi⟩, lo, z, hz, cap, shape⟩, unique⟩
  have direct := direct_pair hi (floor z hz) unique shape
  have small (r : ℕ) (prime : r.Prime) (rn : r ∣ n) (simple : ¬ r^2 ∣ n) (low : r < 41348) :
      r ∈ ({2,3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ) := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using gap r prime rn simple low
  have restrictions := h₁ n S q z perfect rep floor thin n5 (lt_of_lt_of_le (by decide : 0 < 48) a48) small unique
    extra.2.1 hi hz cap direct
  apply bound n perfect nonsq S rep sizes large a4 n3 n5 n7 n19 admissible a16 a32 n31 n223 n607
    n3967 a48 thin floor n8191 n7933 n16381 n19423 gap
  exact ⟨q, ⟨extra, hi⟩, lo, unique, z, hz, cap, direct, restrictions⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H2_R2
