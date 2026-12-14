import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R1_H3_R2

/-! A decomposition of the first-power primes into runs under doubling and subtracting one. -/

namespace OMA.R_Erdos1052_erdos_1052_R6_H3_R1_H3_R2_H1_R1

/-- Count starts of runs of first-power primes under the map p ↦ 2p - 1. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ (a : ℕ) (s : Finset ℕ) (e : ℕ → ℕ),
    Even a → 50 ≤ a → 6 ≤ s.card → Even s.card →
    (∀ p ∈ s, p.Prime ∧ p ≠ 2 ∧ 0 < e p ∧ 7 ≤ p ^ e p ∧ p ^ e p % 6 = 1 ∧
      (p % 3 = 2 → Even (e p) ∧ 2 ≤ e p ∧ (1 + p ^ e p).factorization 2 = 1)) →
    (1 + 2 ^ a) * (∏ p ∈ s, (1 + p ^ e p)) = 2 ^ (a + 1) * (∏ p ∈ s, p ^ e p) →
    (∑ p ∈ s, (1 + p ^ e p).factorization 2) = a + 1 →
    let T := s.filter fun p => e p = 1
    (T.filter fun p => ¬ ∃ q ∈ T, 2 * q - 1 = p).card ≤ B

/-- A balanced profile omits at least one of the first L+1 terms of
every run. The term at index j starting at q is 1 + 2^j (q-1). -/
def H2 : Prop :=
  ∃ L : ℕ, ∀ (a : ℕ) (s : Finset ℕ) (e : ℕ → ℕ),
    Even a → 50 ≤ a → 6 ≤ s.card → Even s.card →
    (∀ p ∈ s, p.Prime ∧ p ≠ 2 ∧ 0 < e p ∧ 7 ≤ p ^ e p ∧ p ^ e p % 6 = 1 ∧
      (p % 3 = 2 → Even (e p) ∧ 2 ≤ e p ∧ (1 + p ^ e p).factorization 2 = 1)) →
    (1 + 2 ^ a) * (∏ p ∈ s, (1 + p ^ e p)) = 2 ^ (a + 1) * (∏ p ∈ s, p ^ e p) →
    (∑ p ∈ s, (1 + p ^ e p).factorization 2) = a + 1 →
    ∀ q ∈ s.filter (fun p => e p = 1), ∃ j ≤ L,
      1 + 2 ^ j * (q - 1) ∉ s.filter (fun p => e p = 1)

private lemma decompose (T : Finset ℕ) (ht : ∀ p ∈ T, 2 ≤ p) (p : ℕ) (hp : p ∈ T) :
    ∃ q ∈ T.filter (fun x => ¬ ∃ y ∈ T, 2 * y - 1 = x), ∃ k : ℕ,
      p = 1 + 2 ^ k * (q - 1) ∧ ∀ j ≤ k, 1 + 2 ^ j * (q - 1) ∈ T := by
  classical
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases hpred : ∃ y ∈ T, 2 * y - 1 = p
    · obtain ⟨y, hy, he⟩ := hpred
      have hy2 := ht y hy
      obtain ⟨q, hq, k, hk, hrun⟩ := ih y (by omega) hy
      have hnext : p = 1 + 2 ^ (k + 1) * (q - 1) := by
        rw [pow_succ]
        rw [Nat.mul_right_comm]
        omega
      refine ⟨q, hq, k + 1, hnext, ?_⟩
      intro j hj
      rcases Nat.lt_or_eq_of_le hj with h | rfl
      · exact hrun j (by omega)
      · rwa [← hnext]
    · have hp2 := ht p hp
      refine ⟨p, Finset.mem_filter.mpr ⟨hp, hpred⟩, 0, ?_, ?_⟩
      · simp only [pow_zero, one_mul]
        omega
      · intro j hj
        have : j = 0 := by omega
        rw [this, pow_zero, one_mul, show 1 + (p - 1) = p by omega]
        exact hp

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H3_R1_H3_R2.H1 := by
  classical
  rintro ⟨B, hb⟩ ⟨L, hl⟩
  refine ⟨B * L, ?_⟩
  intro a s e ha ha50 hs he hcomp hbal hv
  let T := s.filter fun p => e p = 1
  let S := T.filter fun x => ¬ ∃ y ∈ T, 2 * y - 1 = x
  have hS : S.card ≤ B := hb a s e ha ha50 hs he hcomp hbal hv
  have hgap := hl a s e ha ha50 hs he hcomp hbal hv
  have hcover : T ⊆ (S ×ˢ Finset.range L).image
      (fun z : ℕ × ℕ => 1 + 2 ^ z.2 * (z.1 - 1)) := by
    intro p hp
    obtain ⟨q, hq, k, hk, hrun⟩ := decompose T
      (fun x hx => (hcomp x (Finset.mem_filter.mp hx).1).1.two_le) p hp
    obtain ⟨j, hj, hmiss⟩ := hgap q (Finset.mem_filter.mp hq).1
    have hlt : k < j := lt_of_not_ge fun h => hmiss (hrun j h)
    exact Finset.mem_image.mpr ⟨(q, k), Finset.mem_product.mpr
      ⟨hq, Finset.mem_range.mpr (by omega)⟩, hk.symm⟩
  calc
    T.card ≤ _ := Finset.card_le_card hcover
    _ ≤ (S ×ˢ Finset.range L).card := Finset.card_image_le
    _ = S.card * L := by simp
    _ ≤ B * L := Nat.mul_le_mul_right L hS

end OMA.R_Erdos1052_erdos_1052_R6_H3_R1_H3_R2_H1_R1
