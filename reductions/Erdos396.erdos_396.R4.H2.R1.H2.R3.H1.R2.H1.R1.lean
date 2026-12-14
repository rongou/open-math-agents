import OMAReductions.R_Erdos396_erdos_396_R4_H2_R1_H2_R3_H1_R2

/-! Reduce truncated carries to two estimates for simultaneous smooth shifts. -/

open scoped Classical
namespace OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R3_H1_R2_H1_R1

/-- Simultaneously smooth shifted integers in the specified progression. -/
def H1 : Prop :=
  ∀ k v : ℕ, 5 ≤ k → ∃ A : ℕ, ∀ T : ℕ, ∃ N ≥ T,
    let W := (Finset.range N).filter fun n =>
      k < n ∧ (2 * k).factorial ^ (k + 1) ∣ n + 1 ∧
      ∀ i ≤ k, ∀ p : ℕ, p.Prime → p ∣ n - i → p ^ v ≤ n
    N < A * W.card

/-- Relative exceptional-set estimate inside a smooth tuple population. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ v ≥ 2, ∀ u : ℕ, ∃ T : ℕ, ∀ N ≥ T,
    let W := (Finset.range N).filter fun n =>
      k < n ∧ (2 * k).factorial ^ (k + 1) ∣ n + 1 ∧
      ∀ i ≤ k, ∀ p : ℕ, p.Prime → p ∣ n - i → p ^ v ≤ n
    ∀ B : Finset ℕ, B ⊆ W →
      (∀ n ∈ B, ∃ p : ℕ, p.Prime ∧ 2 * k < p ∧ n < p ^ u ∧
        (∃ i ≤ k, p ∣ n - i) ∧
        ∀ j ≥ 2, j ≤ Nat.log p (2 * n) → 2 * (n % p ^ j) < p ^ j) →
      2 * B.card ≤ W.card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R3_H1_R2.H1 := by
  classical
  intro smooth exceptional k hk
  obtain ⟨v, _, hv⟩ := exceptional k hk
  obtain ⟨A, hA⟩ := smooth k v hk
  refine ⟨2 * A, fun u T => ?_⟩
  obtain ⟨t, ht⟩ := hv u
  obtain ⟨N, hN, hsize⟩ := hA (max T t)
  let W := (Finset.range N).filter fun n =>
    k < n ∧ (2 * k).factorial ^ (k + 1) ∣ n + 1 ∧
    ∀ i ≤ k, ∀ p : ℕ, p.Prime → p ∣ n - i → p ^ v ≤ n
  let good := fun n : ℕ => ∀ p : ℕ, p.Prime → 2 * k < p → n < p ^ u →
    ∀ i ≤ k, p ∣ n - i → ∃ j ≥ 2, j ≤ Nat.log p (2 * n) ∧ p ^ j ≤ 2 * (n % p ^ j)
  change N < A * W.card at hsize
  have hb : 2 * (W.filter fun n => ¬ good n).card ≤ W.card := by
    apply ht N ((le_max_right _ _).trans hN) _ (Finset.filter_subset _ _)
    intro n hn
    have fail := (Finset.mem_filter.mp hn).2
    dsimp [good] at fail
    push_neg at fail
    obtain ⟨p, hp, hpk, hu, i, hi, hd, miss⟩ := fail
    exact ⟨p, hp, hpk, hu, ⟨i, hi, hd⟩, miss⟩
  refine ⟨N, (le_max_left _ _).trans hN, W.filter good, ?_, ?_⟩
  · have partition := Finset.card_filter_add_card_filter_not (s := W) good
    have bound : W.card ≤ 2 * (W.filter good).card := by omega
    calc
      N < A * W.card := hsize
      _ ≤ A * (2 * (W.filter good).card) := Nat.mul_le_mul_left _ bound
      _ = _ := by ring
  · intro n hn
    obtain ⟨hnW, hg⟩ := Finset.mem_filter.mp hn
    obtain ⟨hr, hk', hm, _⟩ := Finset.mem_filter.mp hnW
    exact ⟨Finset.mem_range.mp hr, hk', hm, hg⟩

end OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R3_H1_R2_H1_R1
