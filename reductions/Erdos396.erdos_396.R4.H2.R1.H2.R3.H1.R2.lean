import OMAReductions.R_Erdos396_erdos_396_R4_H2_R1_H2_R3

namespace OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R3_H1_R2

/-- Uniform lower density along subsequences for the truncated prime ranges. -/
def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ A : ℕ, ∀ u T : ℕ, ∃ N ≥ T, ∃ S : Finset ℕ,
    N < A * S.card ∧ ∀ n ∈ S, n < N ∧ k < n ∧
      (2 * k).factorial ^ (k + 1) ∣ n + 1 ∧
      ∀ p : ℕ, p.Prime → 2 * k < p → n < p ^ u → ∀ i ≤ k, p ∣ n - i →
        ∃ j ≥ 2, j ≤ Nat.log p (2 * n) ∧ p ^ j ≤ 2 * (n % p ^ j)

/-- The upper density of missed carries from primes below the root cutoff
can be made arbitrarily small, without a progression restriction. -/
def H2 : Prop :=
  ∀ k D : ℕ, ∃ u T : ℕ, ∀ N ≥ T, ∀ B : Finset ℕ,
    (∀ n ∈ B, n < N ∧ k < n ∧ ∃ p : ℕ, p.Prime ∧ 2 * k < p ∧
      p ^ u ≤ n ∧ ∃ i ≤ k, p ∣ n - i ∧
      ∀ j ≥ 2, j ≤ Nat.log p (2 * n) → 2 * (n % p ^ j) < p ^ j) →
    D * B.card ≤ N

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R3.H1 := by
  classical
  intro dense tail k hk
  obtain ⟨A, hA⟩ := dense k hk
  refine ⟨2 * A, fun T => ?_⟩
  obtain ⟨u, t, ht⟩ := tail k (2 * A)
  obtain ⟨N, hN, S, hsize, hs⟩ := hA u (max T t)
  let good := fun n : ℕ => ∀ p : ℕ, p.Prime → 2 * k < p → ∀ i ≤ k, p ∣ n - i →
    ∃ j ≥ 2, j ≤ Nat.log p (2 * n) ∧ p ^ j ≤ 2 * (n % p ^ j)
  have hbad := ht N (le_trans (le_max_right _ _) hN) (S.filter fun n => ¬ good n)
  have hb : (2 * A) * (S.filter fun n => ¬ good n).card ≤ N := by
    apply hbad
    intro n hn
    obtain ⟨hnS, fail⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnN, hkn, _, large⟩ := hs n hnS
    change ¬ (∀ p : ℕ, p.Prime → 2 * k < p → ∀ i ≤ k, p ∣ n - i →
      ∃ j ≥ 2, j ≤ Nat.log p (2 * n) ∧ p ^ j ≤ 2 * (n % p ^ j)) at fail
    push_neg at fail
    obtain ⟨p, hp, hpk, i, hi, hd, miss⟩ := fail
    refine ⟨hnN, hkn, p, hp, hpk, ?_, i, hi, hd, miss⟩
    by_contra! h
    obtain ⟨j, hj, hl, hc⟩ := large p hp hpk h i hi hd
    exact (Nat.not_lt_of_ge hc) (miss j hj hl)
  refine ⟨N, le_trans (le_max_left _ _) hN, S.filter good, ?_, ?_⟩
  · have split := Finset.card_filter_add_card_filter_not (s := S) good
    have eqn := congrArg (fun x : ℕ => A * x) split
    simp only [Nat.mul_add] at eqn
    rw [Nat.mul_assoc] at hb ⊢
    omega
  · intro n hn
    obtain ⟨hnS, hgood⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnN, hkn, hm, _⟩ := hs n hnS
    exact ⟨hnN, hkn, hm, hgood⟩

end OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R3_H1_R2
