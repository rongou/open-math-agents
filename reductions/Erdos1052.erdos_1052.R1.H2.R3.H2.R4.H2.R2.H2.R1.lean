import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R4_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R4_H2_R2_H2_R1

-- Bound matchings of odd primes occurring exactly once in the factorization.
-- Each matched pair consumes a distinct factor q of a distinct unitary factor p+1.
def H1 : Prop :=
  ∀ b : ℕ, ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ 2 ≤ n.factorization p) →
    (∀ r ∈ n.primeFactors,
      ((n.primeFactors.erase 2).filter fun p => p ∣ 1 + r ^ n.factorization r).card ≤ b) →
    ∀ (s : Finset ℕ) (f : ℕ → ℕ),
      (∀ p ∈ s, p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p = 1 ∧
        f p ∈ n.primeFactors ∧ f p ≠ 2 ∧ n.factorization (f p) = 1 ∧ f p ∣ 1+p) →
      Set.InjOn f (s : Set ℕ) → Disjoint s (s.image f) → s.card ≤ C

-- Alternate edges of a simple path give a matching covering all its vertices.
def H2 : Prop :=
  ∀ (v : ℕ → ℕ) (k : ℕ), (∀ i j : ℕ, i < j → j < 2*k → v i ≠ v j) →
    ∃ (s : Finset ℕ) (f : ℕ → ℕ), s.card = k ∧
      Set.InjOn f (s : Set ℕ) ∧ Disjoint s (s.image f) ∧
      ∀ p ∈ s, ∃ i : ℕ, i+1 < 2*k ∧ v i = p ∧ v (i+1) = f p

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R4_H2_R2.H2 := by
  intro hbound hmatch b
  obtain ⟨C, hC⟩ := hbound b
  refine ⟨2*C+1, ?_⟩
  intro n m hn hp hb w _ hw he _ hclean a ha
  by_contra h
  have ordinary (i : ℕ) (hi : i < 2*(C+1)) :
      w (a+i) ≠ 2 ∧ n.factorization (w (a+i)) = 1 := by
    by_contra! hbad
    apply h
    refine ⟨a+i, by omega, by omega, ?_⟩
    by_cases hx : w (a+i) = 2
    · exact Or.inl hx
    · exact Or.inr (hbad hx)
  obtain ⟨s, f, hs, hinj, hdis, hedges⟩ :=
    hmatch (fun i => w (a+i)) (C+1) (by
      intro i j hij hj
      exact (hclean (a+i) (a+j) (by omega) (by omega)).1)
  have hle := hC n hn hp hb s f (by
    intro p hps
    obtain ⟨i, hi, hv, hf⟩ := hedges p hps
    change w (a+i) = p at hv
    change w (a+(i+1)) = f p at hf
    rw [← hf, ← hv]
    obtain ⟨hx, hy⟩ := ordinary i (by omega)
    obtain ⟨hz, ht⟩ := ordinary (i+1) hi
    exact ⟨hw _ (by omega), hx, hy, hw _ (by omega), hz, ht, by
      simpa [Nat.add_assoc, hy] using he (a+i) (by omega)⟩) hinj hdis
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R4_H2_R2_H2_R1
