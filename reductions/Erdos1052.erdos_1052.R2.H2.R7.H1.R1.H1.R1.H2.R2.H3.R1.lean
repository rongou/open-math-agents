import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R1_H1_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R1_H1_R1_H2_R2_H3_R1

-- Follow odd successor factors downwards. A path can stop at a factor
-- charged to c, or at a prime whose successor is a power of two.
-- Squarefreeness on S prevents paths from merging.
def H1 : Prop :=
  ∀ (c b d : ℕ) (S T : Finset ℕ), c ≠ 0 → d ≠ 0 →
    (∀ p ∈ S, p.Prime ∧ 2 < p ∧ ¬ p ∣ c) →
    d * (∏ p ∈ S, (p+1)) ∣ (2^b * c) * (∏ p ∈ S, p) →
    T ⊆ S → (∀ p ∈ T, p ∣ d) →
    ∀ f : ℕ → ℕ, (∀ p ∈ T, f p ∈ S ∧ f p ∣ p+1 ∧ f p ≠ 2) →
    ∃ M ⊆ S, ∃ g : ℕ → ℕ, Set.InjOn g (M : Set ℕ) ∧
      (∀ m ∈ M, (∃ k : ℕ, m+1 = 2^k) ∧ g m ∈ T ∧
        Relation.ReflTransGen (fun x y : ℕ => y ∈ S ∧ y ∣ x+1 ∧ y < x) (f (g m)) m) ∧
      T.card ≤ c.primeFactorsList.length + M.card

-- Count Mersenne endpoints reached from distinct eligible seed primes.
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    (¬ ∃ k h : ℕ, 2 ≤ k ∧ 2 ≤ h ∧ c = 19^k * 181^h) →
    let U := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
    ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ), 5 ≤ a → 4 ≤ S.card →
      S ⊆ Finset.Icc 3 ((2^a + 1) * U) →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a * c) →
      ((2^a + 1) * U) * (∏ p ∈ S, (p+1)) = (2 * (2^a * c)) * (∏ p ∈ S, p) →
      ∀ M ⊆ S, (∀ m ∈ M, ∃ k : ℕ, m+1 = 2^k) →
      (∃ g : ℕ → ℕ, Set.InjOn g (M : Set ℕ) ∧ ∀ m ∈ M,
        g m ∈ S ∧ g m % 3 = 1 ∧ g m ∣ 2^a+1 ∧
        (∀ q ∈ (g m+1).primeFactors, q = 2 ∨ q % 3 = 1) ∧
        ∃ y ∈ S, y ∣ g m+1 ∧ y ≠ 2 ∧
          Relation.ReflTransGen (fun x z : ℕ => z ∈ S ∧ z ∣ x+1 ∧ z < x) y m) →
      M.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R1_H1_R1_H2_R2.H3 := by
  intro paths terminals c hc hp hx
  obtain ⟨K, hK⟩ := terminals c hc hp hx
  refine ⟨c.primeFactorsList.length + K, ?_⟩
  intro a S ha hs hr hS E T f hT _ hf
  let U := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  have hd : (2^a+1) * (∏ p ∈ S, (p+1)) ∣
      (2^(a+1) * c) * (∏ p ∈ S, p) := by
    rw [show 2^(a+1) * c = 2 * (2^a * c) by rw [pow_succ]; ring, ← E]
    exact ⟨U, by dsimp [U]; ring⟩
  have hc0 : c ≠ 0 := by obtain ⟨t, ht⟩ := hc; omega
  obtain ⟨M, hM, g, inj, chain, count⟩ := paths c (a+1) (2^a+1) S T hc0
    (by positivity) (fun p h => ⟨(hS p h).1, (Finset.mem_Icc.mp (hr h)).1,
      fun dv => (hS p h).2 (dv.trans (dvd_mul_left _ _))⟩)
    hd hT (fun p h => (hf p h).2.1) f (fun p h => (hf p h).2.2.2)
  apply count.trans
  apply Nat.add_le_add_left
  apply hK a S ha hs hr hS E M hM (fun m h => (chain m h).1)
  refine ⟨g, inj, ?_⟩
  intro m h
  obtain ⟨_, hgm, path⟩ := chain m h
  obtain ⟨mod3, dv, good, mem, edge, odd⟩ := hf (g m) hgm
  exact ⟨hT hgm, mod3, dv, good, f (g m), mem, edge, odd, path⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R1_H1_R1_H2_R2_H3_R1
