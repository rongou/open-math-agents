import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R1_H2_R2

/-! Bound the number of primes congruent to one modulo three using a matching between
prime divisors and their component sums, together with a bound for each component sum. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R1_H2_R2_H1_R1

def H1 : Prop :=
  ∃ K : ℕ, ∀ n p c q : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) → p ∈ n.primeFactors → p ≠ 2 →
    (∀ r ∈ n.primeFactors, r ≠ 2 → p ≤ r) → n.factorization p = 1 → p + 1 = 2 ^ c →
    Even (n.factorization 2) → q ∈ n.primeFactors → p < q → Odd (n.factorization q) →
    (1 + q ^ n.factorization q).factorization p = 1 →
    (∀ r ∈ n.primeFactors, r ≠ q → ¬ p ∣ 1 + r ^ n.factorization r) →
    ∀ (S : Finset ℕ) (g : ℕ → ℕ), S ⊆ n.primeFactors →
      (∀ s ∈ S, g s ∈ n.primeFactors ∧ g s % 3 = 1 ∧ g s ∣ 1 + s ^ n.factorization s) →
      Set.InjOn g (S : Set ℕ) → S.card ≤ K

def H2 : Prop :=
  ∃ K : ℕ, ∀ n p c q : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) → p ∈ n.primeFactors → p ≠ 2 →
    (∀ r ∈ n.primeFactors, r ≠ 2 → p ≤ r) → n.factorization p = 1 → p + 1 = 2 ^ c →
    Even (n.factorization 2) → q ∈ n.primeFactors → p < q → Odd (n.factorization q) →
    (1 + q ^ n.factorization q).factorization p = 1 →
    (∀ r ∈ n.primeFactors, r ≠ q → ¬ p ∣ 1 + r ^ n.factorization r) →
    ∀ s ∈ n.primeFactors,
      ((1 + s ^ n.factorization s).primeFactors.filter (fun r => r % 3 = 1)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R1_H2_R2.H1 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨B * A, ?_⟩
  intro n p c q hn hs hp hp2 hm he hc ha hq hl ho hv hu
  specialize hA n p c q hn hs hp hp2 hm he hc ha hq hl ho hv hu
  specialize hB n p c q hn hs hp hp2 hm he hc ha hq hl ho hv hu
  let T := n.primeFactors.filter (fun r => r % 3 = 1)
  have supply (r : ℕ) (hr : r ∈ T) : ∃ s ∈ n.primeFactors, r ∣ 1 + s ^ n.factorization s := by
    have hrn := (Finset.mem_filter.mp hr).1
    apply ((Nat.prime_of_mem_primeFactors hrn).prime.dvd_finsetProd_iff _).mp
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact (Nat.dvd_of_mem_primeFactors hrn).mul_left _
  let f (r : ℕ) := if h : r ∈ T then (supply r h).choose else 0
  have hf {r : ℕ} (hr : r ∈ T) : f r ∈ n.primeFactors ∧ r ∣ 1 + f r ^ n.factorization (f r) := by
    simpa [f, hr] using (supply r hr).choose_spec
  let S := T.image f
  have rep (s : ℕ) (hs : s ∈ S) : ∃ r ∈ T, f r = s := Finset.mem_image.mp hs
  let g (s : ℕ) := if h : s ∈ S then (rep s h).choose else 0
  have hg {s : ℕ} (hs : s ∈ S) : g s ∈ T ∧ f (g s) = s := by
    simpa [g, hs] using (rep s hs).choose_spec
  have hsub : S ⊆ n.primeFactors := by
    intro s h
    rw [← (hg h).2]
    exact (hf (hg h).1).1
  have hsize : S.card ≤ A := by
    apply hA S g hsub
    · intro s h
      obtain ⟨hr, eq⟩ := hg h
      exact ⟨(Finset.mem_filter.mp hr).1, (Finset.mem_filter.mp hr).2, by simpa only [eq] using (hf hr).2⟩
    · intro a ha b hb eq
      exact (hg ha).2.symm.trans ((congrArg f eq).trans (hg hb).2)
  apply (Finset.card_le_mul_card_image (f := f) T B ?_).trans (Nat.mul_le_mul_left B hsize)
  intro s h
  apply (Finset.card_le_card ?_).trans (hB s (hsub h))
  intro r hr
  obtain ⟨hrt, eq⟩ := Finset.mem_filter.mp hr
  obtain ⟨hrn, hmod⟩ := Finset.mem_filter.mp hrt
  exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors hrn, eq ▸ (hf hrt).2, by omega⟩, hmod⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R1_H2_R2_H1_R1
