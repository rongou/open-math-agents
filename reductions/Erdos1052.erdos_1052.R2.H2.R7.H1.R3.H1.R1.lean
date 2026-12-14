import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R3

/-! Cover the prime set by the ancestors of its terminal primes. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R3_H1_R1

/- Bound the number of primes at which descent by successor divisibility stops. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    (¬ ∃ k h : ℕ, 2 ≤ k ∧ 2 ≤ h ∧ c = 19^k*181^h) →
    ∃ K : ℕ, ∀ a : ℕ, 5 ≤ a → ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      4 ≤ S.card → S ⊆ Finset.Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) → (S.filter (fun p => ∀ q ∈ S, q < p → ¬ q ∣ p+1)).card ≤ K

/- Bound the number of primes whose descent can reach a single terminal prime. -/
def H2 : Prop := by
  classical
  exact
    ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
      (¬ ∃ k h : ℕ, 2 ≤ k ∧ 2 ≤ h ∧ c = 19^k*181^h) →
      ∃ K : ℕ, ∀ a : ℕ, 5 ≤ a → ∀ S : Finset ℕ,
        let b := 2^a*c
        let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
        4 ≤ S.card → S ⊆ Finset.Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
        u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) → ∀ r ∈ S, (∀ q ∈ S, q < r → ¬ q ∣ r+1) →
        (S.filter (fun p => Relation.ReflTransGen
          (fun x y : ℕ => y ∈ S ∧ y < x ∧ y ∣ x+1) p r)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R3.H1 := by
  classical
  intro ht hb c hc hpow hex
  obtain ⟨T, ht⟩ := ht c hc hpow hex
  obtain ⟨B, hb⟩ := hb c hc hpow hex
  refine ⟨T*B, ?_⟩
  intro a ha S b u hcard hsub hp he
  let R := fun x y : ℕ => y ∈ S ∧ y < x ∧ y ∣ x+1
  let ends := S.filter (fun p => ∀ q ∈ S, q < p → ¬ q ∣ p+1)
  let ancestors := fun r => S.filter (fun p => Relation.ReflTransGen R p r)
  have cover (p : ℕ) (h : p ∈ S) : ∃ r ∈ ends, Relation.ReflTransGen R p r := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      by_cases stop : ∀ q ∈ S, q < p → ¬ q ∣ p+1
      · exact ⟨p, Finset.mem_filter.mpr ⟨h, stop⟩, .refl⟩
      · push Not at stop
        obtain ⟨q, hq, hlt, hd⟩ := stop
        obtain ⟨r, hr, path⟩ := ih q hlt hq
        exact ⟨r, hr, path.head (show R p q from ⟨hq, hlt, hd⟩)⟩
  have sub : S ⊆ ends.biUnion ancestors := by
    intro p h
    obtain ⟨r, hr, path⟩ := cover p h
    exact Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_filter.mpr ⟨h, path⟩⟩
  calc
    S.card ≤ (ends.biUnion ancestors).card := Finset.card_le_card sub
    _ ≤ ∑ r ∈ ends, (ancestors r).card := Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ ends, B := by
      apply Finset.sum_le_sum
      intro r hr
      obtain ⟨hs, stop⟩ := Finset.mem_filter.mp hr
      exact hb a ha S hcard hsub hp he r hs stop
    _ = ends.card * B := by simp
    _ ≤ T * B := Nat.mul_le_mul_right B (ht a ha S hcard hsub hp he)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R3_H1_R1
