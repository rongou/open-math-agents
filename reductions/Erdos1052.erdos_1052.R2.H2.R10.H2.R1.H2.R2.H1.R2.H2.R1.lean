import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R1_H2_R2_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R1_H2_R2_H1_R2_H2_R1

/-- Bound the diversity of binary valuations along a run. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^7*139^2 →
    ∃ L : ℕ,
    ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = 2*b*(∏ p ∈ S, p) →
      let d := fun q : ℕ => ordCompl[2] (1+q)
      ∀ q n : ℕ, (∀ i ≤ n, d^[i] q ∈ S ∧ d^[i] q % 15 = 1) →
        let x := fun i : ℕ => d^[i] q
        let e := fun i : ℕ => (1+x i).factorization 2
        (((Finset.range n).image e).erase 1).card ≤ L

/-- Bound repetitions of any fixed exceptional binary valuation. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^7*139^2 →
    ∃ L : ℕ,
    ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = 2*b*(∏ p ∈ S, p) →
      let d := fun q : ℕ => ordCompl[2] (1+q)
      ∀ q n : ℕ, (∀ i ≤ n, d^[i] q ∈ S ∧ d^[i] q % 15 = 1) →
        let x := fun i : ℕ => d^[i] q
        let e := fun i : ℕ => (1+x i).factorization 2
        ∀ k : ℕ, k ≠ 1 → ((Finset.range n).filter (fun i => e i = k)).card ≤ L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R1_H2_R2_H1_R2.H2 := by
  classical
  intro spec freq c hc hp he
  obtain ⟨A, ha⟩ := spec c hc hp he
  obtain ⟨B, hb⟩ := freq c hc hp he
  refine ⟨A*B, ?_⟩
  intro a S b u h₁ h₂ h₃ h₄ h₅ d q n stay
  let x := fun i : ℕ => d^[i] q
  let e := fun i : ℕ => (1+x i).factorization 2
  let V := ((Finset.range n).image e).erase 1
  let F := fun k : ℕ => (Finset.range n).filter (fun i => e i = k)
  have size : V.card ≤ A := ha a S h₁ h₂ h₃ h₄ h₅ q n stay
  have cover : ((Finset.range n).filter (fun i => 1+x i ≠ 2*x (i+1))) ⊆ V.biUnion F := by
    intro i hi
    obtain ⟨hir, hne⟩ := Finset.mem_filter.mp hi
    have exceptional : e i ≠ 1 := by
      intro h
      apply hne
      have fact := Nat.ordProj_mul_ordCompl_eq_self (1+x i) 2
      change 2^(e i) * d (x i) = 1+x i at fact
      rw [h, pow_one] at fact
      simpa only [x, Function.iterate_succ_apply'] using fact.symm
    exact Finset.mem_biUnion.mpr ⟨e i, Finset.mem_erase.mpr
      ⟨exceptional, Finset.mem_image_of_mem e hir⟩, Finset.mem_filter.mpr ⟨hir,rfl⟩⟩
  calc
    _ ≤ (V.biUnion F).card := Finset.card_le_card cover
    _ ≤ ∑ k ∈ V, (F k).card := Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ V, B := Finset.sum_le_sum fun k hk =>
      hb a S h₁ h₂ h₃ h₄ h₅ q n stay k (Finset.mem_erase.mp hk).1
    _ ≤ A*B := by simpa using Nat.mul_le_mul_right B size

end OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R1_H2_R2_H1_R2_H2_R1
