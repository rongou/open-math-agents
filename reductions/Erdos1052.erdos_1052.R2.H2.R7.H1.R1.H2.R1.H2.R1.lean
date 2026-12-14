import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R1_H2_R1

/-! Count the successors supplying primes and bound the contribution of each successor. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    (¬ ∃ k h : ℕ, 2 ≤ k ∧ 2 ≤ h ∧ c = 19^k * 181^h) →
    let U := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
    ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ), 5 ≤ a → 4 ≤ S.card →
      S ⊆ Finset.Icc 3 ((2^a + 1) * U) →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a * c) →
      ((2^a + 1) * U) * (∏ p ∈ S, (p+1)) = (2 * (2^a * c)) * (∏ p ∈ S, p) →
      (S.filter (fun q => ∃ p ∈ S, ¬ 3 ∣ p+1 ∧ p ∣ q+1)).card ≤ K

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    (¬ ∃ k h : ℕ, 2 ≤ k ∧ 2 ≤ h ∧ c = 19^k * 181^h) →
    let U := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
    ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ), 5 ≤ a → 4 ≤ S.card →
      S ⊆ Finset.Icc 3 ((2^a + 1) * U) →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a * c) →
      ((2^a + 1) * U) * (∏ p ∈ S, (p+1)) = (2 * (2^a * c)) * (∏ p ∈ S, p) →
      ∀ q ∈ S, (S.filter (fun p => ¬ 3 ∣ p+1 ∧ p ∣ q+1)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R1_H2_R1.H2 := by
  classical
  intro suppliers capacity c hc hf he
  obtain ⟨b, hb⟩ := suppliers c hc hf he
  obtain ⟨d, hd⟩ := capacity c hc hf he
  refine ⟨b*d, ?_⟩
  intro a S ha hs hr hp eqn
  let u := (2^a + 1) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  let T := S.filter (fun q => ∃ p ∈ S, ¬ 3 ∣ p+1 ∧ p ∣ q+1)
  let F := fun q : ℕ => S.filter (fun p => ¬ 3 ∣ p+1 ∧ p ∣ q+1)
  let A := S.filter (fun p => ¬ 3 ∣ p+1 ∧ p ∣ u)
  change (S.filter (fun p => ¬ 3 ∣ p+1)).card ≤ A.card + b*d
  have sub : S.filter (fun p => ¬ 3 ∣ p+1) ⊆ A ∪ T.biUnion F := by
    intro p h
    obtain ⟨hm, hg⟩ := Finset.mem_filter.mp h
    by_cases hu : p ∣ u
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm,hg,hu⟩)
    have divides : p ∣ u * (∏ q ∈ S, (q+1)) := by
      change p ∣ ((2^a + 1) * _) * _
      rw [eqn]
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun x : ℕ => x) hm) _
    have hprod := ((hp p hm).1.dvd_mul.mp divides).resolve_left hu
    obtain ⟨q, hq, hdiv⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp (hp p hm).1) (fun q : ℕ => q+1)).mp hprod
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨q, Finset.mem_filter.mpr ⟨hq,p,hm,hg,hdiv⟩, Finset.mem_filter.mpr ⟨hm,hg,hdiv⟩⟩)
  have count : (T.biUnion F).card ≤ b*d := calc
    _ ≤ ∑ q ∈ T, (F q).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ T, d := Finset.sum_le_sum fun q hq =>
      hd a S ha hs hr hp eqn q (Finset.mem_filter.mp hq).1
    _ = T.card * d := by simp
    _ ≤ b*d := Nat.mul_le_mul_right d (hb a S ha hs hr hp eqn)
  exact (Finset.card_le_card sub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left count _))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R1_H2_R1_H2_R1
