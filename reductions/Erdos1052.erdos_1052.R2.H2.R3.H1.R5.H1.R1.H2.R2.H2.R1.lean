import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R5_H1_R1_H2_R2

/-! Count shifted factors supporting Mersenne primes and bound their individual contributions. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R5_H1_R1_H2_R2_H2_R1

open scoped Classical

/- Bound the number of shifted factors with a Mersenne divisor outside the fixed source. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ (V : Finset ℕ) (a : ℕ),
      let s := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
      let h := 2^a+1
      let x := 2^(a+1)+1
      let M := V.filter (fun q => 3 < q ∧ ordCompl[2] (1+q) = 1)
      4 ≤ a → x.Prime → ¬x ∣ c →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r*r ∣ 1+x → r ∣ c) →
      x ∉ V → V ⊆ Finset.Icc 3 (x*s) →
      (∀ p ∈ V, p.Prime ∧ ¬p ∣ (x-1)*c) →
      h * (s * ∏ p ∈ V, (1+p)) = 2^(a+1) * (c * ∏ p ∈ V, p) →
      h.Coprime (∏ q ∈ M, q) → (V.filter fun p => ∃ q ∈ M, ¬ q ∣ s ∧ q ∣ 1+p).card ≤ K

/- Bound the number of distinct such divisors in a single shifted factor. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ (V : Finset ℕ) (a : ℕ),
      let s := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
      let h := 2^a+1
      let x := 2^(a+1)+1
      let M := V.filter (fun q => 3 < q ∧ ordCompl[2] (1+q) = 1)
      4 ≤ a → x.Prime → ¬x ∣ c →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r*r ∣ 1+x → r ∣ c) →
      x ∉ V → V ⊆ Finset.Icc 3 (x*s) →
      (∀ p ∈ V, p.Prime ∧ ¬p ∣ (x-1)*c) →
      h * (s * ∏ p ∈ V, (1+p)) = 2^(a+1) * (c * ∏ p ∈ V, p) →
      h.Coprime (∏ q ∈ M, q) → ∀ p ∈ V, (M.filter fun q => ¬ q ∣ s ∧ q ∣ 1+p).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R5_H1_R1_H2_R2.H2 := by
  classical
  intro sources localBound c hc hp
  obtain ⟨A, hA⟩ := sources c hc hp
  obtain ⟨B, hB⟩ := localBound c hc hp
  let s := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
  refine ⟨s.primeFactors.card + A*B, ?_⟩
  intro V a
  dsimp only
  intro ha hx hn sieve miss box primes balance cop
  let M := V.filter (fun q => 3 < q ∧ ordCompl[2] (1+q) = 1)
  let T := V.filter fun p => ∃ q ∈ M, ¬ q ∣ s ∧ q ∣ 1+p
  let F := fun p : ℕ => M.filter fun q => ¬ q ∣ s ∧ q ∣ 1+p
  have hT : T.card ≤ A := hA V a ha hx hn sieve miss box primes balance cop
  have hF : ∀ p ∈ V, (F p).card ≤ B := hB V a ha hx hn sieve miss box primes balance cop
  have sub : M ⊆ V := Finset.filter_subset ..
  have sp : 0 < s := Finset.prod_pos fun p _ => by positivity
  have small : M ⊆ s.primeFactors ∪ T.biUnion F := by
    intro q hq
    by_cases hd : q ∣ s
    · exact Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨(primes q (sub hq)).1, hd, sp.ne'⟩)
    have prime := (primes q (sub hq)).1
    have rhs : q ∣ 2^(a+1) * (c * ∏ p ∈ V, p) :=
      dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id (sub hq)) _) _
    rw [← balance] at rhs
    have qm : q ∣ ∏ p ∈ M, p := Finset.dvd_prod_of_mem id hq
    have nh : ¬ q ∣ 2^a+1 := fun dv =>
      prime.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd dv qm)
    have shifted := (prime.dvd_mul.mp ((prime.dvd_mul.mp rhs).resolve_left nh)).resolve_left hd
    obtain ⟨p, hv, dv⟩ := (prime.prime.dvd_finsetProd_iff _).mp shifted
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨p, Finset.mem_filter.mpr ⟨hv, q, hq, hd, dv⟩, Finset.mem_filter.mpr ⟨hq, hd, dv⟩⟩)
  have sumBound : (∑ p ∈ T, (F p).card) ≤ ∑ _p ∈ T, B :=
    Finset.sum_le_sum fun p ht => hF p (Finset.mem_filter.mp ht).1
  calc
    M.card ≤ _ := Finset.card_le_card small
    _ ≤ _ := Finset.card_union_le ..
    _ ≤ s.primeFactors.card + ∑ p ∈ T, (F p).card :=
      Nat.add_le_add_left Finset.card_biUnion_le _
    _ ≤ s.primeFactors.card + ∑ _p ∈ T, B := Nat.add_le_add_left sumBound _
    _ ≤ s.primeFactors.card + A * B := by
      simpa using Nat.add_le_add_left (Nat.mul_le_mul_right B hT) s.primeFactors.card

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R5_H1_R1_H2_R2_H2_R1
