import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R3

/-! Bound the repeated odd part by counting and bounding contributions to each prime valuation. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R3_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1

def H1 : Prop :=
  ∃ P : Finset ℕ, ∀ n p c : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) → p ∈ n.primeFactors → p ≠ 2 →
    (∀ q ∈ n.primeFactors, q ≠ 2 → p ≤ q) → n.factorization p = 1 → p + 1 = 2 ^ c →
    ∀ q ∈ n.primeFactors, q ≠ 2 → 2 ≤ n.factorization q → q ∈ P

def H2 : Prop :=
  ∀ q : ℕ, ∃ C : ℕ, ∀ n p c : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) → p ∈ n.primeFactors → p ≠ 2 →
    (∀ q ∈ n.primeFactors, q ≠ 2 → p ≤ q) → n.factorization p = 1 → p + 1 = 2 ^ c →
    q ∈ n.primeFactors → q ≠ 2 → 2 ≤ n.factorization q →
      (n.primeFactors.filter (fun r => q ∣ 1 + r ^ n.factorization r)).card ≤ C

def H3 : Prop :=
  ∀ q : ℕ, ∃ D : ℕ, ∀ n p c : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) → p ∈ n.primeFactors → p ≠ 2 →
    (∀ q ∈ n.primeFactors, q ≠ 2 → p ≤ q) → n.factorization p = 1 → p + 1 = 2 ^ c →
    q ∈ n.primeFactors → q ≠ 2 → 2 ≤ n.factorization q →
      ∀ r ∈ n.primeFactors, (1 + r ^ n.factorization r).factorization q ≤ D

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R3.H1 := by
  classical
  rintro ⟨P, hP⟩ hC hD
  choose C hcBound using hC
  choose D hdBound using hD
  let f (q : ℕ) := (q + 1) ^ (C q * D q)
  refine ⟨∏ q ∈ P, f q, ?_⟩
  intro n p c hn hs hp hp2 hmin he hc
  let R := (n.primeFactors.erase 2).filter (fun q => 2 ≤ n.factorization q)
  have memR {q : ℕ} (hq : q ∈ R) : q ∈ n.primeFactors ∧ q ≠ 2 ∧ 2 ≤ n.factorization q := by
    obtain ⟨hm, hv⟩ := Finset.mem_filter.mp hq
    exact ⟨(Finset.mem_erase.mp hm).2, (Finset.mem_erase.mp hm).1, hv⟩
  have sub : R ⊆ P := fun q hq => hP n p c hn hs hp hp2 hmin he hc q
    (memR hq).1 (memR hq).2.1 (memR hq).2.2
  change (∏ q ∈ R, q ^ n.factorization q) ≤ _
  apply le_trans (b := ∏ q ∈ R, f q)
  · apply Finset.prod_le_prod'
    intro q hq
    obtain ⟨hm, hne, hv⟩ := memR hq
    let S := n.primeFactors.filter (fun r => q ∣ 1 + r ^ n.factorization r)
    let v (r : ℕ) := (1 + r ^ n.factorization r).factorization q
    have bal := congrArg (fun k : ℕ => k.factorization q) (prod_eq_two_mul hn)
    simp only [Nat.factorization_prod_apply (fun (r : ℕ) (_ : r ∈ n.primeFactors) =>
        (by omega : 1 + r ^ n.factorization r ≠ 0)),
      Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn.2.ne', Finsupp.add_apply,
      Nat.prime_two.factorization, Finsupp.single_apply, Ne.symm hne, if_false, zero_add] at bal
    have eqv : n.factorization q = ∑ r ∈ S, v r := by
      rw [← bal]
      symm
      apply Finset.sum_subset (show S ⊆ n.primeFactors from Finset.filter_subset _ _)
      intro r hr h
      apply Nat.factorization_eq_zero_of_not_dvd
      exact fun hd => h (Finset.mem_filter.mpr ⟨hr, hd⟩)
    have bound : n.factorization q ≤ C q * D q := calc
      _ = _ := eqv
      _ ≤ ∑ _r ∈ S, D q := Finset.sum_le_sum fun r hr =>
        hdBound q n p c hn hs hp hp2 hmin he hc hm hne hv r (Finset.mem_filter.mp hr).1
      _ = S.card * D q := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (hcBound q n p c hn hs hp hp2 hmin he hc hm hne hv)
    exact (Nat.pow_le_pow_left (Nat.le_succ q) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos q) bound)
  · exact Nat.le_of_dvd (by dsimp [f]; positivity)
      (Finset.prod_dvd_prod_of_subset R P f sub)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R3_H1_R1
