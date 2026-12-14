import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H1_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H1_R1_H2_R2_H2_R1

open OMA.R_Erdos1052_erdos_1052_R2

-- Count the shifted prime powers divisible by q.
def H1 : Prop :=
  ∀ q : ℕ, ∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let T := n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Odd (n.factorization q))
    4 ≤ S.card → 3 ∉ T → 4 ≤ n.factorization 2 →
    q ∈ T → (n.primeFactors.filter (fun p => q ∣ 1 + p ^ n.factorization p)).card ≤ E

-- Bound the contribution of any one shifted prime power.
def H2 : Prop :=
  ∀ q : ℕ, ∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let T := n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Odd (n.factorization q))
    4 ≤ S.card → 3 ∉ T → 4 ≤ n.factorization 2 →
    q ∈ T → ∀ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization q ≤ E

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H1_R1_H2_R2.H2 := by
  classical
  intro count weight q
  obtain ⟨C, hc⟩ := count q
  obtain ⟨W, hw⟩ := weight q
  refine ⟨C * W, ?_⟩
  intro n hn S T hS hthree htwo hq
  let f := fun p : ℕ => 1 + p ^ n.factorization p
  let D := n.primeFactors.filter (fun p => q ∣ f p)
  have hD : D.card ≤ C := hc n hn hS hthree htwo hq
  have hbal : ∏ p ∈ n.primeFactors, f p = 2 * n := by
    obtain ⟨_, h⟩ := sum_udiv_of_isUnitaryPerfect hn
    exact (sum_udiv_eq_prod hn.2.ne').symm.trans h
  have hv := congrArg (fun m : ℕ => m.factorization q) hbal
  change (∏ p ∈ n.primeFactors, f p).factorization q = (2 * n).factorization q at hv
  rw [Nat.factorization_prod (fun p _ => by dsimp [f]; omega),
    Finsupp.finsetSum_apply, Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply] at hv
  have hs : ∑ p ∈ D, (f p).factorization q = ∑ p ∈ n.primeFactors, (f p).factorization q := by
    apply Finset.sum_subset_zero_on_sdiff (Finset.filter_subset _ _)
    · intro p hp
      obtain ⟨hm, hd⟩ := Finset.mem_sdiff.mp hp
      exact Nat.factorization_eq_zero_of_not_dvd (fun h => hd (Finset.mem_filter.mpr ⟨hm, h⟩))
    · intros
      rfl
  calc
    n.factorization q ≤ ∑ p ∈ D, (f p).factorization q := by omega
    _ ≤ ∑ _p ∈ D, W := Finset.sum_le_sum (fun p hp =>
      hw n hn hS hthree htwo hq p (Finset.mem_filter.mp hp).1)
    _ = D.card * W := by simp
    _ ≤ C * W := Nat.mul_le_mul_right W hD

end OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H1_R1_H2_R2_H2_R1
