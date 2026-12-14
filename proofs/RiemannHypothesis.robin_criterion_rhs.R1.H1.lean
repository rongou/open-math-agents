import OMAReductions.R_RiemannHypothesis_robin_criterion_rhs_R1

/-!
Verify the integer comparison in Robin's reduction for each n from 1 to
5040. Divisor sums are computed from their prime factorizations.
-/

open scoped ArithmeticFunction.sigma
open Finset

private def sigmaFast (n : ℕ) : ℕ :=
  if n = 0 then 0 else
    (n.primeFactorsList.dedup.map fun p =>
      ∑ j ∈ range (n.primeFactorsList.count p + 1), p ^ j).prod

private theorem sigmaFast_eq (n : ℕ) : sigmaFast n = σ 1 n := by
  by_cases h : n = 0
  · simp [sigmaFast, h]
  · have same : n.primeFactorsList.dedup.toFinset = n.primeFactors := by
      change n.primeFactorsList.dedup.toFinset = n.primeFactorsList.toFinset
      ext p
      simp only [List.mem_toFinset, List.mem_dedup]
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors h, ← same]
    rw [List.prod_toFinset _ (List.nodup_dedup _)]
    simp only [sigmaFast, if_neg h, Nat.primeFactorsList_count_eq]

private def bounds (start length : ℕ) : Bool :=
  (List.range' start length).all fun n =>
    decide ((sigmaFast n * 55440)^28 * 55440 < (232128 * n)^28 * n)

private theorem refSigma : σ 1 55440 = 232128 := by
  rw [← sigmaFast_eq]
  decide +kernel

private theorem blocks (block : Fin 45) : bounds (1 + 112 * block.val) 112 = true := by
  fin_cases block <;> decide +kernel

theorem OMA.solution : OMA.R_RiemannHypothesis_robin_criterion_rhs_R1.H1 := by
  intro n positive upper
  let block : Fin 45 := ⟨(n-1)/112, by omega⟩
  have member : n ∈ List.range' (1 + 112 * block.val) 112 := by
    apply List.mem_range'_1.2
    dsimp [block]
    constructor <;> omega
  have comparison := of_decide_eq_true (List.all_eq_true.1 (blocks block) n member)
  simpa only [sigmaFast_eq, refSigma] using comparison
