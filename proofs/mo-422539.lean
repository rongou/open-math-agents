import OMAStatements.S_mo_422539
import Mathlib

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_422539.main := by
  intro a
  have h1 : ∀ n, bind₁ (OMA.S_mo_422539.triangular a) (OMA.S_mo_422539.triangular a n) = X n := by
    intro n
    cases n with
    | zero => simp [OMA.S_mo_422539.triangular]
    | succ n => simp [OMA.S_mo_422539.triangular]
  refine ⟨h1, ?_, ?_, ?_⟩
  · intro n
    cases n with
    | zero => simp [OMA.S_mo_422539.triangular, isWeightedHomogeneous_X]
    | succ n =>
      simp only [OMA.S_mo_422539.triangular]
      refine ⟨?_, ?_, ?_⟩
      · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
        · refine (totalDegree_mul _ _).trans ?_
          simp [totalDegree_X_pow]
        · simp
      · intro j hj
        have := vars_sub_subset _ hj
        rw [Finset.mem_union] at this
        rcases this with h | h
        · have h2 := Finset.mem_of_subset (vars_mul _ _) h
          rw [Finset.mem_union] at h2
          rcases h2 with h2 | h2
          · simp at h2
          · have h3 := Finset.mem_of_subset (vars_pow _ _) h2
            simp at h3
            omega
        · simp at h
          omega
      · have hA : IsWeightedHomogeneous (fun j : ℕ => j + 1) (C (a n) * X 0 ^ (n + 2) : MvPolynomial ℕ ℂ) (n + 1 + 1) := by
          have := (isWeightedHomogeneous_C (fun j : ℕ => j + 1) (a n)).mul
            ((isWeightedHomogeneous_X ℂ (fun j : ℕ => j + 1) 0).pow (n + 2))
          simpa using this
        have hB : IsWeightedHomogeneous (fun j : ℕ => j + 1) (X (n + 1) : MvPolynomial ℕ ℂ) (n + 1 + 1) :=
          isWeightedHomogeneous_X ℂ _ _
        exact (weightedHomogeneousSubmodule ℂ (fun j : ℕ => j + 1) (n + 1 + 1)).sub_mem hA hB
  · intro n h
    have := congrArg (fun p => MvPolynomial.coeff (Finsupp.single (n+1) 1) p) h
    simp [OMA.S_mo_422539.triangular, MvPolynomial.coeff_X, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow] at this
    by_cases hc : ((Finsupp.single 0 n) + Finsupp.single 0 2 : ℕ →₀ ℕ) = Finsupp.single (n+1) 1
    · have h0 := congrArg (fun f => f 0) hc
      simp at h0
    · rw [if_neg hc] at this
      norm_num at this
  · intro p
    induction p using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p n hp => simp [hp, h1]

