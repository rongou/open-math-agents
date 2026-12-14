import OMAStatements.S_arxiv_2108_00531

-- Proposition 1.2 of arXiv:2108.00531. (2) implies (1) by taking monomials of equal degree. For the
-- converse with deg u < deg v, pick k with v_k < u_k, pad u to w = x_k^(deg v - deg u) u and apply
-- the exchange property of the degree deg v component to v and w.

namespace OMA.Proof_arxiv_2108_00531

open MvPolynomial OMA.S_arxiv_2108_00531 Finsupp Finset

theorem key (n : ℕ) (K : Type) [Field K] (I : Ideal (MvPolynomial (Fin n) K)) :
    IsComponentwisePolymatroidal I ↔
      ∀ u v : Fin n →₀ ℕ, monomial u 1 ∈ I → monomial v 1 ∈ I →
        ∑ i, u i ≤ ∑ i, v i → ¬ u ≤ v →
        ∀ i, u i < v i → ∃ j, v j < u j ∧
          monomial (v - single i 1 + single j 1) 1 ∈ I := by
  constructor
  · intro h u v hu hv hd hnd i hi
    obtain ⟨k, hk⟩ : ∃ k, v k < u k := by
      by_contra hc
      simp only [not_exists, not_lt] at hc
      exact hnd (fun k => hc k)
    have hik : i ≠ k := by
      rintro rfl
      omega
    set m := ∑ i, v i - ∑ i, u i
    have hw : monomial (u + single k m) 1 ∈ I := by
      have : monomial (u + single k m) (1 : K)
          = monomial u (1 : K) * monomial (single k m) (1 : K) := by
        rw [monomial_mul, mul_one]
      rw [this]
      exact I.mul_mem_right _ hu
    have hdw : ∑ j, (u + single k m) j = ∑ j, v j := by
      simp only [Finsupp.add_apply, sum_add_distrib, single_apply,
        Finset.sum_ite_eq, mem_univ, if_true]
      omega
    have hwi : (u + single k m) i < v i := by
      simp [Ne.symm hik, hi]
    obtain ⟨j, hj, hmem⟩ := h _ v (u + single k m) rfl hdw hv hw i hwi
    refine ⟨j, ?_, hmem⟩
    by_cases hjk : j = k
    · rw [hjk]
      exact hk
    · simpa [single_apply, Ne.symm hjk] using hj
  · intro h d u v hu hv hum hvm i hi
    refine h v u hvm hum (by omega) ?_ i hi
    intro hle
    have : ∑ j, v j < ∑ j, u j :=
      sum_lt_sum (fun j _ => hle j) ⟨i, mem_univ i, hi⟩
    omega

end OMA.Proof_arxiv_2108_00531

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_00531.main := by
  intro n K _ I _
  exact OMA.Proof_arxiv_2108_00531.key n K I

