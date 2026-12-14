import OMAStatements.S_arxiv_2108_13566

open OMA.S_arxiv_2108_13566

namespace OMA.P_arxiv_2108_13566

theorem coarsen_eq (n : ℕ) (x : CutChains n) :
    coarsen n x = CliffordAlgebra.contractRight (Q := (0 : QuadraticForm ℤ (Cuts n))) x
      (cutWeight n) := rfl

theorem deg (n : ℕ) : ∀ k : ℕ, ∀ x, x ∈ chainDegree n (k + 1) → coarsen n x ∈ chainDegree n k := by
  intro k
  induction k with
  | zero =>
    intro x hx
    simp only [chainDegree, ExteriorAlgebra.exteriorPower, zero_add, pow_one] at hx
    obtain ⟨m, rfl⟩ := hx
    rw [coarsen_eq]
    simp only [chainDegree, ExteriorAlgebra.exteriorPower, pow_zero]
    have := CliffordAlgebra.contractRight_ι (Q := (0 : QuadraticForm ℤ (Cuts n))) (cutWeight n) m
    rw [ExteriorAlgebra.ι] at *
    rw [this]
    exact Submodule.algebraMap_mem _
  | succ k ih =>
    intro x hx
    simp only [chainDegree, ExteriorAlgebra.exteriorPower] at hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      obtain ⟨m, rfl⟩ := hb
      rw [coarsen_eq]
      have := CliffordAlgebra.contractRight_mul_ι (Q := (0 : QuadraticForm ℤ (Cuts n)))
        (cutWeight n) m a
      rw [ExteriorAlgebra.ι] at *
      rw [this]
      refine Submodule.sub_mem _ (Submodule.smul_mem _ _ ha) ?_
      have h2 := ih a ha
      rw [coarsen_eq] at h2
      simp only [chainDegree, ExteriorAlgebra.exteriorPower] at h2 ⊢
      rw [pow_succ]
      exact Submodule.mul_mem_mul h2 ⟨m, rfl⟩
    · intro a b ha hb
      rw [map_add]
      exact Submodule.add_mem _ ha hb

end OMA.P_arxiv_2108_13566

open OMA.P_arxiv_2108_13566 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2108_13566.main := by
  intro n hn
  refine ⟨?_, deg n, ?_⟩
  · intro x
    rw [coarsen_eq, coarsen_eq]
    exact CliffordAlgebra.contractRight_contractRight _ _
  · intro k x hx h0
    let v : Cuts n := Pi.single ⟨0, hn⟩ 1
    have hv : cutWeight n v = 1 := by
      simp [v, cutWeight, LinearMap.sum_apply]
    refine ⟨x * ExteriorAlgebra.ι ℤ v, ?_, ?_⟩
    · simp only [chainDegree, ExteriorAlgebra.exteriorPower] at hx ⊢
      rw [pow_succ]
      exact Submodule.mul_mem_mul hx ⟨v, rfl⟩
    · rw [coarsen_eq] at h0 ⊢
      have := CliffordAlgebra.contractRight_mul_ι (Q := (0 : QuadraticForm ℤ (Cuts n)))
        (cutWeight n) v x
      rw [ExteriorAlgebra.ι] at *
      rw [this, h0, hv, zero_mul, sub_zero, one_smul]
