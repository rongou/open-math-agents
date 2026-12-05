import OMAStatements.S_arxiv_1811_06188
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1811_06188.main := by
  intro n τ weight
  rw [SemidirectProduct.range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
  have hc : ∀ j : Fin (n + 2),
      SemidirectProduct.rightHom (OMA.S_arxiv_1811_06188.crossing τ j) = 1 := by
    intro j
    simp [OMA.S_arxiv_1811_06188.crossing]
  have hl : ∀ l : List (OMA.S_arxiv_1811_06188.CylindricalBraid n τ),
      (∀ x ∈ l, SemidirectProduct.rightHom x = 1) →
      SemidirectProduct.rightHom l.prod = 1 := by
    intro l hl
    rw [map_list_prod]
    exact List.prod_eq_one (by simpa using hl)
  have hs : ∀ i : Fin (n + 2),
      SemidirectProduct.rightHom (OMA.S_arxiv_1811_06188.strandWinding τ i) =
        Multiplicative.ofAdd (1 : ℤ) := by
    intro i
    simp only [OMA.S_arxiv_1811_06188.strandWinding, map_mul]
    rw [hl, hl]
    · simp [OMA.S_arxiv_1811_06188.seam]
    all_goals
      intro x hx
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
      first
        | exact hc j
        | rw [map_inv, hc, inv_one]
  have ht : SemidirectProduct.rightHom (OMA.S_arxiv_1811_06188.translation τ weight) =
      Multiplicative.ofAdd (∑ i, weight i) := by
    unfold OMA.S_arxiv_1811_06188.translation
    rw [map_list_prod, List.map_ofFn, List.prod_ofFn, ofAdd_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Function.comp_apply, map_zpow, hs, ← ofAdd_zsmul, smul_eq_mul, mul_one]
  rw [ht]
  exact ofAdd_eq_one
