import OMAStatements.S_mo_138318
import Mathlib.Tactic

theorem OMA.solution : type_of% @OMA.S_mo_138318.main := by
  intro A _ _ _ _ x y hx hy
  have hsT : star (x + Complex.I • y) = x - Complex.I • y := by
    rw [star_add, star_smul, hx, hy, Complex.star_def, Complex.conj_I, neg_smul, sub_eq_add_neg]
  have hxT : x = ((2 : ℂ)⁻¹) • ((x + Complex.I • y) + star (x + Complex.I • y)) := by
    rw [hsT]
    have : x + Complex.I • y + (x - Complex.I • y) = (2:ℂ) • x := by module
    rw [this, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
  have hyT : y = (-(Complex.I / 2)) • ((x + Complex.I • y) - star (x + Complex.I • y)) := by
    rw [hsT]
    have : x + Complex.I • y - (x - Complex.I • y) = (2 * Complex.I) • y := by module
    have h2 : -(Complex.I / 2) * (2 * Complex.I) = 1 := by
      ring_nf; rw [Complex.I_sq]; ring
    rw [this, smul_smul, h2, one_smul]
  intro T
  refine ⟨hxT, hyT, ?_⟩
  apply le_antisymm
  · apply StarAlgebra.adjoin_le
    intro z hz
    have hT : T ∈ StarAlgebra.adjoin ℂ ({T} : Set A) :=
      StarAlgebra.subset_adjoin ℂ _ (Set.mem_singleton T)
    have hsT' : star T ∈ StarAlgebra.adjoin ℂ ({T} : Set A) := star_mem hT
    rcases hz with rfl | rfl
    · rw [hxT]
      exact StarSubalgebra.smul_mem _ (add_mem hT hsT') _
    · rw [hyT]
      exact StarSubalgebra.smul_mem _ (sub_mem hT hsT') _
  · apply StarAlgebra.adjoin_le
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    have h1 : x ∈ StarAlgebra.adjoin ℂ ({x, y} : Set A) :=
      StarAlgebra.subset_adjoin ℂ _ (by simp)
    have h2 : y ∈ StarAlgebra.adjoin ℂ ({x, y} : Set A) :=
      StarAlgebra.subset_adjoin ℂ _ (by simp)
    exact add_mem h1 (StarSubalgebra.smul_mem _ h2 _)
