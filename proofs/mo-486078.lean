import OMAStatements.S_mo_486078
import Mathlib.Topology.Instances.Irrational

open OMA.S_mo_486078

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_486078.main) := by
  let f : ℝ → AddCircle (1 : ℝ) × AddCircle (1 : ℝ) := fun x => (x, 0)
  have hf : Continuous f :=
    (AddCircle.continuous_mk' (1 : ℝ)).prodMk continuous_const
  have hpre : f ⁻¹' torsionLocus = Set.range ((↑) : ℚ → ℝ) := by
    ext x
    change (∃ n : ℕ, 0 < n ∧ n • f x = (0, 0)) ↔ ∃ q : ℚ, (q : ℝ) = x
    simp only [f, Prod.smul_mk, smul_zero, Prod.mk.injEq, and_true]
    rw [← isOfFinAddOrder_iff_nsmul_eq_zero,
      AddCircle.isOfFinAddOrder_iff_exists_rat_eq_div, div_one]
  have ho : ¬ IsOpen torsionLocus := by
    intro h
    have hu := h.preimage hf
    rw [hpre] at hu
    obtain ⟨x, hx, hq⟩ := dense_irrational.exists_mem_open hu ⟨_, 0, rfl⟩
    exact hx hq
  have hc : ¬ IsClosed torsionLocus := by
    intro h
    have hu := (h.preimage hf).isOpen_compl
    rw [hpre] at hu
    have hd : Dense (Set.range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast
    obtain ⟨x, hq, hx⟩ := hd.exists_mem_open hu ⟨_, irrational_sqrt_two⟩
    exact hx hq
  rintro (h | h | h | h)
  · exact ho h
  · exact hc h
  · exact hc h.isClosed
  · exact ho (isClosed_compl_iff.mp h.isClosed)
