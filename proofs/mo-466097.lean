import OMAStatements.S_mo_466097
import Mathlib

open OMA.S_mo_466097

/-- The dot product with `d` as a linear functional. -/
def opus54_dotL {q : ℕ} (d : Fin q → ZMod 2) : (Fin q → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun z := ∑ j, z j * d j
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' r x := by simp [Finset.mul_sum, mul_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_466097.main := by
  intro p q m a b
  constructor
  · rintro ⟨c, d, h0, h1⟩
    refine ⟨c, fun hmem => ?_⟩
    have hle : Submodule.span (ZMod 2) (Set.range (fun k => row (a k) c)) ≤
        LinearMap.ker (opus54_dotL d) := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact h0 k
    have := hle hmem
    rw [LinearMap.mem_ker] at this
    change (∑ j, row b c j * d j) = 0 at this
    rw [h1] at this
    exact one_ne_zero this
  · rintro ⟨c, hc⟩
    obtain ⟨f, hf, hker⟩ := Submodule.exists_le_ker_of_notMem hc
    refine ⟨c, fun j => f (fun i => if j = i then 1 else 0), ?_, ?_⟩
    · intro k
      have hk := hker (Submodule.subset_span ⟨k, rfl⟩)
      rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ] at hk
      simpa only [smul_eq_mul] using hk
    · have h1 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
      have hv := h1 _ hf
      rw [LinearMap.pi_apply_eq_sum_univ] at hv
      simpa only [smul_eq_mul] using hv
