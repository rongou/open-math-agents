import OMAStatements.S_mo_488480
import Mathlib
open OMA.S_mo_488480 Matrix
theorem OMA.solution : type_of% @OMA.S_mo_488480.main := by
  intro p n hp A B
  constructor
  · exact IsNoetherian.noetherian _
  intro k E h
  let f := (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
  have m (a : Fin k → ℤ_[p]) : (∑ i, a i • E i).map f = ∑ i, f (a i) • (E i).map f := by
    ext x y
    simp [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  constructor
  · rintro ⟨U, g⟩
    have a : (U : Mat p n) ∈ Submodule.span ℤ_[p] (Set.range E) := by
      rw [h]; change _ * A = B * _; rw [← g]; simp [mul_assoc]
    obtain ⟨a, i⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ_[p]).mp a
    refine ⟨fun i => f (a i), ?_⟩
    rw [← m, i]
    change (f.mapMatrix _).det ≠ 0
    rw [← f.map_det]
    exact (((isUnit_iff_isUnit_det _).mp U.isUnit).map f).ne_zero
  · rintro ⟨c, o⟩
    let a : Fin k → ℤ_[p] := fun i => ((c i).val : ℤ_[p])
    have c (i) : f (a i) = c i := by simp [f, a]
    let X := ∑ i, a i • E i
    have d : f X.det ≠ 0 := by
      rw [f.map_det]; change (X.map f).det ≠ 0
      simpa only [X, m, c] using o
    have e : IsUnit X := (isUnit_iff_isUnit_det _).mpr (by
      by_contra h
      apply d
      change X.det ∈ RingHom.ker PadicInt.toZMod
      rw [PadicInt.ker_toZMod]; exact h)
    have b : X ∈ intertw p n A B := by rw [← h]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    refine ⟨e.unit, ?_⟩
    change X * A * _ = B
    rw [show X * A = B * X from b, mul_assoc, e.mul_val_inv, mul_one]
