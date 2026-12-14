import OMAStatements.S_mo_332514
import Mathlib

theorem iota_eq_332514 (R : Type) [CommRing R] (n : ℕ) (M : Type) [AddCommGroup M] [Module R M]
    (b : Module.Basis (Fin n) R M) (v : Fin n → M) :
    exteriorPower.ιMulti R n v = b.det v • exteriorPower.ιMulti R n ⇑b := by
  have h : exteriorPower.ιMulti R n = b.det.smulRight (exteriorPower.ιMulti R n ⇑b) := by
    apply b.ext_alternating
    intro σ hσ
    let e : Equiv.Perm (Fin n) := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ)
    have hv : (fun i => b (σ i)) = ⇑b ∘ ⇑e := rfl
    rw [hv, AlternatingMap.smulRight_apply, AlternatingMap.map_perm, AlternatingMap.map_perm,
      b.det_self]
    rw [Units.smul_def, Units.smul_def, smul_assoc, one_smul]
  have := congrArg (fun F : M [⋀^Fin n]→ₗ[R] ↥(⋀[R]^n M) => F v) h
  simpa only [AlternatingMap.smulRight_apply] using this

theorem OMA.solution : type_of% @OMA.S_mo_332514.main := by
  intro R _ n M _ _ b
  refine ⟨?_, ?_⟩
  · intro f
    apply exteriorPower.linearMap_ext
    ext v
    simp only [LinearMap.compAlternatingMap_apply, exteriorPower.map_apply_ιMulti,
      LinearMap.smul_apply, LinearMap.id_apply]
    rw [iota_eq_332514 R n M b (⇑f ∘ v), iota_eq_332514 R n M b v, b.det_comp, mul_smul]
  · intro S _ φ A
    ext
    simp [Matrix.GeneralLinearGroup.map, RingHom.map_det]
