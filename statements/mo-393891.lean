import Mathlib

namespace OMA.S_mo_393891

open scoped unitInterval
open Metric Real

abbrev Sphere := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

noncomputable def sphereBase : Sphere :=
  ⟨!₂[1, 0, 0], mem_sphere_zero_iff_norm.mpr <| by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)]
    norm_num [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Matrix.cons_val_two]⟩

abbrev BasedMaps := {f : C(Sphere, Sphere) // f sphereBase = sphereBase}

def identityMap : BasedMaps := ⟨ContinuousMap.id Sphere, rfl⟩

noncomputable def rotatedVector (t : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0, cos t * p 1 - sin t * p 2, sin t * p 1 + cos t * p 2]

noncomputable def rotationFamily : C(I × Sphere, Sphere) where
  toFun q := ⟨rotatedVector (2 * π * (q.1 : ℝ)) q.2.val, by
    apply mem_sphere_zero_iff_norm.mpr
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)]
    have hp := congrArg (fun r : ℝ => r ^ 2) (mem_sphere_zero_iff_norm.mp q.2.property)
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at hp
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    let t := 2 * π * (q.1 : ℝ)
    change q.2.val 0 ^ 2 + (cos t * q.2.val 1 - sin t * q.2.val 2) ^ 2 +
      (sin t * q.2.val 1 + cos t * q.2.val 2) ^ 2 = (1 : ℝ) ^ 2
    calc
      _ = q.2.val 0 ^ 2 + (sin t ^ 2 + cos t ^ 2) *
          (q.2.val 1 ^ 2 + q.2.val 2 ^ 2) := by ring
      _ = _ := by rw [sin_sq_add_cos_sq]; linarith⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    have h (j : Fin 3) : Continuous (fun q : I × Sphere => q.2.val j) :=
      (PiLp.continuous_apply 2 _ j).comp (continuous_subtype_val.comp continuous_snd)
    fin_cases i
    · exact h 0
    · change Continuous (fun q : I × Sphere =>
        cos (2 * π * (q.1 : ℝ)) * q.2.val 1 - sin (2 * π * (q.1 : ℝ)) * q.2.val 2)
      fun_prop
    · change Continuous (fun q : I × Sphere =>
        sin (2 * π * (q.1 : ℝ)) * q.2.val 1 + cos (2 * π * (q.1 : ℝ)) * q.2.val 2)
      fun_prop

noncomputable def rotationPath : Path identityMap identityMap where
  toFun t := ⟨rotationFamily.curry t, by
    apply Subtype.ext
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [rotationFamily, rotatedVector, sphereBase]⟩
  continuous_toFun := continuous_induced_rng.2 rotationFamily.curry.continuous
  source' := by
    apply Subtype.ext
    ext p i
    fin_cases i <;> simp [identityMap, rotationFamily, rotatedVector]
  target' := by
    apply Subtype.ext
    ext p i
    fin_cases i <;> simp [identityMap, rotationFamily, rotatedVector]

noncomputable def rotationClass : FundamentalGroup BasedMaps identityMap :=
  FundamentalGroup.fromPath ⟦rotationPath⟧

/--
J.K.T., https://mathoverflow.net/questions/393891

The homotopy class of one full rotation of the unit two-sphere about the x-axis
generates the fundamental group of the space of based self-maps at the identity.

The opening paragraph specifies the sphere basepoint (1, 0, 0) and the identity
as the mapping-space basepoint. The mapping space inherits the compact-open
topology of continuous self-maps. The paragraph introducing f specifies one
turn about the x-axis, modeled by the angle 2πt on the unit interval with both
endpoints at the identity. The positive direction takes the positive y-axis
toward the positive z-axis. Reversing the direction inverts the class and gives
the same generated subgroup. Integer powers use the fundamental group law.

A numerical check at t = 0, 1/4, 1/2, 3/4, 1 compared the images of (0, 1, 0)
with the expected successive y- and z-axis vectors and checked that (1, 0, 0)
stays fixed. Both endpoints were compared with the identity on all six signed
coordinate vectors, with absolute tolerance 10⁻¹².
-/
theorem main : ∀ g : FundamentalGroup BasedMaps identityMap,
    ∃ n : ℤ, rotationClass ^ n = g := by
  sorry

end OMA.S_mo_393891
