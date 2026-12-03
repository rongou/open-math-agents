import Mathlib

/-!
# Convex body with prescribed normals (i.e. the Gauss map of the boundary)

Source: https://mathoverflow.net/questions/420697
Credit: @i-kacba

The ambient dimension is `n + 1`, covering all positive dimensions. On a
line through the origin, monotonicity uses the inherited order on the
parameter set with the origin removed. We state that the given hypotheses
already suffice for the requested convex body.
-/

namespace OMA.S_mo_420697

open Metric NormedSpace Set
open scoped ContDiff InnerProductSpace Manifold

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))
abbrev Sphere (n : ℕ) := sphere (0 : E n) 1
abbrev SphereDiffeomorph (n : ℕ) := Sphere n ≃ₘ⟮𝓡 n, 𝓡 n⟯ Sphere n

variable {n : ℕ}

/-- The degree-zero extension, with an unused value at the origin. -/
noncomputable def radialExtension (g : SphereDiffeomorph n) (x : E n) : E n :=
  if hx : x = 0 then 0
  else g ⟨normalize x, mem_sphere_zero_iff_norm.mpr (norm_normalize hx)⟩

def MonotoneRadialExtension (g : SphereDiffeomorph n) : Prop :=
  ∀ x : E n, x ≠ 0 → ∀ v : E n, v ≠ 0 →
    MonotoneOn (fun t : ℝ => ⟪radialExtension g (x + t • v), v⟫_ℝ)
      {t | x + t • v ≠ 0}

def positiveRay (v : E n) : Set (E n) :=
  {p | ∃ t : ℝ, 0 < t ∧ p = t • v}

/-- Each ray meets the boundary at one point, with the prescribed unique exterior unit normal. -/
def HasPrescribedNormals (g : SphereDiffeomorph n) (C : Set (E n)) : Prop :=
  ∀ v : Sphere n, ∃ p : E n,
    frontier C ∩ positiveRay (v : E n) = {p} ∧
    {u : Sphere n | ∀ z ∈ C, ⟪(u : E n), z - p⟫_ℝ ≤ 0} = {g v}

theorem main :
    ∀ (n : ℕ) (g : SphereDiffeomorph n), MonotoneRadialExtension g →
      ∃ C : Set (E n), IsCompact C ∧ Convex ℝ C ∧ (0 : E n) ∈ interior C ∧
        HasPrescribedNormals g C := by
  sorry

end OMA.S_mo_420697
