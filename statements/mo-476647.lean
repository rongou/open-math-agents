import Mathlib

/-!
# When the integrable system defines a moment map?

Nicolas Medina Sanchez, https://mathoverflow.net/questions/476647

Does a completely integrable system with Delzant image on a compact symplectic
2n-manifold with a Hamiltonian n-torus action give a moment map for
that given action? The implication is the one addressed by Robert Bryant's
sphere and product examples in https://mathoverflow.net/questions/476647#comment-1239748.

The first sentence gives the dimension and the Hamiltonian action. The manifold
is smooth, Hausdorff, second countable, and without boundary, with a smooth,
closed, nondegenerate two-form. The torus is (ℝ/ℤ)ⁿ.
Smoothness of its action is expressed on the lift to ℝⁿ, since the
quotient projection is a local diffeomorphism.

The sentence introducing F = (f₁, …, fₙ) uses complete integrability,
expressed by smoothness, pairwise Poisson commutation, and independent
differentials on a dense set. Its ℝⁿ is the coordinate space
for the dual torus Lie algebra, paired with the Lie algebra using the
standard lattice coordinates. The final sentence takes the image to be
a Delzant polytope, expressed by its irredundant facet inequalities
with integral outward conormals that form a lattice basis at every vertex.
For the moment map in that sentence, we use the sign `d⟨F, ξ⟩ = ω(Xξ, ·)`
and torus invariance, which is equivariance for the trivial coadjoint action.

Controls. For the sphere with normalized height z as the moment map for
one turn per unit time, I checked the reparametrization `z + z^2/4`.
At z = −1/2, 0, and 1/2 its differential has coefficients 3/4, 1,
and 5/4 relative to dz, compared with coefficient 1 for the given action.
The endpoint values are −3/4 and 5/4. The active endpoint normals and
the corner normals of the twofold product have determinant ±1.

Not stated here: the informal wording about mapping onto the Lie algebra
does not give a surjectivity premise, since the final sentence concerns
the compact image. The request for the missing condition is represented
by the central implication whose failure the comment exhibits.
-/

namespace OMA.S_mo_476647

open scoped Manifold ContDiff BigOperators

abbrev Model (n : ℕ) := EuclideanSpace ℝ (Fin (2 * n))

abbrev Torus (n : ℕ) := Fin n → AddCircle (1 : ℝ)

def torusProjection {n : ℕ} (t : Fin n → ℝ) : Torus n :=
  fun i => (t i : AddCircle (1 : ℝ))

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]

abbrev TwoForm (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Model n) M] :=
  (x : M) → ContinuousAlternatingMap ℝ (TangentSpace 𝓘(ℝ, Model n) x) ℝ (Fin 2)

noncomputable def formInChart (form : TwoForm n M) (p : M) (y : Model n) :
    ContinuousAlternatingMap ℝ (Model n) ℝ (Fin 2) :=
  let g : Model n → M := (chartAt (Model n) p).symm
  (form (g y)).compContinuousLinearMap
    ((mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) g y).comp
      (NormedSpace.fromTangentSpace y).symm.toContinuousLinearMap)

def IsSymplectic (form : TwoForm n M) : Prop :=
  (∀ p : M,
    let U := (chartAt (Model n) p).target
    ContDiffOn ℝ ∞ (formInChart form p) U ∧
      ∀ y ∈ U, extDerivWithin (formInChart form p) U y = 0) ∧
  ∀ (x : M) (v : TangentSpace 𝓘(ℝ, Model n) x),
    (∀ w : TangentSpace 𝓘(ℝ, Model n) x, form x ![v, w] = 0) → v = 0

def IsIntegrable (form : TwoForm n M) (F : M → Fin n → ℝ) : Prop :=
  ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, Fin n → ℝ) ∞ F ∧
  Dense {x | LinearIndependent ℝ (fun i => mvfderiv 𝓘(ℝ, Model n) (fun y => F y i) x)} ∧
  ∀ x : M, ∃ X : Fin n → TangentSpace 𝓘(ℝ, Model n) x,
    (∀ (i : Fin n) (v : TangentSpace 𝓘(ℝ, Model n) x),
      mvfderiv 𝓘(ℝ, Model n) (fun y => F y i) x v = form x ![X i, v]) ∧
    ∀ i j, form x ![X i, X j] = 0

def IsDelzant (P : Set (Fin n → ℝ)) : Prop :=
  IsCompact P ∧ (interior P).Nonempty ∧
  ∃ (m : ℕ) (normal : Fin m → Fin n → ℤ) (bound : Fin m → ℝ),
    let pairing := fun (j : Fin m) (y : Fin n → ℝ) => ∑ i, (normal j i : ℝ) * y i
    P = {y | ∀ j, pairing j y ≤ bound j} ∧
    (∀ j, normal j ≠ 0 ∧ ∃ y : Fin n → ℝ,
      pairing j y = bound j ∧ ∀ k, k ≠ j → pairing k y < bound k) ∧
    ∀ v ∈ P.extremePoints ℝ,
      ∃ b : Module.Basis {j : Fin m // pairing j v = bound j} ℤ (Fin n → ℤ),
        ∀ j, b j = normal j.val

variable [AddAction (Torus n) M]

noncomputable def infinitesimalAction (ξ : Fin n → ℝ) (x : M) :
    TangentSpace 𝓘(ℝ, Model n) x :=
  mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Model n)
    (fun t => torusProjection t +ᵥ x) 0
    ((NormedSpace.fromTangentSpace (0 : Fin n → ℝ)).symm ξ)

def IsMomentMap (form : TwoForm n M) (F : M → Fin n → ℝ) : Prop :=
  ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, Fin n → ℝ) ∞ F ∧
  (∀ (g : Torus n) (x : M), F (g +ᵥ x) = F x) ∧
  ∀ (ξ : Fin n → ℝ) (x : M) (v : TangentSpace 𝓘(ℝ, Model n) x),
    mvfderiv 𝓘(ℝ, Model n) (fun y => ∑ i, F y i * ξ i) x v =
      form x ![infinitesimalAction ξ x, v]

def IsHamiltonianAction (form : TwoForm n M) : Prop :=
  ContMDiff (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, Model n)) 𝓘(ℝ, Model n) ∞
    (fun p : (Fin n → ℝ) × M => torusProjection p.1 +ᵥ p.2) ∧
  ∃ μ : M → Fin n → ℝ, IsMomentMap form μ

theorem main : ∀ [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [IsManifold 𝓘(ℝ, Model n) ∞ M] (form : TwoForm n M) (F : M → Fin n → ℝ),
    IsSymplectic form → IsHamiltonianAction form → IsIntegrable form F →
    IsDelzant (Set.range F) → IsMomentMap form F := by
  sorry

end OMA.S_mo_476647
