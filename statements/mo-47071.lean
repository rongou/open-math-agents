import Mathlib

/-!
# Endomorphism of a Type III Factor Satisfying `φ ∘ φ ≃ φ ⊕ φ`

Problem: `mo-47071`
Reference: https://mathoverflow.net/questions/47071

Let `M` be a type III von Neumann factor, and let `φ : M → M` be an irreducible normal
*-endomorphism (i.e., `φ(M)' ∩ M = ℂ · 1`). Let `v₁, v₂ ∈ M` be isometries with orthogonal
ranges summing to `1` (`v₁* v₁ = v₂* v₂ = v₁ v₁* + v₂ v₂* = 1`), and define
`(φ ⊕ φ)(m) = v₁ φ(m) v₁* + v₂ φ(m) v₂*`.

Question: Does there exist a type III factor `M`, an irreducible normal *-endomorphism
`φ : M → M`, isometries `v₁, v₂ ∈ M` with `v₁* v₁ = v₂* v₂ = v₁ v₁* + v₂ v₂* = 1`, and a
unitary `u ∈ M` such that `φ (φ m) = u (v₁ φ(m) v₁* + v₂ φ(m) v₂*) u*` for all `m ∈ M`?
-/

namespace OMA.S_mo_47071

/-- A unital `ℂ`-*-subalgebra `M` of `B(H)` is a von Neumann algebra if it equals its
bicommutant `M''`. -/
def IsVonNeumannAlgebra {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : StarSubalgebra ℂ (H →L[ℂ] H)) : Prop :=
  Set.centralizer (Set.centralizer (M : Set (H →L[ℂ] H))) = (M : Set (H →L[ℂ] H))

/-- A von Neumann algebra `M` is a factor if its center consists only of scalar multiples
of the identity. -/
def IsFactor {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : StarSubalgebra ℂ (H →L[ℂ] H)) : Prop :=
  IsVonNeumannAlgebra M ∧
  ∀ x : M, (∀ y : M, x * y = y * x) → ∃ c : ℂ, x = c • (1 : M)

/-- An element `p` of a *-ring is a projection if `p * p = p` and `star p = p`. -/
def IsProjection {A : Type*} [Ring A] [StarRing A] (p : A) : Prop :=
  p * p = p ∧ star p = p

/-- A projection `p` in `M` is finite if every partial isometry `v ∈ M` with `v* v = p`
and `v v* ≤ p` satisfies `v v* = p`. -/
def IsFiniteProjection {A : Type*} [Ring A] [StarRing A] (p : A) : Prop :=
  IsProjection p ∧
  ∀ v : A, star v * v = p → v * star v * p = v * star v → v * star v = p

/-- A von Neumann factor `M` is of type III if it is nontrivial and contains no nonzero
finite projections. -/
def IsTypeIIIFactor {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : StarSubalgebra ℂ (H →L[ℂ] H)) : Prop :=
  IsFactor M ∧ Nontrivial M ∧ ∀ p : M, IsProjection p → p ≠ 0 → ¬ IsFiniteProjection p

/-- A unital *-endomorphism `φ : M →⋆ₐ[ℂ] M` is normal if it is completely additive on
families of pairwise orthogonal projections in the strong operator topology. -/
def IsNormalEndomorphism {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : StarSubalgebra ℂ (H →L[ℂ] H)) (φ : M →⋆ₐ[ℂ] M) : Prop :=
  ∀ (ι : Type) (p : ι → M) (s : M),
    (∀ i, IsProjection (p i)) →
    (∀ i j, i ≠ j → p i * p j = 0) →
    (∀ x : H, HasSum (fun i => (p i : H →L[ℂ] H) x) ((s : H →L[ℂ] H) x)) →
    ∀ x : H, HasSum (fun i => ((φ (p i) : M) : H →L[ℂ] H) x) (((φ s : M) : H →L[ℂ] H) x)

/-- An endomorphism `φ : M →⋆ₐ[ℂ] M` is irreducible if its relative commutant `φ(M)' ∩ M`
consists only of scalar multiples of `1`. -/
def IsIrreducibleEndomorphism {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : StarSubalgebra ℂ (H →L[ℂ] H)) (φ : M →⋆ₐ[ℂ] M) : Prop :=
  ∀ x : M, (∀ m : M, x * φ m = φ m * x) → ∃ c : ℂ, x = c • (1 : M)

theorem main :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (M : StarSubalgebra ℂ (H →L[ℂ] H)) (φ : M →⋆ₐ[ℂ] M) (v₁ v₂ u : M),
      IsTypeIIIFactor M ∧
      IsNormalEndomorphism M φ ∧
      IsIrreducibleEndomorphism M φ ∧
      star v₁ * v₁ = 1 ∧
      star v₂ * v₂ = 1 ∧
      v₁ * star v₁ + v₂ * star v₂ = 1 ∧
      star u * u = 1 ∧
      u * star u = 1 ∧
      ∀ m : M, φ (φ m) = u * (v₁ * φ m * star v₁ + v₂ * φ m * star v₂) * star u := by
  sorry

end OMA.S_mo_47071
