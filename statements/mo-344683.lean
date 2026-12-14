import Mathlib

/-!
# On L¹(M′, τ′)

Source: https://mathoverflow.net/questions/344683
Asker: user136400
Credit: @evnsnclr

This states the first precise part of the question. For a type II₁ factor M with
faithful trace τ in standard form, the trace-norm completions of M and its
commutant M′, with τ′(x′) = τ(J x′* J), are complex-linearly isometrically
isomorphic. This is the isometric-isomorphism alternative in the sentence
asking whether L¹(M′, τ′) and L¹(M, τ) are equal or isometrically isomorphic.
Matthew Daws confirms this alternative in
https://mathoverflow.net/questions/344683#comment862058_344683.

The opening sentence specifies a type II₁ factor with its faithful trace in
standard form. The trace is represented in the tracial standard form by its
cyclic separating vector and modular conjugation. The vector has unit norm,
as in the later sentence defining the vector state ωτ. The positive scalar
is τ(1), so the normalized trace corresponds to mass 1. The trace identity
is imposed on M, and normality comes from the vector realization.
The center consists of scalars and every nonzero projection has a proper
nonzero subprojection, giving the factor and type II conditions in the
presence of the faithful finite trace.

The sentences defining the norms use the positive operator absolute value
sqrt(x* x). The inner product is written with the operator in the linear
slot. The trace of a positive operator is real, so the norm uses its real
part. The sentences specifying completion are expressed by Banach spaces
with dense complex-linear norm-preserving embeddings of M and M′. This
characterizes the completions up to isometric isomorphism.

Not stated here: Literal equality of abstract completions depends on their
realization. The later vector-state question is a separate part, and the
L² identification is the motivation for that part.

Control: In the finite-dimensional tracial standard representation by left
and right multiplication on 2 by 2 matrices, compared tr₂(|a|) and tr₂(|a*|)
using the two singular values, with tr₂ the normalized trace. The values
agreed to within 10⁻¹² for zero, a nilpotent matrix unit and a complex
nonnormal matrix. This checks the norm convention in a finite model.
-/

namespace OMA.S_mo_344683

open scoped ComplexConjugate

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def IsDiffuseFactor (M : VonNeumannAlgebra H) : Prop :=
  (∀ x ∈ M, x ∈ M.commutant → ∃ z : ℂ, x = z • (1 : H →L[ℂ] H)) ∧
  (∀ p ∈ M, IsStarProjection p → p ≠ 0 →
    ∃ q ∈ M, IsStarProjection q ∧ q ≠ 0 ∧ q ≠ p ∧ p * q = q)

noncomputable def conjugate (J : H ≃ₗᵢ⋆[ℂ] H) (x : H →L[ℂ] H) : H →L[ℂ] H :=
  J.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (x.comp J.toContinuousLinearEquiv.toContinuousLinearMap)

noncomputable def vectorFunctional (Ω : H) (x : H →L[ℂ] H) : ℂ :=
  inner ℂ Ω (x Ω)

structure TracialStandardForm (M : VonNeumannAlgebra H) where
  Ω : H
  J : H ≃ₗᵢ⋆[ℂ] H
  unit_vector : ‖Ω‖ = 1
  cyclic : DenseRange (fun x : M.toStarSubalgebra => (x : H →L[ℂ] H) Ω)
  separating : Function.Injective (fun x : M.toStarSubalgebra => (x : H →L[ℂ] H) Ω)
  tracial : ∀ x ∈ M, ∀ y ∈ M, vectorFunctional Ω (x * y) = vectorFunctional Ω (y * x)
  involution : Function.Involutive J
  modular : ∀ x ∈ M, J (x Ω) = (star x) Ω
  conjugates_commutant : ∀ x : H →L[ℂ] H, x ∈ M.commutant ↔ conjugate J x ∈ M

noncomputable def traceNorm (τ : (H →L[ℂ] H) → ℂ) (x : H →L[ℂ] H) : ℝ :=
  (τ (CFC.abs x)).re

def Completes {A : Type u} [AddCommGroup A] [Module ℂ A] (p : A → ℝ)
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] : Prop :=
  ∃ i : A →ₗ[ℂ] E, Function.Injective i ∧ DenseRange i ∧ ∀ x, ‖i x‖ = p x

theorem main :
    ∀ (M : VonNeumannAlgebra H), IsDiffuseFactor M →
    ∀ (s : TracialStandardForm M) (mass : ℝ), 0 < mass →
    let τ : (H →L[ℂ] H) → ℂ := fun x => (mass : ℂ) * vectorFunctional s.Ω x
    let τ' : (H →L[ℂ] H) → ℂ := fun x => τ (conjugate s.J (star x))
    ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : NormedSpace ℂ E) (_ : CompleteSpace E)
      (F : Type u) (_ : NormedAddCommGroup F) (_ : NormedSpace ℂ F) (_ : CompleteSpace F),
      Completes (fun x : M.toStarSubalgebra => traceNorm τ x) E ∧
      Completes (fun x : M.commutant.toStarSubalgebra => traceNorm τ' x) F ∧
      Nonempty (F ≃ₗᵢ[ℂ] E) := by
  sorry

end OMA.S_mo_344683
