import Mathlib

/-!
# Extending gauge transformations wrt connections

Source: https://mathoverflow.net/questions/489722
Asker: Ivan Karpov
Credit: @evnsnclr

If two connections on a principal SU(n)-bundle are related by a gauge transformation
near a closed compact set D, can a possibly different global gauge transformation
relate them on a smaller open neighborhood of D?

The opening sentence is read with the usual convention that a smooth manifold is
finite-dimensional, Hausdorff, second countable, and without boundary. The sentence
introducing g allows it to be given on the closure of U. We use that domain and test
the pullback equation on U. Smoothness on the closure is expressed by smoothness
within that set. A gauge given on an open neighborhood can be used in this
formulation by first choosing a smaller neighborhood of D whose closure lies in
the original one. The question about topological obstructions and its linked
extension question motivate reading the open subset W of U as still containing D.
https://mathoverflow.net/questions/295310/extend-a-gauge-transformation

The principal bundle is presented by smooth transition functions on an open cover.
If the jth local section is the ith section multiplied on the right by tᵢⱼ,
a local connection has matrix form Aⱼ = tᵢⱼ⁻¹ Aᵢ tᵢⱼ + tᵢⱼ⁻¹ dtᵢⱼ on the
overlap. Gauge transformations and pullbacks use these same local sections.
Smoothness and derivatives of the matrix data are taken entry by entry. Each
local condition concerns the prescribed domain of its matrix data. The local
gauge in the conclusion is taken on W, where it agrees with the global gauge
and relates the two connections.

Not stated here: the separate question about flatness away from D and the suggested
dimension and CW-type restrictions. The statement concerns the initial extension
question for arbitrary compact smooth manifolds.

Controls: for SU(2), checked the identity pullback and compared two successive
pullbacks with the pullback by their product at t = 0, 0.37, and 1.1. The maximum
entrywise residual was below 5 ⋅ 10⁻¹⁶. Also checked that the resulting form was
skew-Hermitian and traceless to that tolerance.
-/

namespace OMA.S_mo_489722

open scoped Manifold ContDiff

universe u v

abbrev ComplexMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

abbrev SU (n : ℕ) := ↥(Matrix.specialUnitaryGroup (Fin n) ℂ)

variable {m n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]

noncomputable abbrev BaseModel (m : ℕ) := 𝓘(ℝ, EuclideanSpace ℝ (Fin m))

structure PrincipalBundle (m n : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] where
  Index : Type v
  patch : Index → Set M
  isOpen_patch : ∀ i, IsOpen (patch i)
  covers : ∀ x : M, ∃ i, x ∈ patch i
  transition : Index → Index → M → SU n
  smooth_transition : ∀ i j (row col : Fin n),
    ContMDiffOn (BaseModel m) 𝓘(ℝ, ℂ) ∞
      (fun x => (transition i j x).val row col) (patch i ∩ patch j)
  transition_self : ∀ i x, x ∈ patch i → transition i i x = 1
  transition_mul : ∀ i j k x, x ∈ patch i → x ∈ patch j → x ∈ patch k →
    transition i j x * transition j k x = transition i k x

noncomputable def pullbackForm (S : Set M) (g : M → SU n) (x : M)
    (A : ComplexMatrix n) (v : TangentSpace (BaseModel m) x) : ComplexMatrix n :=
  ((g x)⁻¹).val * A * (g x).val +
    ((g x)⁻¹).val * (Matrix.of fun row col =>
      mfderivWithin (BaseModel m) 𝓘(ℝ, ℂ) (fun y => (g y).val row col) S x v)

variable [IsManifold (BaseModel m) ∞ M]

structure Connection (P : PrincipalBundle.{u, v} m n M) where
  form : P.Index → (x : M) → TangentSpace (BaseModel m) x →ₗ[ℝ] ComplexMatrix n
  smooth_form : ∀ i (row col : Fin n),
    ContMDiffOn (BaseModel m).tangent 𝓘(ℝ, ℂ) ∞
      (fun p : TangentBundle (BaseModel m) M => form i p.1 p.2 row col)
      {p : TangentBundle (BaseModel m) M | p.1 ∈ P.patch i}
  lie_algebra : ∀ i x, x ∈ P.patch i → ∀ v,
    (form i x v).conjTranspose = -(form i x v) ∧ Matrix.trace (form i x v) = 0
  compatible : ∀ i j x, x ∈ P.patch i ∩ P.patch j → ∀ v,
    form j x v =
      pullbackForm (P.patch i ∩ P.patch j) (P.transition i j) x (form i x v) v

structure GaugeOn (P : PrincipalBundle.{u, v} m n M) (S : Set M) where
  value : P.Index → M → SU n
  smooth_value : ∀ i (row col : Fin n),
    ContMDiffOn (BaseModel m) 𝓘(ℝ, ℂ) ∞
      (fun x => (value i x).val row col) (P.patch i ∩ S)
  compatible : ∀ i j x, x ∈ P.patch i → x ∈ P.patch j → x ∈ S →
    value i x * P.transition i j x = P.transition i j x * value j x

def ConjugatesOn {P : PrincipalBundle.{u, v} m n M} {S : Set M}
    (g : GaugeOn P S) (W : Set M) (A₁ A₂ : Connection P) : Prop :=
  W ⊆ S ∧ ∀ i x, x ∈ P.patch i ∩ W → ∀ v,
    pullbackForm (P.patch i ∩ W) (g.value i) x (A₁.form i x v) v = A₂.form i x v

theorem main :
    ∀ [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    (P : PrincipalBundle.{u, v} m n M) (D U : Set M)
    (hDclosed : IsClosed D) (hDcompact : IsCompact D) (hU : IsOpen U) (hDU : D ⊆ U)
    (A₁ A₂ : Connection P) (g : GaugeOn P (closure U))
    (_h : ConjugatesOn g U A₁ A₂),
    ∃ (W : Set M) (gLocal : GaugeOn P W) (gGlobal : GaugeOn P Set.univ),
      IsOpen W ∧ D ⊆ W ∧ W ⊆ U ∧
      (∀ i x, x ∈ P.patch i ∩ W → gLocal.value i x = gGlobal.value i x) ∧
      ConjugatesOn gLocal W A₁ A₂ := by
  sorry

end OMA.S_mo_489722
