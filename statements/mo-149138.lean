import Mathlib

/-!
# Paracompactness and inner product on vector bundles

Source: https://mathoverflow.net/questions/149138 (asked by Ali Taghavi; tagged gn.general-topology,
vector-bundles). The source states:

> Let `X` be a Hausdorff topological space. It is well-known that every vector bundle on `X`
> possesses a continuous inner product, provided that `X` is paracompact.
> Is the converse true? -- Namely assume that `X` is a Hausdorff space such that every
> vector bundle on `X` has a continuous inner product, does this imply that `X` is paracompact?

What is stated. `main` is the converse implication as asked: for every Hausdorff space `X`, if every
(real, finite-rank, locally trivial) vector bundle over `X` admits a continuous inner product, then
`X` is paracompact. The proof is omitted here: the problem is open and is not claimed here.
A proof of `main` answers the question yes; a proof of `¬ main` (a Hausdorff space that is not
paracompact although every vector bundle over it has a continuous inner product) answers it no.

Conventions and why this reading.
* Vector bundles are real, finite-rank, and locally trivial with linear transition maps, as in the
  standard topological reading. Fibres are modelled on `Fin n → ℝ`, and `n` ranges over all of `ℕ`
  (so bundles of every rank, including rank 0, are covered). Mathlib's `FiberBundle` and
  `VectorBundle` classes give local triviality with linear trivialisations.
  Requiring the rank to be constant on each fibre-model `Fin n → ℝ` loses nothing: a bundle whose
  rank is only locally constant splits over the clopen rank-strata, and each stratum extends to a
  rank-`n` bundle over all of `X` by the trivial bundle on the complement. So the hypothesis
  "every bundle has a continuous inner product" is the same under either convention.
  Complex bundles are covered too: a Hermitian metric on a complex bundle gives a real one on
  the underlying real bundle, and a real metric can be averaged over multiplication by `i` to become
  Hermitian. Therefore complex bundles add no new hypotheses.
* A continuous inner product on a bundle `E` over `X` is a family `g x : E x →ₗ[ℝ] E x →ₗ[ℝ] ℝ` of
  symmetric bilinear forms, positive definite on each fibre, such that `v ↦ g (proj v) v v` is
  continuous on the total space. This is equivalent to continuity of the coefficient matrices of `g`
  in any local frame: the coefficient `g (s_i x) (s_j x)` is recovered by polarisation from the
  continuous sections `s_i`, `s_i + s_j`, and conversely a continuous matrix gives a continuous
  quadratic form. So this is the standard notion of a continuous (Riemannian) metric.
* `ParacompactSpace X` is Mathlib's definition (every open cover has a locally finite open
  refinement). Since `X` is assumed Hausdorff, this is paracompact Hausdorff in the usual sense.
* The universe of `X` is `Type`, and the fibres `E x` are `Type`-valued as well.
-/

namespace OMA.S_mo_149138

/-- `HasContinuousInnerProduct n E`: the bundle `E` over `X` with fibre `Fin n → ℝ` admits a
continuous inner product. That is, there are symmetric bilinear forms `g x` on the fibres `E x`,
each positive definite (`0 < g x v v` for `v ≠ 0`), such that the fibrewise squared length
`v ↦ g v.proj v.snd v.snd` is continuous on the total space. -/
def HasContinuousInnerProduct {X : Type} [TopologicalSpace X] (n : ℕ) (E : X → Type)
    [∀ x, TopologicalSpace (E x)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (Bundle.TotalSpace (Fin n → ℝ) E)] : Prop :=
  ∃ g : ∀ x : X, E x →ₗ[ℝ] E x →ₗ[ℝ] ℝ,
    (∀ (x : X) (v w : E x), g x v w = g x w v) ∧
    (∀ (x : X) (v : E x), v ≠ 0 → 0 < g x v v) ∧
    Continuous (fun p : Bundle.TotalSpace (Fin n → ℝ) E => g p.proj p.snd p.snd)

/-- Every (real, finite-rank, locally trivial) vector bundle over the space `X` admits a continuous
inner product. The bundles range over all ranks `n` and all `Type`-valued families `E` of fibres. -/
def EveryVectorBundleHasContinuousInnerProduct (X : Type) [TopologicalSpace X] : Prop :=
  ∀ (n : ℕ) (E : X → Type) [∀ x, TopologicalSpace (E x)] [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [TopologicalSpace (Bundle.TotalSpace (Fin n → ℝ) E)]
    [FiberBundle (Fin n → ℝ) E] [VectorBundle ℝ (Fin n → ℝ) E],
    HasContinuousInnerProduct n E

/-- The converse asked on MathOverflow 149138: a Hausdorff space on which every vector bundle has a
continuous inner product is paracompact. -/
theorem main : ∀ (X : Type) [TopologicalSpace X] [T2Space X],
    EveryVectorBundleHasContinuousInnerProduct X → ParacompactSpace X := by
  sorry

end OMA.S_mo_149138
