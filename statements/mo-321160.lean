import Mathlib

/-!
# Extension of Valdivia–Vogt isomorphism from D(K) to E′(K)

Pedro Lauridsen Ribeiro, https://mathoverflow.net/questions/321160

For every compact K with nonempty interior in the manifold of the opening sentence,
can one choose a topological linear isomorphism D(K) ≃ s that extends to a
topological linear isomorphism E′(K) ≃ s′ along the usual inclusions?

The opening sentence is read with smooth real manifolds without boundary, with
positive dimension as implicit in the asserted isomorphism to the infinite-dimensional
space s. The functions and sequences are complex-valued, following the scalar
convention in the Wilson-basis answer. For the top forms in the definition of E′(K),
we use a positive smooth volume form in an oriented atlas. Its measure is denoted
by μ, and multiplication by that form identifies smooth functions with smooth top
forms for use as tests.
D(K) carries the topology of uniform convergence of all derivatives on compact
subsets of charts, as in the question's Fréchet topology. For E′(K) we use the
topology inherited from the strong dual of all smooth top forms, as indicated by its
definition using ambient compactly supported distributions. The regular distribution
of f acts by integrating f times the test function against μ.
The displayed powers (1+n)^k define the topology of s with n starting at zero.
The question identifies the polynomially growing sequences with the dual of s.
We use the strong dual, where a rapid sequence acts by the bilinear series
pairing. The extension condition uses this inclusion and the regular distribution
inclusion. The compact sets can have arbitrary boundary, as the author emphasizes in
the comments.

Not stated here: the restriction-of-transpose question and the commutative table
from the comments. The title asks for the extension itself.

For the control on the real line with K = [0,1] ∪ {2}, every smooth function supported
in K vanishes in a neighborhood of 2. Its regular distribution pairs to zero
with a smooth bump supported near 2 and equal to 1 at 2. The Dirac distribution
at 2 belongs to E′(K) and pairs to 1 with the same bump. Evaluation on that bump
is continuous in the strong dual topology, so the closure of the regular
distributions misses the Dirac distribution. The question gives density of
s in s′. A trapezoid check with a smooth bump in [0,1] and a test bump of
radius 1/4 about 2 gave 0 for the regular pairing on each of 40, 400 and 4000
panels and 1 for the point evaluation. The same separation occurs on the
connected planar set [0,1]² ∪ ([1,2] × {0}), with a test bump near (3/2,0).
-/

namespace OMA.S_mo_321160

open MeasureTheory Set
open scoped ContDiff Manifold UniformConvergence

abbrev Model (d : ℕ) := EuclideanSpace ℝ (Fin d)

section Manifold

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model d) M]

/-- A measure given by a positive smooth volume form in an oriented smooth atlas. -/
def OrientedSmoothVolume [MeasurableSpace M] (μ : Measure M) : Prop :=
  ∃ A : Set (OpenPartialHomeomorph M (Model d)),
    A ⊆ IsManifold.maximalAtlas (𝓘(ℝ, Model d)) ∞ M ∧
    (∀ x : M, ∃ e ∈ A, x ∈ e.source) ∧
    (∀ e ∈ A, ∀ e' ∈ A, ∀ x ∈ e.source ∩ e'.source,
      0 < LinearMap.det (fderiv ℝ (fun z => e' (e.symm z)) (e x)).toLinearMap) ∧
    (∀ e ∈ A, ∃ w : Model d → ℝ,
      ContDiffOn ℝ ∞ w e.target ∧
      (∀ z ∈ e.target, 0 < w z) ∧
      Measure.map e (μ.restrict e.source) =
        (volume.restrict e.target).withDensity (fun z => ENNReal.ofReal (w z)))

def smoothSubmodule : Submodule ℂ (M → ℂ) where
  carrier := {f | ContMDiff (𝓘(ℝ, Model d)) (𝓘(ℝ, ℂ)) ∞ f}
  zero_mem' := contMDiff_const
  add_mem' hf hg := hf.add hg
  smul_mem' c f hf := by
    change ContMDiff (𝓘(ℝ, Model d)) (𝓘(ℝ, ℂ)) ∞ (fun x => c * f x)
    exact (ContinuousLinearMap.mul ℝ ℂ c).contMDiff.comp hf

abbrev SmoothFunctions (d : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (Model d) M] := ↥(smoothSubmodule (d := d) (M := M))

noncomputable instance : TopologicalSpace (SmoothFunctions d M) :=
  ⨅ x : M, ⨅ k : ℕ,
    let e := chartAt (Model d) x
    TopologicalSpace.induced
      (fun f : SmoothFunctions d M =>
        UniformOnFun.ofFun {L : Set (Model d) | IsCompact L ∧ L ⊆ e.target}
          (iteratedFDeriv ℝ k (fun z => f.val (e.symm z))))
      inferInstance

def testFunctions (K : Set M) : Submodule ℂ (SmoothFunctions d M) where
  carrier := {f | ∀ x ∉ K, f.val x = 0}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg x hx
    change f.val x + g.val x = 0
    rw [hf x hx, hg x hx, add_zero]
  smul_mem' := by
    intro c f hf x hx
    change c * f.val x = 0
    rw [hf x hx, mul_zero]

def supportedDistributions (K : Set M) : Submodule ℂ (StrongDual ℂ (SmoothFunctions d M)) where
  carrier := {u | ∀ g : SmoothFunctions d M, tsupport g.val ⊆ Kᶜ → u g = 0}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv g hg
    change u g + v g = 0
    rw [hu g hg, hv g hg, add_zero]
  smul_mem' := by
    intro c u hu g hg
    change c * u g = 0
    rw [hu g hg, mul_zero]

end Manifold

def sequenceWeight (k n : ℕ) : ℂ := (1 + (n : ℂ)) ^ k

def rapidSequences : Submodule ℂ (ℕ → ℂ) where
  carrier := {a | ∀ k : ℕ, ∃ C : ℝ, ∀ n, ‖sequenceWeight k n * a n‖ ≤ C}
  zero_mem' := by
    intro k
    exact ⟨0, by simp⟩
  add_mem' := by
    intro a b ha hb k
    obtain ⟨A, hA⟩ := ha k
    obtain ⟨B, hB⟩ := hb k
    refine ⟨A + B, fun n => ?_⟩
    change ‖sequenceWeight k n * (a n + b n)‖ ≤ A + B
    rw [mul_add]
    exact (norm_add_le _ _).trans (add_le_add (hA n) (hB n))
  smul_mem' := by
    intro c a ha k
    obtain ⟨A, hA⟩ := ha k
    refine ⟨‖c‖ * A, fun n => ?_⟩
    change ‖sequenceWeight k n * (c * a n)‖ ≤ ‖c‖ * A
    rw [mul_left_comm, norm_mul]
    exact mul_le_mul_of_nonneg_left (hA n) (norm_nonneg c)

abbrev RapidSequences := ↥rapidSequences

noncomputable instance : TopologicalSpace RapidSequences :=
  ⨅ k : ℕ, TopologicalSpace.induced
    (fun a : RapidSequences => UniformFun.ofFun (fun n => sequenceWeight k n * a.val n))
    inferInstance

theorem main : ∀ (d : ℕ) (_ : 0 < d) (M : Type*) [TopologicalSpace M]
    [T2Space M] [ParacompactSpace M] [ConnectedSpace M] [ChartedSpace (Model d) M]
    [IsManifold (𝓘(ℝ, Model d)) ∞ M] [MeasurableSpace M] [BorelSpace M]
    (μ : Measure M) (_ : OrientedSmoothVolume (d := d) μ)
    (K : Set M) (_ : IsCompact K) (_ : (interior K).Nonempty),
    ∃ Φ : testFunctions (d := d) K ≃L[ℂ] RapidSequences,
      ∃ Ψ : supportedDistributions (d := d) K ≃L[ℂ] StrongDual ℂ RapidSequences,
        ∀ f : testFunctions (d := d) K,
          ∃ u : supportedDistributions (d := d) K,
            (∀ g : SmoothFunctions d M, u.val g = ∫ x, f.val.val x * g.val x ∂μ) ∧
            (∀ a : RapidSequences, Ψ u a = ∑' n, (Φ f).val n * a.val n) := by
  sorry

end OMA.S_mo_321160
