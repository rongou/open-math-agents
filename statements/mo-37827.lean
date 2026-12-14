import Mathlib

/-!
# Tensor product of a line bundle with a large multiple of another positive line bundle also positive?

Asked by pinaki at https://mathoverflow.net/questions/37827

On a noncompact complex manifold, does every positive holomorphic line bundle L and every
holomorphic line bundle E admit a threshold after which every tensor product L^m ⊗ E is positive?

The opening sentence uses a complex manifold, modeled here on finite-dimensional complex
coordinate space with the usual Hausdorff and second-countability conventions. The last
paragraph specifies noncompactness. The phrase *for all sufficiently large m* is encoded
as a natural-number threshold, which also describes the same tail if m ranges over integers.

The bundles are represented by holomorphic transition scalars, with a local frame on an
open neighborhood of each point. Any line bundle admits such a choice of frames. Tensor
products multiply the transition scalars on the intersected frame domains.

Pinaki's comment https://mathoverflow.net/questions/37827#comment88245_37827 specifies
positivity by the existence of a Hermitian metric with positive Chern curvature. A real
potential φ is the negative log of the squared frame norm, so its overlap law describes
one global metric. In holomorphic coordinates its Levi diagonal has the sign of the
sum of the real Hessian in directions v and iv. Strict positivity is tested on nonzero v,
as in the positive (1,1) form convention in the comment.

Not stated here: the affine algebraic variety question is a separate special case, and
the compact case is given as background.

Controls. In the two affine charts of the projective line, numerical samples checked
the overlap law for log(1 + |z|²) under inversion and compared the Hessian trace by
centered finite differences with 4|v|²/(1 + |z|²)². For m from 0 through 4, sampled
overlaps also checked that the transition scalars z^m and z^(-m) multiply to 1.
-/

namespace OMA.S_mo_37827

open Set
open scoped Manifold ContDiff

universe u

/-- Local frames satisfy eⱼ = transition i j • eᵢ on their common domain. -/
structure HolomorphicLineBundle (d : ℕ) (X : Type u) [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] where
  domain : X → Set X
  isOpen_domain : ∀ i, IsOpen (domain i)
  mem_domain : ∀ i, i ∈ domain i
  transition : X → X → X → ℂ
  nonzero : ∀ i j x, x ∈ domain i → x ∈ domain j → transition i j x ≠ 0
  cocycle : ∀ i j k x, x ∈ domain i → x ∈ domain j → x ∈ domain k →
    transition i j x * transition j k x = transition i k x
  holomorphic : ∀ i j, MDifferentiableOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ)
    (transition i j) (domain i ∩ domain j)

variable {d : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The local frames for L^m ⊗ E come from tensoring the given frames. -/
def HolomorphicLineBundle.tensorPowTensor (L E : HolomorphicLineBundle d X) (m : ℕ) :
    HolomorphicLineBundle d X where
  domain i := L.domain i ∩ E.domain i
  isOpen_domain i := (L.isOpen_domain i).inter (E.isOpen_domain i)
  mem_domain i := ⟨L.mem_domain i, E.mem_domain i⟩
  transition i j x := L.transition i j x ^ m * E.transition i j x
  nonzero i j x hi hj :=
    mul_ne_zero (pow_ne_zero m (L.nonzero i j x hi.1 hj.1)) (E.nonzero i j x hi.2 hj.2)
  cocycle i j k x hi hj hk := by
    rw [← L.cocycle i j k x hi.1 hj.1 hk.1, ← E.cocycle i j k x hi.2 hj.2 hk.2, mul_pow]
    ac_rfl
  holomorphic i j := by
    apply MDifferentiableOn.mul
    · exact ((L.holomorphic i j).pow m).mono (fun _ hx => ⟨hx.1.1, hx.2.1⟩)
    · exact (E.holomorphic i j).mono (fun _ hx => ⟨hx.1.2, hx.2.2⟩)

/-- The Levi form on a diagonal, up to a positive normalization factor. -/
noncomputable def leviDiagonal (f : (Fin d → ℂ) → ℝ) (z v : Fin d → ℂ) : ℝ :=
  iteratedFDeriv ℝ 2 f z ![v, v] +
    iteratedFDeriv ℝ 2 f z ![Complex.I • v, Complex.I • v]

def HolomorphicLineBundle.Positive (L : HolomorphicLineBundle d X) : Prop :=
  ∃ potential : X → X → ℝ,
    (∀ i j x, x ∈ L.domain i → x ∈ L.domain j →
      potential j x = potential i x - Real.log (Complex.normSq (L.transition i j x))) ∧
    ∀ i x, x ∈ L.domain i →
      let chart := chartAt (Fin d → ℂ) x
      let f := potential i ∘ chart.symm
      ContDiffAt ℝ ∞ f (chart x) ∧
        ∀ v : Fin d → ℂ, v ≠ 0 → 0 < leviDiagonal f (chart x) v

theorem main :
    ∀ (d : ℕ) (X : Type u) [TopologicalSpace X] [T2Space X]
      [SecondCountableTopology X] [ChartedSpace (Fin d → ℂ) X]
      [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X],
      ¬ IsCompact (univ : Set X) →
      ∀ (L E : HolomorphicLineBundle d X), L.Positive →
        ∃ M : ℕ, ∀ m : ℕ, M ≤ m → (L.tensorPowTensor E m).Positive := by
  sorry

end OMA.S_mo_37827
