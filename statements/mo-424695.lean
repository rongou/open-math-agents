import Mathlib

namespace OMA.S_mo_424695

open Filter MeasureTheory Set Topology

def UnitDisk : Set ℂ := Metric.ball 0 1

abbrev DiskFunction := UnitDisk → ℂ

noncomputable def extendByZero (f : DiskFunction) (z : ℂ) : ℂ := by
  classical
  exact if hz : z ∈ UnitDisk then f ⟨z, hz⟩ else 0

noncomputable def radialMean (p : ℝ) (f : DiskFunction) (r : ℝ) : ℝ :=
  Real.circleAverage (fun z => ‖extendByZero f z‖ ^ p) 0 r

def Hardy (p : ℝ) : Set DiskFunction :=
  {f | AnalyticOnNhd ℂ (extendByZero f) UnitDisk ∧
    ∃ C : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1, radialMean p f r ≤ C}

def HardyClosed (p : ℝ) (M : Submodule ℂ DiskFunction) : Prop :=
  ∀ f ∈ Hardy p,
    (∀ ε : ℝ, 0 < ε → ∃ g ∈ M, ∀ r ∈ Ioo (0 : ℝ) 1,
      radialMean p (f - g) r < ε) →
    f ∈ M

def shift (f : DiskFunction) : DiskFunction := fun z => (z : ℂ) * f z

def IsInner (φ : DiskFunction) : Prop :=
  AnalyticOnNhd ℂ (extendByZero φ) UnitDisk ∧
    (∃ C : ℝ, ∀ z : UnitDisk, ‖φ z‖ ≤ C) ∧
    ∀ᵐ θ ∂(volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))),
      ∃ w : ℂ, ‖w‖ = 1 ∧
        Tendsto (fun r : ℝ => extendByZero φ (circleMap 0 r θ))
          (𝓝[<] (1 : ℝ)) (𝓝 w)

/--
MathOverflow question by an_ordinary_mathematician.
https://mathoverflow.net/questions/424695

Does there exist an exponent p and a nonzero closed complex subspace of the disk
Hardy space H^p that is invariant under multiplication by z but cannot be written
as the space of all products of one inner function with functions of H^p?

The sentence about H^p with p ≠ 1, 2 gives the exclusions. The finite positive
range comes from Christian Remling's comment and Garnett's Exercise 18(a), which
the asker confirms. The opening sentence invokes Beurling's characterization of
invariant subspaces. Its conventional nonzero restriction is explicit in
Garnett's Theorem 7.1, so the zero subspace is excluded here as well.
https://mathoverflow.net/questions/424695#comment1091736_424695

The opening formula for the shift uses the analytic Hardy spaces on the open
unit disk. Functions are defined on the disk, and extension by zero provides
inputs to Mathlib's analytic and circular mean definitions. The uniform bound
on circular p-means defines membership. Closedness uses arbitrarily small
uniform circular p-means of differences within H^p. This gives the usual Hardy
topology for every positive p, including the quasi-norm range. The opening
sentence's inner functions are bounded analytic functions with radial limits of
modulus one at almost every boundary angle, measured by Lebesgue measure.

Not stated here: the general literature inquiry and the background cases p = 1
and p = 2. The last sentence asks the specific existence question.

Controls. At 512 equally spaced angles for each of the radii 0.2, 0.6, 0.9
and 0.999 and exponents p = 1/2 and p = 3, the sampled means of 1, z and z²
agreed with r^(kp) for degrees k = 0, 1 and 2 to within 10⁻¹². The sampled
means of the difference z² − z were positive. At radius 0.999 the sampled
moduli of z were within 0.001001 of one and those of 2z exceeded 1.99.
The constant inner multiplier 1 gives H^p, and the excluded zero subspace
cannot be the image of an inner multiplier since 1 belongs to H^p.
-/
theorem main :
    ∃ p : ℝ, 0 < p ∧ p ≠ 1 ∧ p ≠ 2 ∧
      ∃ M : Submodule ℂ DiskFunction,
        M ≠ ⊥ ∧ (M : Set DiskFunction) ⊆ Hardy p ∧ HardyClosed p M ∧
        (∀ f ∈ M, shift f ∈ M) ∧
        ¬ ∃ φ : DiskFunction, IsInner φ ∧
          (M : Set DiskFunction) = (fun f : DiskFunction => φ * f) '' Hardy p := by
  sorry

end OMA.S_mo_424695

