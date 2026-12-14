import Mathlib

namespace OMA.S_mo_141729

open Bundle TopologicalSpace
open scoped Manifold ContDiff

universe u v

section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]

abbrev OneForm (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] :=
  (x : M) → TangentSpace I x →L[ℝ] ℝ

/-- The exterior derivative of a one-form, evaluated using a chart at the point. -/
noncomputable def exteriorDerivative (I : ModelWithCorners ℝ E H)
    (α : OneForm I M) (x : M) (v w : TangentSpace I x) : ℝ :=
  let c := extChartAt I x
  let localForm : E → E →L[ℝ] ℝ := fun a =>
    (α (c.symm a)).comp
      ((mfderiv 𝓘(ℝ, E) I c.symm a).comp (NormedSpace.fromTangentSpace a).symm.toContinuousLinearMap)
  let d := fderiv ℝ localForm (c x)
  let dc := NormedSpace.fromTangentSpace (c x) ∘ mfderiv I 𝓘(ℝ, E) c x
  d (dc v) (dc w) - d (dc w) (dc v)

/-- The two-form d(e^t α) on the product with the real line. -/
noncomputable def symplectizationForm (I : ModelWithCorners ℝ E H)
    (α : OneForm I M) (p : ℝ × M) (v w : ℝ × E) : ℝ :=
  Real.exp p.1 *
    (v.1 * α p.2 w.2 - w.1 * α p.2 v.2 + exteriorDerivative I α p.2 v.2 w.2)

/-- A smooth contact form has nondegenerate d(e^t α), equivalently at t = 0. -/
def IsContactForm (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] (α : OneForm I M) : Prop :=
  ContMDiff I.tangent 𝓘(ℝ) ∞ (fun v : TangentBundle I M => α v.1 v.2) ∧
  ∀ (x : M) (v : ℝ × E), (∀ w, symplectizationForm I α (0, x) v w = 0) → v = 0

end

def cylinder {M : Type*} [TopologicalSpace M] (U : Opens M) : Opens (ℝ × M) :=
  ⟨Prod.snd ⁻¹' (U : Set M), U.isOpen.preimage continuous_snd⟩

abbrev Eucl (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable abbrev model (n : ℕ) := 𝓘(ℝ, Eucl n)

abbrev Cotangent (n : ℕ) (K : Type u) [TopologicalSpace K] [ChartedSpace (Eucl n) K] :=
  TotalSpace (Eucl n →L[ℝ] ℝ)
    (fun x : K => TangentSpace (model n) x →L[ℝ] Bundle.Trivial K ℝ x)

abbrev Jet (n : ℕ) (K : Type u) [TopologicalSpace K] [ChartedSpace (Eucl n) K] :=
  ℝ × Cotangent n K

noncomputable abbrev jetModel (n : ℕ) :=
  𝓘(ℝ).prod ((model n).prod 𝓘(ℝ, Eucl n →L[ℝ] ℝ))

section

variable {n : ℕ} {K : Type u} [TopologicalSpace K] [ChartedSpace (Eucl n) K]
  {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Eucl (2 * n + 1)) Y]

noncomputable def zeroJet (x : K) : Jet n K :=
  (0, TotalSpace.mk' (Eucl n →L[ℝ] ℝ) x 0)

noncomputable def jetBase (j : Jet n K) : K := j.2.proj

section

variable [IsManifold (model n) ∞ K]

/-- The canonical contact form dz minus the tautological cotangent one-form. -/
noncomputable def jetForm : OneForm (jetModel n) (Jet n K) := fun j =>
  let dz := (NormedSpace.fromTangentSpace j.1).toContinuousLinearMap.comp
    (mfderiv (jetModel n) 𝓘(ℝ) Prod.fst j)
  let covector : TangentSpace (model n) (jetBase j) →L[ℝ] ℝ := j.2.2
  dz - covector.comp (mfderiv (jetModel n) (model n) jetBase j)

/-- An ordinary Weinstein chart on the cylinder over the embedding i. -/
structure WeinsteinChart (lambdaY : OneForm (model (2 * n + 1)) Y) (i : K → Y)
    (U : Opens (ℝ × Jet n K)) (V : Opens (ℝ × Y)) where
  map : Diffeomorph (𝓘(ℝ).prod (jetModel n)) (𝓘(ℝ).prod (model (2 * n + 1))) U V ∞
  memSource : ∀ (t : ℝ) (x : K), (t, zeroJet x) ∈ U
  onZeroSection : ∀ (t : ℝ) (x : K), (map ⟨(t, zeroJet x), memSource t x⟩).val = (t, i x)
  preservesForm : ∀ p : U,
    let D := mfderiv (𝓘(ℝ).prod (jetModel n)) (𝓘(ℝ).prod (model (2 * n + 1)))
      (fun q : U => (map q).val) p
    let Dinc := mfderiv (𝓘(ℝ).prod (jetModel n)) (𝓘(ℝ).prod (jetModel n))
      (fun q : U => q.val) p
    ∀ v w, symplectizationForm (model (2 * n + 1)) lambdaY (map p).val (D v) (D w) =
      symplectizationForm (jetModel n) jetForm p.val (Dinc v) (Dinc w)

end

/--
Chris Gerig, https://mathoverflow.net/questions/141729

For a Legendrian embedding K in a contact manifold (Y, λ), can a Lagrangian chart
of the cylinder over K be chosen to project to a Legendrian chart of K?
The hypothesis hWeinstein is the ordinary Weinstein theorem on that cylinder,
as in the question about getting the Legendrian neighborhood directly from
the Lagrangian neighborhood theorem. It supplies a symplectic chart on open
neighborhoods of the whole cylinder with its prescribed map on the zero section.

The symplectization sentence specifies d(e^t λ). The cotangent model for the
ordinary chart is written as ℝ × J¹K with d(e^t (dz − p dq)). In cotangent
coordinates (t, q, a, b), the identification has a = e^t z and b = e^t p
and uses minus the exterior derivative of the tautological one-form.
The last sentence about the translation action is expressed by a chart on
product neighborhoods with first coordinate t + g(j) and second coordinate ψ(j).
The desired Legendrian neighborhood uses the standard cooriented contact
condition ψ*λ = e^(−g) (dz − p dq). The manifolds are smooth, Hausdorff,
second-countable and without boundary, with dim Y = 2 dim K + 1 as in the
question’s contact and Legendrian setup.

Numerical controls in jet dimensions one and three compared the pullback of
minus the derivative of the tautological form with d(e^t (dz − p dq))
on coordinate basis pairs, at zero and off the zero section. They also
checked that translation in t scales both cotangent components by e^s
for a translation by s.
-/
theorem main : ∀ [T2Space K] [SecondCountableTopology K] [IsManifold (model n) ∞ K]
    [T2Space Y] [SecondCountableTopology Y] [IsManifold (model (2 * n + 1)) ∞ Y]
    (lambdaY : OneForm (model (2 * n + 1)) Y) (hContact : IsContactForm (model (2 * n + 1)) lambdaY)
    (i : K → Y) (hi : Manifold.IsSmoothEmbedding (model n) (model (2 * n + 1)) ∞ i)
    (hLegendrian : ∀ x v, lambdaY (i x) (mfderiv (model n) (model (2 * n + 1)) i x v) = 0)
    (hWeinstein : ∃ U V, Nonempty (WeinsteinChart lambdaY i U V)),
    ∃ (U : Opens (Jet n K)) (V : Opens Y)
      (ψ : Diffeomorph (jetModel n) (model (2 * n + 1)) U V ∞) (g : U → ℝ)
      (F : WeinsteinChart lambdaY i (cylinder U) (cylinder V)),
      ContMDiff (jetModel n) 𝓘(ℝ) ∞ g ∧
      (∀ x : K, ∃ hx : zeroJet x ∈ U, (ψ ⟨zeroJet x, hx⟩).val = i x) ∧
      (∀ (t : ℝ) (j : U), (F.map ⟨(t, j.val), j.property⟩).val = (t + g j, (ψ j).val)) ∧
      (∀ (j : U) v,
        let D := mfderiv (jetModel n) (model (2 * n + 1)) (fun k : U => (ψ k).val) j
        let Dinc := mfderiv (jetModel n) (jetModel n) (fun k : U => k.val) j
        lambdaY (ψ j).val (D v) = Real.exp (-g j) * jetForm j.val (Dinc v)) := by
  sorry

end

end OMA.S_mo_141729
