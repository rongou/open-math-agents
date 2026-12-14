import Mathlib

/-!
# Haar measure on Galois groups and the rational idèle quotient

For a Galois extension, a closed subgroup has positive probability exactly
when its fixed field has finite degree. In that case its probability is
the reciprocal of the degree. Equivalently it is open. On each finite
Galois quotient every element has probability the reciprocal of the group
order. The same statements apply to an absolute Galois group.

The rational idèle group is represented by its nonzero real and p-adic
coordinates, with integral unit coordinates at all but finitely many primes.
The proof constructs a unique rational multiplier clearing the finite
valuations and matching the real sign. Its remaining coordinates are a
real logarithm and a family of units in the p-adic integers.

We use the classical reciprocity identification of the compact quotient
with the product of local units as in the question (Milne, Class Field
Theory, chapter V, section 5). In these coordinates the kernel measure
counts the diagonal rationals and takes Lebesgue measure in the real
logarithm. Conditional integration along this kernel leaves the compact
Haar probability. The direct pushforward of the full idèle measure has
infinite total mass. A unit-mass window recovers the quotient probability,
as does the pushforward of Galois Haar probability. Multiplying kernel
Haar by c divides quotient Haar by c at fixed total measure.

Source: https://mathoverflow.net/questions/113922/haar-measure-on-galois-groups
Reciprocity input: https://www.jmilne.org/math/CourseNotes/CFTc.pdf#page=190
-/

noncomputable section
open MeasureTheory Set TopologicalSpace
open scoped Pointwise NNReal ENNReal
namespace OMA.S_mo_113922




section
local instance ratDiscreteFibres : MeasurableSpace ℚˣ := ⊤
variable {U : Type*} [MeasurableSpace U]

abbrev KernelCoord := ℚˣ × ℝ

def kernelMeasure : Measure KernelCoord := (Measure.count : Measure ℚˣ).prod (volume : Measure ℝ)

def unitWindow : Set KernelCoord := ({1} : Set ℚˣ) ×ˢ Icc (0:ℝ) 1
end


section
local instance primeFact' (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

structure RationalIdele where
  arch : ℝ
  arch_ne : arch ≠ 0
  finite : (p : Nat.Primes) → ℚ_[p.val]
  finite_ne : ∀ p, finite p ≠ 0
  support_finite : {p : Nat.Primes | (finite p).valuation ≠ 0}.Finite
end

section
local instance pf (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

abbrev LocalUnits := (p : Nat.Primes) → ℤ_[p.val]ˣ

abbrev SplitCoord := (ℚˣ × ℝ) × LocalUnits
end


section
local instance ratDiscreteReciprocity : MeasurableSpace ℚˣ := ⊤

instance unitsMeas : MeasurableSpace LocalUnits := borel _

instance unitsBorel : BorelSpace LocalUnits := ⟨rfl⟩
end


section
local instance ratDiscreteFull : MeasurableSpace ℚˣ := ⊤
local instance primeFull (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

theorem main :
    (∀ (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      [CompactSpace G] [MeasurableSpace G] [BorelSpace G],
      ∃! μ : Measure G, μ.IsHaarMeasure ∧ IsProbabilityMeasure μ) ∧
    (∀ {k K : Type*} [Field k] [Field K] [Algebra k K] [IsGalois k K]
      [MeasurableSpace Gal(K/k)] [BorelSpace Gal(K/k)] (μ : Measure Gal(K/k))
      [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ] (H : ClosedSubgroup Gal(K/k)),
      (0 < μ (H : Set Gal(K/k)) ↔ FiniteDimensional k (IntermediateField.fixedField H.1)) ∧
      (0 < μ (H : Set Gal(K/k)) ↔ IsOpen (H : Set Gal(K/k))) ∧
      (FiniteDimensional k (IntermediateField.fixedField H.1) →
        μ (H : Set Gal(K/k)) = ((Module.finrank k (IntermediateField.fixedField H.1) : ℝ≥0∞))⁻¹) ∧
      (¬ FiniteDimensional k (IntermediateField.fixedField H.1) → μ (H : Set Gal(K/k)) = 0)) ∧
    (∀ {G D : Type*} [Group G] [Group D] [TopologicalSpace G] [TopologicalSpace D]
      [IsTopologicalGroup G] [IsTopologicalGroup D] [CompactSpace D]
      [MeasurableSpace G] [MeasurableSpace D] [BorelSpace G] [BorelSpace D]
      (μ : Measure G) (ν : Measure D) [μ.IsHaarMeasure] [ν.IsHaarMeasure]
      [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [Finite D] [DiscreteTopology D]
      (f : G →* D), Continuous f → Function.Surjective f → ∀ d : D,
        μ (f ⁻¹' {d}) = ((Nat.card D : ℝ≥0∞))⁻¹) ∧
    (∃ e : RationalIdele ≃ SplitCoord, ∀ w : SplitCoord,
      (e.symm w).arch = (w.1.1.val:ℝ) * Real.exp w.1.2 ∧
      ∀ p : Nat.Primes, (e.symm w).finite p = (w.1.1.val:ℚ_[p.val]) * (w.2 p:ℚ_[p.val])) ∧
    (∀ {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
      [BorelSpace G] (μ : Measure G) (ν : Measure LocalUnits) [μ.IsHaarMeasure] [ν.IsHaarMeasure]
      [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (f : G →* LocalUnits), Continuous f → Function.Surjective f →
      μ.map f = ν ∧ (kernelMeasure.prod ν).map Prod.snd = (∞:ℝ≥0∞) • ν ∧
      ((kernelMeasure.restrict unitWindow).prod ν).map Prod.snd = ν ∧
      (∀ η : Measure LocalUnits, SFinite η → kernelMeasure.prod ν = kernelMeasure.prod η → ν = η) ∧
      (∀ c : ℝ≥0, c ≠ 0 → (c • kernelMeasure).prod (c⁻¹ • ν) = kernelMeasure.prod ν)) := by
  sorry
end

end OMA.S_mo_113922
