import Mathlib

/-!
# Coverage of the Learned-Miller–Thomas bound

Source: https://arxiv.org/html/1905.06208, Conjecture 1.

The sample and the auxiliary uniform sample both use finite product
measures. The quantile is taken from the auxiliary uniform law with the
observed sample held fixed. At α = 1 the coverage requirement is trivial.
-/

namespace OMA.S_arxiv_1905_06208

open MeasureTheory
open scoped BigOperators

noncomputable def ordered (n : ℕ) (x : Fin n → ℝ) : List ℝ := by
  classical
  exact (List.ofFn x).mergeSort (· ≤ ·)

noncomputable def inducedMean (n : ℕ) (x u : Fin n → ℝ) : ℝ :=
  let z := ordered n x
  let v := ordered n u
  1 - ∑ i : Fin n, v[i.val]?.getD 0 * (z[i.val + 1]?.getD 1 - z[i.val]?.getD 0)

noncomputable def uniformLaw : Measure ℝ :=
  volume.restrict (Set.Icc 0 1)

noncomputable def upperBound (n : ℕ) (α : ℝ) (x : Fin n → ℝ) : ℝ :=
  sInf {y : ℝ | ENNReal.ofReal (1 - α) ≤
    (Measure.pi (fun _ : Fin n => uniformLaw)) {u | inducedMean n x u ≤ y}}

theorem main :
    ∀ (n : ℕ), 0 < n → ∀ ν : Measure ℝ,
      IsProbabilityMeasure ν → (∀ᵐ x ∂ν, x ∈ Set.Icc (0 : ℝ) 1) →
      ∀ α ∈ Set.Icc (0 : ℝ) 1,
        ENNReal.ofReal (1 - α) ≤
          (Measure.pi (fun _ : Fin n => ν))
            {x | (∫ t, t ∂ν) ≤ upperBound n α x} := by
  sorry

end OMA.S_arxiv_1905_06208
