import Mathlib

/-!
# Square-integrable representations are c-tempered

David Kazhdan and Alexander Yom Din, *On tempered representations*,
Proposition 2.6 and Definition 2.1.
https://arxiv.org/abs/2111.11970

The mass of a set is its integral against a squared matrix coefficient.
The two c-temperedness conditions are expressed as bounded normalized masses
and eventual uniform bounds on normalized masses of the two-sided symmetric
differences. The argument applies whenever every matrix coefficient is square
integrable, as is the case in the paper for a square-integrable irreducible representation.
-/

open Set Filter MeasureTheory
open scoped ENNReal symmDiff

namespace OMA.S_arxiv_2111_11970

variable {G V : Type*} [Group G] [MeasurableSpace G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

noncomputable def density (π : G →* (V ≃ₗᵢ[ℂ] V)) (v w : V) (g : G) : ℝ≥0∞ :=
  ENNReal.ofReal (‖inner ℂ (π g v) w‖ ^ 2)

noncomputable def mass (μ : Measure G) (π : G →* (V ≃ₗᵢ[ℂ] V)) (v w : V) : Measure G :=
  μ.withDensity (density π v w)

def shifted (S : Set G) (a b : G) : Set G :=
  {g | b * g * a⁻¹ ∈ S}

theorem main : ∀ {G V : Type*}
    [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] [Nontrivial V]
    (μ : Measure G) [μ.IsHaarMeasure] (π : G →* (V ≃ₗᵢ[ℂ] V))
    (hcont : ∀ v : V, Continuous fun g => π g v)
    (hsq : ∀ v w, mass μ π v w univ ≠ ∞)
    (F : ℕ → Set G) (hopen : ∀ n, IsOpen (F n))
    (hcompact : ∀ n, IsCompact (closure (F n)))
    (hmono : Monotone F) (hone : (1 : G) ∈ F 0) (hcover : ⋃ n, F n = univ),
    ∃ v₀ : V, ‖v₀‖ = 1 ∧
      (∀ v w, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ n,
        mass μ π v w (F n) / mass μ π v₀ v₀ (F n) ≤ C) ∧
      (∀ v w (K : Set G), IsCompact K → ∀ ε : ℝ≥0∞, 0 < ε →
        ∀ᶠ n in atTop, ∀ a ∈ K, ∀ b ∈ K,
          mass μ π v w (F n ∆ shifted (F n) a b) / mass μ π v₀ v₀ (F n) ≤ ε) := by
  sorry

end OMA.S_arxiv_2111_11970
