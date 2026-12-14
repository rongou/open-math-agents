import Mathlib

/-!
# Affine-special-linear invariant point processes

Mikołaj Frączyk and Simon Machado,
*ASL_n(Z) invariant random subsets of Z^n*,
https://arxiv.org/abs/2605.16921, Conjecture 1.5.

Use the counting-event sigma algebra for simple locally finite point
configurations. The law of the two processes in a coupling must be invariant
under the diagonal affine-special-linear action.
-/

namespace OMA.S_arxiv_2605_16921

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

abbrev Point (d : ℕ) := Fin d → ℝ

structure Configuration (d : ℕ) where
  points : Set (Point d)

noncomputable def Configuration.count {d : ℕ} (B : Set (Point d))
    (S : Configuration d) : ℝ≥0∞ :=
  (S.points ∩ B).encard.toENNReal

noncomputable instance (d : ℕ) : MeasurableSpace (Configuration d) :=
  ⨆ B : {B : Set (Point d) // MeasurableSet B},
    MeasurableSpace.comap (Configuration.count B.val) inferInstance

def Configuration.locallyFinite {d : ℕ} (S : Configuration d) : Prop :=
  ∀ K : Set (Point d), IsCompact K → (S.points ∩ K).Finite

def Configuration.affine {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b : Point d) (S : Configuration d) : Configuration d :=
  ⟨(fun x => A.mulVec x + b) '' S.points⟩

def Invariant {d : ℕ} (μ : Measure (Configuration d)) : Prop :=
  ∀ (A : Matrix (Fin d) (Fin d) ℝ) (b : Point d), A.det = 1 →
    Measure.map (Configuration.affine A b) μ = μ

def PoissonLaw {d : ℕ} (μ : Measure (Configuration d)) : Prop :=
  ∃ η : ℝ≥0, 0 < η ∧ (∀ B : Set (Point d), MeasurableSet B →
    ∫⁻ S, S.count B ∂μ = (η : ℝ≥0∞) * volume B) ∧
    ∀ B C : Set (Point d), MeasurableSet B → MeasurableSet C → Disjoint B C →
      IndepFun (Configuration.count B) (Configuration.count C) μ

def CutProjectLaw {d : ℕ} (μ : Measure (Configuration d)) : Prop :=
  ∃ (m : ℕ) (W : Set (Point m)), IsCompact W ∧ volume W ≠ 0 ∧
    ∀ᵐ S ∂μ, ∃ (L : (Point d × Point m) ≃ₗ[ℝ] (Point d × Point m))
      (a : Point d × Point m), S.points = Prod.fst ''
        {x : Point d × Point m | x.2 ∈ W ∧
          ∃ (i : Fin d → ℤ) (j : Fin m → ℤ),
            x = L (fun k => (i k : ℝ), fun k => (j k : ℝ)) + a}

def MeetsInInvariantCoupling {d : ℕ} (μ ν : Measure (Configuration d)) : Prop :=
  ∃ γ : Measure (Configuration d × Configuration d), IsProbabilityMeasure γ ∧
    γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν ∧
    (∀ (A : Matrix (Fin d) (Fin d) ℝ) (b : Point d), A.det = 1 →
      γ.map (fun z => (z.1.affine A b, z.2.affine A b)) = γ) ∧
    ∀ᵐ z ∂γ, (z.1.points ∩ z.2.points).Nonempty

/-- The dichotomy of Conjecture 1.5 of Frączyk and Machado. -/
theorem main : ∀ (d : ℕ), 0 < d → ∀ μ : Measure (Configuration d),
    IsProbabilityMeasure μ → (∀ᵐ S ∂μ, S.locallyFinite) → Invariant μ →
    PoissonLaw μ ∨
      ∃ ν : Measure (Configuration d), IsProbabilityMeasure ν ∧
        CutProjectLaw ν ∧ Invariant ν ∧ MeetsInInvariantCoupling μ ν := by
  sorry

end OMA.S_arxiv_2605_16921
