import Mathlib
open MeasureTheory
open scoped NNReal

/-!
Poisson counting process subinterval distribution
Source: https://mathoverflow.net/questions/360554
Credit: @jaredwilder

READING CHOICES:
- Model the finite-horizon homogeneous Poisson process by K having Poisson(rate times T)
  and conditional on K, K independent uniform arrival times in the interval [0,T].
- An arrival exactly at the left endpoint does not belong to (t,t+tau];
  an arrival at the right endpoint does. Thus the count agrees with N(t+tau)-N(t).
- Window start t ranges over all real times satisfying 0 <= t and t+tau <= T.
- n is any natural number, including zero; T and tau are strictly positive.
- The answer is an exact countable Poisson mixture of finite-dimensional
  integrals of the event of an admissible window, not a claim of elementary closed form.
-/

namespace OMA.S_mo_360554

abbrev Config : Type := (k : ℕ) × (Fin k → ℝ)

noncomputable def timeLaw (T : ℝ) : Measure ℝ :=
  (ENNReal.ofReal T⁻¹) • (volume.restrict (Set.Icc 0 T))

noncomputable def sampleLaw (T : ℝ) (k : ℕ) : Measure (Fin k → ℝ) :=
  Measure.pi (fun _ : Fin k => timeLaw T)

def window (T τ : ℝ) (n k : ℕ) (x : Fin k → ℝ) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ t + τ ≤ T ∧
    (Finset.univ.filter (fun i : Fin k => t < x i ∧ x i ≤ t + τ)).card = n

def scanEvent (T τ : ℝ) (n : ℕ) : Set Config :=
  {ω | window T τ n ω.1 ω.2}

noncomputable def weight (r : ℝ≥0) (T : ℝ) (k : ℕ) : ENNReal :=
  ENNReal.ofReal (Real.exp (-(r : ℝ) * T) * ((r : ℝ) * T) ^ k / ((Nat.factorial k : ℕ) : ℝ))

noncomputable def scanMeasure (r : ℝ≥0) (T : ℝ) : Measure Config :=
  Measure.sum (fun k : ℕ => (weight r T k) •
    (sampleLaw T k).map (fun x : Fin k → ℝ => (⟨k, x⟩ : Config)))

theorem main :
    ∀ (r : ℝ≥0) (T τ : ℝ) (n : ℕ), 0 < T → 0 < τ →
    scanMeasure r T (scanEvent T τ n) =
      ∑' k : ℕ, weight r T k * sampleLaw T k {x | window T τ n k x} := by
  sorry

end OMA.S_mo_360554
