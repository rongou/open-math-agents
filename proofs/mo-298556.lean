import OMAStatements.S_mo_298556
import Mathlib

open MeasureTheory ProbabilityTheory

namespace LabA

/-- The conditional Jensen gap at step `i`. -/
noncomputable def gap {Ω : Type} {m : MeasurableSpace Ω} (μ : Measure Ω)
    (ℱ : Filtration ℕ m) (X : ℕ → Ω → ℝ) (i : ℕ) : Ω → ℝ :=
  μ[(fun ω => |X (i + 1) ω|) | ℱ i] - |μ[X (i + 1) | ℱ i]|

/-- The accumulated gaps. -/
noncomputable def acc {Ω : Type} {m : MeasurableSpace Ω} (μ : Measure Ω)
    (ℱ : Filtration ℕ m) (X : ℕ → Ω → ℝ) (n : ℕ) : Ω → ℝ :=
  ∑ i ∈ Finset.range n, gap μ ℱ X i

theorem gap_sm {Ω : Type} {m : MeasurableSpace Ω} (μ : Measure Ω)
    (ℱ : Filtration ℕ m) (X : ℕ → Ω → ℝ) (i : ℕ) :
    StronglyMeasurable[ℱ i] (gap μ ℱ X i) := by
  have h : StronglyMeasurable[ℱ i] (μ[X (i + 1) | ℱ i]) := stronglyMeasurable_condExp
  have h2 : StronglyMeasurable[ℱ i] (μ[(fun ω => |X (i + 1) ω|) | ℱ i]) :=
    stronglyMeasurable_condExp
  have h3 : StronglyMeasurable[ℱ i] (fun ω => ‖(μ[X (i + 1) | ℱ i]) ω‖) := h.norm
  exact h2.sub h3

theorem gap_int {Ω : Type} {m : MeasurableSpace Ω} (μ : Measure Ω)
    (ℱ : Filtration ℕ m) (X : ℕ → Ω → ℝ) (i : ℕ) :
    Integrable (gap μ ℱ X i) μ := by
  have h : Integrable (μ[X (i + 1) | ℱ i]) μ := integrable_condExp
  have h2 : Integrable (μ[(fun ω => |X (i + 1) ω|) | ℱ i]) μ := integrable_condExp
  exact h2.sub h.abs

theorem acc_sm {Ω : Type} {m : MeasurableSpace Ω} (μ : Measure Ω)
    (ℱ : Filtration ℕ m) (X : ℕ → Ω → ℝ) (n k : ℕ) (hnk : n ≤ k + 1) :
    StronglyMeasurable[ℱ k] (acc μ ℱ X n) := by
  unfold acc
  refine Finset.stronglyMeasurable_sum _ (fun i hi => ?_)
  have hi' : i ≤ k := by
    have := Finset.mem_range.1 hi
    omega
  exact (gap_sm μ ℱ X i).mono (ℱ.mono hi')

theorem acc_int {Ω : Type} {m : MeasurableSpace Ω} (μ : Measure Ω)
    (ℱ : Filtration ℕ m) (X : ℕ → Ω → ℝ) (n : ℕ) :
    Integrable (acc μ ℱ X n) μ := by
  unfold acc
  exact integrable_finsetSum' _ (fun i _ => gap_int μ ℱ X i)

theorem acc_succ {Ω : Type} {m : MeasurableSpace Ω} (μ : Measure Ω)
    (ℱ : Filtration ℕ m) (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    acc μ ℱ X (n + 1) ω = acc μ ℱ X n ω + gap μ ℱ X n ω := by
  unfold acc
  rw [Finset.sum_range_succ, Pi.add_apply]

theorem gap_apply {Ω : Type} {m : MeasurableSpace Ω} (μ : Measure Ω)
    (ℱ : Filtration ℕ m) (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    gap μ ℱ X n ω =
      (μ[(fun ω => |X (n + 1) ω|) | ℱ n]) ω - |(μ[X (n + 1) | ℱ n]) ω| := rfl

theorem result : type_of% @OMA.S_mo_298556.main := by
  intro Ω m μ _ ℱ X hadp hint hle
  intro A
  show Supermartingale (fun n => (fun ω => |X n ω|) - acc μ ℱ X n) ℱ μ ∧
    (∀ᵐ ω ∂μ, Monotone (fun n => acc μ ℱ X n ω)) ∧
    Martingale (martingalePart X ℱ μ) ℱ μ
  refine ⟨?_, ?_, martingale_martingalePart hadp hint⟩
  · refine supermartingale_nat ?_ ?_ ?_
    · intro n
      have h : StronglyMeasurable[ℱ n] (X n) := hadp n
      have habs : StronglyMeasurable[ℱ n] (fun ω => ‖X n ω‖) := h.norm
      exact habs.sub (acc_sm μ ℱ X n n (Nat.le_succ n))
    · intro n
      exact (hint n).abs.sub (acc_int μ ℱ X n)
    · intro n
      have hA : μ[acc μ ℱ X (n + 1) | ℱ n] = acc μ ℱ X (n + 1) :=
        condExp_of_stronglyMeasurable (ℱ.le n) (acc_sm μ ℱ X (n + 1) n le_rfl)
          (acc_int μ ℱ X (n + 1))
      have hsub := condExp_sub (hint (n + 1)).abs (acc_int μ ℱ X (n + 1)) (ℱ n)
      filter_upwards [hsub, hle n] with ω h1 h2
      have h2' : |(μ[X (n + 1) | ℱ n]) ω| ≤ |X n ω| := h2
      show (μ[(fun ω => |X (n + 1) ω|) - acc μ ℱ X (n + 1) | ℱ n]) ω ≤
        |X n ω| - acc μ ℱ X n ω
      rw [h1, Pi.sub_apply, hA, acc_succ, gap_apply]
      linarith
  · have hj : ∀ i : ℕ, ∀ᵐ ω ∂μ,
        |(μ[X (i + 1) | ℱ i]) ω| ≤ (μ[(fun ω => |X (i + 1) ω|) | ℱ i]) ω :=
      fun i => abs_condExp_ae_le_condExp_abs (X (i + 1))
    have hj' : ∀ᵐ ω ∂μ, ∀ i : ℕ,
        |(μ[X (i + 1) | ℱ i]) ω| ≤ (μ[(fun ω => |X (i + 1) ω|) | ℱ i]) ω := ae_all_iff.2 hj
    filter_upwards [hj'] with ω hω
    refine monotone_nat_of_le_succ (fun n => ?_)
    show acc μ ℱ X n ω ≤ acc μ ℱ X (n + 1) ω
    have h' : |(μ[X (n + 1) | ℱ n]) ω| ≤ (μ[(fun ω => |X (n + 1) ω|) | ℱ n]) ω := hω n
    rw [acc_succ, gap_apply]
    linarith

end LabA

theorem OMA.solution : type_of% @OMA.S_mo_298556.main := LabA.result
