import OMAStatements.S_mo_422596
import Mathlib
-- Credit: @pankajarm

namespace OMA.X200w1B

open Filter MeasureTheory OMA.S_mo_422596

theorem words_single (n : ℕ) :
    words {fun _ => (0 : Fin 2)} n = {fun _ => 0} := by
  ext w
  simp only [words, Set.mem_singleton_iff, exists_eq_left, Set.mem_ofPred_eq]
  constructor
  · intro h; funext i; exact (h i).symm
  · intro h i; rw [h]

theorem wc_single (n : ℕ) : wordComplexity {fun _ => (0 : Fin 2)} n = 1 := by
  unfold wordComplexity
  rw [Finset.card_eq_one]
  refine ⟨fun _ => 0, ?_⟩
  ext w
  rw [Set.Finite.mem_toFinset, words_single]
  simp

theorem sol : type_of% @OMA.S_mo_422596.main := by
  letI tF : TopologicalSpace (Fin 2) := ⊥
  letI mS : MeasurableSpace (ℤ → Fin 2) := borel (ℤ → Fin 2)
  haveI : DiscreteTopology (Fin 2) := ⟨rfl⟩
  haveI : BorelSpace (ℤ → Fin 2) := ⟨rfl⟩
  have hsh : Continuous shift := continuous_pi fun k => continuous_apply (k + 1)
  have hshm : Measurable shift := hsh.measurable
  have hfix : shift (fun _ => (0 : Fin 2)) = fun _ => 0 := rfl
  have hfixn : ∀ n : ℕ, shift^[n] (fun _ => (0 : Fin 2)) = fun _ => 0 := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl
  haveI : MeasurableSingletonClass (ℤ → Fin 2) :=
    ⟨fun x => (isClosed_singleton (x := x)).measurableSet⟩
  show ∃ X : Set (ℤ → Fin 2),
      (X.Nonempty ∧ IsClosed X ∧ shift '' X = X) ∧
      (∀ Y : Set (ℤ → Fin 2), Y ⊆ X → Y.Nonempty → IsClosed Y → shift '' Y ⊆ Y → Y = X) ∧
      Tendsto (fun n : ℕ => Real.log (wordComplexity X n : ℝ) / (n : ℝ)) atTop (nhds 0) ∧
      ∃ μ : Measure (ℤ → Fin 2),
        IsProbabilityMeasure μ ∧
        μ Xᶜ = 0 ∧
        MeasurePreserving shift μ μ ∧
        ∀ A B : Set (ℤ → Fin 2), MeasurableSet A → MeasurableSet B →
          Tendsto (fun n : ℕ => μ (A ∩ (shift^[n] ⁻¹' B))) atTop (nhds (μ A * μ B))
  refine ⟨{fun _ => 0}, ⟨Set.singleton_nonempty _, isClosed_singleton, ?_⟩, ?_, ?_,
    Measure.dirac (fun _ => 0), inferInstance, ?_, ⟨hshm, ?_⟩, ?_⟩
  · rw [Set.image_singleton, hfix]
  · intro Y hY hne _ _
    exact (Set.Nonempty.subset_singleton_iff hne).1 hY
  · simp only [wc_single, Nat.cast_one, Real.log_one, zero_div]
    exact tendsto_const_nhds
  · rw [Measure.dirac_apply]; simp
  · rw [Measure.map_dirac' hshm, hfix]
  · intro A B _ _
    have : (fun n : ℕ => Measure.dirac (fun _ => (0 : Fin 2)) (A ∩ (shift^[n] ⁻¹' B))) =
        fun _ => Measure.dirac (fun _ => (0 : Fin 2)) A * Measure.dirac (fun _ => (0 : Fin 2)) B := by
      funext n
      rw [Measure.dirac_apply, Measure.dirac_apply, Measure.dirac_apply]
      by_cases hA : (fun _ => (0 : Fin 2)) ∈ A <;> by_cases hB : (fun _ => (0 : Fin 2)) ∈ B <;>
        simp [Set.indicator, hA, hB, hfixn n]
    rw [this]
    exact tendsto_const_nhds

end OMA.X200w1B

theorem OMA.solution : type_of% @OMA.S_mo_422596.main := OMA.X200w1B.sol
