import OMAStatements.S_mo_22689

open OMA.S_mo_22689 MeasureTheory Filter Set

namespace DPPSelection

private theorem envelope_bdd {X : Type*} (g : ℕ → X → ℝ) (B : ℝ)
    (hg : ∀ n x, g n x ∈ Set.Icc (-B) B) :
    ∀ x, BddBelow (Set.range fun n => g n x) :=
  fun x => ⟨-B, by rintro _ ⟨n, rfl⟩; exact (hg n x).1⟩

private theorem measurable_envelope {X : Type*} [MeasurableSpace X]
    (g : ℕ → X → ℝ) (hMeas : ∀ n, Measurable (g n))
    (hBdd : ∀ x, BddBelow (Set.range fun n => g n x)) :
    Measurable (envelope g) := by
  apply measurable_of_Iio
  intro b
  have hEq : (envelope g) ⁻¹' Set.Iio b = ⋃ n : ℕ, (g n) ⁻¹' Set.Iio b := by
    ext x
    constructor
    · intro hx
      change sInf (Set.range fun n => g n x) < b at hx
      obtain ⟨v, ⟨n, rfl⟩, hv⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hx
      exact mem_iUnion.mpr ⟨n, hv⟩
    · intro h
      obtain ⟨n, hn⟩ := mem_iUnion.mp h
      exact (csInf_le (hBdd x) (Set.mem_range_self n)).trans_lt hn
  rw [hEq]
  exact MeasurableSet.iUnion fun n => (hMeas n) measurableSet_Iio

private theorem countable_selector {X : Type*} [MeasurableSpace X]
    (g : ℕ → X → ℝ) (hMeas : ∀ n, Measurable (g n))
    (hBdd : ∀ x, BddBelow (Set.range fun n => g n x))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ s : X → ℕ, Measurable s ∧ ∀ x, g (s x) x < envelope g x + ε := by
  classical
  have hExists (x : X) : ∃ n, g n x < envelope g x + ε := by
    have hlt : sInf (Set.range fun n => g n x) < envelope g x + ε := by
      change envelope g x < envelope g x + ε
      linarith
    obtain ⟨v, ⟨n, rfl⟩, hv⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hlt
    exact ⟨n, hv⟩
  let s := fun x => Nat.find (hExists x)
  refine ⟨s, ?_, fun x => Nat.find_spec (hExists x)⟩
  apply measurable_to_countable'
  intro k
  have hEnv := measurable_envelope g hMeas hBdd
  have hm (j : ℕ) : MeasurableSet {x | g j x < envelope g x + ε} :=
    measurableSet_lt (hMeas j) (hEnv.add_const _)
  have hEq : s ⁻¹' {k} =
      {x | g k x < envelope g x + ε} ∩
      ⋂ j : ℕ, {x | j < k → ¬ g j x < envelope g x + ε} := by
    ext x
    simp [s, Nat.find_eq_iff]
  rw [hEq]
  apply (hm k).inter
  apply MeasurableSet.iInter
  intro j
  by_cases hj : j < k
  · have hComp : {x : X | j < k → ¬ g j x < envelope g x + ε} =
        {x : X | g j x < envelope g x + ε}ᶜ := by
      ext x
      simp [hj]
    rw [hComp]
    exact (hm j).compl
  · simp [hj]

private theorem measurable_selected {X : Type*} [MeasurableSpace X]
    (g : ℕ → X → ℝ) (hMeas : ∀ n, Measurable (g n))
    (s : X → ℕ) (hs : Measurable s) :
    Measurable (fun x => g (s x) x) := by
  intro A hA
  have hEq : (fun x => g (s x) x) ⁻¹' A =
      ⋃ n : ℕ, (s ⁻¹' {n}) ∩ ((g n) ⁻¹' A) := by
    ext x
    simp [Set.mem_iUnion]
  rw [hEq]
  exact MeasurableSet.iUnion fun n => (hs (.singleton n)).inter (hMeas n hA)

theorem integral_envelope {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (g : ℕ → X → ℝ) (B : ℝ)
    (hMeas : ∀ n, Measurable (g n)) (hYes : ∀ n x, g n x ∈ Set.Icc (-B) B) :
    (∫ x, envelope g x ∂μ) =
      sInf {z | ∃ s : X → ℕ, Measurable s ∧ z = ∫ x, g (s x) x ∂μ} := by
  let A : Set ℝ := {z | ∃ s : X → ℕ, Measurable s ∧ z = ∫ x, g (s x) x ∂μ}
  let v := ∫ x, envelope g x ∂μ
  have hA : A.Nonempty := ⟨∫ x, g 0 x ∂μ, fun _ => 0, measurable_const, rfl⟩
  have hBdd := envelope_bdd g B hYes
  have hVE (x : X) : envelope g x ∈ Set.Icc (-B) B := by
    refine ⟨le_csInf (Set.range_nonempty _) ?_, ?_⟩
    · intro _ h
      obtain ⟨n, rfl⟩ := h
      exact (hYes n x).1
    · exact (csInf_le (hBdd x) (Set.mem_range_self 0)).trans (hYes 0 x).2
  have hvI : Integrable (envelope g) μ :=
    Integrable.of_mem_Icc _ _ (measurable_envelope g hMeas hBdd).aemeasurable
      (Eventually.of_forall hVE)
  have hI (s : X → ℕ) (hs : Measurable s) : Integrable (fun x => g (s x) x) μ :=
    Integrable.of_mem_Icc _ _ (measurable_selected g hMeas s hs).aemeasurable
      (Eventually.of_forall fun x => hYes (s x) x)
  have hLower : ∀ z ∈ A, v ≤ z := by
    rintro z ⟨s, hs, rfl⟩
    exact integral_mono hvI (hI s hs) (fun x => csInf_le (hBdd x) (Set.mem_range_self (s x)))
  refine le_antisymm (le_csInf hA hLower) ?_
  change sInf A ≤ v
  by_contra! hgt
  let ε := (sInf A - v) / 2
  have hε : ε > 0 := by dsimp [ε]; linarith
  obtain ⟨s, hs, hOpt⟩ := countable_selector g hMeas hBdd ε hε
  have hFinal : sInf A ≤ ∫ x, g (s x) x ∂μ :=
    csInf_le ⟨v, hLower⟩ ⟨s, hs, rfl⟩
  have hUpper : (∫ x, g (s x) x ∂μ) ≤ v + ε := by
    have H := integral_mono (hI s hs) (hvI.add (integrable_const ε))
      (fun x => (hOpt x).le)
    change (∫ x, g (s x) x ∂μ) ≤ ∫ x, envelope g x + ε ∂μ at H
    rw [integral_add hvI (integrable_const ε)] at H
    simpa [v] using H
  dsimp [ε] at hUpper
  linarith

theorem failure_without_pasting :
    (∀ a : Bool, (mismatch a false + mismatch a true) / 2 = 1 / 2) ∧
      (mismatch false false + mismatch true true) / 2 = 0 := by
  constructor
  · intro a
    cases a <;> norm_num [mismatch]
  · norm_num [mismatch]

theorem failure_without_state_sufficiency :
    observed false 1 = observed true 1 ∧
      ¬ ∃ continuation : ℝ × ℝ → ℝ, ∀ bit : Bool,
        continuation (observed bit 1) = (observed bit (stopTime bit)).2 := by
  have hsame : observed false 1 = observed true 1 := by norm_num [observed]
  refine ⟨hsame, ?_⟩
  rintro ⟨continuation, h⟩
  have h0 := h false
  have h1 := h true
  rw [hsame] at h0
  simp [observed, stopTime] at h0 h1
  linarith

end DPPSelection

theorem OMA.solution : type_of% @OMA.S_mo_22689.main := by
  refine ⟨?_, DPPSelection.failure_without_pasting,
    DPPSelection.failure_without_state_sufficiency⟩
  intro X _ μ _ g B hMeas hBdd
  exact DPPSelection.integral_envelope μ g B hMeas hBdd
