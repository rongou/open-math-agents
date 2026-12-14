import OMAStatements.S_mo_168909

open OMA.S_mo_168909
open scoped Manifold ContDiff TensorProduct

private abbrev E₀ := Fin 0 → ℝ
private abbrev A₀ := BoundedContinuousFunction ℕ ℂ
private noncomputable abbrev I₀ := 𝓘(ℝ, E₀)

private noncomputable def spike (n : ℕ) : A₀ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun m => if m = n then 1 else 0, continuous_of_discreteTopology⟩ 1 (by
      intro x y
      change dist (if x = n then (1 : ℂ) else 0) (if y = n then 1 else 0) ≤ 1
      by_cases hx : x = n <;> by_cases hy : y = n <;> simp [hx, hy])

private lemma spike_apply (n m : ℕ) :
    spike n m = if m = n then 1 else 0 := rfl

private lemma independent_spike : LinearIndependent ℝ spike := by
  classical
  rw [linearIndependent_iff']
  intro s g h i hi
  let ev : A₀ →+ ℂ :=
    { toFun := fun a => a i
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have he := congrArg ev h
  rw [map_sum, map_zero, Finset.sum_eq_single i] at he
  · change g i • spike i i = (0 : ℂ) at he
    simpa [spike_apply, Complex.real_smul] using he
  · intro j hj hji
    change g j • spike j i = (0 : ℂ)
    simp [spike_apply, Ne.symm hji]
  · exact fun hn => False.elim (hn hi)

private lemma tensor_values [ChartedSpace E₀ ℕ]
    (t : C^∞⟮I₀, ℕ; 𝓘(ℝ), ℝ⟯ ⊗[ℝ] A₀) :
    ∃ s : Finset A₀, ∀ n : ℕ, canonical I₀ ℕ A₀ t n ∈ Submodule.span ℝ (s : Set A₀) := by
  classical
  induction t using TensorProduct.induction_on with
  | zero =>
    exact ⟨∅, fun n => by simp⟩
  | tmul f a =>
    refine ⟨{a}, fun n => ?_⟩
    change f n • a ∈ _
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  | add t u ht hu =>
    obtain ⟨s, hs⟩ := ht
    obtain ⟨r, hr⟩ := hu
    refine ⟨s ∪ r, fun n => ?_⟩
    rw [map_add]
    change canonical I₀ ℕ A₀ t n + canonical I₀ ℕ A₀ u n ∈ _
    rw [Finset.coe_union]
    exact Submodule.add_mem _
      (Submodule.span_mono Set.subset_union_left (hs n))
      (Submodule.span_mono Set.subset_union_right (hr n))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_168909.main) := by
  classical
  intro h
  let : ChartedSpace E₀ ℕ := ChartedSpace.ofDiscreteTopology
  let : IsManifold I₀ ∞ ℕ := IsManifold.of_discreteTopology ∞
  let f : C^∞⟮I₀, ℕ; 𝓘(ℝ, A₀), A₀⟯ := ⟨spike, contMDiff_of_discreteTopology⟩
  obtain ⟨t, ht⟩ := (@h E₀ _ _ _ E₀ _ I₀ _ ℕ _ _ _ _ _ A₀ _).2 f
  obtain ⟨s, hs⟩ := tensor_values t
  rw [ht] at hs
  change ∀ n, spike n ∈ Submodule.span ℝ (s : Set A₀) at hs
  let V := Submodule.span ℝ (s : Set A₀)
  let : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ s.finite_toSet
  let v : ℕ → V := fun n => ⟨spike n, hs n⟩
  have hv : LinearIndependent ℝ v := LinearIndependent.of_comp V.subtype independent_spike
  have hn : LinearIndependent ℝ (fun i : Fin (Module.finrank ℝ V + 1) => v i.val) :=
    hv.comp Fin.val Fin.val_injective
  have hc := hn.fintype_card_le_finrank
  simp at hc
