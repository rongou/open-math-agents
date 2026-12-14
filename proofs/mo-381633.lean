import OMAStatements.S_mo_381633

open OMA.S_mo_381633

namespace OMA.P_mo_381633

open MeasureTheory ProbabilityTheory

theorem part1 {Ω : Type*} {ι : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) (m : ι → MeasurableSpace Ω) (h_le : ∀ i, m i ≤ mΩ)
    (k : ℕ) (G : SimpleGraph ι) (hdeg : ∀ i, (G.neighborSet i).encard ≤ k)
    (hind : iIndep m μ) : GraphDependent m μ k G := by
  refine ⟨hdeg, fun i => ?_⟩
  have hd : Disjoint ({i} : Set ι) {j | j ≠ i ∧ ¬ G.Adj i j} :=
    Set.disjoint_singleton_left.mpr (fun h => h.1 rfl)
  have := indep_iSup_of_disjoint h_le hind hd
  rw [iSup_singleton] at this
  exact this

theorem part2 {Ω : Type*} {ι : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m : ι → MeasurableSpace Ω)
    (G : SimpleGraph ι) (hdeg : ∀ i, (G.neighborSet i).encard ≤ ((0 : ℕ) : ℕ∞))
    (hG : ∀ i, Indep (m i) (⨆ j ∈ {j | j ≠ i ∧ ¬ G.Adj i j}, m j) μ) : iIndep m μ := by
  have noadj : ∀ a j, ¬ G.Adj a j := by
    intro a j h
    have h2 : (0 : ℕ∞) < (G.neighborSet a).encard := Set.encard_pos.mpr ⟨j, h⟩
    have h3 := hdeg a
    rw [Nat.cast_zero] at h3
    exact absurd h3 (not_le.mpr h2)
  classical
  rw [iIndep_iff]
  intro s f hf
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biInter_insert, Finset.prod_insert ha,
      ← ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]
    refine (Indep_iff _ _ μ).mp (hG a) _ _ (hf a (Finset.mem_insert_self a s)) ?_
    refine Finset.measurableSet_biInter (m := ⨆ j ∈ {j | j ≠ a ∧ ¬ G.Adj a j}, m j) s
      (fun i hi => ?_)
    have hi' : i ≠ a := fun h => ha (h ▸ hi)
    exact (le_iSup₂ (f := fun j (_ : j ∈ {j | j ≠ a ∧ ¬ G.Adj a j}) => m j) i
      ⟨hi', noadj a i⟩) _ (hf i (Finset.mem_insert_of_mem hi))

end OMA.P_mo_381633

theorem OMA.solution : type_of% @OMA.S_mo_381633.main := by
  intro Ω ι mΩ μ _ m h_le
  refine ⟨fun k G hdeg hind => OMA.P_mo_381633.part1 μ m h_le k G hdeg hind, ?_⟩
  constructor
  · rintro ⟨G, hdeg, hG⟩
    exact OMA.P_mo_381633.part2 μ m G hdeg hG
  · intro hind
    refine ⟨⊥, OMA.P_mo_381633.part1 μ m h_le 0 ⊥ (fun i => ?_) hind⟩
    simp
