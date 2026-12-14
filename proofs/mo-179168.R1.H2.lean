import OMAReductions.R_mo_179168_R1

-- Step mo-179168.R1.H2: hypothesis H2 of reduction mo-179168.R1
-- Credit: @ryanchard
-- Proof: choose a basis b of V indexed by J; linear functionals correspond to
-- coefficient vectors c : J → K via b.constr. Give K the discrete topology, so
-- J → K is compact (Tychonoff). Each avoidance set {c | (b.constr K c) (v i) ≠ 0}
-- is closed, and the finite intersection property is the hypothesis.

theorem OMA.solution : OMA.R_mo_179168_R1.H2 := by
  intro K V ι _ _ _ _ v hfin
  classical
  letI : TopologicalSpace K := ⊥
  haveI : DiscreteTopology K := ⟨rfl⟩
  haveI : ContinuousAdd K := ⟨continuous_of_discreteTopology⟩
  let J := Module.Free.ChooseBasisIndex K V
  let b : Module.Basis J K V := Module.Free.chooseBasis K V
  let t : ι → Set (J → K) := fun i => {c | (b.constr K c) (v i) ≠ 0}
  have hcont : ∀ i, Continuous fun c : J → K => (b.constr K c) (v i) := by
    intro i
    have : (fun c : J → K => (b.constr K c) (v i)) =
        fun c => ∑ j ∈ (b.repr (v i)).support, (b.repr (v i)) j • c j := by
      funext c
      rw [Module.Basis.constr_apply]
      rfl
    rw [this]
    refine continuous_finset_sum _ fun j _ => ?_
    exact (continuous_of_discreteTopology (f := fun x : K => (b.repr (v i)) j • x)).comp
      (continuous_apply j)
  have hclosed : ∀ i, IsClosed (t i) := fun i =>
    (isClosed_discrete ({0}ᶜ : Set K)).preimage (hcont i)
  have hne := isCompact_univ.inter_iInter_nonempty t hclosed (by
    intro u
    obtain ⟨f, hf⟩ := hfin u
    refine ⟨fun j => f (b j), Set.mem_univ _, ?_⟩
    simp only [Set.mem_iInter]
    intro i hi
    show (b.constr K fun j => f (b j)) (v i) ≠ 0
    rw [Module.Basis.constr_self]
    exact hf i hi)
  obtain ⟨c, -, hc⟩ := hne
  refine ⟨b.constr K c, fun i => ?_⟩
  exact Set.mem_iInter.mp hc i
