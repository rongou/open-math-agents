import OMAStatements.S_mo_470507

open OMA.S_mo_470507

namespace OMA.P_mo_470507

def D : Type := ℕ → Bool

instance instTopD : TopologicalSpace D := ⊥

instance instDiscD : DiscreteTopology D := ⟨rfl⟩

def toD (x : ℕ → Bool) : D := x

def fD : C(D, ℕ → Bool) := ⟨fun x => x, continuous_of_discreteTopology⟩

lemma homotopic_eq {A Y : Type} [TopologicalSpace A] [TopologicalSpace Y]
    [TotallyDisconnectedSpace Y] {f0 f1 : C(A, Y)} (H : f0.Homotopic f1) : f0 = f1 := by
  obtain ⟨F⟩ := H
  ext a
  have hc : Continuous (fun t : unitInterval => F (t, a)) :=
    F.continuous.comp (Continuous.prodMk continuous_id continuous_const)
  have hs := (isPreconnected_range hc).subsingleton
  rw [← F.apply_zero a, ← F.apply_one a]
  exact hs ⟨0, rfl⟩ ⟨1, rfl⟩

lemma lift_cont {P : Type} [TopologicalSpace P] [LocallyConnectedSpace P]
    (g : C(P, ℕ → Bool)) : Continuous (fun p => toD (g p)) := by
  apply IsLocallyConstant.continuous
  apply IsLocallyConstant.of_constant_on_connected_components
  intro x y hy
  have hs := ((isPreconnected_connectedComponent (x := x)).image g g.continuous.continuousOn).subsingleton
  exact hs ⟨y, hy, rfl⟩ ⟨x, mem_connectedComponent, rfl⟩

lemma infD : ¬ Finite D := by
  intro hfin
  have : Finite (ℕ → Bool) := hfin
  have hinj : Function.Injective (fun n : ℕ => fun m : ℕ => decide (m = n)) := by
    intro a b hab
    have := congrFun hab a
    simp at this
    exact this
  exact not_finite_iff_infinite.mpr (Infinite.of_injective _ hinj) this

end OMA.P_mo_470507

open OMA.P_mo_470507 in
theorem OMA.solution : type_of% @OMA.S_mo_470507.main := by
  refine ⟨⟨D, ℕ → Bool, inferInstance, inferInstance, fD, ?_, ℕ → Bool, inferInstance,
    inferInstance, inferInstance, ?_⟩, ?_⟩
  · intro P _ _
    constructor
    · intro g
      refine ⟨⟨fun p => toD (g p), lift_cont g⟩, ?_⟩
      exact ContinuousMap.Homotopic.refl g
    · intro h j H
      have e := homotopic_eq H
      have : h = j := ContinuousMap.ext fun p => congrArg (fun φ => φ p) e
      subst this
      exact ContinuousMap.Homotopic.refl _
  · rintro ⟨hs, -⟩
    obtain ⟨h, hH⟩ := hs (ContinuousMap.id _)
    have e := homotopic_eq hH
    have hy : ∀ y : ℕ → Bool, fD (h y) = y := fun y => congrArg (fun φ => φ y) e
    have hr : Set.range h = Set.univ :=
      Set.eq_univ_of_forall fun d => ⟨d, hy d⟩
    have hf := (isCompact_range h.continuous).finite_of_discrete
    rw [hr] at hf
    exact infD (Set.finite_univ_iff.mp hf)
  · rintro X Y _ _ f ⟨KX, _, _, _, iX, rX, hX⟩ ⟨KY, _, _, _, iY, rY, hY⟩ hT
    obtain ⟨h, hh⟩ := (hT KY).1 rY
    have h2 : (f.comp (h.comp iY)).Homotopic (ContinuousMap.id Y) :=
      (hh.comp (ContinuousMap.Homotopic.refl iY)).trans hY
    refine ⟨h.comp iY, ?_, h2⟩
    have hinj : (((h.comp iY).comp f).comp rX).Homotopic rX :=
      (hT KX).2 _ _ (h2.comp (ContinuousMap.Homotopic.refl (f.comp rX)))
    exact ((ContinuousMap.Homotopic.refl ((h.comp iY).comp f)).comp hX.symm).trans
      ((hinj.comp (ContinuousMap.Homotopic.refl iX)).trans hX)
