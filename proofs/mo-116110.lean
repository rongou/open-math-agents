import OMAStatements.S_mo_116110

open OMA.S_mo_116110 SimpleGraph

private lemma q0 {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : V → W)
    (hf : ∀ u v, u ≠ v → ¬ G.Adj u v → f u ≠ f v ∧ ¬ H.Adj (f u) (f v)) :
    G.indepNum ≤ H.indepNum := by
  obtain ⟨S, hS_indep, hS_card⟩ := G.exists_isNIndepSet_indepNum
  have h_inj : Set.InjOn f S := by
    intro u hu v hv huv
    by_contra hne
    exact (hf u v hne (hS_indep hu hv hne)).1 huv
  have h_img_indep : H.IsIndepSet (S.image f : Set W) := by
    intro a ha b hb hab
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at ha hb
    obtain ⟨u, hu, rfl⟩ := ha
    obtain ⟨v, hv, rfl⟩ := hb
    have huv : u ≠ v := fun h => hab (congrArg f h)
    exact (hf u v huv (hS_indep hu hv huv)).2
  rw [← hS_card, ← Finset.card_image_of_injOn h_inj]
  exact h_img_indep.card_le_indepNum

private lemma q1 {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (k : ℕ) (f : V → W)
    (hf : ∀ u v, u ≠ v → ¬ G.Adj u v → f u ≠ f v ∧ ¬ H.Adj (f u) (f v)) :
    (strongPower G k).indepNum ≤ (strongPower H k).indepNum := by
  apply q0 (fun (x : Fin k → V) (i : Fin k) => f (x i))
  intro x y hxy h_nonadj
  simp only [strongPower, ne_eq, not_and, not_forall, not_or] at h_nonadj
  obtain ⟨i, hi_ne, hi_nonadj⟩ := h_nonadj hxy
  obtain ⟨hfi_ne, hfi_nonadj⟩ := hf (x i) (y i) hi_ne hi_nonadj
  refine ⟨fun h => hfi_ne (congrFun h i), ?_⟩
  simp only [strongPower, ne_eq, not_and, not_forall, not_or]
  intro _
  exact ⟨i, hfi_ne, hfi_nonadj⟩

private lemma q2 (rem : Finset (Fin 5))
    (hrem : rem ⊆ {0, 1}) (k : ℕ) :
    (strongPower (wheel rem) k).indepNum = (strongPower (cycleGraph 5) k).indepNum := by
  apply le_antisymm
  · let phi : Option (Fin 5) → Fin 5 := fun o => match o with
      | none => 3
      | some i => i
    apply q1 k phi
    intro u v huv h_nonadj
    rcases u with _ | i <;> rcases v with _ | j
    · exact absurd rfl huv
    · have := hrem (by simpa [wheel] using h_nonadj : j ∈ rem)
      simp at this
      rcases this with rfl | rfl <;> refine ⟨by decide, ?_⟩ <;> simp [phi, cycleGraph_adj] <;> decide
    · have := hrem (by simpa [wheel] using h_nonadj : i ∈ rem)
      simp at this
      rcases this with rfl | rfl <;> refine ⟨by decide, ?_⟩ <;> simp [phi, cycleGraph_adj] <;> decide
    · exact ⟨fun h => huv (congrArg some h), h_nonadj⟩
  · exact q1 k some fun u v huv h => ⟨fun h => huv (Option.some.inj h), h⟩

private lemma q3 (rem : Finset (Fin 5)) (hrem : rem ⊆ {0, 1}) :
    shannonCapacity (wheel rem) = shannonCapacity (cycleGraph 5) := by
  simp only [shannonCapacity, q2 rem hrem]

theorem OMA.solution : type_of% @OMA.S_mo_116110.main :=
  ⟨q3 ∅ (Finset.empty_subset _), q3 {0} (by decide),
    q3 {0, 1} (Finset.Subset.refl _)⟩
