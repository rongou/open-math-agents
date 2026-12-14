import OMAReductions.R_mo_284101_R1

open Filter Set OMA.S_mo_284101

-- Credit: @longvvy

private def flipOutside {X : Type} [DecidableEq X] (I : Finset X) :
    (X → Bool) ≃ₜ (X → Bool) where
  toFun s x := if x ∈ I then s x else !(s x)
  invFun s x := if x ∈ I then s x else !(s x)
  left_inv s := by
    funext x
    by_cases hx : x ∈ I <;> simp [hx]
  right_inv s := by
    funext x
    by_cases hx : x ∈ I <;> simp [hx]
  continuous_toFun := by
    apply continuous_pi
    intro x
    by_cases hx : x ∈ I
    · simpa [hx] using (continuous_apply x : Continuous fun s : X → Bool => s x)
    · simpa [hx, Function.comp_def] using (continuous_of_discreteTopology (f := Bool.not)).comp
        (continuous_apply x : Continuous fun s : X → Bool => s x)
  continuous_invFun := by
    apply continuous_pi
    intro x
    by_cases hx : x ∈ I
    · simpa [hx] using (continuous_apply x : Continuous fun s : X → Bool => s x)
    · simpa [hx, Function.comp_def] using (continuous_of_discreteTopology (f := Bool.not)).comp
        (continuous_apply x : Continuous fun s : X → Bool => s x)

theorem OMA.solution : OMA.R_mo_284101_R1.H1 := by
  classical
  intro X _ F hF hAnalytic hFree
  by_contra hSplit
  have positive {T : Set X} (hT : Tᶜ ∉ F) : IsPositive F T := by
    intro U hU
    by_contra hEmpty
    apply hT
    refine mem_of_superset hU ?_
    intro x hx
    exact fun hTx => hEmpty ⟨x, hTx, hx⟩
  have chooseSide (T : Set X) : T ∈ F ∨ Tᶜ ∈ F := by
    by_contra! h
    exact hSplit ⟨T, positive h.2, positive (by simpa using h.1)⟩
  have excl {T : Set X} (hT : T ∈ F) : Tᶜ ∉ F := by
    intro hc
    have h := inter_mem hT hc
    simp at h
  let S : Set (X → Bool) := {s | representedSet s ∈ F}
  let c := flipOutside (∅ : Finset X)
  have c_set (s : X → Bool) : representedSet (c s) = (representedSet s)ᶜ := by
    ext x
    cases hx : s x <;> simp [representedSet, c, flipOutside, hx]
  have c_pre : c ⁻¹' S = Sᶜ := by
    ext s
    change representedSet (c s) ∈ F ↔ representedSet s ∉ F
    rw [c_set]
    exact ⟨fun hc hs => excl hs hc, fun hs => (chooseSide _).resolve_left hs⟩
  have c_img : c '' S = Sᶜ := by
    rw [← c_pre, ← Homeomorph.preimage_symm]
    congr 1
  borelize (X → Bool)
  have hS : MeasureTheory.AnalyticSet S := hAnalytic
  have hSc : MeasureTheory.AnalyticSet Sᶜ := c_img ▸ hS.image_of_continuous c.continuous
  obtain ⟨U, hU, hSU⟩ := (hS.measurableSet_of_compl hSc).residualEq_isOpen
  have hUne : U.Nonempty := by
    by_contra h
    have hScompl : Sᶜ ∈ residual (X → Bool) := by
      filter_upwards [hSU] with s hs
      exact fun hsS => h ⟨s, hs.mp hsS⟩
    have hSres := (tendsto_residual_of_isOpenMap c.continuous c.isOpenMap) hScompl
    have hc : c ⁻¹' Sᶜ = S := by rw [preimage_compl, c_pre, compl_compl]
    change c ⁻¹' Sᶜ ∈ residual (X → Bool) at hSres
    rw [hc] at hSres
    have hEmpty : (∅ : Set (X → Bool)) ∈ residual _ := by
      simpa using inter_mem hSres hScompl
    have hDense := dense_of_mem_residual hEmpty
    have hPoint := hDense (fun _ : X => false)
    simpa using hPoint
  obtain ⟨s, hs⟩ := hUne
  obtain ⟨I, V, hV, hVU⟩ := isOpen_pi_iff.mp hU s hs
  let W := (I : Set X).pi V
  have hW : IsOpen W := isOpen_set_pi I.finite_toSet (fun x hx => (hV x hx).1)
  have hsW : s ∈ W := fun x hx => (hV x hx).2
  let f := flipOutside I
  have hflip : ∀ q ∈ W, f q ∈ W := by
    intro q hq x hx
    have hxI : x ∈ I := hx
    simpa [f, flipOutside, hxI] using hq x hx
  let A : Set (X → Bool) := {q | q ∈ S ↔ q ∈ U}
  have hA : A ∈ residual (X → Bool) := by
    filter_upwards [hSU] with q hq
    exact Iff.of_eq hq
  have hAf : f ⁻¹' A ∈ residual (X → Bool) :=
    (tendsto_residual_of_isOpenMap f.continuous f.isOpenMap) hA
  obtain ⟨q, hqW, hq⟩ := (dense_of_mem_residual (inter_mem hA hAf)).inter_open_nonempty
    W hW ⟨s, hsW⟩
  have hqS : q ∈ S := hq.1.mpr (hVU hqW)
  have hfqS : f q ∈ S := hq.2.mpr (hVU (hflip q hqW))
  have hI : (I : Set X)ᶜ ∈ F :=
    le_cofinite_iff_compl_singleton_mem.mpr hFree (by simp)
  have hBoth : representedSet q ∩ representedSet (f q) ∈ F := inter_mem hqS hfqS
  have hSub : representedSet q ∩ representedSet (f q) ⊆ (I : Set X) := by
    intro x hx
    by_contra hNot
    change x ∉ I at hNot
    have ht : q x = true := hx.1
    have hf : f q x = true := hx.2
    simp [f, flipOutside, hNot, ht] at hf
  exact excl (mem_of_superset hBoth hSub) hI
