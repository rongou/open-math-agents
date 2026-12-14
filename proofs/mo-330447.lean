import OMAStatements.S_mo_330447

open OMA.S_mo_330447

namespace OMA.P_mo_330447

open scoped DirectSum

variable {R : Type} [Ring R]

lemma closed_iso {P : ModuleCat R → Prop} (hP : ClosedClass P) {M N : ModuleCat R}
    (e : M ≃ₗ[R] N) (h : P M) : P N :=
  hP.1 e.toLinearMap e.surjective h

lemma closed_top {P : ModuleCat R → Prop} (hP : ClosedClass P) (M : ModuleCat R) :
    P (ModuleCat.of R (⊤ : Submodule R M)) ↔ P M := by
  constructor
  · intro h
    exact closed_iso hP (M := ModuleCat.of R (⊤ : Submodule R M)) (N := M)
      Submodule.topEquiv h
  · intro h
    exact closed_iso hP (M := M) (N := ModuleCat.of R (⊤ : Submodule R M))
      Submodule.topEquiv.symm h

lemma closed_map {P : ModuleCat R → Prop} (hP : ClosedClass P) {M N : ModuleCat R}
    (f : M →ₗ[R] N) (S : Submodule R M) (h : P (ModuleCat.of R S)) :
    P (ModuleCat.of R (S.map f)) :=
  hP.1 (M := ModuleCat.of R S) (N := ModuleCat.of R (S.map f)) (f.submoduleMap S)
    (f.submoduleMap_surjective S) h

lemma closed_iSup {P : ModuleCat R → Prop} (hP : ClosedClass P) {M : ModuleCat R}
    {ι : Type} (S : ι → Submodule R M) (h : ∀ i, P (ModuleCat.of R (S i))) :
    P (ModuleCat.of R (⨆ i, S i : Submodule R M)) := by
  classical
  have hsum := hP.2.1 (fun i => ModuleCat.of R (S i)) h
  let g : (⨁ i, ((ModuleCat.of R (S i)) : Type)) →ₗ[R] M :=
    DirectSum.toModule R ι M (fun i => (S i).subtype)
  have hrange : LinearMap.range g = ⨆ i, S i := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      induction x using DirectSum.induction_on with
      | zero => simp
      | of i y =>
        have : g (DirectSum.of (fun i => ((ModuleCat.of R (S i)) : Type)) i y) = (y : M) :=
          DirectSum.toModule_lof (R := R) (M := fun i => ((ModuleCat.of R (S i)) : Type)) i y
        rw [this]
        exact Submodule.mem_iSup_of_mem i y.2
      | add x y hx hy =>
        rw [map_add]
        exact Submodule.add_mem _ hx hy
    · refine iSup_le fun i => ?_
      intro y hy
      refine ⟨DirectSum.lof R ι (fun i => ((ModuleCat.of R (S i)) : Type)) i ⟨y, hy⟩, ?_⟩
      exact DirectSum.toModule_lof (R := R) (M := fun i => ((ModuleCat.of R (S i)) : Type)) i _
  exact hP.1 (M := ModuleCat.of R (⨁ i, ((ModuleCat.of R (S i)) : Type)))
    (N := ModuleCat.of R (⨆ i, S i : Submodule R M))
    ((LinearEquiv.ofEq _ _ hrange).toLinearMap ∘ₗ g.rangeRestrict)
    ((LinearEquiv.ofEq _ _ hrange).surjective.comp g.surjective_rangeRestrict) hsum

lemma closed_trace {P : ModuleCat R → Prop} (hP : ClosedClass P) (M : ModuleCat R) :
    P (ModuleCat.of R (Trace P M)) :=
  closed_iSup hP (fun S : {S : Submodule R M // P (ModuleCat.of R S)} => S.val)
    (fun S => S.2)

lemma part1 (τ : Assignment R) (hτ : Good τ) :
    ClosedClass (Fixed τ) ∧ Trace (Fixed τ) = τ := by
  obtain ⟨h1, h2, h3⟩ := hτ
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro M N f hf hM
    unfold Fixed at *
    rw [eq_top_iff]
    have := h1 f
    rw [hM, Submodule.map_top, LinearMap.range_eq_top.mpr hf] at this
    exact this
  · intro ι V hV
    classical
    unfold Fixed at *
    rw [eq_top_iff]
    intro x _
    induction x using DirectSum.induction_on with
    | zero => exact Submodule.zero_mem _
    | of i y =>
      have := h1 (M := V i) (N := ModuleCat.of R (⨁ i, (V i : Type)))
        (DirectSum.lof R ι (fun i => (V i : Type)) i)
      rw [hV i] at this
      exact this (Submodule.mem_map_of_mem (Submodule.mem_top (x := y)))
    | add x y hx hy => exact Submodule.add_mem _ (hx trivial) (hy trivial)
  · intro M hM
    exact ⟨τ M, h3 M hM, h2 M⟩
  · funext M
    apply le_antisymm
    · refine iSup_le fun S => ?_
      have := h1 (M := ModuleCat.of R S.val) (N := M) S.val.subtype
      have hS : τ (ModuleCat.of R S.val) = ⊤ := S.2
      rw [hS] at this
      simpa using this
    · exact le_iSup_of_le (⟨τ M, h2 M⟩ : {S : Submodule R M // Fixed τ (ModuleCat.of R S)})
        le_rfl

lemma part2 (P : ModuleCat R → Prop) (hP : ClosedClass P) :
    Good (Trace P) ∧ Fixed (Trace P) = P := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro M N f
    unfold Trace
    rw [Submodule.map_iSup]
    refine iSup_le fun S => ?_
    exact le_iSup_of_le
      (⟨S.val.map f, closed_map hP f S.val S.2⟩ : {S : Submodule R N // P (ModuleCat.of R S)})
      le_rfl
  · intro M
    rw [eq_top_iff]
    exact le_iSup_of_le
      (⟨⊤, (closed_top hP _).mpr (closed_trace hP M)⟩ :
        {S : Submodule R (ModuleCat.of R (Trace P M)) // P (ModuleCat.of R S)}) le_rfl
  · intro M hM hbot
    obtain ⟨S, hS, hPS⟩ := hP.2.2 M hM
    apply hS
    rw [eq_bot_iff, ← hbot]
    exact le_iSup_of_le (⟨S, hPS⟩ : {S : Submodule R M // P (ModuleCat.of R S)}) le_rfl
  · funext M
    apply propext
    unfold Fixed
    constructor
    · intro h
      have := closed_trace hP M
      rw [h] at this
      exact (closed_top hP M).mp this
    · intro h
      rw [eq_top_iff]
      exact le_iSup_of_le
        (⟨⊤, (closed_top hP M).mpr h⟩ : {S : Submodule R M // P (ModuleCat.of R S)}) le_rfl

end OMA.P_mo_330447

theorem OMA.solution : type_of% @OMA.S_mo_330447.main := by
  intro R _
  exact ⟨fun τ hτ => OMA.P_mo_330447.part1 τ hτ,
    fun P hP => OMA.P_mo_330447.part2 P hP⟩
