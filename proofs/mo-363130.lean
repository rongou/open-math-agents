import OMAStatements.S_mo_363130

namespace OMA.S_mo_363130.Aux

open CategoryTheory CategoryTheory.Limits Opposite

theorem key {K J : Type} [Field K] [SmallCategory J] (F : J ⥤ ModuleCat.{0} K)
    (c : Cone F) (hc : IsLimit c) (hF : ∀ j, FiniteDimensional K (F.obj j))
    (hV : FiniteDimensional K c.pt) :
    Nonempty (IsColimit ((linearDual K).mapCocone c.op)) := by
  let G := F.op ⋙ linearDual K
  let s := (linearDual K).mapCocone c.op
  let P := colimit.isColimit G
  let φ := P.desc s
  have hfac : ∀ j : J, ∀ f : Module.Dual K (F.obj j),
      φ.hom ((colimit.ι G (op j)).hom f) = f ∘ₗ (c.π.app j).hom := by
    intro j f
    have := P.fac s (op j)
    exact congrArg (fun m => m.hom f) this
  -- separation
  have sep : ∀ v : c.pt, (∀ j, c.π.app j v = 0) → v = 0 := by
    intro v hv
    have h := hc.hom_ext (W := ModuleCat.of K K)
      (f := ModuleCat.ofHom (LinearMap.toSpanSingleton K c.pt v)) (f' := 0) (by
        intro j
        ext
        simp [hv j])
    have := congrArg (fun m => m.hom (1 : K)) h
    simpa using this
  -- every functional on colim factors
  have fact : ∀ g : Module.Dual K (colimit G : ModuleCat K), ∃ v : c.pt,
      ∀ w, g w = (show Module.Dual K c.pt from φ.hom w) v := by
    intro g
    let x : ∀ j, F.obj j := fun j =>
      (Module.evalEquiv K (F.obj j)).symm (g ∘ₗ (colimit.ι G (op j)).hom)
    have hx : ∀ j (f : Module.Dual K (F.obj j)), f (x j) = g ((colimit.ι G (op j)).hom f) := by
      intro j f
      simp [x, Module.apply_evalEquiv_symm_apply]
    have hcompat : ∀ (j k : J) (u : j ⟶ k), F.map u (x j) = x k := by
      intro j k u
      rw [← sub_eq_zero]
      apply (Module.forall_dual_apply_eq_zero_iff K (F.map u (x j) - x k)).mp
      intro f
      rw [map_sub, sub_eq_zero, hx k f]
      have e1 : f (F.map u (x j)) = (f ∘ₗ (F.map u).hom) (x j) := rfl
      rw [e1, hx j]
      have hw := colimit.w G u.op
      have := congrArg (fun m => g (m.hom f)) hw
      exact this
    let cone : Cone F := {
      pt := ModuleCat.of K K
      π := {
        app := fun j => ModuleCat.ofHom (LinearMap.toSpanSingleton K _ (x j))
        naturality := by
          intro j k u
          ext
          simp [hcompat j k u] } }
    let v := (hc.lift cone).hom (1 : K)
    have hv : ∀ j, c.π.app j v = x j := by
      intro j
      change (hc.lift cone ≫ c.π.app j).hom 1 = _
      rw [hc.fac]
      simp [cone]
    refine ⟨v, fun w => ?_⟩
    have : ModuleCat.ofHom g = φ ≫ ModuleCat.ofHom (Module.Dual.eval K c.pt v) := by
      apply P.hom_ext
      intro j
      ext f
      change g ((colimit.ι G j).hom f) =
        (show Module.Dual K c.pt from φ.hom ((colimit.ι G (op j.unop)).hom f)) v
      rw [hfac, ← hx]
      simp [hv]
    exact congrArg (fun m => m.hom w) this
  have hinj : Function.Injective φ.hom := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    apply (Module.forall_dual_apply_eq_zero_iff K w).mp
    intro g
    obtain ⟨v, hv⟩ := fact g
    rw [hv, hw]
    rfl
  have hsurj : Function.Surjective φ.hom := by
    rw [← LinearMap.range_eq_top]
    let R : Submodule K (Module.Dual K c.pt) := LinearMap.range φ.hom
    have : FiniteDimensional K R :=
      (Submodule.fg_iff_finiteDimensional _).mp (IsNoetherian.noetherian _)
    have h1 := Subspace.dualCoannihilator_dualAnnihilator_eq (W := R)
    have h2 : R.dualCoannihilator = ⊥ := by
      rw [eq_bot_iff]
      intro v hv
      rw [Submodule.mem_dualCoannihilator] at hv
      rw [Submodule.mem_bot]
      apply sep
      intro j
      apply (Module.forall_dual_apply_eq_zero_iff K _).mp
      intro f
      have := hv _ ⟨_, hfac j f⟩
      simpa using this
    change R = ⊤
    rw [← h1, h2, Submodule.dualAnnihilator_bot]
  have : IsIso φ := by
    let e := LinearEquiv.ofBijective φ.hom ⟨hinj, hsurj⟩
    have he : φ = e.toModuleIso.hom := rfl
    rw [he]
    infer_instance
  exact ⟨IsColimit.ofPointIso P⟩

end OMA.S_mo_363130.Aux

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_363130.main := by
  intro K J _ _ c D L hD hL hlim
  obtain ⟨hlim⟩ := hlim
  refine ⟨HomologicalComplex.isColimitOfEval _ _ (fun n => ?_)⟩
  have hlimn := isLimitOfPreserves (HomologicalComplex.eval _ c n) hlim
  exact (OMA.S_mo_363130.Aux.key (D ⋙ HomologicalComplex.eval _ c n)
    ((HomologicalComplex.eval _ c n).mapCone L) hlimn (fun j => hD j n) (hL n)).some
