import OMAStatements.S_mo_492095

open CategoryTheory OMA.S_mo_492095

private structure Disc (α : Type) : Type where
  val : α

private instance (α : Type) : PartialOrder (Disc α) where
  le a b := a.val = b.val
  lt _ _ := False
  le_refl _ := rfl
  le_trans _ _ _ h1 h2 := h1.trans h2
  lt_iff_le_not_ge _ _ := ⟨False.elim, fun ⟨h1, h2⟩ => h2 h1.symm⟩
  le_antisymm a b h1 _ := by cases a; cases b; cases h1; rfl

theorem OMA.solution : type_of% @OMA.S_mo_492095.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X Y f g hfg
    ext x
    have eq := congrArg (fun k : PartOrd.of PUnit ⟶ Y => k PUnit.unit)
      (hfg (PartOrd.of PUnit) rfl (PartOrd.ofHom (OrderHom.const PUnit x)))
    simpa [PartOrd.comp_apply, PartOrd.ofHom_apply] using eq
  · intro X Y e he f
    obtain ⟨x, hx⟩ := he (f PUnit.unit)
    refine ⟨PartOrd.ofHom (OrderHom.const PUnit x), PartOrd.ext fun u => ?_⟩
    cases u
    simpa [PartOrd.comp_apply, PartOrd.ofHom_apply] using hx
  · rintro ⟨J, _, D, c, hD, ⟨hc⟩, ⟨iso⟩⟩
    let C_disc : PartOrd.{0} := PartOrd.of (Disc c.pt)
    let c' : Limits.Cocone D :=
      { pt := C_disc
        ι :=
          { app := fun j => PartOrd.ofHom
              ⟨fun x => ⟨c.ι.app j x⟩, fun x y _ => by
                have : Subsingleton (D.obj j) := by rw [hD j]; infer_instance
                exact congrArg (c.ι.app j) (Subsingleton.elim x y)⟩
            naturality := fun {j₁ j₂} u => by
              ext x
              exact congrArg Disc.mk (by
                change c.ι.app j₂ (D.map u x) = c.ι.app j₁ x
                rw [← PartOrd.comp_apply, c.w u]) } }
    let m : c.pt ⟶ C_disc := hc.desc c'
    let ι_id : C_disc ⟶ c.pt := PartOrd.ofHom ⟨Disc.val, fun _ _ h => h ▸ le_rfl⟩
    have hm : m ≫ ι_id = 𝟙 c.pt := by
      apply hc.hom_ext
      intro j
      ext x
      exact congrArg (fun k : D.obj j ⟶ C_disc => (k x).val) (hc.fac c' j)
    have hm_val (a : c.pt) : (m a).val = a :=
      congrArg (fun k ↦ k a) hm
    have hdisc : (m (iso.inv 0)).val = (m (iso.inv 1)).val :=
      m.hom.monotone (iso.inv.hom.monotone (by decide))
    rw [hm_val, hm_val] at hdisc
    have h01 : (0 : Fin 2) = 1 := by
      have h := congrArg (fun x : c.pt => iso.hom x) hdisc
      simpa [PartOrd.hom_inv_apply] using h
    exact absurd h01 (by decide)

