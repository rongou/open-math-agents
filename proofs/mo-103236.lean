import OMAStatements.S_mo_103236

open OMA.S_mo_103236

/-! ### Helper Lemmas for Preadditive Categories & Shift Autoequivalences -/

private theorem add_cancel_left (C : AddCat) {X Y : C.Obj} {f g h : C.Hom X Y}
    (heq : C.add f g = C.add f h) : g = h := by
  calc
    g = C.add (C.zero X Y) g := (C.zero_add g).symm
    _ = C.add (C.add (C.neg f) f) g := by rw [C.neg_add]
    _ = C.add (C.neg f) (C.add f g) := C.add_assoc _ _ _
    _ = C.add (C.neg f) (C.add f h) := by rw [heq]
    _ = C.add (C.add (C.neg f) f) h := (C.add_assoc _ _ _).symm
    _ = C.add (C.zero X Y) h := by rw [C.neg_add]
    _ = h := C.zero_add h

private theorem neg_unique (C : AddCat) {X Y : C.Obj} {f g : C.Hom X Y}
    (h : C.add f g = C.zero X Y) : g = C.neg f :=
  add_cancel_left C (h.trans (C.add_neg f).symm)

private theorem comp_neg (C : AddCat) {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z) :
    C.comp f (C.neg g) = C.neg (C.comp f g) := by
  apply neg_unique C
  rw [← C.comp_add, C.add_neg, C.comp_zero]

private theorem neg_comp (C : AddCat) {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z) :
    C.comp (C.neg f) g = C.neg (C.comp f g) := by
  apply neg_unique C
  rw [← C.add_comp, C.add_neg, C.zero_comp]

private theorem shift_zero (C : ShiftAddCat) (X Y : C.Obj) :
    C.shiftHom (C.zero X Y) = C.zero (C.shiftObj X) (C.shiftObj Y) := by
  apply add_cancel_left C.toAddCat (f := C.shiftHom (C.zero X Y))
  rw [← C.shift_add, C.add_zero, C.add_zero]

private theorem shift_neg (C : ShiftAddCat) {X Y : C.Obj} (f : C.Hom X Y) :
    C.shiftHom (C.neg f) = C.neg (C.shiftHom f) := by
  apply neg_unique C.toAddCat
  rw [← C.shift_add, C.add_neg, shift_zero]

private theorem unshift_zero (C : ShiftAddCat) (X Y : C.Obj) :
    C.unshiftHom (C.zero X Y) = C.zero (C.unshiftObj X) (C.unshiftObj Y) := by
  apply add_cancel_left C.toAddCat (f := C.unshiftHom (C.zero X Y))
  rw [← C.unshift_add, C.add_zero, C.add_zero]

private theorem unshift_neg (C : ShiftAddCat) {X Y : C.Obj} (f : C.Hom X Y) :
    C.unshiftHom (C.neg f) = C.neg (C.unshiftHom f) := by
  apply neg_unique C.toAddCat
  rw [← C.unshift_add, C.add_neg, unshift_zero]

private theorem shiftUnshift_inv_nat (C : ShiftAddCat) {X Y : C.Obj} (f : C.Hom X Y) :
    C.comp f (C.shiftUnshift Y).inv =
      C.comp (C.shiftUnshift X).inv (C.shiftHom (C.unshiftHom f)) := by
  calc
    C.comp f (C.shiftUnshift Y).inv
        = C.comp (C.id X) (C.comp f (C.shiftUnshift Y).inv) := (C.id_comp _).symm
    _ = C.comp (C.comp (C.shiftUnshift X).inv (C.shiftUnshift X).hom)
          (C.comp f (C.shiftUnshift Y).inv) := by rw [(C.shiftUnshift X).inv_hom]
    _ = C.comp (C.shiftUnshift X).inv
          (C.comp (C.comp (C.shiftUnshift X).hom f) (C.shiftUnshift Y).inv) := by
          rw [C.comp_assoc, C.comp_assoc]
    _ = C.comp (C.shiftUnshift X).inv
          (C.comp (C.comp (C.shiftHom (C.unshiftHom f)) (C.shiftUnshift Y).hom)
            (C.shiftUnshift Y).inv) := by rw [C.shiftUnshift_nat]
    _ = C.comp (C.shiftUnshift X).inv
          (C.comp (C.shiftHom (C.unshiftHom f))
            (C.comp (C.shiftUnshift Y).hom (C.shiftUnshift Y).inv)) := by rw [C.comp_assoc]
    _ = C.comp (C.shiftUnshift X).inv (C.shiftHom (C.unshiftHom f)) := by
          rw [(C.shiftUnshift Y).hom_inv, C.comp_id]

private theorem unshiftShift_inv_nat (C : ShiftAddCat) {X Y : C.Obj} (f : C.Hom X Y) :
    C.comp f (C.unshiftShift Y).inv =
      C.comp (C.unshiftShift X).inv (C.unshiftHom (C.shiftHom f)) := by
  calc
    C.comp f (C.unshiftShift Y).inv
        = C.comp (C.id X) (C.comp f (C.unshiftShift Y).inv) := (C.id_comp _).symm
    _ = C.comp (C.comp (C.unshiftShift X).inv (C.unshiftShift X).hom)
          (C.comp f (C.unshiftShift Y).inv) := by rw [(C.unshiftShift X).inv_hom]
    _ = C.comp (C.unshiftShift X).inv
          (C.comp (C.comp (C.unshiftShift X).hom f) (C.unshiftShift Y).inv) := by
          rw [C.comp_assoc, C.comp_assoc]
    _ = C.comp (C.unshiftShift X).inv
          (C.comp (C.comp (C.unshiftHom (C.shiftHom f)) (C.unshiftShift Y).hom)
            (C.unshiftShift Y).inv) := by rw [C.unshiftShift_nat]
    _ = C.comp (C.unshiftShift X).inv
          (C.comp (C.unshiftHom (C.shiftHom f))
            (C.comp (C.unshiftShift Y).hom (C.unshiftShift Y).inv)) := by rw [C.comp_assoc]
    _ = C.comp (C.unshiftShift X).inv (C.unshiftHom (C.shiftHom f)) := by
          rw [(C.unshiftShift Y).hom_inv, C.comp_id]

private theorem iso_inv_unique (C : AddCat) {X Y : C.Obj} (i : AddIso C X Y)
    (g : C.Hom Y X) (h : C.comp i.hom g = C.id X) : g = i.inv := by
  calc
    g = C.comp (C.id Y) g := (C.id_comp g).symm
    _ = C.comp (C.comp i.inv i.hom) g := by rw [i.inv_hom]
    _ = C.comp i.inv (C.comp i.hom g) := C.comp_assoc _ _ _
    _ = C.comp i.inv (C.id X) := by rw [h]
    _ = i.inv := C.comp_id _

private theorem triangle_shift_inv (C : ShiftAddCat) (X : C.Obj) :
    C.shiftHom (C.unshiftShift X).inv = (C.shiftUnshift (C.shiftObj X)).inv := by
  apply iso_inv_unique C.toAddCat (C.shiftUnshift (C.shiftObj X))
  rw [← C.triangle_shift, ← C.shift_comp, (C.unshiftShift X).hom_inv, C.shift_id]

private theorem triangle_unshift_inv (C : ShiftAddCat) (X : C.Obj) :
    C.unshiftHom (C.shiftUnshift X).inv = (C.unshiftShift (C.unshiftObj X)).inv := by
  apply iso_inv_unique C.toAddCat (C.unshiftShift (C.unshiftObj X))
  rw [← C.triangle_unshift, ← C.unshift_comp, (C.shiftUnshift X).hom_inv, C.unshift_id]

private theorem shiftHom_injective (C : ShiftAddCat) {X Y : C.Obj} {f g : C.Hom X Y}
    (h : C.shiftHom f = C.shiftHom g) : f = g := by
  calc
    f = C.comp (C.id X) f := (C.id_comp f).symm
    _ = C.comp (C.comp (C.unshiftShift X).inv (C.unshiftShift X).hom) f := by
          rw [(C.unshiftShift X).inv_hom]
    _ = C.comp (C.unshiftShift X).inv (C.comp (C.unshiftShift X).hom f) := C.comp_assoc _ _ _
    _ = C.comp (C.unshiftShift X).inv (C.comp (C.unshiftHom (C.shiftHom f)) (C.unshiftShift Y).hom) := by
          rw [C.unshiftShift_nat]
    _ = C.comp (C.unshiftShift X).inv (C.comp (C.unshiftHom (C.shiftHom g)) (C.unshiftShift Y).hom) := by
          rw [h]
    _ = C.comp (C.unshiftShift X).inv (C.comp (C.unshiftShift X).hom g) := by
          rw [C.unshiftShift_nat]
    _ = C.comp (C.comp (C.unshiftShift X).inv (C.unshiftShift X).hom) g := (C.comp_assoc _ _ _).symm
    _ = g := by rw [(C.unshiftShift X).inv_hom, C.id_comp]

private theorem adjEhom_zero {V M : ShiftAddCat} (E : EnrichedShiftData V M)
    (v : V.Obj) (m n : M.Obj) :
    E.adjEhom v m n (M.zero (E.actObj v m) n) = V.zero v (E.ehomObj m n) := by
  apply add_cancel_left V.toAddCat (f := E.adjEhom v m n (M.zero (E.actObj v m) n))
  rw [← E.adjEhom_add, M.add_zero, V.add_zero]

private theorem adjEhom_neg {V M : ShiftAddCat} (E : EnrichedShiftData V M)
    {v : V.Obj} {m n : M.Obj} (h : M.Hom (E.actObj v m) n) :
    E.adjEhom v m n (M.neg h) = V.neg (E.adjEhom v m n h) := by
  apply neg_unique V.toAddCat
  rw [← E.adjEhom_add, M.add_neg, adjEhom_zero]

private theorem adjEhom_symm_nat_left {V M : ShiftAddCat} (E : EnrichedShiftData V M)
    {v₁ v₂ : V.Obj} {m n : M.Obj} (fv : V.Hom v₂ v₁) (g : V.Hom v₁ (E.ehomObj m n)) :
    (E.adjEhom v₂ m n).symm (V.comp fv g) =
      M.comp (E.actHom fv (M.id m)) ((E.adjEhom v₁ m n).symm g) := by
  apply (E.adjEhom v₂ m n).injective
  rw [(E.adjEhom v₂ m n).apply_symm_apply]
  have hnat := E.adjEhom_nat fv (M.id m) (M.id n) ((E.adjEhom v₁ m n).symm g)
  rw [M.comp_id, (E.adjEhom v₁ m n).apply_symm_apply] at hnat
  have hehom_id : E.ehomHom (M.id m) (M.id n) = V.id (E.ehomObj m n) := by
    have h := E.adjEhom_nat (V.id (E.ehomObj m n)) (M.id m) (M.id n)
      ((E.adjEhom (E.ehomObj m n) m n).symm (V.id (E.ehomObj m n)))
    rw [E.act_id, M.id_comp, M.comp_id,
      (E.adjEhom (E.ehomObj m n) m n).apply_symm_apply, V.id_comp, V.id_comp] at h
    exact h.symm
  rw [hehom_id, V.comp_id] at hnat
  exact hnat.symm

private theorem adjCotens_symm_nat_left {V M : ShiftAddCat} (E : EnrichedShiftData V M)
    {v : V.Obj} {m₁ m₂ n : M.Obj} (fm : M.Hom m₂ m₁) (g : M.Hom m₁ (E.cotensObj v n)) :
    (E.adjCotens v m₂ n).symm (M.comp fm g) =
      M.comp (E.actHom (V.id v) fm) ((E.adjCotens v m₁ n).symm g) := by
  apply (E.adjCotens v m₂ n).injective
  rw [(E.adjCotens v m₂ n).apply_symm_apply]
  have hnat := E.adjCotens_nat (V.id v) fm (M.id n) ((E.adjCotens v m₁ n).symm g)
  rw [M.comp_id, (E.adjCotens v m₁ n).apply_symm_apply] at hnat
  have hcot_id : E.cotensHom (V.id v) (M.id n) = M.id (E.cotensObj v n) := by
    have h := E.adjCotens_nat (V.id v) (M.id (E.cotensObj v n)) (M.id n)
      ((E.adjCotens v (E.cotensObj v n) n).symm (M.id (E.cotensObj v n)))
    rw [E.act_id, M.id_comp, M.comp_id,
      (E.adjCotens v (E.cotensObj v n) n).apply_symm_apply, M.id_comp, M.id_comp] at h
    exact h.symm
  rw [hcot_id, M.comp_id] at hnat
  exact hnat.symm

private theorem shiftLeft_inv_nat {V M : ShiftAddCat} (E : EnrichedShiftData V M)
    {v₁ v₂ : V.Obj} {m₁ m₂ : M.Obj} (fv : V.Hom v₁ v₂) (fm : M.Hom m₁ m₂) :
    M.comp (M.shiftHom (E.actHom fv fm)) (E.shiftLeft v₂ m₂).inv =
      M.comp (E.shiftLeft v₁ m₁).inv (E.actHom (V.shiftHom fv) fm) := by
  calc
    M.comp (M.shiftHom (E.actHom fv fm)) (E.shiftLeft v₂ m₂).inv
        = M.comp (M.id _) (M.comp (M.shiftHom (E.actHom fv fm)) (E.shiftLeft v₂ m₂).inv) :=
          (M.id_comp _).symm
    _ = M.comp (M.comp (E.shiftLeft v₁ m₁).inv (E.shiftLeft v₁ m₁).hom)
          (M.comp (M.shiftHom (E.actHom fv fm)) (E.shiftLeft v₂ m₂).inv) := by
          rw [(E.shiftLeft v₁ m₁).inv_hom]
    _ = M.comp (E.shiftLeft v₁ m₁).inv
          (M.comp (M.comp (E.shiftLeft v₁ m₁).hom (M.shiftHom (E.actHom fv fm)))
            (E.shiftLeft v₂ m₂).inv) := by rw [M.comp_assoc, M.comp_assoc]
    _ = M.comp (E.shiftLeft v₁ m₁).inv
          (M.comp (M.comp (E.actHom (V.shiftHom fv) fm) (E.shiftLeft v₂ m₂).hom)
            (E.shiftLeft v₂ m₂).inv) := by rw [E.shiftLeft_nat]
    _ = M.comp (E.shiftLeft v₁ m₁).inv
          (M.comp (E.actHom (V.shiftHom fv) fm)
            (M.comp (E.shiftLeft v₂ m₂).hom (E.shiftLeft v₂ m₂).inv)) := by rw [M.comp_assoc]
    _ = M.comp (E.shiftLeft v₁ m₁).inv (E.actHom (V.shiftHom fv) fm) := by
          rw [(E.shiftLeft v₂ m₂).hom_inv, M.comp_id]

private theorem shiftRight_inv_nat {V M : ShiftAddCat} (E : EnrichedShiftData V M)
    {v₁ v₂ : V.Obj} {m₁ m₂ : M.Obj} (fv : V.Hom v₁ v₂) (fm : M.Hom m₁ m₂) :
    M.comp (M.shiftHom (E.actHom fv fm)) (E.shiftRight v₂ m₂).inv =
      M.comp (E.shiftRight v₁ m₁).inv (E.actHom fv (M.shiftHom fm)) := by
  calc
    M.comp (M.shiftHom (E.actHom fv fm)) (E.shiftRight v₂ m₂).inv
        = M.comp (M.id _) (M.comp (M.shiftHom (E.actHom fv fm)) (E.shiftRight v₂ m₂).inv) :=
          (M.id_comp _).symm
    _ = M.comp (M.comp (E.shiftRight v₁ m₁).inv (E.shiftRight v₁ m₁).hom)
          (M.comp (M.shiftHom (E.actHom fv fm)) (E.shiftRight v₂ m₂).inv) := by
          rw [(E.shiftRight v₁ m₁).inv_hom]
    _ = M.comp (E.shiftRight v₁ m₁).inv
          (M.comp (M.comp (E.shiftRight v₁ m₁).hom (M.shiftHom (E.actHom fv fm)))
            (E.shiftRight v₂ m₂).inv) := by rw [M.comp_assoc, M.comp_assoc]
    _ = M.comp (E.shiftRight v₁ m₁).inv
          (M.comp (M.comp (E.actHom fv (M.shiftHom fm)) (E.shiftRight v₂ m₂).hom)
            (E.shiftRight v₂ m₂).inv) := by rw [E.shiftRight_nat]
    _ = M.comp (E.shiftRight v₁ m₁).inv
          (M.comp (E.actHom fv (M.shiftHom fm))
            (M.comp (E.shiftRight v₂ m₂).hom (E.shiftRight v₂ m₂).inv)) := by rw [M.comp_assoc]
    _ = M.comp (E.shiftRight v₁ m₁).inv (E.actHom fv (M.shiftHom fm)) := by
          rw [(E.shiftRight v₂ m₂).hom_inv, M.comp_id]

private theorem unshiftLeft_hom_inv {V M : ShiftAddCat} (E : EnrichedShiftData V M)
    (v : V.Obj) (m : M.Obj) :
    M.comp (unshiftLeftHom E v m) (unshiftLeftInv E v m) = M.id _ := by
  unfold unshiftLeftHom unshiftLeftInv
  rw [M.comp_assoc, ← M.comp_assoc (M.unshiftHom _), ← M.unshift_comp,
    M.comp_assoc, ← M.comp_assoc (E.actHom (V.shiftUnshift v).hom _),
    ← E.act_comp, (V.shiftUnshift v).hom_inv, M.id_comp, E.act_id, M.id_comp,
    (E.shiftLeft _ _).inv_hom, M.unshift_id, M.id_comp, (M.unshiftShift _).inv_hom]

private theorem unshiftLeft_inv_hom {V M : ShiftAddCat} (E : EnrichedShiftData V M)
    (v : V.Obj) (m : M.Obj) :
    M.comp (unshiftLeftInv E v m) (unshiftLeftHom E v m) = M.id _ := by
  unfold unshiftLeftHom unshiftLeftInv
  rw [M.comp_assoc, ← M.comp_assoc (M.unshiftShift _).hom, (M.unshiftShift _).hom_inv,
    M.id_comp, ← M.unshift_comp, M.comp_assoc,
    ← M.comp_assoc (E.shiftLeft _ _).hom, (E.shiftLeft _ _).hom_inv, M.id_comp,
    ← E.act_comp, (V.shiftUnshift v).inv_hom, M.id_comp, E.act_id, M.unshift_id]

private theorem unshiftLeft_nat {V M : ShiftAddCat} (E : EnrichedShiftData V M)
    {v₁ v₂ : V.Obj} {m₁ m₂ : M.Obj} (fv : V.Hom v₁ v₂) (fm : M.Hom m₁ m₂) :
    M.comp (E.actHom (V.unshiftHom fv) fm) (unshiftLeftHom E v₂ m₂) =
      M.comp (unshiftLeftHom E v₁ m₁) (M.unshiftHom (E.actHom fv fm)) := by
  unfold unshiftLeftHom
  rw [← M.comp_assoc, unshiftShift_inv_nat, M.comp_assoc, ← M.unshift_comp,
    M.comp_assoc, ← M.unshift_comp]
  congr 1
  apply congrArg M.unshiftHom
  rw [← M.comp_assoc, shiftLeft_inv_nat, M.comp_assoc, ← E.act_comp, M.comp_assoc, ← E.act_comp,
    V.shiftUnshift_nat, M.comp_id, M.id_comp]

private theorem unshiftRight_hom_inv {V M : ShiftAddCat} (E : EnrichedShiftData V M)
    (v : V.Obj) (m : M.Obj) :
    M.comp (unshiftRightHom E v m) (unshiftRightInv E v m) = M.id _ := by
  unfold unshiftRightHom unshiftRightInv
  rw [M.comp_assoc, ← M.comp_assoc (M.unshiftHom _), ← M.unshift_comp,
    M.comp_assoc, ← M.comp_assoc (E.actHom _ (M.shiftUnshift m).hom),
    ← E.act_comp, V.id_comp, (M.shiftUnshift m).hom_inv, E.act_id, M.id_comp,
    (E.shiftRight _ _).inv_hom, M.unshift_id, M.id_comp, (M.unshiftShift _).inv_hom]

private theorem unshiftRight_inv_hom {V M : ShiftAddCat} (E : EnrichedShiftData V M)
    (v : V.Obj) (m : M.Obj) :
    M.comp (unshiftRightInv E v m) (unshiftRightHom E v m) = M.id _ := by
  unfold unshiftRightHom unshiftRightInv
  rw [M.comp_assoc, ← M.comp_assoc (M.unshiftShift _).hom, (M.unshiftShift _).hom_inv,
    M.id_comp, ← M.unshift_comp, M.comp_assoc,
    ← M.comp_assoc (E.shiftRight _ _).hom, (E.shiftRight _ _).hom_inv, M.id_comp,
    ← E.act_comp, V.id_comp, (M.shiftUnshift m).inv_hom, E.act_id, M.unshift_id]

private theorem unshiftRight_nat {V M : ShiftAddCat} (E : EnrichedShiftData V M)
    {v₁ v₂ : V.Obj} {m₁ m₂ : M.Obj} (fv : V.Hom v₁ v₂) (fm : M.Hom m₁ m₂) :
    M.comp (E.actHom fv (M.unshiftHom fm)) (unshiftRightHom E v₂ m₂) =
      M.comp (unshiftRightHom E v₁ m₁) (M.unshiftHom (E.actHom fv fm)) := by
  unfold unshiftRightHom
  rw [← M.comp_assoc, unshiftShift_inv_nat, M.comp_assoc, ← M.unshift_comp,
    M.comp_assoc, ← M.unshift_comp]
  congr 1
  apply congrArg M.unshiftHom
  rw [← M.comp_assoc, shiftRight_inv_nat, M.comp_assoc, ← E.act_comp, M.comp_assoc, ← E.act_comp,
    M.shiftUnshift_nat, V.comp_id, V.id_comp]

/-! ### Part 1: Derived Enriched-Hom Shift Isomorphisms (Yoneda) -/

private theorem ehomShiftRightMap_nat {V M : ShiftAddCat} (E : EnrichedShiftData V M)
    {v₁ v₂ : V.Obj} (m n : M.Obj) (fv : V.Hom v₂ v₁)
    (f : V.Hom v₁ (E.ehomObj m (M.shiftObj n))) :
    V.comp fv (ehomShiftRightMap E v₁ m n f) =
      ehomShiftRightMap E v₂ m n (V.comp fv f) := by
  unfold ehomShiftRightMap
  rw [← V.comp_assoc, shiftUnshift_inv_nat, V.comp_assoc, ← V.shift_comp]
  congr 1
  apply congrArg V.shiftHom
  rw [adjEhom_symm_nat_left, M.unshift_comp, M.comp_assoc (M.unshiftHom (E.actHom fv _)),
    ← M.comp_assoc (unshiftLeftHom E v₂ m), ← unshiftLeft_nat, M.comp_assoc]
  have h := E.adjEhom_nat (V.unshiftHom fv) (M.id m) (M.id n)
    (M.comp (unshiftLeftHom E v₁ m)
      (M.comp (M.unshiftHom ((E.adjEhom v₁ m (M.shiftObj n)).symm f)) (M.unshiftShift n).hom))
  rw [M.comp_id] at h
  have hehom_id : E.ehomHom (M.id m) (M.id n) = V.id (E.ehomObj m n) := by
    have h0 := E.adjEhom_nat (V.id (E.ehomObj m n)) (M.id m) (M.id n)
      ((E.adjEhom (E.ehomObj m n) m n).symm (V.id (E.ehomObj m n)))
    rw [E.act_id, M.id_comp, M.comp_id,
      (E.adjEhom (E.ehomObj m n) m n).apply_symm_apply, V.id_comp, V.id_comp] at h0
    exact h0.symm
  rw [hehom_id, V.comp_id] at h
  exact h.symm

private theorem ehomShiftRightMapInv_nat {V M : ShiftAddCat} (E : EnrichedShiftData V M)
    {v₁ v₂ : V.Obj} (m n : M.Obj) (fv : V.Hom v₂ v₁)
    (g : V.Hom v₁ (V.shiftObj (E.ehomObj m n))) :
    V.comp fv (ehomShiftRightMapInv E v₁ m n g) =
      ehomShiftRightMapInv E v₂ m n (V.comp fv g) := by
  unfold ehomShiftRightMapInv
  have hnat := E.adjEhom_nat fv (M.id m) (M.id (M.shiftObj n))
    (M.comp (M.shiftUnshift (E.actObj v₁ m)).inv
      (M.shiftHom (M.comp (unshiftLeftInv E v₁ m)
        ((E.adjEhom (V.unshiftObj v₁) m n).symm
          (V.comp (V.unshiftHom g) (V.unshiftShift (E.ehomObj m n)).hom)))))
  rw [M.comp_id] at hnat
  have hehom_id : E.ehomHom (M.id m) (M.id (M.shiftObj n)) = V.id (E.ehomObj m (M.shiftObj n)) := by
    have h0 := E.adjEhom_nat (V.id (E.ehomObj m (M.shiftObj n))) (M.id m) (M.id (M.shiftObj n))
      ((E.adjEhom (E.ehomObj m (M.shiftObj n)) m (M.shiftObj n)).symm (V.id _))
    rw [E.act_id, M.id_comp, M.comp_id,
      (E.adjEhom _ m (M.shiftObj n)).apply_symm_apply, V.id_comp, V.id_comp] at h0
    exact h0.symm
  rw [hehom_id, V.comp_id] at hnat
  rw [← hnat]
  apply congrArg (E.adjEhom v₂ m (M.shiftObj n))
  rw [← M.comp_assoc, shiftUnshift_inv_nat, M.comp_assoc, ← M.shift_comp,
    V.unshift_comp, V.comp_assoc (V.unshiftHom fv),
    adjEhom_symm_nat_left E (V.unshiftHom fv)]
  congr 1
  apply congrArg M.shiftHom
  rw [← M.comp_assoc, ← M.comp_assoc]
  congr 1
  calc
    M.comp (M.unshiftHom (E.actHom fv (M.id m))) (unshiftLeftInv E v₁ m)
        = M.comp (M.id _) (M.comp (M.unshiftHom (E.actHom fv (M.id m))) (unshiftLeftInv E v₁ m)) :=
          (M.id_comp _).symm
    _ = M.comp (M.comp (unshiftLeftInv E v₂ m) (unshiftLeftHom E v₂ m))
          (M.comp (M.unshiftHom (E.actHom fv (M.id m))) (unshiftLeftInv E v₁ m)) := by
          rw [unshiftLeft_inv_hom]
    _ = M.comp (unshiftLeftInv E v₂ m)
          (M.comp (M.comp (unshiftLeftHom E v₂ m) (M.unshiftHom (E.actHom fv (M.id m))))
            (unshiftLeftInv E v₁ m)) := by rw [M.comp_assoc, M.comp_assoc]
    _ = M.comp (unshiftLeftInv E v₂ m)
          (M.comp (M.comp (E.actHom (V.unshiftHom fv) (M.id m)) (unshiftLeftHom E v₁ m))
            (unshiftLeftInv E v₁ m)) := by rw [unshiftLeft_nat]
    _ = M.comp (unshiftLeftInv E v₂ m)
          (M.comp (E.actHom (V.unshiftHom fv) (M.id m))
            (M.comp (unshiftLeftHom E v₁ m) (unshiftLeftInv E v₁ m))) := by rw [M.comp_assoc]
    _ = M.comp (unshiftLeftInv E v₂ m) (E.actHom (V.unshiftHom fv) (M.id m)) := by
          rw [unshiftLeft_hom_inv, M.comp_id]

private theorem ehomShiftRightMap_left_inv {V M : ShiftAddCat} (E : EnrichedShiftData V M)
    (v : V.Obj) (m n : M.Obj) (f : V.Hom v (E.ehomObj m (M.shiftObj n))) :
    ehomShiftRightMapInv E v m n (ehomShiftRightMap E v m n f) = f := by
  unfold ehomShiftRightMapInv ehomShiftRightMap
  rw [V.unshift_comp, V.comp_assoc, V.unshiftShift_nat, ← V.comp_assoc,
    triangle_unshift_inv, (V.unshiftShift _).inv_hom, V.id_comp,
    (E.adjEhom (V.unshiftObj v) m n).symm_apply_apply,
    ← M.comp_assoc, unshiftLeft_inv_hom, M.id_comp,
    M.shift_comp, ← M.comp_assoc, ← shiftUnshift_inv_nat,
    M.comp_assoc, M.triangle_shift, (M.shiftUnshift _).inv_hom, M.comp_id,
    (E.adjEhom v m (M.shiftObj n)).apply_symm_apply]

private theorem ehomShiftRightMap_right_inv {V M : ShiftAddCat} (E : EnrichedShiftData V M)
    (v : V.Obj) (m n : M.Obj) (g : V.Hom v (V.shiftObj (E.ehomObj m n))) :
    ehomShiftRightMap E v m n (ehomShiftRightMapInv E v m n g) = g := by
  unfold ehomShiftRightMap ehomShiftRightMapInv
  rw [(E.adjEhom v m (M.shiftObj n)).symm_apply_apply,
    M.unshift_comp, M.comp_assoc, M.unshiftShift_nat, triangle_unshift_inv,
    ← M.comp_assoc (M.unshiftShift _).inv, (M.unshiftShift _).inv_hom, M.id_comp,
    ← M.comp_assoc, unshiftLeft_hom_inv, M.id_comp,
    (E.adjEhom (V.unshiftObj v) m n).apply_symm_apply,
    V.shift_comp, ← V.comp_assoc, ← shiftUnshift_inv_nat,
    V.comp_assoc, V.triangle_shift, (V.shiftUnshift _).inv_hom, V.comp_id]

private theorem ehomShiftLeftMap_nat {V M : ShiftAddCat} (E : EnrichedShiftData V M)
    {v₁ v₂ : V.Obj} (m n : M.Obj) (fv : V.Hom v₂ v₁)
    (f : V.Hom v₁ (E.ehomObj (M.shiftObj m) n)) :
    V.comp fv (ehomShiftLeftMap E v₁ m n f) =
      ehomShiftLeftMap E v₂ m n (V.comp fv f) := by
  unfold ehomShiftLeftMap
  rw [← V.comp_assoc, unshiftShift_inv_nat, V.comp_assoc, ← V.unshift_comp]
  congr 1
  apply congrArg V.unshiftHom
  rw [adjEhom_symm_nat_left]
  have h := E.adjEhom_nat (V.shiftHom fv) (M.id m) (M.id n)
    (M.comp (M.comp (E.shiftLeft v₁ m).hom (E.shiftRight v₁ m).inv)
      ((E.adjEhom v₁ (M.shiftObj m) n).symm f))
  rw [M.comp_id] at h
  have hehom_id : E.ehomHom (M.id m) (M.id n) = V.id (E.ehomObj m n) := by
    have h0 := E.adjEhom_nat (V.id (E.ehomObj m n)) (M.id m) (M.id n)
      ((E.adjEhom (E.ehomObj m n) m n).symm (V.id (E.ehomObj m n)))
    rw [E.act_id, M.id_comp, M.comp_id,
      (E.adjEhom (E.ehomObj m n) m n).apply_symm_apply, V.id_comp, V.id_comp] at h0
    exact h0.symm
  rw [hehom_id, V.comp_id] at h
  rw [← h]
  apply congrArg (E.adjEhom (V.shiftObj v₂) m n)
  rw [← M.comp_assoc, ← M.comp_assoc, ← M.comp_assoc]
  congr 1
  rw [E.shiftLeft_nat, M.comp_assoc, shiftRight_inv_nat, ← M.comp_assoc, M.shift_id]

private theorem ehomShiftLeftMapInv_nat {V M : ShiftAddCat} (E : EnrichedShiftData V M)
    {v₁ v₂ : V.Obj} (m n : M.Obj) (fv : V.Hom v₂ v₁)
    (g : V.Hom v₁ (V.unshiftObj (E.ehomObj m n))) :
    V.comp fv (ehomShiftLeftMapInv E v₁ m n g) =
      ehomShiftLeftMapInv E v₂ m n (V.comp fv g) := by
  unfold ehomShiftLeftMapInv
  have hnat := E.adjEhom_nat fv (M.id (M.shiftObj m)) (M.id n)
    (M.comp (M.comp (E.shiftRight v₁ m).hom (E.shiftLeft v₁ m).inv)
      ((E.adjEhom (V.shiftObj v₁) m n).symm
        (V.comp (V.shiftHom g) (V.shiftUnshift (E.ehomObj m n)).hom)))
  rw [M.comp_id] at hnat
  have hehom_id : E.ehomHom (M.id (M.shiftObj m)) (M.id n) = V.id (E.ehomObj (M.shiftObj m) n) := by
    have h0 := E.adjEhom_nat (V.id (E.ehomObj (M.shiftObj m) n)) (M.id (M.shiftObj m)) (M.id n)
      ((E.adjEhom (E.ehomObj (M.shiftObj m) n) (M.shiftObj m) n).symm (V.id _))
    rw [E.act_id, M.id_comp, M.comp_id,
      (E.adjEhom _ (M.shiftObj m) n).apply_symm_apply, V.id_comp, V.id_comp] at h0
    exact h0.symm
  rw [hehom_id, V.comp_id] at hnat
  rw [← hnat]
  apply congrArg (E.adjEhom v₂ (M.shiftObj m) n)
  rw [V.shift_comp, V.comp_assoc (V.shiftHom fv),
    adjEhom_symm_nat_left E (V.shiftHom fv),
    ← M.comp_assoc, ← M.comp_assoc, ← M.comp_assoc]
  congr 1
  rw [← M.shift_id m, E.shiftRight_nat, M.comp_assoc, shiftLeft_inv_nat, ← M.comp_assoc]

private theorem ehomShiftLeftMap_left_inv {V M : ShiftAddCat} (E : EnrichedShiftData V M)
    (v : V.Obj) (m n : M.Obj) (f : V.Hom v (E.ehomObj (M.shiftObj m) n)) :
    ehomShiftLeftMapInv E v m n (ehomShiftLeftMap E v m n f) = f := by
  unfold ehomShiftLeftMapInv ehomShiftLeftMap
  rw [V.shift_comp, V.comp_assoc, V.shiftUnshift_nat, ← V.comp_assoc,
    triangle_shift_inv, (V.shiftUnshift _).inv_hom, V.id_comp,
    (E.adjEhom (V.shiftObj v) m n).symm_apply_apply,
    ← M.comp_assoc, M.comp_assoc (E.shiftRight v m).hom,
    ← M.comp_assoc (E.shiftLeft v m).inv, (E.shiftLeft v m).inv_hom, M.id_comp,
    (E.shiftRight v m).hom_inv, M.id_comp,
    (E.adjEhom v (M.shiftObj m) n).apply_symm_apply]

private theorem ehomShiftLeftMap_right_inv {V M : ShiftAddCat} (E : EnrichedShiftData V M)
    (v : V.Obj) (m n : M.Obj) (g : V.Hom v (V.unshiftObj (E.ehomObj m n))) :
    ehomShiftLeftMap E v m n (ehomShiftLeftMapInv E v m n g) = g := by
  unfold ehomShiftLeftMap ehomShiftLeftMapInv
  rw [(E.adjEhom v (M.shiftObj m) n).symm_apply_apply,
    ← M.comp_assoc, M.comp_assoc (E.shiftLeft v m).hom,
    ← M.comp_assoc (E.shiftRight v m).inv, (E.shiftRight v m).inv_hom, M.id_comp,
    (E.shiftLeft v m).hom_inv, M.id_comp,
    (E.adjEhom (V.shiftObj v) m n).apply_symm_apply,
    V.unshift_comp, ← V.comp_assoc, ← unshiftShift_inv_nat,
    V.comp_assoc, V.triangle_unshift, (V.unshiftShift _).inv_hom, V.comp_id]

private theorem ehomShift_part1 {V M : ShiftAddCat} (E : EnrichedShiftData V M) (m n : M.Obj) :
    (V.comp (ehomShiftRightHom E m n) (ehomShiftRightInv E m n) = V.id _ ∧
     V.comp (ehomShiftRightInv E m n) (ehomShiftRightHom E m n) = V.id _) ∧
    (V.comp (ehomShiftLeftHom E m n) (ehomShiftLeftInv E m n) = V.id _ ∧
     V.comp (ehomShiftLeftInv E m n) (ehomShiftLeftHom E m n) = V.id _) ∧
    (∀ (v : V.Obj) (f : V.Hom v (E.ehomObj m (M.shiftObj n))),
      V.comp f (ehomShiftRightHom E m n) = ehomShiftRightMap E v m n f) ∧
    (∀ (v : V.Obj) (f : V.Hom v (E.ehomObj (M.shiftObj m) n)),
      V.comp f (ehomShiftLeftHom E m n) = ehomShiftLeftMap E v m n f) := by
  have hR_comp : ∀ (v : V.Obj) (f : V.Hom v (E.ehomObj m (M.shiftObj n))),
      V.comp f (ehomShiftRightHom E m n) = ehomShiftRightMap E v m n f := by
    intro v f
    unfold ehomShiftRightHom
    rw [ehomShiftRightMap_nat, V.comp_id]
  have hR_inv_comp : ∀ (v : V.Obj) (g : V.Hom v (V.shiftObj (E.ehomObj m n))),
      V.comp g (ehomShiftRightInv E m n) = ehomShiftRightMapInv E v m n g := by
    intro v g
    unfold ehomShiftRightInv
    rw [ehomShiftRightMapInv_nat, V.comp_id]
  have hL_comp : ∀ (v : V.Obj) (f : V.Hom v (E.ehomObj (M.shiftObj m) n)),
      V.comp f (ehomShiftLeftHom E m n) = ehomShiftLeftMap E v m n f := by
    intro v f
    unfold ehomShiftLeftHom
    rw [ehomShiftLeftMap_nat, V.comp_id]
  have hL_inv_comp : ∀ (v : V.Obj) (g : V.Hom v (V.unshiftObj (E.ehomObj m n))),
      V.comp g (ehomShiftLeftInv E m n) = ehomShiftLeftMapInv E v m n g := by
    intro v g
    unfold ehomShiftLeftInv
    rw [ehomShiftLeftMapInv_nat, V.comp_id]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, hR_comp, hL_comp⟩
  · rw [hR_inv_comp]; exact ehomShiftRightMap_left_inv E _ m n (V.id _)
  · rw [hR_comp]; exact ehomShiftRightMap_right_inv E _ m n (V.id _)
  · rw [hL_inv_comp]; exact ehomShiftLeftMap_left_inv E _ m n (V.id _)
  · rw [hL_comp]; exact ehomShiftLeftMap_right_inv E _ m n (V.id _)

/-! ### Part 2: Derived Cotensor Shift Isomorphisms (Yoneda) -/

private theorem cotensShiftRightMap_nat {V M : ShiftAddCat} (E : EnrichedShiftData V M)
    (v : V.Obj) {m₁ m₂ : M.Obj} (n : M.Obj) (fm : M.Hom m₂ m₁)
    (f : M.Hom m₁ (E.cotensObj v (M.shiftObj n))) :
    M.comp fm (cotensShiftRightMap E v m₁ n f) =
      cotensShiftRightMap E v m₂ n (M.comp fm f) := by
  unfold cotensShiftRightMap
  rw [← M.comp_assoc, shiftUnshift_inv_nat, M.comp_assoc, ← M.shift_comp]
  congr 1
  apply congrArg M.shiftHom
  rw [adjCotens_symm_nat_left, M.unshift_comp, M.comp_assoc (M.unshiftHom (E.actHom _ fm)),
    ← M.comp_assoc (unshiftRightHom E v m₂), ← unshiftRight_nat, M.comp_assoc]
  have h := E.adjCotens_nat (V.id v) (M.unshiftHom fm) (M.id n)
    (M.comp (unshiftRightHom E v m₁)
      (M.comp (M.unshiftHom ((E.adjCotens v m₁ (M.shiftObj n)).symm f)) (M.unshiftShift n).hom))
  rw [M.comp_id] at h
  have hcot_id : E.cotensHom (V.id v) (M.id n) = M.id (E.cotensObj v n) := by
    have h0 := E.adjCotens_nat (V.id v) (M.id (E.cotensObj v n)) (M.id n)
      ((E.adjCotens v (E.cotensObj v n) n).symm (M.id (E.cotensObj v n)))
    rw [E.act_id, M.id_comp, M.comp_id,
      (E.adjCotens v (E.cotensObj v n) n).apply_symm_apply, M.id_comp, M.id_comp] at h0
    exact h0.symm
  rw [hcot_id, M.comp_id] at h
  exact h.symm

private theorem cotensShiftRightMapInv_nat {V M : ShiftAddCat} (E : EnrichedShiftData V M)
    (v : V.Obj) {m₁ m₂ : M.Obj} (n : M.Obj) (fm : M.Hom m₂ m₁)
    (g : M.Hom m₁ (M.shiftObj (E.cotensObj v n))) :
    M.comp fm (cotensShiftRightMapInv E v m₁ n g) =
      cotensShiftRightMapInv E v m₂ n (M.comp fm g) := by
  unfold cotensShiftRightMapInv
  have hnat := E.adjCotens_nat (V.id v) fm (M.id (M.shiftObj n))
    (M.comp (M.shiftUnshift (E.actObj v m₁)).inv
      (M.shiftHom (M.comp (unshiftRightInv E v m₁)
        ((E.adjCotens v (M.unshiftObj m₁) n).symm
          (M.comp (M.unshiftHom g) (M.unshiftShift (E.cotensObj v n)).hom)))))
  rw [M.comp_id] at hnat
  have hcot_id : E.cotensHom (V.id v) (M.id (M.shiftObj n)) = M.id (E.cotensObj v (M.shiftObj n)) := by
    have h0 := E.adjCotens_nat (V.id v) (M.id (E.cotensObj v (M.shiftObj n))) (M.id (M.shiftObj n))
      ((E.adjCotens v (E.cotensObj v (M.shiftObj n)) (M.shiftObj n)).symm (M.id _))
    rw [E.act_id, M.id_comp, M.comp_id,
      (E.adjCotens v _ (M.shiftObj n)).apply_symm_apply, M.id_comp, M.id_comp] at h0
    exact h0.symm
  rw [hcot_id, M.comp_id] at hnat
  rw [← hnat]
  apply congrArg (E.adjCotens v m₂ (M.shiftObj n))
  rw [← M.comp_assoc, shiftUnshift_inv_nat, M.comp_assoc, ← M.shift_comp,
    M.unshift_comp, M.comp_assoc (M.unshiftHom fm),
    adjCotens_symm_nat_left E (M.unshiftHom fm)]
  congr 1
  apply congrArg M.shiftHom
  rw [← M.comp_assoc, ← M.comp_assoc]
  congr 1
  calc
    M.comp (M.unshiftHom (E.actHom (V.id v) fm)) (unshiftRightInv E v m₁)
        = M.comp (M.id _) (M.comp (M.unshiftHom (E.actHom (V.id v) fm)) (unshiftRightInv E v m₁)) :=
          (M.id_comp _).symm
    _ = M.comp (M.comp (unshiftRightInv E v m₂) (unshiftRightHom E v m₂))
          (M.comp (M.unshiftHom (E.actHom (V.id v) fm)) (unshiftRightInv E v m₁)) := by
          rw [unshiftRight_inv_hom]
    _ = M.comp (unshiftRightInv E v m₂)
          (M.comp (M.comp (unshiftRightHom E v m₂) (M.unshiftHom (E.actHom (V.id v) fm)))
            (unshiftRightInv E v m₁)) := by rw [M.comp_assoc, M.comp_assoc]
    _ = M.comp (unshiftRightInv E v m₂)
          (M.comp (M.comp (E.actHom (V.id v) (M.unshiftHom fm)) (unshiftRightHom E v m₁))
            (unshiftRightInv E v m₁)) := by rw [unshiftRight_nat]
    _ = M.comp (unshiftRightInv E v m₂)
          (M.comp (E.actHom (V.id v) (M.unshiftHom fm))
            (M.comp (unshiftRightHom E v m₁) (unshiftRightInv E v m₁))) := by rw [M.comp_assoc]
    _ = M.comp (unshiftRightInv E v m₂) (E.actHom (V.id v) (M.unshiftHom fm)) := by
          rw [unshiftRight_hom_inv, M.comp_id]

private theorem cotensShiftRightMap_left_inv {V M : ShiftAddCat} (E : EnrichedShiftData V M)
    (v : V.Obj) (m n : M.Obj) (f : M.Hom m (E.cotensObj v (M.shiftObj n))) :
    cotensShiftRightMapInv E v m n (cotensShiftRightMap E v m n f) = f := by
  unfold cotensShiftRightMapInv cotensShiftRightMap
  rw [M.unshift_comp, M.comp_assoc, M.unshiftShift_nat, ← M.comp_assoc,
    triangle_unshift_inv, (M.unshiftShift _).inv_hom, M.id_comp,
    (E.adjCotens v (M.unshiftObj m) n).symm_apply_apply,
    ← M.comp_assoc, unshiftRight_inv_hom, M.id_comp,
    M.shift_comp, ← M.comp_assoc, ← shiftUnshift_inv_nat,
    M.comp_assoc, M.triangle_shift, (M.shiftUnshift _).inv_hom, M.comp_id,
    (E.adjCotens v m (M.shiftObj n)).apply_symm_apply]

private theorem cotensShiftRightMap_right_inv {V M : ShiftAddCat} (E : EnrichedShiftData V M)
    (v : V.Obj) (m n : M.Obj) (g : M.Hom m (M.shiftObj (E.cotensObj v n))) :
    cotensShiftRightMap E v m n (cotensShiftRightMapInv E v m n g) = g := by
  unfold cotensShiftRightMap cotensShiftRightMapInv
  rw [(E.adjCotens v m (M.shiftObj n)).symm_apply_apply,
    M.unshift_comp, M.comp_assoc, M.unshiftShift_nat, triangle_unshift_inv,
    ← M.comp_assoc (M.unshiftShift _).inv, (M.unshiftShift _).inv_hom, M.id_comp,
    ← M.comp_assoc, unshiftRight_hom_inv, M.id_comp,
    (E.adjCotens v (M.unshiftObj m) n).apply_symm_apply,
    M.shift_comp, ← M.comp_assoc, ← shiftUnshift_inv_nat,
    M.comp_assoc, M.triangle_shift, (M.shiftUnshift _).inv_hom, M.comp_id]

private theorem cotensShiftLeftMap_nat {V M : ShiftAddCat} (E : EnrichedShiftData V M)
    (v : V.Obj) {m₁ m₂ : M.Obj} (n : M.Obj) (fm : M.Hom m₂ m₁)
    (f : M.Hom m₁ (E.cotensObj (V.shiftObj v) n)) :
    M.comp fm (cotensShiftLeftMap E v m₁ n f) =
      cotensShiftLeftMap E v m₂ n (M.comp fm f) := by
  unfold cotensShiftLeftMap
  rw [← M.comp_assoc, unshiftShift_inv_nat, M.comp_assoc, ← M.unshift_comp]
  congr 1
  apply congrArg M.unshiftHom
  rw [adjCotens_symm_nat_left]
  have h := E.adjCotens_nat (V.id v) (M.shiftHom fm) (M.id n)
    (M.comp (M.comp (E.shiftRight v m₁).hom (E.shiftLeft v m₁).inv)
      ((E.adjCotens (V.shiftObj v) m₁ n).symm f))
  rw [M.comp_id] at h
  have hcot_id : E.cotensHom (V.id v) (M.id n) = M.id (E.cotensObj v n) := by
    have h0 := E.adjCotens_nat (V.id v) (M.id (E.cotensObj v n)) (M.id n)
      ((E.adjCotens v (E.cotensObj v n) n).symm (M.id (E.cotensObj v n)))
    rw [E.act_id, M.id_comp, M.comp_id,
      (E.adjCotens v (E.cotensObj v n) n).apply_symm_apply, M.id_comp, M.id_comp] at h0
    exact h0.symm
  rw [hcot_id, M.comp_id] at h
  rw [← h]
  apply congrArg (E.adjCotens v (M.shiftObj m₂) n)
  rw [← M.comp_assoc, ← M.comp_assoc, ← M.comp_assoc]
  congr 1
  rw [E.shiftRight_nat, M.comp_assoc, shiftLeft_inv_nat, ← M.comp_assoc, V.shift_id]

private theorem cotensShiftLeftMapInv_nat {V M : ShiftAddCat} (E : EnrichedShiftData V M)
    (v : V.Obj) {m₁ m₂ : M.Obj} (n : M.Obj) (fm : M.Hom m₂ m₁)
    (g : M.Hom m₁ (M.unshiftObj (E.cotensObj v n))) :
    M.comp fm (cotensShiftLeftMapInv E v m₁ n g) =
      cotensShiftLeftMapInv E v m₂ n (M.comp fm g) := by
  unfold cotensShiftLeftMapInv
  have hnat := E.adjCotens_nat (V.id (V.shiftObj v)) fm (M.id n)
    (M.comp (M.comp (E.shiftLeft v m₁).hom (E.shiftRight v m₁).inv)
      ((E.adjCotens v (M.shiftObj m₁) n).symm
        (M.comp (M.shiftHom g) (M.shiftUnshift (E.cotensObj v n)).hom)))
  rw [M.comp_id] at hnat
  have hcot_id : E.cotensHom (V.id (V.shiftObj v)) (M.id n) = M.id (E.cotensObj (V.shiftObj v) n) := by
    have h0 := E.adjCotens_nat (V.id (V.shiftObj v)) (M.id (E.cotensObj (V.shiftObj v) n)) (M.id n)
      ((E.adjCotens (V.shiftObj v) (E.cotensObj (V.shiftObj v) n) n).symm (M.id _))
    rw [E.act_id, M.id_comp, M.comp_id,
      (E.adjCotens (V.shiftObj v) _ n).apply_symm_apply, M.id_comp, M.id_comp] at h0
    exact h0.symm
  rw [hcot_id, M.comp_id] at hnat
  rw [← hnat]
  apply congrArg (E.adjCotens (V.shiftObj v) m₂ n)
  rw [M.shift_comp, M.comp_assoc (M.shiftHom fm),
    adjCotens_symm_nat_left E (M.shiftHom fm),
    ← M.comp_assoc, ← M.comp_assoc, ← M.comp_assoc]
  congr 1
  rw [← V.shift_id v, E.shiftLeft_nat, M.comp_assoc, shiftRight_inv_nat, ← M.comp_assoc]

private theorem cotensShiftLeftMap_left_inv {V M : ShiftAddCat} (E : EnrichedShiftData V M)
    (v : V.Obj) (m n : M.Obj) (f : M.Hom m (E.cotensObj (V.shiftObj v) n)) :
    cotensShiftLeftMapInv E v m n (cotensShiftLeftMap E v m n f) = f := by
  unfold cotensShiftLeftMapInv cotensShiftLeftMap
  rw [M.shift_comp, M.comp_assoc (M.shiftHom (M.unshiftShift m).inv),
    M.shiftUnshift_nat, ← M.comp_assoc (M.shiftHom (M.unshiftShift m).inv),
    triangle_shift_inv, (M.shiftUnshift _).inv_hom, M.id_comp,
    (E.adjCotens v (M.shiftObj m) n).symm_apply_apply,
    ← M.comp_assoc, M.comp_assoc (E.shiftLeft v m).hom,
    ← M.comp_assoc (E.shiftRight v m).inv, (E.shiftRight v m).inv_hom, M.id_comp,
    (E.shiftLeft v m).hom_inv, M.id_comp,
    (E.adjCotens (V.shiftObj v) m n).apply_symm_apply]

private theorem cotensShiftLeftMap_right_inv {V M : ShiftAddCat} (E : EnrichedShiftData V M)
    (v : V.Obj) (m n : M.Obj) (g : M.Hom m (M.unshiftObj (E.cotensObj v n))) :
    cotensShiftLeftMap E v m n (cotensShiftLeftMapInv E v m n g) = g := by
  unfold cotensShiftLeftMap cotensShiftLeftMapInv
  rw [(E.adjCotens (V.shiftObj v) m n).symm_apply_apply,
    ← M.comp_assoc, M.comp_assoc (E.shiftRight v m).hom,
    ← M.comp_assoc (E.shiftLeft v m).inv, (E.shiftLeft v m).inv_hom, M.id_comp,
    (E.shiftRight v m).hom_inv, M.id_comp,
    (E.adjCotens v (M.shiftObj m) n).apply_symm_apply,
    M.unshift_comp, ← M.comp_assoc, ← unshiftShift_inv_nat,
    M.comp_assoc, M.triangle_unshift, (M.unshiftShift _).inv_hom, M.comp_id]

private theorem cotensShift_part2 {V M : ShiftAddCat} (E : EnrichedShiftData V M)
    (v : V.Obj) (n : M.Obj) :
    (M.comp (cotensShiftRightHom E v n) (cotensShiftRightInv E v n) = M.id _ ∧
     M.comp (cotensShiftRightInv E v n) (cotensShiftRightHom E v n) = M.id _) ∧
    (M.comp (cotensShiftLeftHom E v n) (cotensShiftLeftInv E v n) = M.id _ ∧
     M.comp (cotensShiftLeftInv E v n) (cotensShiftLeftHom E v n) = M.id _) ∧
    (∀ (m : M.Obj) (f : M.Hom m (E.cotensObj v (M.shiftObj n))),
      M.comp f (cotensShiftRightHom E v n) = cotensShiftRightMap E v m n f) ∧
    (∀ (m : M.Obj) (f : M.Hom m (E.cotensObj (V.shiftObj v) n)),
      M.comp f (cotensShiftLeftHom E v n) = cotensShiftLeftMap E v m n f) := by
  have hR_comp : ∀ (m : M.Obj) (f : M.Hom m (E.cotensObj v (M.shiftObj n))),
      M.comp f (cotensShiftRightHom E v n) = cotensShiftRightMap E v m n f := by
    intro m f
    unfold cotensShiftRightHom
    rw [cotensShiftRightMap_nat, M.comp_id]
  have hR_inv_comp : ∀ (m : M.Obj) (g : M.Hom m (M.shiftObj (E.cotensObj v n))),
      M.comp g (cotensShiftRightInv E v n) = cotensShiftRightMapInv E v m n g := by
    intro m g
    unfold cotensShiftRightInv
    rw [cotensShiftRightMapInv_nat, M.comp_id]
  have hL_comp : ∀ (m : M.Obj) (f : M.Hom m (E.cotensObj (V.shiftObj v) n)),
      M.comp f (cotensShiftLeftHom E v n) = cotensShiftLeftMap E v m n f := by
    intro m f
    unfold cotensShiftLeftHom
    rw [cotensShiftLeftMap_nat, M.comp_id]
  have hL_inv_comp : ∀ (m : M.Obj) (g : M.Hom m (M.unshiftObj (E.cotensObj v n))),
      M.comp g (cotensShiftLeftInv E v n) = cotensShiftLeftMapInv E v m n g := by
    intro m g
    unfold cotensShiftLeftInv
    rw [cotensShiftLeftMapInv_nat, M.comp_id]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, hR_comp, hL_comp⟩
  · rw [hR_inv_comp]; exact cotensShiftRightMap_left_inv E v _ n (M.id _)
  · rw [hR_comp]; exact cotensShiftRightMap_right_inv E v _ n (M.id _)
  · rw [hL_inv_comp]; exact cotensShiftLeftMap_left_inv E v _ n (M.id _)
  · rw [hL_comp]; exact cotensShiftLeftMap_right_inv E v _ n (M.id _)

/-! ### Part 3: Exact Equivalence `SatisfiesEnrichedTC2 E ↔ EhomAntiComm E` -/

private def path1Act {V M : ShiftAddCat} (E : EnrichedShiftData V M) (v : V.Obj) (m : M.Obj) :
    M.Hom (E.actObj v m) (M.unshiftObj (E.actObj v (M.shiftObj m))) :=
  M.comp (E.actHom (V.shiftUnshift v).inv (M.id m))
    (M.comp (E.shiftLeft (V.unshiftObj v) m).hom
      (M.comp (E.shiftRight (V.unshiftObj v) m).inv (unshiftLeftHom E v (M.shiftObj m))))

private def path2Act {V M : ShiftAddCat} (E : EnrichedShiftData V M) (v : V.Obj) (m : M.Obj) :
    M.Hom (E.actObj v m) (M.unshiftObj (E.actObj v (M.shiftObj m))) :=
  M.comp (M.unshiftShift (E.actObj v m)).inv (M.unshiftHom (E.shiftRight v m).inv)

private theorem ehom_path1_eval {V M : ShiftAddCat} (E : EnrichedShiftData V M)
    (v : V.Obj) (m n : M.Obj) (h : M.Hom (E.actObj v (M.shiftObj m)) (M.shiftObj n)) :
    V.comp (E.adjEhom v (M.shiftObj m) (M.shiftObj n) h)
      (V.comp (ehomShiftRightHom E (M.shiftObj m) n)
        (V.comp (V.shiftHom (ehomShiftLeftHom E m n)) (V.shiftUnshift (E.ehomObj m n)).hom)) =
    E.adjEhom v m n
      (M.comp (path1Act E v m) (M.comp (M.unshiftHom h) (M.unshiftShift n).hom)) := by
  have h1 := (ehomShift_part1 E (M.shiftObj m) n).2.2.1 v
    (E.adjEhom v (M.shiftObj m) (M.shiftObj n) h)
  have h2 := (ehomShift_part1 E m n).2.2.2 (V.unshiftObj v)
    (E.adjEhom (V.unshiftObj v) (M.shiftObj m) n
      (M.comp (unshiftLeftHom E v (M.shiftObj m))
        (M.comp (M.unshiftHom h) (M.unshiftShift n).hom)))
  rw [← V.comp_assoc, h1]
  unfold ehomShiftRightMap
  rw [(E.adjEhom v (M.shiftObj m) (M.shiftObj n)).symm_apply_apply,
    V.comp_assoc, ← V.comp_assoc (V.shiftHom _), ← V.shift_comp, h2]
  unfold ehomShiftLeftMap
  rw [(E.adjEhom (V.unshiftObj v) (M.shiftObj m) n).symm_apply_apply,
    V.shift_comp, V.comp_assoc, V.shiftUnshift_nat, triangle_shift_inv,
    ← V.comp_assoc (V.shiftUnshift (V.shiftObj (V.unshiftObj v))).inv,
    (V.shiftUnshift (V.shiftObj (V.unshiftObj v))).inv_hom, V.id_comp]
  have hnat := E.adjEhom_nat (V.shiftUnshift v).inv (M.id m) (M.id n)
    (M.comp (M.comp (E.shiftLeft (V.unshiftObj v) m).hom (E.shiftRight (V.unshiftObj v) m).inv)
      (M.comp (unshiftLeftHom E v (M.shiftObj m))
        (M.comp (M.unshiftHom h) (M.unshiftShift n).hom)))
  rw [M.comp_id] at hnat
  have hehom_id : E.ehomHom (M.id m) (M.id n) = V.id (E.ehomObj m n) := by
    have h0 := E.adjEhom_nat (V.id (E.ehomObj m n)) (M.id m) (M.id n)
      ((E.adjEhom (E.ehomObj m n) m n).symm (V.id (E.ehomObj m n)))
    rw [E.act_id, M.id_comp, M.comp_id,
      (E.adjEhom (E.ehomObj m n) m n).apply_symm_apply, V.id_comp, V.id_comp] at h0
    exact h0.symm
  rw [hehom_id, V.comp_id] at hnat
  rw [← hnat]
  apply congrArg (E.adjEhom v m n)
  unfold path1Act
  rw [M.comp_assoc, M.comp_assoc, M.comp_assoc, M.comp_assoc]

private theorem ehom_path2_eval {V M : ShiftAddCat} (E : EnrichedShiftData V M)
    (v : V.Obj) (m n : M.Obj) (h : M.Hom (E.actObj v (M.shiftObj m)) (M.shiftObj n)) :
    V.comp (E.adjEhom v (M.shiftObj m) (M.shiftObj n) h)
      (V.comp (ehomShiftLeftHom E m (M.shiftObj n))
        (V.comp (V.unshiftHom (ehomShiftRightHom E m n)) (V.unshiftShift (E.ehomObj m n)).hom)) =
    E.adjEhom v m n
      (M.comp (path2Act E v m) (M.comp (M.unshiftHom h) (M.unshiftShift n).hom)) := by
  have h1 := (ehomShift_part1 E m (M.shiftObj n)).2.2.2 v
    (E.adjEhom v (M.shiftObj m) (M.shiftObj n) h)
  have h2 := (ehomShift_part1 E m n).2.2.1 (V.shiftObj v)
    (E.adjEhom (V.shiftObj v) m (M.shiftObj n)
      (M.comp (M.comp (E.shiftLeft v m).hom (E.shiftRight v m).inv) h))
  rw [← V.comp_assoc, h1]
  unfold ehomShiftLeftMap
  rw [(E.adjEhom v (M.shiftObj m) (M.shiftObj n)).symm_apply_apply,
    V.comp_assoc, ← V.comp_assoc (V.unshiftHom _), ← V.unshift_comp, h2]
  unfold ehomShiftRightMap
  rw [(E.adjEhom (V.shiftObj v) m (M.shiftObj n)).symm_apply_apply,
    V.unshift_comp, V.comp_assoc, V.unshiftShift_nat, triangle_unshift_inv,
    ← V.comp_assoc (V.unshiftShift (V.unshiftObj (V.shiftObj v))).inv,
    (V.unshiftShift (V.unshiftObj (V.shiftObj v))).inv_hom, V.id_comp]
  have hnat := E.adjEhom_nat (V.unshiftShift v).inv (M.id m) (M.id n)
    (M.comp (unshiftLeftHom E (V.shiftObj v) m)
      (M.comp (M.unshiftHom (M.comp (M.comp (E.shiftLeft v m).hom (E.shiftRight v m).inv) h))
        (M.unshiftShift n).hom))
  rw [M.comp_id] at hnat
  have hehom_id : E.ehomHom (M.id m) (M.id n) = V.id (E.ehomObj m n) := by
    have h0 := E.adjEhom_nat (V.id (E.ehomObj m n)) (M.id m) (M.id n)
      ((E.adjEhom (E.ehomObj m n) m n).symm (V.id (E.ehomObj m n)))
    rw [E.act_id, M.id_comp, M.comp_id,
      (E.adjEhom (E.ehomObj m n) m n).apply_symm_apply, V.id_comp, V.id_comp] at h0
    exact h0.symm
  rw [hehom_id, V.comp_id] at hnat
  rw [← hnat]
  apply congrArg (E.adjEhom v m n)
  have hpath2 : M.comp (E.actHom (V.unshiftShift v).inv (M.id m))
      (M.comp (unshiftLeftHom E (V.shiftObj v) m)
        (M.unshiftHom (M.comp (E.shiftLeft v m).hom (E.shiftRight v m).inv))) =
      path2Act E v m := by
    unfold path2Act unshiftLeftHom
    rw [M.unshift_comp, M.comp_assoc, M.comp_assoc,
      ← M.comp_assoc (E.actHom (V.unshiftShift v).inv _),
      unshiftShift_inv_nat, M.comp_assoc, ← M.unshift_comp,
      ← M.unshift_comp, ← M.unshift_comp]
    congr 1
    apply congrArg M.unshiftHom
    rw [← M.comp_assoc, ← M.comp_assoc, shiftLeft_inv_nat, M.comp_assoc,
      M.comp_assoc (E.shiftLeft v m).inv, ← M.comp_assoc (E.actHom _ _),
      ← E.act_comp, triangle_shift_inv, (V.shiftUnshift _).inv_hom, M.id_comp, E.act_id,
      M.id_comp, ← M.comp_assoc, (E.shiftLeft v m).inv_hom, M.id_comp]
  rw [M.unshift_comp, M.comp_assoc (M.unshiftHom (M.comp (E.shiftLeft v m).hom _)),
    ← M.comp_assoc (unshiftLeftHom _ _ _), ← M.comp_assoc (E.actHom (V.unshiftShift v).inv _),
    hpath2]

private theorem shift_path1Act {V M : ShiftAddCat} (E : EnrichedShiftData V M)
    (v : V.Obj) (m : M.Obj) :
    M.comp (M.shiftHom (path1Act E v m)) (M.shiftUnshift (E.actObj v (M.shiftObj m))).hom =
    M.comp (M.shiftHom (E.actHom (V.shiftUnshift v).inv (M.id m)))
      (M.comp (M.shiftHom (E.shiftLeft (V.unshiftObj v) m).hom)
        (M.comp (M.shiftHom (E.shiftRight (V.unshiftObj v) m).inv)
          (M.comp (E.shiftLeft (V.unshiftObj v) (M.shiftObj m)).inv
            (E.actHom (V.shiftUnshift v).hom (M.id (M.shiftObj m)))))) := by
  unfold path1Act unshiftLeftHom
  rw [M.shift_comp, M.shift_comp, M.shift_comp, M.shift_comp,
    M.comp_assoc, M.comp_assoc, M.comp_assoc, M.comp_assoc,
    M.shiftUnshift_nat, ← M.comp_assoc (M.shiftHom (M.unshiftShift _).inv),
    triangle_shift_inv, (M.shiftUnshift _).inv_hom, M.id_comp]

private theorem shift_path2Act {V M : ShiftAddCat} (E : EnrichedShiftData V M)
    (v : V.Obj) (m : M.Obj) :
    M.comp (M.shiftHom (path2Act E v m)) (M.shiftUnshift (E.actObj v (M.shiftObj m))).hom =
    (E.shiftRight v m).inv := by
  unfold path2Act
  rw [M.shift_comp, M.comp_assoc, M.shiftUnshift_nat, ← M.comp_assoc,
    triangle_shift_inv, (M.shiftUnshift _).inv_hom, M.id_comp]

private theorem tc2_implies_path1_eq_neg_path2 {V M : ShiftAddCat} (E : EnrichedShiftData V M)
    (hTC2 : SatisfiesEnrichedTC2 E) (v : V.Obj) (m : M.Obj) :
    path1Act E v m = M.neg (path2Act E v m) := by
  apply shiftHom_injective M
  rw [shift_neg]
  have hiso : ∀ (f g : M.Hom (M.shiftObj (E.actObj v m))
        (M.shiftObj (M.unshiftObj (E.actObj v (M.shiftObj m))))),
      M.comp f (M.shiftUnshift (E.actObj v (M.shiftObj m))).hom =
      M.comp g (M.shiftUnshift (E.actObj v (M.shiftObj m))).hom → f = g := by
    intro f g heq
    calc
      f = M.comp f (M.id _) := (M.comp_id f).symm
      _ = M.comp f (M.comp (M.shiftUnshift _).hom (M.shiftUnshift _).inv) := by
            rw [(M.shiftUnshift _).hom_inv]
      _ = M.comp (M.comp f (M.shiftUnshift _).hom) (M.shiftUnshift _).inv := (M.comp_assoc _ _ _).symm
      _ = M.comp (M.comp g (M.shiftUnshift _).hom) (M.shiftUnshift _).inv := by rw [heq]
      _ = M.comp g (M.comp (M.shiftUnshift _).hom (M.shiftUnshift _).inv) := M.comp_assoc _ _ _
      _ = g := by rw [(M.shiftUnshift _).hom_inv, M.comp_id]
  apply hiso
  rw [shift_path1Act, neg_comp, shift_path2Act]
  have hmid : M.comp (M.shiftHom (E.shiftLeft (V.unshiftObj v) m).hom)
      (M.comp (M.shiftHom (E.shiftRight (V.unshiftObj v) m).inv)
        (E.shiftLeft (V.unshiftObj v) (M.shiftObj m)).inv) =
      M.neg (E.shiftRight (V.shiftObj (V.unshiftObj v)) m).inv := by
    have h0 := hTC2 (V.unshiftObj v) m
    have h1 := congrArg (fun k => M.comp (E.shiftRight (V.shiftObj (V.unshiftObj v)) m).inv
      (M.comp k (M.comp (M.shiftHom (E.shiftRight (V.unshiftObj v) m).inv)
        (E.shiftLeft (V.unshiftObj v) (M.shiftObj m)).inv))) h0
    rw [neg_comp, comp_neg,
      M.comp_assoc (E.shiftRight _ _).hom,
      ← M.comp_assoc (E.shiftRight _ _).inv (E.shiftRight _ _).hom,
      (E.shiftRight _ _).inv_hom, M.id_comp] at h1
    rw [M.comp_assoc (E.shiftLeft _ _).hom,
      ← M.comp_assoc (M.shiftHom (E.shiftRight _ _).hom), ← M.shift_comp,
      (E.shiftRight _ _).hom_inv, M.shift_id, M.id_comp,
      (E.shiftLeft _ _).hom_inv, M.comp_id] at h1
    have hnn : ∀ {X Y : M.Obj} (f : M.Hom X Y), M.neg (M.neg f) = f := fun f =>
      (neg_unique M.toAddCat (M.neg_add f)).symm
    have h2 := congrArg M.neg h1
    rw [hnn] at h2
    exact h2.symm
  rw [← M.comp_assoc (M.shiftHom (E.shiftRight _ _).inv),
    ← M.comp_assoc (M.shiftHom (E.shiftLeft _ _).hom),
    hmid, neg_comp, comp_neg, ← M.comp_assoc, ← M.shift_id m, shiftRight_inv_nat,
    M.comp_assoc, ← E.act_comp, (V.shiftUnshift v).inv_hom, M.shift_id, M.id_comp,
    E.act_id, M.comp_id]

private theorem tc2_iff_ehomAntiComm {V M : ShiftAddCat} (E : EnrichedShiftData V M) :
    SatisfiesEnrichedTC2 E ↔ EhomAntiComm E := by
  constructor
  · intro hTC2 m n
    let v := E.ehomObj (M.shiftObj m) (M.shiftObj n)
    let h := (E.adjEhom v (M.shiftObj m) (M.shiftObj n)).symm (V.id v)
    have hid : E.adjEhom v (M.shiftObj m) (M.shiftObj n) h = V.id v :=
      (E.adjEhom v (M.shiftObj m) (M.shiftObj n)).apply_symm_apply (V.id v)
    have hp1 := ehom_path1_eval E v m n h
    have hp2 := ehom_path2_eval E v m n h
    rw [hid, V.id_comp] at hp1 hp2
    rw [hp1, hp2, tc2_implies_path1_eq_neg_path2 E hTC2 v m, neg_comp, adjEhom_neg]
  · intro hAnti w m
    let v := V.shiftObj w
    let n := E.actObj v m
    let h := (E.shiftRight v m).hom
    have hp1 := ehom_path1_eval E v m n h
    have hp2 := ehom_path2_eval E v m n h
    rw [hAnti m n, comp_neg, hp2, ← adjEhom_neg] at hp1
    have hact := (E.adjEhom v m n).injective hp1
    rw [← neg_comp] at hact
    have hright_inv : M.comp (M.comp (M.unshiftHom h) (M.unshiftShift n).hom)
        (M.comp (M.unshiftShift n).inv (M.unshiftHom (E.shiftRight v m).inv)) = M.id _ := by
      rw [M.comp_assoc, ← M.comp_assoc (M.unshiftShift n).hom, (M.unshiftShift n).hom_inv,
        M.id_comp, ← M.unshift_comp, (E.shiftRight v m).hom_inv, M.unshift_id]
    have hpath : path1Act E v m = M.neg (path2Act E v m) := by
      calc
        path1Act E v m = M.comp (path1Act E v m) (M.id _) := (M.comp_id _).symm
        _ = M.comp (M.comp (path1Act E v m) (M.comp (M.unshiftHom h) (M.unshiftShift n).hom))
              (M.comp (M.unshiftShift n).inv (M.unshiftHom (E.shiftRight v m).inv)) := by
              rw [M.comp_assoc, hright_inv]
        _ = M.comp (M.comp (M.neg (path2Act E v m)) (M.comp (M.unshiftHom h) (M.unshiftShift n).hom))
              (M.comp (M.unshiftShift n).inv (M.unshiftHom (E.shiftRight v m).inv)) := by
              rw [hact]
        _ = M.comp (M.neg (path2Act E v m)) (M.id _) := by rw [M.comp_assoc, hright_inv]
        _ = M.neg (path2Act E v m) := M.comp_id _
    have hsh := congrArg (fun k => M.comp (M.shiftHom k) (M.shiftUnshift (E.actObj v (M.shiftObj m))).hom) hpath
    rw [shift_path1Act, shift_neg, neg_comp, shift_path2Act] at hsh
    have hbase : M.comp (M.shiftHom (E.shiftLeft (V.unshiftObj v) m).hom)
        (M.comp (M.shiftHom (E.shiftRight (V.unshiftObj v) m).inv)
          (E.shiftLeft (V.unshiftObj v) (M.shiftObj m)).inv) =
        M.neg (E.shiftRight (V.shiftObj (V.unshiftObj v)) m).inv := by
      have h1 := congrArg (fun k =>
        M.comp (M.shiftHom (E.actHom (V.shiftUnshift v).hom (M.id m)))
          (M.comp k (E.actHom (V.shiftUnshift v).inv (M.id (M.shiftObj m))))) hsh
      rw [M.comp_assoc, M.comp_assoc, M.comp_assoc, M.comp_assoc,
        ← M.comp_assoc (M.shiftHom (E.actHom (V.shiftUnshift v).hom _)),
        ← M.shift_comp, ← E.act_comp, (V.shiftUnshift v).hom_inv, M.id_comp, E.act_id,
        M.shift_id, M.id_comp,
        ← E.act_comp, (V.shiftUnshift v).hom_inv, M.id_comp, E.act_id, M.comp_id] at h1
      rw [neg_comp, comp_neg, ← M.comp_assoc (M.shiftHom (E.actHom (V.shiftUnshift v).hom _)),
        ← M.shift_id m, shiftRight_inv_nat,
        M.comp_assoc (E.shiftRight _ m).inv, ← E.act_comp, (V.shiftUnshift v).hom_inv,
        M.shift_id, M.id_comp, E.act_id, M.comp_id] at h1
      exact h1
    have htrans : M.comp (M.shiftHom (E.shiftLeft w m).hom)
        (M.comp (M.shiftHom (E.shiftRight w m).inv)
          (E.shiftLeft w (M.shiftObj m)).inv) =
        M.neg (E.shiftRight (V.shiftObj w) m).inv := by
      have hu := V.unshiftShift w
      have h1 := congrArg (fun k =>
        M.comp (M.shiftHom (E.actHom (V.shiftHom hu.inv) (M.id m)))
          (M.comp k (E.actHom (V.shiftHom hu.hom) (M.id (M.shiftObj m))))) hbase
      rw [M.comp_assoc, M.comp_assoc,
        ← M.comp_assoc (M.shiftHom (E.actHom (V.shiftHom hu.inv) (M.id m))),
        ← M.shift_comp, E.shiftLeft_nat, M.shift_comp,
        M.comp_assoc, ← M.comp_assoc (M.shiftHom (M.shiftHom _)),
        ← M.shift_comp, shiftRight_inv_nat, M.shift_comp,
        M.comp_assoc, ← M.comp_assoc (M.shiftHom (E.actHom _ _)),
        shiftLeft_inv_nat, M.comp_assoc, ← E.act_comp, ← V.shift_comp,
        hu.inv_hom, V.shift_id, M.shift_id, M.id_comp, E.act_id, M.comp_id] at h1
      rw [neg_comp, comp_neg, ← M.comp_assoc (M.shiftHom (E.actHom (V.shiftHom hu.inv) (M.id m))),
        ← M.shift_id m, shiftRight_inv_nat,
        M.comp_assoc (E.shiftRight (V.shiftObj w) m).inv, ← E.act_comp, ← V.shift_comp,
        hu.inv_hom, V.shift_id, M.shift_id, M.id_comp, E.act_id, M.comp_id] at h1
      exact h1
    have hfin := congrArg (fun k =>
      M.comp (E.shiftRight (V.shiftObj w) m).hom
        (M.comp k (M.comp (E.shiftLeft w (M.shiftObj m)).hom
          (M.shiftHom (E.shiftRight w m).hom)))) htrans
    rw [M.comp_assoc, M.comp_assoc,
      ← M.comp_assoc (E.shiftLeft w (M.shiftObj m)).inv, (E.shiftLeft w (M.shiftObj m)).inv_hom,
      M.id_comp, ← M.shift_comp, (E.shiftRight w m).inv_hom, M.shift_id, M.comp_id] at hfin
    rw [neg_comp, comp_neg, ← M.comp_assoc, (E.shiftRight (V.shiftObj w) m).hom_inv,
      M.id_comp] at hfin
    have hneg := congrArg M.neg hfin
    have hnn : ∀ {X Y : M.Obj} (f : M.Hom X Y), M.neg (M.neg f) = f := fun f =>
      (neg_unique M.toAddCat (M.neg_add f)).symm
    rw [hnn] at hneg
    exact hneg.symm

/-! ### Part 4: Base-Change / Restriction Preserves Enriched TC2 -/

private theorem restrict_preserves_tc2 {W V M : ShiftAddCat}
    (A : ShiftAdjunction W V) (E : EnrichedShiftData V M)
    (hTC2 : SatisfiesEnrichedTC2 E) :
    SatisfiesEnrichedTC2 (restrictEnriched A E) := by
  intro w m
  change M.comp (M.comp (E.actHom (A.FShift w).hom (M.id (M.shiftObj m)))
      (E.shiftLeft (A.FObj w) (M.shiftObj m)).hom)
      (M.shiftHom (E.shiftRight (A.FObj w) m).hom) =
    M.neg (M.comp (E.shiftRight (A.FObj (W.shiftObj w)) m).hom
      (M.shiftHom (M.comp (E.actHom (A.FShift w).hom (M.id m))
        (E.shiftLeft (A.FObj w) m).hom)))
  rw [M.comp_assoc, hTC2 (A.FObj w) m, comp_neg, ← M.comp_assoc,
    ← M.shift_id m, E.shiftRight_nat, M.comp_assoc, ← M.shift_comp]

/-! ### Parts 5 & 6: Positive (`koszulEnriched`) & Negative (`naiveEnriched`) Witnesses -/

private theorem int_emod_two (a : Int) : a % 2 = 0 ∨ a % 2 = 1 := by
  have h0 : 0 ≤ a % 2 := Int.emod_nonneg a (by decide)
  have h2 : a % 2 < 2 := Int.emod_lt_of_pos a (by decide)
  cases h : a % 2 with
  | ofNat n =>
    match n with
    | 0 => exact Or.inl rfl
    | 1 => exact Or.inr rfl
    | k + 2 =>
      rw [h] at h2
      exact False.elim ((Int.not_lt.mpr (Int.ofNat_le.mpr (Nat.le_add_left 2 k))) h2)
  | negSucc n =>
    rw [h] at h0
    exact False.elim ((Int.not_le.mpr (Int.negSucc_lt_zero n)) h0)

private theorem koszulSign_succ (a : Int) : koszulSign (a + 1) = -koszulSign a := by
  unfold koszulSign
  rcases int_emod_two a with h | h
  · have h1 : (a + 1) % 2 = 1 := by
      rw [Int.add_emod, h]
      rfl
    simp [h, h1]
  · have h1 : (a + 1) % 2 = 0 := by
      rw [Int.add_emod, h]
      rfl
    simp [h, h1]

private theorem koszulEnriched_tc2 : SatisfiesEnrichedTC2 koszulEnriched := by
  intro (v : Int) (m : Int)
  apply Subtype.ext
  change (1 : Int) * koszulSign v = -(koszulSign (v + 1) * (1 : Int))
  rw [Int.one_mul, Int.mul_one, koszulSign_succ, Int.neg_neg]

private theorem naiveEnriched_not_tc2 : ¬ SatisfiesEnrichedTC2 naiveEnriched := by
  intro hTC2
  have h0 := hTC2 (0 : Int) (0 : Int)
  have hval := congrArg Subtype.val h0
  change (1 : Int) * (1 : Int) = -((1 : Int) * (1 : Int)) at hval
  cases hval

/-! ### Main Theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_103236.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro V M E m n
    exact ehomShift_part1 E m n
  · intro V M E v n
    exact cotensShift_part2 E v n
  · intro V M E
    exact tc2_iff_ehomAntiComm E
  · intro W V M A E hTC2
    exact restrict_preserves_tc2 A E hTC2
  · refine ⟨koszulEnriched_tc2, (tc2_iff_ehomAntiComm koszulEnriched).mp koszulEnriched_tc2, ?_⟩
    intro h
    have hval := congrArg Subtype.val h
    change (1 : Int) = -(1 : Int) at hval
    cases hval
  · refine ⟨naiveEnriched_not_tc2, ?_⟩
    intro hAnti
    exact naiveEnriched_not_tc2 ((tc2_iff_ehomAntiComm naiveEnriched).mpr hAnti)
