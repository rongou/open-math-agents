import OMAStatements.S_mo_345634

namespace OMA.P_mo_345634

open OMA.S_mo_345634

private def lift {K : HomotopyCatWithRel} {P X Y : K.Obj}
    (w : GProjWitness K P) (s : K.HomK X Y) (hs : K.IsGQis s) (f : K.HomK P Y) :
    K.HomK P X :=
  (w.postCompEquiv s hs).invFun f

private theorem lift_spec {K : HomotopyCatWithRel} {P X Y : K.Obj}
    (w : GProjWitness K P) (s : K.HomK X Y) (hs : K.IsGQis s) (f : K.HomK P Y) :
    K.compK (lift w s hs f) s = f := by
  rw [← w.postCompEquiv_toFun s hs]
  exact (w.postCompEquiv s hs).right_inv f

private theorem lift_unique {K : HomotopyCatWithRel} {P X Y : K.Obj}
    (w : GProjWitness K P) (s : K.HomK X Y) (hs : K.IsGQis s) {g : K.HomK P X} {f : K.HomK P Y}
    (h : K.compK g s = f) : g = lift w s hs f := by
  have h1 : (w.postCompEquiv s hs).toFun g = f := by
    rw [w.postCompEquiv_toFun]
    exact h
  have h2 := congrArg (w.postCompEquiv s hs).invFun h1
  rw [(w.postCompEquiv s hs).left_inv g] at h2
  exact h2

private def resEquiv (K : HomotopyCatWithRel) (X Y : K.Obj) (P P' : GProperRes K X) :
    Equiv (K.HomK P.obj Y) (K.HomK P'.obj Y) :=
  let u : K.HomK P.obj P'.obj := lift P.gproj P'.aug P'.aug_gqis P.aug
  let v : K.HomK P'.obj P.obj := lift P'.gproj P.aug P.aug_gqis P'.aug
  have huv : K.compK u v = K.idK P.obj := by
    have h1 : K.compK (K.compK u v) P.aug = P.aug := by
      rw [K.compK_assoc, lift_spec, lift_spec]
    have h2 : K.compK (K.idK P.obj) P.aug = P.aug := K.idK_compK P.aug
    exact (lift_unique P.gproj P.aug P.aug_gqis h1).trans
      (lift_unique P.gproj P.aug P.aug_gqis h2).symm
  have hvu : K.compK v u = K.idK P'.obj := by
    have h1 : K.compK (K.compK v u) P'.aug = P'.aug := by
      rw [K.compK_assoc, lift_spec, lift_spec]
    have h2 : K.compK (K.idK P'.obj) P'.aug = P'.aug := K.idK_compK P'.aug
    exact (lift_unique P'.gproj P'.aug P'.aug_gqis h1).trans
      (lift_unique P'.gproj P'.aug P'.aug_gqis h2).symm
  { toFun := fun f => K.compK v f
    invFun := fun g => K.compK u g
    left_inv := fun f => by dsimp only; rw [← K.compK_assoc, huv, K.idK_compK]
    right_inv := fun g => by dsimp only; rw [← K.compK_assoc, hvu, K.idK_compK] }

private theorem part1 (K : HomotopyCatWithRel) (X Y : K.Obj) (P P' : GProperRes K X) :
    Nonempty (Equiv (K.HomK P.obj Y) (K.HomK P'.obj Y)) :=
  ⟨resEquiv K X Y P P'⟩

private theorem part2_id (K : HomotopyCatWithRel) (R : GResAssignment K) (X : K.Obj) :
    relLocMap K R (K.idK X) = relDerivedId K R X := by
  symm
  apply lift_unique (R.res X).gproj (R.res X).aug (R.res X).aug_gqis
  dsimp only [relDerivedId]
  rw [K.idK_compK, K.compK_idK]

private theorem part2_comp (K : HomotopyCatWithRel) (R : GResAssignment K)
    {X Y Z : K.Obj} (f : K.HomK X Y) (g : K.HomK Y Z) :
    relLocMap K R (K.compK f g) =
    relDerivedComp K R (relLocMap K R f) (relLocMap K R g) := by
  symm
  apply lift_unique (R.res X).gproj (R.res Z).aug (R.res Z).aug_gqis
  dsimp only [relDerivedComp, relLocMap]
  rw [K.compK_assoc]
  have h1 : K.compK (lift (R.res Y).gproj (R.res Z).aug (R.res Z).aug_gqis
      (K.compK (R.res Y).aug g)) (R.res Z).aug = K.compK (R.res Y).aug g :=
    lift_spec (R.res Y).gproj (R.res Z).aug (R.res Z).aug_gqis _
  change K.compK (lift (R.res X).gproj (R.res Y).aug (R.res Y).aug_gqis
      (K.compK (R.res X).aug f))
    (K.compK (lift (R.res Y).gproj (R.res Z).aug (R.res Z).aug_gqis
      (K.compK (R.res Y).aug g)) (R.res Z).aug) =
    K.compK (R.res X).aug (K.compK f g)
  rw [h1, ← K.compK_assoc]
  have h2 : K.compK (lift (R.res X).gproj (R.res Y).aug (R.res Y).aug_gqis
      (K.compK (R.res X).aug f)) (R.res Y).aug = K.compK (R.res X).aug f :=
    lift_spec (R.res X).gproj (R.res Y).aug (R.res Y).aug_gqis _
  rw [h2, K.compK_assoc]

private theorem part2_inv (K : HomotopyCatWithRel) (R : GResAssignment K)
    {X Y : K.Obj} (s : K.HomK X Y) (hs : K.IsGQis s) :
    ∃ v : RelDerivedHom K R Y X,
      relDerivedComp K R (relLocMap K R s) v = relDerivedId K R X ∧
      relDerivedComp K R v (relLocMap K R s) = relDerivedId K R Y := by
  let s' : K.HomK (R.res X).obj Y := K.compK (R.res X).aug s
  have hs' : K.IsGQis s' := K.gqis_comp (R.res X).aug_gqis hs
  let q : K.HomK (R.res X).obj (R.res Y).obj := relLocMap K R s
  let v : K.HomK (R.res Y).obj (R.res X).obj := lift (R.res Y).gproj s' hs' (R.res Y).aug
  have hv : K.compK v s' = (R.res Y).aug := lift_spec (R.res Y).gproj s' hs' (R.res Y).aug
  have hq : K.compK q (R.res Y).aug = s' :=
    lift_spec (R.res X).gproj (R.res Y).aug (R.res Y).aug_gqis s'
  refine ⟨v, ?_, ?_⟩
  · have h1 : K.compK (K.compK q v) s' = s' := by
      rw [K.compK_assoc, hv, hq]
    have h2 : K.compK (K.idK (R.res X).obj) s' = s' := K.idK_compK s'
    exact (lift_unique (R.res X).gproj s' hs' h1).trans
      (lift_unique (R.res X).gproj s' hs' h2).symm
  · have h1 : K.compK (K.compK v q) (R.res Y).aug = (R.res Y).aug := by
      rw [K.compK_assoc, hq, hv]
    have h2 : K.compK (K.idK (R.res Y).obj) (R.res Y).aug = (R.res Y).aug :=
      K.idK_compK (R.res Y).aug
    exact (lift_unique (R.res Y).gproj (R.res Y).aug (R.res Y).aug_gqis h1).trans
      (lift_unique (R.res Y).gproj (R.res Y).aug (R.res Y).aug_gqis h2).symm

private def relExtEquiv (K : HomotopyCatWithRel) (R : GResAssignment K)
    (M N : K.Obj) (P : GProperRes K M) (n : Nat) :
    Equiv (RelExt K P n N) (RelDerivedHom K R M (K.shift n N)) :=
  let e1 : Equiv (K.HomK P.obj (K.shift n N)) (K.HomK (R.res M).obj (K.shift n N)) :=
    resEquiv K M (K.shift n N) P (R.res M)
  let e2 : Equiv (K.HomK (R.res M).obj (K.shift n N))
      (K.HomK (R.res M).obj (R.res (K.shift n N)).obj) :=
    ((R.res M).gproj.postCompEquiv
      (R.res (K.shift n N)).aug (R.res (K.shift n N)).aug_gqis).symm
  e1.trans e2

private theorem part3 (K : HomotopyCatWithRel) (R : GResAssignment K)
    (M N : K.Obj) (P : GProperRes K M) (n : Nat) :
    Nonempty (Equiv (RelExt K P n N) (RelDerivedHom K R M (K.shift n N))) :=
  ⟨relExtEquiv K R M N P n⟩

private theorem part4 (K : HomotopyCatWithRel) (R : GResAssignment K)
    (G N : K.Obj) (w : GProjWitness K G) (n : Nat) :
    Nonempty (Equiv (RelDerivedHom K R G (K.shift n N)) (K.HomK G (K.shift n N))) :=
  let P : GProperRes K G := ⟨G, w, K.idK G, K.gqis_id G⟩
  ⟨(relExtEquiv K R G N P n).symm⟩

private theorem part5_rel_deg0 :
    ∃ u v : RelDerivedHom DualNumRelModel DualNumRelRes (0 : Nat)
      (DualNumRelModel.shift 0 (0 : Nat)), u ≠ v := by
  refine ⟨⟨false, Or.inr rfl⟩, ⟨true, Or.inl rfl⟩, ?_⟩
  intro h
  have hv := congrArg Subtype.val h
  cases hv

private theorem part5_rel_pos (n : Nat)
    (u v : RelDerivedHom DualNumRelModel DualNumRelRes (0 : Nat)
      (DualNumRelModel.shift (n + 1) (0 : Nat))) : u = v := by
  have hu : u.val = false := by
    rcases u.property with h | h
    · cases h
    · exact h
  have hv : v.val = false := by
    rcases v.property with h | h
    · cases h
    · exact h
  exact Subtype.ext (hu.trans hv.symm)

private theorem part5_abs_nonneg (n : Nat) :
    ∃ u v : DualNumAbsModel.HomK (0 : Nat) (DualNumAbsModel.shift n (0 : Nat)), u ≠ v := by
  refine ⟨⟨false, Or.inr rfl⟩, ⟨true, Or.inl (Nat.zero_le _)⟩, ?_⟩
  intro h
  have hv := congrArg Subtype.val h
  cases hv

private theorem part5_abs_neg (n : Nat)
    (u v : DualNumAbsModel.HomK ((n + 1 : Nat)) (0 : Nat)) : u = v := by
  have hu : u.val = false := by
    rcases u.property with h | h
    · exact False.elim (Nat.not_succ_le_zero n h)
    · exact h
  have hv : v.val = false := by
    rcases v.property with h | h
    · exact False.elim (Nat.not_succ_le_zero n h)
    · exact h
  exact Subtype.ext (hu.trans hv.symm)

private theorem part5_tate_nonneg (n : Nat) :
    ∃ u v : DualNumTateModel.HomK (0 : Nat) (DualNumTateModel.shift n (0 : Nat)), u ≠ v :=
  ⟨false, true, fun h => Bool.false_ne_true h⟩

private theorem part5_tate_neg (n : Nat) :
    ∃ u v : DualNumTateModel.HomK ((n + 1 : Nat)) (0 : Nat), u ≠ v :=
  ⟨false, true, fun h => Bool.false_ne_true h⟩

end OMA.P_mo_345634

theorem OMA.solution : type_of% @OMA.S_mo_345634.main :=
  ⟨OMA.P_mo_345634.part1,
   fun K R => ⟨OMA.P_mo_345634.part2_id K R,
               OMA.P_mo_345634.part2_comp K R,
               OMA.P_mo_345634.part2_inv K R⟩,
   OMA.P_mo_345634.part3,
   OMA.P_mo_345634.part4,
   ⟨OMA.P_mo_345634.part5_rel_deg0,
    OMA.P_mo_345634.part5_rel_pos,
    OMA.P_mo_345634.part5_abs_nonneg,
    OMA.P_mo_345634.part5_abs_neg,
    OMA.P_mo_345634.part5_tate_nonneg,
    OMA.P_mo_345634.part5_tate_neg⟩⟩
