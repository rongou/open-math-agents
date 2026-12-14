import OMAStatements.S_mo_388691

open OMA.S_mo_388691

namespace OMA.P_mo_388691

/-! ### Part 1: Basic Lemmas & Morita Equivalence from a Morita Idempotent -/

private theorem poActHom_ext {S : Pomonoid} {X Y : PoAct S} {f g : PoActHom X Y}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; funext x; exact h x

private def poActIsoTrans {S : Pomonoid} {X Y Z : PoAct S}
    (e1 : PoActIso X Y) (e2 : PoActIso Y Z) : PoActIso X Z where
  hom := poActComp e2.hom e1.hom
  inv := poActComp e1.inv e2.inv
  inv_hom := poActHom_ext fun x => by
    change e1.inv.toFun (e2.inv.toFun (e2.hom.toFun (e1.hom.toFun x))) = x
    have h2 := congrArg (fun φ : PoActHom Y Y => φ.toFun (e1.hom.toFun x)) e2.inv_hom
    have h1 := congrArg (fun φ : PoActHom X X => φ.toFun x) e1.inv_hom
    exact (congrArg e1.inv.toFun h2).trans h1
  hom_inv := poActHom_ext fun z => by
    change e2.hom.toFun (e1.hom.toFun (e1.inv.toFun (e2.inv.toFun z))) = z
    have h1 := congrArg (fun φ : PoActHom Y Y => φ.toFun (e2.inv.toFun z)) e1.hom_inv
    have h2 := congrArg (fun φ : PoActHom Z Z => φ.toFun z) e2.hom_inv
    exact (congrArg e2.hom.toFun h1).trans h2

private def poActFunctorMapIso {S T : Pomonoid} (F : PoActFunctor S T)
    {X Y : PoAct S} (e : PoActIso X Y) : PoActIso (F.obj X) (F.obj Y) where
  hom := F.map e.hom
  inv := F.map e.inv
  inv_hom := by rw [← F.map_comp, e.inv_hom, F.map_id]
  hom_inv := by rw [← F.map_comp, e.hom_inv, F.map_id]

private def cornerElem (S : Pomonoid) (m : MoritaIdempotent S) (s : S.Carrier) :
    (cornerPomonoid S m.e m.idem).Carrier :=
  ⟨S.mul (S.mul m.e s) m.e,
    by rw [← S.mul_assoc, ← S.mul_assoc, m.idem],
    by rw [S.mul_assoc, m.idem]⟩

private def conjElem (S : Pomonoid) (m : MoritaIdempotent S) (s : S.Carrier) :
    (cornerPomonoid S m.e m.idem).Carrier :=
  cornerElem S m (S.mul (S.mul m.v s) m.u)

private theorem conjElem_mul (S : Pomonoid) (m : MoritaIdempotent S) (s1 s2 : S.Carrier) :
    (cornerPomonoid S m.e m.idem).mul (conjElem S m s1) (conjElem S m s2) =
    conjElem S m (S.mul s1 s2) := by
  apply Subtype.ext
  change S.mul (S.mul (S.mul m.e (S.mul (S.mul m.v s1) m.u)) m.e)
               (S.mul (S.mul m.e (S.mul (S.mul m.v s2) m.u)) m.e) =
         S.mul (S.mul m.e (S.mul (S.mul m.v (S.mul s1 s2)) m.u)) m.e
  simp only [S.mul_assoc]
  rw [← S.mul_assoc m.e m.e, m.idem]
  have hmid : S.mul m.u (S.mul m.e (S.mul m.v (S.mul s2 (S.mul m.u m.e)))) =
              S.mul s2 (S.mul m.u m.e) := by
    rw [← S.mul_assoc m.u m.e, ← S.mul_assoc (S.mul m.u m.e) m.v, m.full, S.one_mul]
  rw [hmid]

private def moritaFObj (S : Pomonoid) (m : MoritaIdempotent S) (X : PoAct S) :
    PoAct (cornerPomonoid S m.e m.idem) where
  Carrier := { x : X.Carrier // X.act x m.e = x }
  le := fun a b => X.le a.1 b.1
  act := fun a t => ⟨X.act a.1 t.1, by rw [X.act_mul, t.2.2]⟩
  le_refl := fun a => X.le_refl a.1
  le_trans := fun h1 h2 => X.le_trans h1 h2
  le_antisymm := fun h1 h2 => Subtype.ext (X.le_antisymm h1 h2)
  act_one := fun a => Subtype.ext a.2
  act_mul := fun a t1 t2 => Subtype.ext (X.act_mul a.1 t1.1 t2.1)
  act_le := fun h1 h2 => X.act_le h1 h2

private def moritaF (S : Pomonoid) (m : MoritaIdempotent S) :
    PoActFunctor S (cornerPomonoid S m.e m.idem) where
  obj := moritaFObj S m
  map := fun f =>
    { toFun := fun a => ⟨f.toFun a.1, by rw [← f.map_act, a.2]⟩
      map_le := fun h => f.map_le h
      map_act := fun a t => Subtype.ext (f.map_act a.1 t.1) }
  map_id := fun _ => poActHom_ext fun _ => Subtype.ext rfl
  map_comp := fun _ _ => poActHom_ext fun _ => Subtype.ext rfl

private def moritaGObj (S : Pomonoid) (m : MoritaIdempotent S)
    (Y : PoAct (cornerPomonoid S m.e m.idem)) : PoAct S where
  Carrier := { y : Y.Carrier // Y.act y (conjElem S m S.one) = y }
  le := fun a b => Y.le a.1 b.1
  act := fun a s =>
    ⟨Y.act a.1 (conjElem S m s), by
      rw [Y.act_mul, conjElem_mul, S.mul_one]⟩
  le_refl := fun a => Y.le_refl a.1
  le_trans := fun h1 h2 => Y.le_trans h1 h2
  le_antisymm := fun h1 h2 => Subtype.ext (Y.le_antisymm h1 h2)
  act_one := fun a => Subtype.ext a.2
  act_mul := fun a s1 s2 => Subtype.ext (by
    change Y.act (Y.act a.1 (conjElem S m s1)) (conjElem S m s2) =
           Y.act a.1 (conjElem S m (S.mul s1 s2))
    rw [Y.act_mul, conjElem_mul])
  act_le := fun h1 h2 =>
    Y.act_le h1 (S.mul_le_mul (S.mul_le_mul (S.le_refl m.e)
      (S.mul_le_mul (S.mul_le_mul (S.le_refl m.v) h2) (S.le_refl m.u))) (S.le_refl m.e))

private def moritaG (S : Pomonoid) (m : MoritaIdempotent S) :
    PoActFunctor (cornerPomonoid S m.e m.idem) S where
  obj := moritaGObj S m
  map := fun g =>
    { toFun := fun a => ⟨g.toFun a.1, by rw [← g.map_act, a.2]⟩
      map_le := fun h => g.map_le h
      map_act := fun a s => Subtype.ext (g.map_act a.1 (conjElem S m s)) }
  map_id := fun _ => poActHom_ext fun _ => Subtype.ext rfl
  map_comp := fun _ _ => poActHom_ext fun _ => Subtype.ext rfl

private theorem moritaEquivOfIdem (S : Pomonoid) (m : MoritaIdempotent S) :
    Nonempty (PoActEquiv S (cornerPomonoid S m.e m.idem)) := by
  let T := cornerPomonoid S m.e m.idem
  let eu : T.Carrier := cornerElem S m m.u
  let ev : T.Carrier := cornerElem S m m.v
  have heu_f : T.mul eu (conjElem S m S.one) = eu := by
    apply Subtype.ext
    change S.mul (S.mul (S.mul m.e m.u) m.e) (S.mul (S.mul m.e (S.mul (S.mul m.v S.one) m.u)) m.e) =
           S.mul (S.mul m.e m.u) m.e
    rw [S.mul_one]
    simp only [S.mul_assoc]
    rw [← S.mul_assoc m.e m.e, m.idem]
    rw [← S.mul_assoc m.u m.e, ← S.mul_assoc (S.mul m.u m.e) m.v, m.full, S.one_mul]
  have heu_e : T.mul eu (conjElem S m m.e) = eu := by
    apply Subtype.ext
    change S.mul (S.mul (S.mul m.e m.u) m.e) (S.mul (S.mul m.e (S.mul (S.mul m.v m.e) m.u)) m.e) =
           S.mul (S.mul m.e m.u) m.e
    simp only [S.mul_assoc]
    rw [← S.mul_assoc m.e m.e, m.idem]
    rw [← S.mul_assoc m.u m.e, ← S.mul_assoc (S.mul m.u m.e) m.v, m.full, S.one_mul]
    rw [← S.mul_assoc m.e m.e, m.idem]
  have heu_ev : T.mul eu ev = T.one := by
    apply Subtype.ext
    change S.mul (S.mul (S.mul m.e m.u) m.e) (S.mul (S.mul m.e m.v) m.e) = m.e
    simp only [S.mul_assoc]
    rw [← S.mul_assoc m.e m.e, m.idem]
    rw [← S.mul_assoc m.u m.e, ← S.mul_assoc (S.mul m.u m.e) m.v, m.full, S.one_mul]
    exact m.idem
  have hev_eu : T.mul ev eu = conjElem S m m.e := by
    apply Subtype.ext
    change S.mul (S.mul (S.mul m.e m.v) m.e) (S.mul (S.mul m.e m.u) m.e) =
           S.mul (S.mul m.e (S.mul (S.mul m.v m.e) m.u)) m.e
    simp only [S.mul_assoc]
    rw [← S.mul_assoc m.e m.e, m.idem]
  have hev_conj : ∀ t : T.Carrier, T.mul (conjElem S m t.1) ev = T.mul ev t := by
    intro t
    apply Subtype.ext
    change S.mul (S.mul (S.mul m.e (S.mul (S.mul m.v t.1) m.u)) m.e) (S.mul (S.mul m.e m.v) m.e) =
           S.mul (S.mul (S.mul m.e m.v) m.e) t.1
    simp only [S.mul_assoc]
    rw [← S.mul_assoc m.e m.e, m.idem]
    rw [← S.mul_assoc m.u m.e, ← S.mul_assoc (S.mul m.u m.e) m.v, m.full, S.one_mul]
    rw [t.2.1, t.2.2]
  have hue_conj : ∀ s : S.Carrier,
      S.mul (S.mul m.u m.e) (conjElem S m s).1 = S.mul s (S.mul m.u m.e) := by
    intro s
    change S.mul (S.mul m.u m.e) (S.mul (S.mul m.e (S.mul (S.mul m.v s) m.u)) m.e) =
           S.mul s (S.mul m.u m.e)
    simp only [S.mul_assoc]
    rw [← S.mul_assoc m.e m.e, m.idem]
    rw [← S.mul_assoc m.u m.e, ← S.mul_assoc (S.mul m.u m.e) m.v, m.full, S.one_mul]
  have hconj_v : ∀ s : S.Carrier,
      S.mul (conjElem S m s).1 m.v = S.mul (S.mul m.e m.v) s := by
    intro s
    change S.mul (S.mul (S.mul m.e (S.mul (S.mul m.v s) m.u)) m.e) m.v =
           S.mul (S.mul m.e m.v) s
    simp only [S.mul_assoc]
    rw [← S.mul_assoc m.u m.e, m.full, S.mul_one]
  refine Nonempty.intro
    { toFun := moritaF S m
      invFun := moritaG S m
      unit := fun X =>
        { hom :=
            { toFun := fun x =>
                ⟨⟨X.act x (S.mul m.u m.e), by rw [X.act_mul, S.mul_assoc, m.idem]⟩,
                 Subtype.ext (by
                   change X.act (X.act x (S.mul m.u m.e)) (conjElem S m S.one).1 =
                          X.act x (S.mul m.u m.e)
                   rw [X.act_mul, hue_conj S.one, S.one_mul])⟩
              map_le := fun h => X.act_le h (S.le_refl _)
              map_act := fun x s => Subtype.ext (Subtype.ext (by
                change X.act (X.act x s) (S.mul m.u m.e) =
                       X.act (X.act x (S.mul m.u m.e)) (conjElem S m s).1
                rw [X.act_mul, X.act_mul, hue_conj s])) }
          inv :=
            { toFun := fun z => X.act z.1.1 m.v
              map_le := fun h => X.act_le h (S.le_refl _)
              map_act := fun z s => by
                change X.act (X.act z.1.1 (conjElem S m s).1) m.v = X.act (X.act z.1.1 m.v) s
                rw [X.act_mul, hconj_v s, ← X.act_mul, ← X.act_mul, z.1.2] }
          inv_hom := poActHom_ext fun x => by
            change X.act (X.act x (S.mul m.u m.e)) m.v = x
            rw [X.act_mul, m.full, X.act_one]
          hom_inv := poActHom_ext fun z => Subtype.ext (Subtype.ext (by
            change X.act (X.act z.1.1 m.v) (S.mul m.u m.e) = z.1.1
            have hz := congrArg Subtype.val z.2
            change X.act z.1.1 (conjElem S m S.one).1 = z.1.1 at hz
            rw [← hz, X.act_mul, X.act_mul]
            congr 1
            change S.mul (S.mul (S.mul m.e (S.mul (S.mul m.v S.one) m.u)) m.e)
                         (S.mul m.v (S.mul m.u m.e)) =
                   S.mul (S.mul m.e (S.mul (S.mul m.v S.one) m.u)) m.e
            rw [S.mul_one]
            simp only [S.mul_assoc]
            rw [← S.mul_assoc m.u m.e, ← S.mul_assoc (S.mul m.u m.e) m.v, m.full, S.one_mul])) }
      unit_nat := fun {X Y} f => poActHom_ext fun x => Subtype.ext (Subtype.ext (by
        exact (f.map_act x (S.mul m.u m.e)).symm))
      counit := fun Y =>
        { hom :=
            { toFun := fun z => Y.act z.1.1 ev
              map_le := fun h => Y.act_le h (T.le_refl _)
              map_act := fun z t => by
                change Y.act (Y.act z.1.1 (conjElem S m t.1)) ev = Y.act (Y.act z.1.1 ev) t
                rw [Y.act_mul, Y.act_mul, hev_conj t] }
          inv :=
            { toFun := fun y =>
                ⟨⟨Y.act y eu, by rw [Y.act_mul, heu_f]⟩,
                 Subtype.ext (by
                   change Y.act (Y.act y eu) (conjElem S m m.e) = Y.act y eu
                   rw [Y.act_mul, heu_e])⟩
              map_le := fun h => Y.act_le h (T.le_refl _)
              map_act := fun y t => Subtype.ext (Subtype.ext (by
                change Y.act (Y.act y t) eu = Y.act (Y.act y eu) (conjElem S m t.1)
                rw [Y.act_mul, Y.act_mul]
                congr 1
                apply Subtype.ext
                change S.mul t.1 (S.mul (S.mul m.e m.u) m.e) =
                       S.mul (S.mul (S.mul m.e m.u) m.e)
                             (S.mul (S.mul m.e (S.mul (S.mul m.v t.1) m.u)) m.e)
                simp only [S.mul_assoc]
                rw [← S.mul_assoc m.e m.e, m.idem]
                rw [← S.mul_assoc m.u m.e, ← S.mul_assoc (S.mul m.u m.e) m.v, m.full, S.one_mul]
                rw [← S.mul_assoc m.e t.1, t.2.1, ← S.mul_assoc t.1 m.e, t.2.2])) }
          inv_hom := poActHom_ext fun z => Subtype.ext (Subtype.ext (by
            change Y.act (Y.act z.1.1 ev) eu = z.1.1
            rw [Y.act_mul, hev_eu]
            exact congrArg Subtype.val z.2))
          hom_inv := poActHom_ext fun y => by
            change Y.act (Y.act y eu) ev = y
            rw [Y.act_mul, heu_ev, Y.act_one] }
      counit_nat := fun {Y Z} g => poActHom_ext fun z => by
        exact (g.map_act z.1.1 ev).symm }

/-! ### Part 2: Transport along Pomonoid Isomorphisms & Surjective Morita Contexts -/

private def poActRestrict {S T : Pomonoid} (φ : PomonoidHom S T) : PoActFunctor T S where
  obj := fun Y =>
    { Carrier := Y.Carrier
      le := Y.le
      act := fun y s => Y.act y (φ.toFun s)
      le_refl := Y.le_refl
      le_trans := Y.le_trans
      le_antisymm := Y.le_antisymm
      act_one := fun y => by rw [φ.map_one, Y.act_one]
      act_mul := fun y s1 s2 => by rw [φ.map_mul, Y.act_mul]
      act_le := fun h1 h2 => Y.act_le h1 (φ.map_le h2) }
  map := fun g =>
    { toFun := g.toFun
      map_le := g.map_le
      map_act := fun y s => g.map_act y (φ.toFun s) }
  map_id := fun _ => poActHom_ext fun _ => rfl
  map_comp := fun _ _ => poActHom_ext fun _ => rfl

private def poActEquivOfIso {S T : Pomonoid} (φ : PomonoidIso S T) : PoActEquiv S T where
  toFun := poActRestrict φ.invHom
  invFun := poActRestrict φ.toHom
  unit := fun X =>
    { hom :=
        { toFun := fun x => x
          map_le := fun h => h
          map_act := fun x s => by
            change X.act x s = X.act x (φ.invHom.toFun (φ.toHom.toFun s))
            rw [φ.left_inv] }
      inv :=
        { toFun := fun x => x
          map_le := fun h => h
          map_act := fun x s => by
            change X.act x (φ.invHom.toFun (φ.toHom.toFun s)) = X.act x s
            rw [φ.left_inv] }
      inv_hom := poActHom_ext fun _ => rfl
      hom_inv := poActHom_ext fun _ => rfl }
  unit_nat := fun _ => poActHom_ext fun _ => rfl
  counit := fun Y =>
    { hom :=
        { toFun := fun y => y
          map_le := fun h => h
          map_act := fun y t => by
            change Y.act y (φ.toHom.toFun (φ.invHom.toFun t)) = Y.act y t
            rw [φ.right_inv] }
      inv :=
        { toFun := fun y => y
          map_le := fun h => h
          map_act := fun y t => by
            change Y.act y t = Y.act y (φ.toHom.toFun (φ.invHom.toFun t))
            rw [φ.right_inv] }
      inv_hom := poActHom_ext fun _ => rfl
      hom_inv := poActHom_ext fun _ => rfl }
  counit_nat := fun _ => poActHom_ext fun _ => rfl

private def poActEquivTrans {S T U : Pomonoid}
    (E1 : PoActEquiv S T) (E2 : PoActEquiv T U) : PoActEquiv S U where
  toFun :=
    { obj := fun X => E2.toFun.obj (E1.toFun.obj X)
      map := fun f => E2.toFun.map (E1.toFun.map f)
      map_id := fun X => by rw [E1.toFun.map_id, E2.toFun.map_id]
      map_comp := fun g f => by rw [E1.toFun.map_comp, E2.toFun.map_comp] }
  invFun :=
    { obj := fun Z => E1.invFun.obj (E2.invFun.obj Z)
      map := fun h => E1.invFun.map (E2.invFun.map h)
      map_id := fun Z => by rw [E2.invFun.map_id, E1.invFun.map_id]
      map_comp := fun g f => by rw [E2.invFun.map_comp, E1.invFun.map_comp] }
  unit := fun X =>
    poActIsoTrans (E1.unit X) (poActFunctorMapIso E1.invFun (E2.unit (E1.toFun.obj X)))
  unit_nat := fun {X Y} f => by
    change poActComp (poActComp (E1.invFun.map (E2.unit (E1.toFun.obj Y)).hom) (E1.unit Y).hom) f =
           poActComp (E1.invFun.map (E2.invFun.map (E2.toFun.map (E1.toFun.map f))))
             (poActComp (E1.invFun.map (E2.unit (E1.toFun.obj X)).hom) (E1.unit X).hom)
    have hassoc : ∀ {A B C D : PoAct S} (h3 : PoActHom C D) (h2 : PoActHom B C) (h1 : PoActHom A B),
        poActComp (poActComp h3 h2) h1 = poActComp h3 (poActComp h2 h1) :=
      fun _ _ _ => poActHom_ext fun _ => rfl
    rw [hassoc, E1.unit_nat f, ← hassoc, ← E1.invFun.map_comp, E2.unit_nat (E1.toFun.map f),
        E1.invFun.map_comp, hassoc]
  counit := fun Z =>
    poActIsoTrans (poActFunctorMapIso E2.toFun (E1.counit (E2.invFun.obj Z))) (E2.counit Z)
  counit_nat := fun {Z1 Z2} g => by
    change poActComp (poActComp (E2.counit Z2).hom (E2.toFun.map (E1.counit (E2.invFun.obj Z2)).hom))
             (E2.toFun.map (E1.toFun.map (E1.invFun.map (E2.invFun.map g)))) =
           poActComp g (poActComp (E2.counit Z1).hom (E2.toFun.map (E1.counit (E2.invFun.obj Z1)).hom))
    have hassoc : ∀ {A B C D : PoAct U} (h3 : PoActHom C D) (h2 : PoActHom B C) (h1 : PoActHom A B),
        poActComp (poActComp h3 h2) h1 = poActComp h3 (poActComp h2 h1) :=
      fun _ _ _ => poActHom_ext fun _ => rfl
    rw [hassoc, ← E2.toFun.map_comp, E1.counit_nat (E2.invFun.map g),
        E2.toFun.map_comp, ← hassoc, E2.counit_nat g, hassoc]

private theorem moritaOfContext (S T : Pomonoid) (hC : Nonempty (SurjectiveMoritaContext S T)) :
    ∃ m : MoritaIdempotent S,
      Nonempty (PomonoidIso T (cornerPomonoid S m.e m.idem)) ∧
      Nonempty (PoActEquiv S T) := by
  refine hC.elim fun C => ?_
  let e : S.Carrier := C.mu C.q0 C.p0
  have hidem : S.mul e e = e := by
    change S.mul (C.mu C.q0 C.p0) (C.mu C.q0 C.p0) = C.mu C.q0 C.p0
    rw [← C.mu_lAct, C.assoc_Q, C.tau_surj, C.rActQ_one]
  let m : MoritaIdempotent S :=
    { e := e
      u := C.mu C.q1 C.p0
      v := C.mu C.q0 C.p1
      idem := hidem
      full := by
        change S.mul (S.mul (C.mu C.q1 C.p0) (C.mu C.q0 C.p0)) (C.mu C.q0 C.p1) = S.one
        have h1 : S.mul (C.mu C.q1 C.p0) (C.mu C.q0 C.p0) = C.mu C.q1 C.p0 := by
          rw [← C.mu_lAct, C.assoc_Q, C.tau_surj, C.rActQ_one]
        rw [h1, ← C.mu_lAct, C.assoc_Q, C.tau_surj, C.rActQ_one, C.mu_surj] }
  let φ : PomonoidIso T (cornerPomonoid S m.e m.idem) :=
    { toHom :=
        { toFun := fun t =>
            ⟨C.mu (C.rActQ C.q0 t) C.p0,
              by
                change S.mul (C.mu C.q0 C.p0) (C.mu (C.rActQ C.q0 t) C.p0) = C.mu (C.rActQ C.q0 t) C.p0
                rw [← C.mu_lAct, C.assoc_Q, C.tau_rAct, C.tau_surj, T.one_mul],
              by
                change S.mul (C.mu (C.rActQ C.q0 t) C.p0) (C.mu C.q0 C.p0) = C.mu (C.rActQ C.q0 t) C.p0
                rw [← C.mu_lAct, C.assoc_Q, C.tau_surj, C.rActQ_one]⟩
          map_one := Subtype.ext (by
            change C.mu (C.rActQ C.q0 T.one) C.p0 = C.mu C.q0 C.p0
            rw [C.rActQ_one])
          map_mul := fun t1 t2 => Subtype.ext (by
            change C.mu (C.rActQ C.q0 (T.mul t1 t2)) C.p0 =
                   S.mul (C.mu (C.rActQ C.q0 t1) C.p0) (C.mu (C.rActQ C.q0 t2) C.p0)
            rw [← C.mu_lAct, C.assoc_Q, C.tau_rAct, C.tau_surj, T.one_mul, C.rActQ_mul])
          map_le := fun h => C.mu_le (C.rActQ_le (C.leQ_refl C.q0) h) (C.leP_refl C.p0) }
      invHom :=
        { toFun := fun s => C.tau (C.rActP C.p0 s.1) C.q0
          map_one := by
            change C.tau (C.rActP C.p0 (C.mu C.q0 C.p0)) C.q0 = T.one
            rw [← C.assoc_P, C.tau_surj, C.lActP_one, C.tau_surj]
          map_mul := fun s1 s2 => by
            change C.tau (C.rActP C.p0 (S.mul s1.1 s2.1)) C.q0 =
                   T.mul (C.tau (C.rActP C.p0 s1.1) C.q0) (C.tau (C.rActP C.p0 s2.1) C.q0)
            rw [← C.tau_lAct, C.assoc_P, C.rActP_mul, C.mu_rAct, ← S.mul_assoc, s1.2.2]
          map_le := fun h => C.tau_le (C.rActP_le (C.leP_refl C.p0) h) (C.leQ_refl C.q0) }
      left_inv := fun t => by
        change C.tau (C.rActP C.p0 (C.mu (C.rActQ C.q0 t) C.p0)) C.q0 = t
        rw [← C.assoc_P, C.tau_lAct, C.tau_rAct, C.tau_surj, T.one_mul, T.mul_one]
      right_inv := fun s => Subtype.ext (by
        change C.mu (C.rActQ C.q0 (C.tau (C.rActP C.p0 s.1) C.q0)) C.p0 = s.1
        rw [← C.assoc_Q, C.mu_lAct, C.mu_rAct, s.2.1, s.2.2]) }
  let φSymm : PomonoidIso (cornerPomonoid S m.e m.idem) T :=
    { toHom := φ.invHom, invHom := φ.toHom, left_inv := φ.right_inv, right_inv := φ.left_inv }
  refine ⟨m, ⟨φ⟩, ?_⟩
  exact (moritaEquivOfIdem S m).elim fun E =>
    ⟨poActEquivTrans E (poActEquivOfIso φSymm)⟩

/-! ### Part 3: Non-Trivial Non-Discrete Pomonoid Witness `End_Ord(ℕ)` -/

private def endOrdNat : Pomonoid where
  Carrier := { f : Nat → Nat // ∀ a b, a ≤ b → f a ≤ f b }
  one := ⟨fun n => n, fun _ _ h => h⟩
  mul := fun g f => ⟨fun n => g.1 (f.1 n), fun _ _ h => g.2 _ _ (f.2 _ _ h)⟩
  le := fun f g => ∀ n, f.1 n ≤ g.1 n
  one_mul := fun _ => Subtype.ext rfl
  mul_one := fun _ => Subtype.ext rfl
  mul_assoc := fun _ _ _ => Subtype.ext rfl
  le_refl := fun _ _ => Nat.le_refl _
  le_trans := fun h1 h2 n => Nat.le_trans (h1 n) (h2 n)
  le_antisymm := fun h1 h2 => Subtype.ext (funext fun n => Nat.le_antisymm (h1 n) (h2 n))
  mul_le_mul := fun {_ g2 f1 _} hg hf n => Nat.le_trans (hg (f1.1 n)) (g2.2 _ _ (hf n))

private theorem div2_mono {a b : Nat} (h : a ≤ b) : a / 2 ≤ b / 2 :=
  Nat.div_le_div_right h

private def endOrdNatMorita : MoritaIdempotent endOrdNat where
  e := ⟨fun n => 2 * (n / 2), fun _ _ h => Nat.mul_le_mul_left 2 (div2_mono h)⟩
  u := ⟨fun n => n / 2, fun _ _ h => div2_mono h⟩
  v := ⟨fun n => 2 * n, fun _ _ h => Nat.mul_le_mul_left 2 h⟩
  idem := Subtype.ext (funext fun n => by
    change 2 * (2 * (n / 2) / 2) = 2 * (n / 2)
    rw [Nat.mul_div_cancel_left (n / 2) (by decide : 0 < 2)])
  full := Subtype.ext (funext fun n => by
    change 2 * (2 * n / 2) / 2 = n
    rw [Nat.mul_div_cancel_left n (by decide : 0 < 2),
        Nat.mul_div_cancel_left n (by decide : 0 < 2)])

private theorem endOrdNat_witness :
    ∃ (S : Pomonoid) (m : MoritaIdempotent S),
      m.e ≠ S.one ∧
      (∃ a b : S.Carrier, S.le a b ∧ a ≠ b) ∧
      Nonempty (PoActEquiv S (cornerPomonoid S m.e m.idem)) := by
  refine ⟨endOrdNat, endOrdNatMorita, ?_, ?_, moritaEquivOfIdem endOrdNat endOrdNatMorita⟩
  · intro h
    have h1 := congrArg (fun f : endOrdNat.Carrier => f.1 1) h
    exact (by decide : 2 * (1 / 2) ≠ 1) h1
  · let a : endOrdNat.Carrier := ⟨fun _ => 0, fun _ _ _ => Nat.le_refl 0⟩
    let b : endOrdNat.Carrier := ⟨fun _ => 1, fun _ _ _ => Nat.le_refl 1⟩
    refine ⟨a, b, fun _ => Nat.zero_le 1, ?_⟩
    intro hab
    have h0 := congrArg (fun f : endOrdNat.Carrier => f.1 0) hab
    exact Nat.zero_ne_one h0

/-! ### Part 4: Failure Contrast for Non-Full Idempotent `(Bool, &&, true)` -/

private def boolAndPomonoid : Pomonoid where
  Carrier := Bool
  one := true
  mul := Bool.and
  le := Eq
  one_mul := fun b => by cases b <;> rfl
  mul_one := fun b => by cases b <;> rfl
  mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  le_refl := fun _ => rfl
  le_trans := fun h1 h2 => h1.trans h2
  le_antisymm := fun h1 _ => h1
  mul_le_mul := fun h1 h2 => by subst h1; subst h2; rfl

private def IsTerminal {S : Pomonoid} (T : PoAct S) : Prop :=
  ∀ X : PoAct S, ∃ f : PoActHom X T, ∀ g : PoActHom X T, g = f

private def TerminalIsGenerator (S : Pomonoid) : Prop :=
  ∀ (T : PoAct S), IsTerminal T →
    ∀ {X Y : PoAct S} (f g : PoActHom X Y),
      (∀ k : PoActHom T X, poActComp f k = poActComp g k) → f = g

private theorem poActIso_hom_inv_apply {S : Pomonoid} {X Y : PoAct S}
    (e : PoActIso X Y) (y : Y.Carrier) : e.hom.toFun (e.inv.toFun y) = y :=
  congrArg (fun φ : PoActHom Y Y => φ.toFun y) e.hom_inv

private theorem poActIso_inv_hom_apply {S : Pomonoid} {X Y : PoAct S}
    (e : PoActIso X Y) (x : X.Carrier) : e.inv.toFun (e.hom.toFun x) = x :=
  congrArg (fun φ : PoActHom X X => φ.toFun x) e.inv_hom

private theorem poActEquiv_preserves_terminalIsGenerator {S T : Pomonoid}
    (E : PoActEquiv S T) (hT : TerminalIsGenerator T) : TerminalIsGenerator S := by
  intro TermS hTermS X Y f g hfg
  have hTermT : IsTerminal (E.toFun.obj TermS) := by
    intro W
    rcases hTermS (E.invFun.obj W) with ⟨h0, huniq⟩
    let h0' : PoActHom (E.invFun.obj W) (E.invFun.obj (E.toFun.obj TermS)) :=
      poActComp (E.unit TermS).hom h0
    refine ⟨poActComp (E.counit (E.toFun.obj TermS)).hom
              (poActComp (E.toFun.map h0') (E.counit W).inv), fun k => ?_⟩
    have h1 : poActComp (E.unit TermS).inv (E.invFun.map k) = h0 :=
      huniq (poActComp (E.unit TermS).inv (E.invFun.map k))
    have h1' : E.invFun.map k = h0' := by
      apply poActHom_ext
      intro z
      have hz := congrArg (fun φ : PoActHom _ _ => φ.toFun z) h1
      have h2 := congrArg (E.unit TermS).hom.toFun hz
      have h3 := poActIso_hom_inv_apply (E.unit TermS) ((E.invFun.map k).toFun z)
      exact h3.symm.trans h2
    have hnat := E.counit_nat k
    rw [← h1']
    apply poActHom_ext
    intro w
    have hw := congrArg (fun φ : PoActHom _ _ => φ.toFun ((E.counit W).inv.toFun w)) hnat
    have hcW := poActIso_hom_inv_apply (E.counit W) w
    exact (congrArg k.toFun hcW).symm.trans hw.symm
  have hFfg : E.toFun.map f = E.toFun.map g := by
    apply hT (E.toFun.obj TermS) hTermT
    intro k
    have hk : poActComp f (poActComp (E.unit X).inv (poActComp (E.invFun.map k) (E.unit TermS).hom)) =
              poActComp g (poActComp (E.unit X).inv (poActComp (E.invFun.map k) (E.unit TermS).hom)) :=
      hfg _
    have hGF : poActComp (E.invFun.map (E.toFun.map f)) (E.invFun.map k) =
               poActComp (E.invFun.map (E.toFun.map g)) (E.invFun.map k) := by
      apply poActHom_ext
      intro z
      have hz := congrArg (fun φ : PoActHom _ _ => φ.toFun ((E.unit TermS).inv.toFun z)) hk
      have hTinv := poActIso_hom_inv_apply (E.unit TermS) z
      have hz' : f.toFun ((E.unit X).inv.toFun ((E.invFun.map k).toFun z)) =
                 g.toFun ((E.unit X).inv.toFun ((E.invFun.map k).toFun z)) := by
        change f.toFun ((E.unit X).inv.toFun ((E.invFun.map k).toFun
                 ((E.unit TermS).hom.toFun ((E.unit TermS).inv.toFun z)))) =
               g.toFun ((E.unit X).inv.toFun ((E.invFun.map k).toFun
                 ((E.unit TermS).hom.toFun ((E.unit TermS).inv.toFun z)))) at hz
        rw [hTinv] at hz
        exact hz
      have hcX := poActIso_hom_inv_apply (E.unit X) ((E.invFun.map k).toFun z)
      have hL := congrArg (fun φ : PoActHom _ _ =>
        φ.toFun ((E.unit X).inv.toFun ((E.invFun.map k).toFun z))) (E.unit_nat f)
      have hR := congrArg (fun φ : PoActHom _ _ =>
        φ.toFun ((E.unit X).inv.toFun ((E.invFun.map k).toFun z))) (E.unit_nat g)
      change (E.invFun.map (E.toFun.map f)).toFun ((E.invFun.map k).toFun z) =
             (E.invFun.map (E.toFun.map g)).toFun ((E.invFun.map k).toFun z)
      rw [← hcX]
      exact hL.symm.trans ((congrArg (E.unit Y).hom.toFun hz').trans hR)
    have hFGF : poActComp (E.toFun.map (E.invFun.map (poActComp (E.toFun.map f) k))) (E.counit (E.toFun.obj TermS)).inv =
                poActComp (E.toFun.map (E.invFun.map (poActComp (E.toFun.map g) k))) (E.counit (E.toFun.obj TermS)).inv := by
      rw [E.invFun.map_comp, E.invFun.map_comp, hGF]
    apply poActHom_ext
    intro t
    have hnf := congrArg (fun φ : PoActHom _ _ =>
      φ.toFun ((E.counit (E.toFun.obj TermS)).inv.toFun t)) (E.counit_nat (poActComp (E.toFun.map f) k))
    have hng := congrArg (fun φ : PoActHom _ _ =>
      φ.toFun ((E.counit (E.toFun.obj TermS)).inv.toFun t)) (E.counit_nat (poActComp (E.toFun.map g) k))
    have hcT := poActIso_hom_inv_apply (E.counit (E.toFun.obj TermS)) t
    have hm := congrArg (fun φ : PoActHom _ _ => φ.toFun t) hFGF
    have h1 := congrArg (E.counit (E.toFun.obj Y)).hom.toFun hm
    have h2 : (poActComp (E.toFun.map f) k).toFun ((E.counit (E.toFun.obj TermS)).hom.toFun
                ((E.counit (E.toFun.obj TermS)).inv.toFun t)) =
              (poActComp (E.toFun.map g) k).toFun ((E.counit (E.toFun.obj TermS)).hom.toFun
                ((E.counit (E.toFun.obj TermS)).inv.toFun t)) :=
      hnf.symm.trans (h1.trans hng)
    rw [hcT] at h2
    exact h2
  have hGFfg : E.invFun.map (E.toFun.map f) = E.invFun.map (E.toFun.map g) :=
    congrArg E.invFun.map hFfg
  apply poActHom_ext
  intro x
  have hnf := congrArg (fun φ : PoActHom _ _ => φ.toFun x) (E.unit_nat f)
  have hng := congrArg (fun φ : PoActHom _ _ => φ.toFun x) (E.unit_nat g)
  have heq : (E.unit Y).hom.toFun (f.toFun x) = (E.unit Y).hom.toFun (g.toFun x) :=
    hnf.trans ((congrArg (fun φ : PoActHom _ _ => φ.toFun ((E.unit X).hom.toFun x)) hGFfg).trans hng.symm)
  have hinv := congrArg (E.unit Y).inv.toFun heq
  have hL := poActIso_inv_hom_apply (E.unit Y) (f.toFun x)
  have hR := poActIso_inv_hom_apply (E.unit Y) (g.toFun x)
  exact hL.symm.trans (hinv.trans hR)

private theorem boolAnd_contrast :
    ∃ (S : Pomonoid) (e : S.Carrier) (hidem : S.mul e e = e),
      e ≠ S.one ∧
      (∀ u v : S.Carrier, S.mul (S.mul u e) v ≠ S.one) ∧
      ¬ Nonempty (PoActEquiv S (cornerPomonoid S e hidem)) := by
  refine ⟨boolAndPomonoid, false, rfl, Bool.false_ne_true, ?_, ?_⟩
  · intro u v
    cases u <;> cases v <;> exact Bool.false_ne_true
  · rintro ⟨E⟩
    let T := cornerPomonoid boolAndPomonoid false rfl
    have hTgen : TerminalIsGenerator T := by
      intro TermT hTermT X Y f g hfg
      apply poActHom_ext
      intro x
      let unitAct : PoAct T :=
        { Carrier := PUnit
          le := fun _ _ => True
          act := fun _ _ => PUnit.unit
          le_refl := fun _ => trivial
          le_trans := fun _ _ => trivial
          le_antisymm := fun _ _ => rfl
          act_one := fun _ => rfl
          act_mul := fun _ _ _ => rfl
          act_le := fun _ _ => trivial }
      rcases hTermT unitAct with ⟨uToTerm, _⟩
      let pt : PoActHom TermT X :=
        { toFun := fun _ => x
          map_le := fun _ => X.le_refl x
          map_act := fun _ t => by
            have ht : t = T.one := Subtype.ext (by
              have h1 := t.2.1
              change Bool.and false t.1 = t.1 at h1
              exact h1.symm)
            rw [ht, X.act_one] }
      exact congrArg (fun φ : PoActHom TermT Y => φ.toFun (uToTerm.toFun PUnit.unit)) (hfg pt)
    have hSgen : TerminalIsGenerator boolAndPomonoid :=
      poActEquiv_preserves_terminalIsGenerator E hTgen
    let termS : PoAct boolAndPomonoid :=
      { Carrier := PUnit
        le := fun _ _ => True
        act := fun _ _ => PUnit.unit
        le_refl := fun _ => trivial
        le_trans := fun _ _ => trivial
        le_antisymm := fun _ _ => rfl
        act_one := fun _ => rfl
        act_mul := fun _ _ _ => rfl
        act_le := fun _ _ => trivial }
    have hTermS : IsTerminal termS := fun W =>
      ⟨{ toFun := fun _ => PUnit.unit, map_le := fun _ => trivial, map_act := fun _ _ => rfl },
       fun _ => poActHom_ext fun _ => rfl⟩
    let regS : PoAct boolAndPomonoid :=
      { Carrier := Bool
        le := Eq
        act := Bool.and
        le_refl := fun _ => rfl
        le_trans := fun h1 h2 => h1.trans h2
        le_antisymm := fun h1 _ => h1
        act_one := fun b => by cases b <;> rfl
        act_mul := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
        act_le := fun h1 h2 => by subst h1; subst h2; rfl }
    let fId : PoActHom regS regS := poActId regS
    let fFalse : PoActHom regS regS :=
      { toFun := fun _ => false
        map_le := fun _ => rfl
        map_act := fun _ b => by cases b <;> rfl }
    have hagree : ∀ k : PoActHom termS regS, poActComp fId k = poActComp fFalse k := by
      intro k
      apply poActHom_ext
      intro u
      have hfix := k.map_act u false
      change k.toFun PUnit.unit = Bool.and (k.toFun u) false at hfix
      cases u
      cases hk : k.toFun PUnit.unit
      · exact hk
      · rw [hk] at hfix
        exact Bool.noConfusion hfix
    have heq : fId = fFalse := hSgen termS hTermS fId fFalse hagree
    have htrue := congrArg (fun φ : PoActHom regS regS => φ.toFun true) heq
    exact Bool.noConfusion htrue

end OMA.P_mo_388691

theorem OMA.solution : type_of% @OMA.S_mo_388691.main :=
  ⟨OMA.P_mo_388691.moritaEquivOfIdem,
   OMA.P_mo_388691.moritaOfContext,
   OMA.P_mo_388691.endOrdNat_witness,
   OMA.P_mo_388691.boolAnd_contrast⟩
