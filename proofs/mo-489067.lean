import OMAStatements.S_mo_489067
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_489067

namespace OMA.X172A

theorem cc (G : Groupoid) {a a' b b' : G.Mor} (ha : a = a') (hb : b = b')
    (h : G.src a = G.tgt b) (h' : G.src a' = G.tgt b') : G.comp a b h = G.comp a' b' h' := by
  subst ha; subst hb; rfl

theorem idc (G : Groupoid) {x : G.Obj} {γ : G.Mor} (hx : x = G.tgt γ)
    (h : G.src (G.id x) = G.tgt γ) : G.comp (G.id x) γ h = γ := by
  subst hx; exact G.id_comp γ

theorem cid (G : Groupoid) {x : G.Obj} {γ : G.Mor} (hx : G.src γ = x)
    (h : G.src γ = G.tgt (G.id x)) : G.comp γ (G.id x) h = γ := by
  subst hx; exact G.comp_id γ

theorem inv_unique (G : Groupoid) (a b : G.Mor) (h : G.src a = G.tgt b)
    (hab : G.comp a b h = G.id (G.src b)) : a = G.inv b := by
  have h2 : G.src a = G.tgt (G.comp b (G.inv b) (G.tgt_inv b).symm) :=
    h.trans (G.tgt_comp _ _ _).symm
  have h3 : G.src (G.comp a b h) = G.tgt (G.inv b) :=
    (G.src_comp _ _ _).trans (G.tgt_inv b).symm
  have h4 : G.src (G.id (G.src b)) = G.tgt (G.inv b) :=
    (G.src_id _).trans (G.tgt_inv b).symm
  calc a = G.comp a (G.id (G.src a)) (G.tgt_id _).symm := (G.comp_id a).symm
    _ = G.comp a (G.comp b (G.inv b) (G.tgt_inv b).symm) h2 :=
        cc G rfl (by rw [G.comp_inv, h]) _ _
    _ = G.comp (G.comp a b h) (G.inv b) h3 := G.comp_assoc a b (G.inv b) _ h
    _ = G.comp (G.id (G.src b)) (G.inv b) h4 := cc G hab rfl _ _
    _ = G.inv b := idc G (G.tgt_inv b).symm _

theorem inv_inv' (G : Groupoid) (γ : G.Mor) : G.inv (G.inv γ) = γ := by
  symm
  apply inv_unique G γ (G.inv γ) (G.tgt_inv γ).symm
  rw [G.comp_inv γ, G.src_inv]

theorem inv_id' (G : Groupoid) (x : G.Obj) : G.inv (G.id x) = G.id x := by
  symm
  apply inv_unique G (G.id x) (G.id x) ((G.src_id x).trans (G.tgt_id x).symm)
  rw [idc G (G.tgt_id x).symm, G.src_id]

theorem cancel_left (G : Groupoid) (a b : G.Mor) (h : G.src a = G.tgt b)
    (h' : G.src (G.inv a) = G.tgt (G.comp a b h)) :
    G.comp (G.inv a) (G.comp a b h) h' = b := by
  refine (G.comp_assoc (G.inv a) a b h (G.src_inv a)).trans ?_
  refine (cc G (G.inv_comp a) rfl _ ((G.src_id _).trans h)).trans ?_
  exact idc G h _

theorem cancel_right (G : Groupoid) (a b : G.Mor) (h1 : G.src a = G.tgt (G.inv b))
    (h2 : G.src (G.comp a (G.inv b) h1) = G.tgt b) :
    G.comp (G.comp a (G.inv b) h1) b h2 = a := by
  refine (G.comp_assoc a (G.inv b) b (G.src_inv b) h1).symm.trans ?_
  refine (cc G rfl (G.inv_comp b) _ (h1.trans ((G.tgt_inv b).trans (G.tgt_id _).symm))).trans ?_
  exact cid G (h1.trans (G.tgt_inv b)) _

theorem cancel_right' (G : Groupoid) (a b : G.Mor) (h1 : G.src a = G.tgt b)
    (h2 : G.src (G.comp a b h1) = G.tgt (G.inv b)) :
    G.comp (G.comp a b h1) (G.inv b) h2 = a := by
  refine (G.comp_assoc a b (G.inv b) (G.tgt_inv b).symm h1).symm.trans ?_
  refine (cc G rfl (G.comp_inv b) _ (h1.trans (G.tgt_id _).symm)).trans ?_
  exact cid G h1 _

theorem inv_comp_rev (G : Groupoid) (a b : G.Mor) (h : G.src a = G.tgt b)
    (h' : G.src (G.inv b) = G.tgt (G.inv a)) :
    G.inv (G.comp a b h) = G.comp (G.inv b) (G.inv a) h' := by
  symm
  apply inv_unique G _ _ ((G.src_comp _ _ _).trans ((G.src_inv a).trans (G.tgt_comp _ _ _).symm))
  refine (G.comp_assoc (G.inv b) (G.inv a) (G.comp a b h)
    ((G.src_inv a).trans (G.tgt_comp _ _ _).symm) h').symm.trans ?_
  refine (cc G rfl (cancel_left G a b h ((G.src_inv a).trans (G.tgt_comp _ _ _).symm)) _
    (G.src_inv b)).trans ?_
  rw [G.inv_comp b, G.src_comp]

def toMor' (G : Groupoid) {x y : G.Obj}
    (φ : TorsorIso (trivialTorsor G x) (trivialTorsor G y)) :
    { γ : G.Mor // G.src γ = x ∧ G.tgt γ = y } :=
  ⟨G.inv (φ.toFun ⟨G.id x, G.src_id x⟩).1,
    (G.src_inv _).trans ((φ.g_compat _).trans (G.tgt_id x)),
    (G.tgt_inv _).trans (φ.toFun ⟨G.id x, G.src_id x⟩).2⟩

def ofMor' (G : Groupoid) {x y : G.Obj} (m : { γ : G.Mor // G.src γ = x ∧ G.tgt γ = y }) :
    TorsorIso (trivialTorsor G x) (trivialTorsor G y) where
  toFun p := ⟨G.comp p.1 (G.inv m.1) (p.2.trans (m.2.1.symm.trans (G.tgt_inv _).symm)),
    (G.src_comp _ _ _).trans ((G.src_inv _).trans m.2.2)⟩
  invFun q := ⟨G.comp q.1 m.1 (q.2.trans m.2.2.symm), (G.src_comp _ _ _).trans m.2.1⟩
  left_inv _ := Subtype.ext (cancel_right G _ _ _ _)
  right_inv _ := Subtype.ext (cancel_right' G _ _ _ _)
  f_compat _ := rfl
  g_compat _ := G.tgt_comp _ _ _
  act_compat _ _ _ := Subtype.ext (G.comp_assoc _ _ _ _ _).symm

theorem act_ide (G : Groupoid) {x : G.Obj} (p : (trivialTorsor G x).T)
    (hp : G.src p.1 = (trivialTorsor G x).g ⟨G.id x, G.src_id x⟩) :
    (trivialTorsor G x).act ⟨G.id x, G.src_id x⟩ p.1 hp = p :=
  Subtype.ext (cid G p.2 _)

theorem part1 (G : Groupoid) :
      ∃ (toMor : ∀ {x y : G.Obj}, TorsorIso (trivialTorsor G x) (trivialTorsor G y) →
          { γ : G.Mor // G.src γ = x ∧ G.tgt γ = y })
        (ofMor : ∀ {x y : G.Obj}, { γ : G.Mor // G.src γ = x ∧ G.tgt γ = y } →
          TorsorIso (trivialTorsor G x) (trivialTorsor G y)),
        (∀ {x y} (φ : TorsorIso (trivialTorsor G x) (trivialTorsor G y)) (p : (trivialTorsor G x).T),
          (ofMor (toMor φ)).toFun p = φ.toFun p) ∧
        (∀ {x y} (m : { γ : G.Mor // G.src γ = x ∧ G.tgt γ = y }),
          toMor (ofMor m) = m) ∧
        (∀ x, (toMor (torsorIsoId (trivialTorsor G x))).1 = G.id x) ∧
        (∀ {x y z} (ψ : TorsorIso (trivialTorsor G y) (trivialTorsor G z))
          (φ : TorsorIso (trivialTorsor G x) (trivialTorsor G y)),
          (toMor (torsorIsoComp ψ φ)).1 =
            G.comp (toMor ψ).1 (toMor φ).1 ((toMor ψ).2.1.trans (toMor φ).2.2.symm)) := by
  refine ⟨fun φ => toMor' G φ, fun m => ofMor' G m, ?_, ?_, ?_, ?_⟩
  · intro x y φ p
    have hp : G.src p.1 = (trivialTorsor G x).g ⟨G.id x, G.src_id x⟩ :=
      p.2.trans (G.tgt_id x).symm
    have e := φ.act_compat ⟨G.id x, G.src_id x⟩ p.1 hp
    rw [act_ide G p hp] at e
    rw [e]
    apply Subtype.ext
    exact cc G rfl (inv_inv' G (φ.toFun ⟨G.id x, G.src_id x⟩).1) _ _
  · intro x y m
    apply Subtype.ext
    show G.inv (G.comp (G.id x) (G.inv m.1)
      ((G.src_id x).trans (m.2.1.symm.trans (G.tgt_inv _).symm))) = m.1
    rw [idc G (m.2.1.symm.trans (G.tgt_inv _).symm), inv_inv']
  · intro x
    exact inv_id' G x
  · intro x y z ψ φ
    show G.inv (ψ.toFun (φ.toFun ⟨G.id x, G.src_id x⟩)).1 = _
    have hp : G.src (φ.toFun ⟨G.id x, G.src_id x⟩).1 =
        (trivialTorsor G y).g ⟨G.id y, G.src_id y⟩ :=
      (φ.toFun ⟨G.id x, G.src_id x⟩).2.trans (G.tgt_id y).symm
    have e := ψ.act_compat ⟨G.id y, G.src_id y⟩ _ hp
    rw [act_ide G _ hp] at e
    rw [e]
    exact inv_comp_rev G _ _ _ _

def toEq' {H : GroupData} {X : Type} {A : GroupAction H X} {S : Type}
    (P : GroupoidTorsor (actionGroupoid H X A) S) : EquivGroupTorsor H X A S where
  T := P.T
  f := P.f
  f_surj := P.f_surj
  g := P.g
  act t h := P.act t (P.g t, h) rfl
  f_act t h := P.f_act _ _ _
  g_equiv t h := P.g_act _ _ _
  act_one t := P.act_id t
  act_mul t h1 h2 := P.act_comp t (P.g t, h1) (P.g (P.act t (P.g t, h1) rfl), h2) rfl
    (P.g_act _ _ _)
  shear_exists t1 t2 h := by
    obtain ⟨γ, hγ, e⟩ := P.shear_exists t1 t2 h
    refine ⟨γ.2, ?_⟩
    obtain ⟨a, b⟩ := γ
    change a = P.g t1 at hγ
    subst hγ
    exact e
  shear_unique t1 h1 h2 e := congrArg Prod.snd (P.shear_unique t1 (P.g t1, h1) (P.g t1, h2) rfl rfl e)

def ofEq' {H : GroupData} {X : Type} {A : GroupAction H X} {S : Type}
    (Q : EquivGroupTorsor H X A S) : GroupoidTorsor (actionGroupoid H X A) S where
  T := Q.T
  f := Q.f
  f_surj := Q.f_surj
  g := Q.g
  act t γ _ := Q.act t γ.2
  f_act t γ _ := Q.f_act _ _
  g_act t γ h := by
    have h' : γ.1 = Q.g t := h
    show Q.g (Q.act t γ.2) = A.smul γ.1 γ.2
    rw [Q.g_equiv, h']
  act_id t := Q.act_one t
  act_comp t γ δ _ _ := Q.act_mul t γ.2 δ.2
  shear_exists t1 t2 h := by
    obtain ⟨k, e⟩ := Q.shear_exists t1 t2 h
    exact ⟨(Q.g t1, k), rfl, e⟩
  shear_unique t1 γ1 γ2 h1 h2 e := by
    obtain ⟨a, b⟩ := γ1
    obtain ⟨c, d⟩ := γ2
    change a = Q.g t1 at h1
    change c = Q.g t1 at h2
    subst h1
    subst h2
    exact Prod.ext rfl (Q.shear_unique t1 b d e)

theorem part2 (H : GroupData) (X : Type) (A : GroupAction H X) (S : Type) :
      ∃ (toEq : GroupoidTorsor (actionGroupoid H X A) S → EquivGroupTorsor H X A S)
        (ofEq : EquivGroupTorsor H X A S → GroupoidTorsor (actionGroupoid H X A) S),
        (∀ P, (toEq P).T = P.T) ∧
        (∀ Q, (ofEq Q).T = Q.T) ∧
        (∀ Q, toEq (ofEq Q) = Q) ∧
        (∀ P, ofEq (toEq P) = P) := by
  refine ⟨toEq', ofEq', fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · intro Q
    cases Q
    rfl
  · intro P
    cases P with
    | mk T f fs g act fa ga ai ac se su =>
      simp only [ofEq', toEq']
      congr
      funext t γ h
      obtain ⟨a, b⟩ := γ
      change a = g t at h
      subst h
      rfl

theorem part3 (G : Groupoid) (U : Type) (u : U → G.Obj) (u1 : U) :
      ∃ (fwd : { p : (pullbackGroupoid G U u).Mor // (pullbackGroupoid G U u).src p = u1 } →
          Sigma (fun γ : { γ : G.Mor // G.src γ = u u1 } => { u2 : U // u u2 = G.tgt γ.1 }))
        (bwd : Sigma (fun γ : { γ : G.Mor // G.src γ = u u1 } => { u2 : U // u u2 = G.tgt γ.1 }) →
          { p : (pullbackGroupoid G U u).Mor // (pullbackGroupoid G U u).src p = u1 }),
        (∀ x, bwd (fwd x) = x) ∧ (∀ y, fwd (bwd y) = y) := by
  refine ⟨fun p => ⟨⟨p.1.1.2.2, p.1.2.1.trans (congrArg u p.2)⟩, ⟨p.1.1.2.1, p.1.2.2.symm⟩⟩,
    fun q => ⟨⟨(u1, q.2.1, q.1.1), q.1.2, q.2.2.symm⟩, rfl⟩, ?_, ?_⟩
  · rintro ⟨⟨⟨a, b, γ⟩, h1, h2⟩, hx⟩
    change a = u1 at hx
    subst hx
    rfl
  · rintro ⟨⟨γ, hγ⟩, ⟨u2, hu⟩⟩
    rfl

def sgc : Option Bool → Option Bool → Option Bool
  | some a, some b => some (xor a b)
  | _, g => g

def sgi : Bool → Option Bool
  | true => none
  | false => some false

theorem sgc_assoc : ∀ ε δ γ : Option Bool, δ.isNone = γ.isNone → ε.isNone = δ.isNone →
    sgc ε (sgc δ γ) = sgc (sgc ε δ) γ := by decide

theorem sg_src_comp : ∀ δ γ : Option Bool, δ.isNone = γ.isNone →
    (sgc δ γ).isNone = γ.isNone := by decide

theorem sg_tgt_comp : ∀ δ γ : Option Bool, δ.isNone = γ.isNone →
    (sgc δ γ).isNone = δ.isNone := by decide

theorem sg_none : ∀ m : Option Bool, m.isNone = true → m = none := by decide

def sg : Groupoid where
  Obj := Bool
  Mor := Option Bool
  src m := m.isNone
  tgt m := m.isNone
  id := sgi
  comp δ γ _ := sgc δ γ
  inv m := m
  src_id := by decide
  tgt_id := by decide
  src_comp δ γ h := sg_src_comp δ γ h
  tgt_comp δ γ h := sg_tgt_comp δ γ h
  comp_assoc ε δ γ h1 h2 := sgc_assoc ε δ γ h1 h2
  id_comp := by decide
  comp_id := by decide
  src_inv _ := rfl
  tgt_inv _ := rfl
  inv_comp := by decide
  comp_inv := by decide

theorem part4 : (∃ (G : Groupoid) (x0 x1 : G.Obj),
      x0 ≠ x1 ∧
      (¬ Nonempty (TorsorIso (trivialTorsor G x0) (trivialTorsor G x1))) ∧
      (∃ φ : TorsorIso (trivialTorsor G x0) (trivialTorsor G x0),
        ∃ p, φ.toFun p ≠ (torsorIsoId (trivialTorsor G x0)).toFun p) ∧
      (∀ φ : TorsorIso (trivialTorsor G x1) (trivialTorsor G x1),
        ∀ p, φ.toFun p = (torsorIsoId (trivialTorsor G x1)).toFun p) ∧
      (∃ γ1 γ2 : G.Mor, G.src γ1 = x0 ∧ G.src γ2 = x0 ∧ γ1 ≠ γ2) ∧
      (∀ γ1 γ2 : G.Mor, G.src γ1 = x1 → G.src γ2 = x1 → γ1 = γ2) ∧
      (∀ (t1 t2 : Empty), (fun _ : Empty => ()) t1 = (fun _ : Empty => ()) t2 →
        ∃ (γ : G.Mor) (h : G.src γ = Empty.rec (motive := fun _ => G.Obj) t1),
          Empty.rec (motive := fun _ => Empty) t1 = t2) ∧
      (¬ ∃ t : Empty, (fun _ : Empty => ()) t = ())) := by
  refine ⟨sg, false, true, fun h => Bool.noConfusion h, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨φ⟩
    have h1 := φ.g_compat ⟨sg.id false, sg.src_id false⟩
    have h2 := (φ.toFun ⟨sg.id false, sg.src_id false⟩).2
    have h3 : (φ.toFun ⟨sg.id false, sg.src_id false⟩).1.isNone = true := h2
    have h4 : (φ.toFun ⟨sg.id false, sg.src_id false⟩).1.isNone = false := h1
    rw [h3] at h4
    exact Bool.noConfusion h4
  · refine ⟨ofMor' sg ⟨some true, rfl, rfl⟩, ⟨some false, rfl⟩, ?_⟩
    intro h
    have := congrArg Subtype.val h
    have h5 : (some true : Option Bool) = some false := this
    exact Bool.noConfusion (Option.some.inj h5)
  · intro φ p
    apply Subtype.ext
    exact (sg_none _ (φ.toFun p).2).trans (sg_none _ p.2).symm
  · exact ⟨some false, some true, rfl, rfl, fun h => Bool.noConfusion (Option.some.inj h)⟩
  · intro a b ha hb
    exact (sg_none a ha).trans (sg_none b hb).symm
  · intro t1
    exact t1.elim
  · rintro ⟨t, _⟩
    exact t.elim

end OMA.X172A

theorem OMA.solution : type_of% @OMA.S_mo_489067.main :=
  ⟨OMA.X172A.part1, OMA.X172A.part2, OMA.X172A.part3, OMA.X172A.part4⟩
