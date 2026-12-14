import OMAStatements.S_mo_474817

open OMA.S_mo_474817

namespace OMA.P_mo_474817

theorem mono_iff {X Y : Groupoid} (F : GpdFunctor X Y) :
    IsMono F ↔ IsEmbedding F := by
  constructor
  · intro h a b g
    let p : HomotopyFiber F (F.obj b) := ⟨a, g⟩
    let q : HomotopyFiber F (F.obj b) := ⟨b, Y.id (F.obj b)⟩
    obtain ⟨u, hu⟩ := h (F.obj b) p q
    have he : F.map u.hom = g := by
      have e := u.comm
      change Y.comp (F.map u.hom) (Y.id (F.obj b)) = g at e
      rwa [Y.comp_id] at e
    refine ⟨u.hom, he, ?_⟩
    intro f hf
    let v : FiberHom p q := ⟨f, by
      change Y.comp (F.map f) (Y.id (F.obj b)) = g
      rw [Y.comp_id, hf]⟩
    exact congrArg FiberHom.hom (hu v)
  · intro h y p q
    obtain ⟨f, hf, hu⟩ := h p.src q.src (Y.comp p.path (Y.inv q.path))
    have hc : Y.comp (F.map f) q.path = p.path := by
      rw [hf, Y.comp_assoc, Y.inv_comp, Y.comp_id]
    let u : FiberHom p q := ⟨f, hc⟩
    refine ⟨u, ?_⟩
    intro v
    have e : F.map v.hom = Y.comp p.path (Y.inv q.path) := by
      have ev := congrArg (fun z => Y.comp z (Y.inv q.path)) v.comm
      rwa [Y.comp_assoc, Y.comp_inv, Y.comp_id] at ev
    have eh := hu v.hom e
    change v = ⟨f, hc⟩
    cases v with
    | mk vh vc =>
      change vh = f at eh
      subst vh
      rfl

theorem path_iff (X : Groupoid) (a b : X.Obj) :
    pi0Mk X a = pi0Mk X b ↔ Nonempty (X.Hom a b) :=
  ⟨@Quotient.exact _ (pi0Setoid X) a b, @Quotient.sound _ (pi0Setoid X) a b⟩

instance discrete_subsingleton (A : Type) (a b : A) :
    Subsingleton ((discreteGpd A).Hom a b) :=
  ⟨by intro f g; cases f; cases g; rfl⟩

instance tau_subsingleton (X : Groupoid) (a b : pi0 X) :
    Subsingleton ((tau0Obj X).Hom a b) :=
  discrete_subsingleton (pi0 X) a b

theorem discrete_ext {X : Groupoid} {A : Type}
    (F G : GpdFunctor X (discreteGpd A)) (h : F.obj = G.obj) : F = G := by
  cases F with
  | mk fo fm fi fc =>
    cases G with
    | mk go gm gi gc =>
      change fo = go at h
      subst go
      have e : @fm = @gm := by
        funext a b f
        exact @Subsingleton.elim _ (discrete_subsingleton A (fo a) (fo b)) _ _
      cases e
      rfl

theorem universal (X : Groupoid) (A : Type) (G : GpdFunctor X (discreteGpd A)) :
    ∃ H : GpdFunctor (tau0Obj X) (discreteGpd A),
      GpdFunctor.comp (tau0Unit X) H = G ∧
      ∀ H' : GpdFunctor (tau0Obj X) (discreteGpd A),
        GpdFunctor.comp (tau0Unit X) H' = G → H' = H := by
  let hobj : pi0 X → A := Quotient.lift G.obj (fun _ _ ⟨f⟩ => (G.map f).down)
  let H : GpdFunctor (tau0Obj X) (discreteGpd A) :=
    { obj := hobj
      map := fun f => ⟨congrArg hobj f.down⟩
      map_id := fun _ => Subsingleton.elim _ _
      map_comp := fun _ _ => Subsingleton.elim _ _ }
  refine ⟨H, discrete_ext _ _ rfl, ?_⟩
  intro H' he
  apply discrete_ext
  funext x
  refine Quotient.inductionOn x ?_
  intro a
  exact congrArg (fun F : GpdFunctor X (discreteGpd A) => F.obj a) he

theorem discrete_mono {X Y : Groupoid} (F : GpdFunctor (tau0Obj X) (tau0Obj Y))
    (hi : ∀ a b, F.obj a = F.obj b → a = b) : IsMono F := by
  apply (mono_iff F).2
  intro a b g
  let f : (tau0Obj X).Hom a b := ⟨hi a b g.down⟩
  exact ⟨f, @Subsingleton.elim _ (tau_subsingleton Y (F.obj a) (F.obj b)) _ _,
    fun f' _ => @Subsingleton.elim _ (tau_subsingleton X a b) _ _⟩

theorem preserve {X Y : Groupoid} (F : GpdFunctor X Y) (h : IsMono F) :
    (∀ x y : pi0 X, pi0Map F x = pi0Map F y → x = y) ∧ IsMono (tau0Map F) := by
  have hi : ∀ x y : pi0 X, pi0Map F x = pi0Map F y → x = y := by
    intro x y
    refine Quotient.inductionOn x ?_
    intro a
    refine Quotient.inductionOn y ?_
    intro b e
    obtain ⟨g⟩ := (path_iff Y (F.obj a) (F.obj b)).1 e
    obtain ⟨f, _, _⟩ := (mono_iff F).1 h a b g
    exact (path_iff X a b).2 ⟨f⟩
  exact ⟨hi, discrete_mono (tau0Map F) hi⟩

theorem inl_mono : IsMono bz2InlFunctor := by
  apply (mono_iff bz2InlFunctor).2
  intro a b g
  exact ⟨g, rfl, fun f hf => hf⟩

theorem pt_not_mono : ¬ IsMono ptToBZ2Functor := by
  intro h
  obtain ⟨f, hf, _⟩ := (mono_iff ptToBZ2Functor).1 h () () true
  change false = true at hf
  cases hf

theorem pt_trunc_mono : IsMono (tau0Map ptToBZ2Functor) := by
  apply discrete_mono
  intro a b _
  refine Quotient.inductionOn a ?_
  intro x
  refine Quotient.inductionOn b ?_
  intro y
  exact (path_iff unitGpd x y).2 ⟨()⟩

end OMA.P_mo_474817

open OMA.P_mo_474817

theorem OMA.solution : type_of% @OMA.S_mo_474817.main := by
  exact ⟨fun _ _ F => mono_iff F, path_iff, universal,
    fun _ _ F => preserve F,
    inl_mono, (preserve bz2InlFunctor inl_mono).2, pt_not_mono, pt_trunc_mono⟩
