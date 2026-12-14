import OMAStatements.S_mo_84807
import Mathlib.Logic.Equiv.Defs

open OMA.S_mo_84807

universe u

/-! ### Part 1: Classical Set-based profunctor equivalences and composition compatibility -/

private lemma q33 {A : SmallCat.{u}} {F G : Copsh A} {φ ψ : CopshHom F G}
    (h : ∀ a x, φ.app a x = ψ.app a x) : φ = ψ := by
  cases φ; cases ψ
  congr 1; funext a x; exact h a x

private lemma q90 {A B : SmallCat.{u}} {P Q : Profunctor A B} {η θ : ProfHom P Q}
    (h : ∀ a b x, η.app a b x = θ.app a b x) : η = θ := by
  cases η; cases θ
  congr 1; funext a b x; exact h a b x

private lemma q150 {A B : SmallCat.{u}} {F G : OpToCopsh A B}
    {η θ : OpToCopshHom F G} (h : ∀ a b x, (η.app a).app b x = (θ.app a).app b x) :
    η = θ := by
  cases η; cases θ
  congr 1; funext a; exact q33 (h a)

private lemma q146 {A B : SmallCat.{u}} {L M : CopshFunctor A B}
    {η θ : CopshNatTrans L M} (h : ∀ F b x, (η.app F).app b x = (θ.app F).app b x) :
    η = θ := by
  cases η; cases θ
  congr 1; funext F; exact q33 (h F)

private def q147 {A B : SmallCat.{u}} (F : OpToCopsh A B) : Profunctor A B where
  obj a b := (F.obj a).obj b
  lmap f x := (F.map f).app _ x
  rmap g x := (F.obj _).map g x
  lmap_id a b x := by rw [F.map_id]; rfl
  lmap_comp f g x := by rw [F.map_comp]; rfl
  rmap_id a b x := (F.obj a).map_id b x
  rmap_comp f g x := (F.obj _).map_comp f g x
  lr_comm f g x := (F.map f).naturality g x

private lemma q143 (A B : SmallCat.{u}) :
    Function.Bijective (@curryProf A B) := by
  constructor
  · intro P Q h
    have h1 := congrArg q147 h
    cases P; cases Q
    exact h1
  · intro F
    refine ⟨q147 F, ?_⟩
    cases F with
    | mk obj map map_id map_comp =>
      rfl

private def q160 {A B : SmallCat.{u}} {P Q : Profunctor A B}
    (η : OpToCopshHom (curryProf P) (curryProf Q)) : ProfHom P Q where
  app a b x := (η.app a).app b x
  nat_left f x := by
    have h := congrArg (fun k => k.app _ x) (η.naturality f)
    exact h
  nat_right g x := (η.app _).naturality g x

private lemma q132 (A B : SmallCat.{u}) (P Q : Profunctor A B) :
    Function.Bijective (@curryProfHom A B P Q) := by
  constructor
  · intro η θ h
    exact q90 (fun a b x => congrArg (fun k => (k.app a).app b x) h)
  · intro η
    refine ⟨q160 η, ?_⟩
    exact q150 (fun _ _ _ => rfl)

private inductive SetTensorRel {A B : SmallCat.{u}}
    (P : Profunctor A B) (F : Copsh A) (b : B.Obj) :
    (Σ a : A.Obj, P.obj a b × F.obj a) → (Σ a : A.Obj, P.obj a b × F.obj a) → Prop
  | step {a a' : A.Obj} (f : A.Hom a a') (p : P.obj a' b) (x : F.obj a) :
      SetTensorRel P F b ⟨a, P.lmap f p, x⟩ ⟨a', p, F.map f x⟩

private def q105 {A B : SmallCat.{u}} (P : Profunctor A B) (F : Copsh A) : Copsh B where
  obj b := Quot (SetTensorRel P F b)
  map g := Quot.lift (fun ⟨a, p, x⟩ => Quot.mk _ ⟨a, P.rmap g p, x⟩) (by
    intro _ _ h
    cases h with
    | step f p x =>
      dsimp only
      rw [← P.lr_comm]
      exact Quot.sound (SetTensorRel.step f (P.rmap g p) x))
  map_id b q := by
    refine Quot.inductionOn q ?_
    rintro ⟨a, p, x⟩
    change Quot.mk (SetTensorRel P F b) ⟨a, P.rmap (B.id b) p, x⟩ =
      Quot.mk (SetTensorRel P F b) ⟨a, p, x⟩
    rw [P.rmap_id]
  map_comp g h q := by
    refine Quot.inductionOn q ?_
    rintro ⟨a, p, x⟩
    change Quot.mk (SetTensorRel P F _) ⟨a, P.rmap (B.comp g h) p, x⟩ =
      Quot.mk (SetTensorRel P F _) ⟨a, P.rmap h (P.rmap g p), x⟩
    rw [P.rmap_comp]

private def q155 {A B : SmallCat.{u}} (P : Profunctor A B)
    {F G : Copsh A} (φ : CopshHom F G) : CopshHom (q105 P F) (q105 P G) where
  app b := Quot.lift (fun ⟨a, p, x⟩ => Quot.mk _ ⟨a, p, φ.app a x⟩) (by
    intro _ _ h
    cases h with
    | step f p x =>
      dsimp only
      rw [φ.naturality]
      exact Quot.sound (SetTensorRel.step f p (φ.app _ x)))
  naturality g q := by
    refine Quot.inductionOn q ?_
    rintro ⟨a, p, x⟩
    rfl

private def q38 {A B : SmallCat.{u}} (P : Profunctor A B) : CopshFunctor A B where
  obj := q105 P
  map := q155 P
  map_id F := q33 (fun b q => by
    refine Quot.inductionOn q ?_
    rintro ⟨a, p, x⟩; rfl)
  map_comp φ ψ := q33 (fun b q => by
    refine Quot.inductionOn q ?_
    rintro ⟨a, p, x⟩; rfl)

private def q95 {A B : SmallCat.{u}} {P Q : Profunctor A B} (η : ProfHom P Q) :
    CopshNatTrans (q38 P) (q38 Q) where
  app F :=
    { app := fun b => Quot.lift (fun ⟨a, p, x⟩ => Quot.mk _ ⟨a, η.app a b p, x⟩) (by
        intro _ _ h
        cases h with
        | step f p x =>
          dsimp only
          rw [η.nat_left]
          exact Quot.sound (SetTensorRel.step f (η.app _ b p) x))
      naturality := fun g q => by
        refine Quot.inductionOn q ?_
        rintro ⟨a, p, x⟩
        change Quot.mk (SetTensorRel Q F _) ⟨a, η.app a _ (P.rmap g p), x⟩ =
          Quot.mk (SetTensorRel Q F _) ⟨a, Q.rmap g (η.app a _ p), x⟩
        rw [η.nat_right] }
  naturality φ := q33 (fun b q => by
    refine Quot.inductionOn q ?_
    rintro ⟨a, p, x⟩; rfl)

private def q112 {A B : SmallCat.{u}} (P : Profunctor A B) (G : Copsh B) : Copsh A where
  obj a := CopshHom ((curryProf P).obj a) G
  map f α := CopshHom.comp ((curryProf P).map f) α
  map_id a α := q33 (fun b p => by
    dsimp only [curryProf] at p ⊢
    exact congrArg (α.app b) (P.lmap_id a b p))
  map_comp f g α := q33 (fun b p => by
    dsimp only [curryProf] at p ⊢
    exact congrArg (α.app b) (P.lmap_comp f g p))

private def q48 {A B : SmallCat.{u}} (P : Profunctor A B)
    (F : Copsh A) (G : Copsh B) (ψ : CopshHom ((q38 P).obj F) G) :
    CopshHom F (q112 P G) where
  app a x :=
    { app := fun b p => ψ.app b (Quot.mk _ ⟨a, p, x⟩)
      naturality := fun g p => ψ.naturality g (Quot.mk _ ⟨a, p, x⟩) }
  naturality f x := q33 (fun b p => by
    change ψ.app b (Quot.mk _ ⟨_, p, F.map f x⟩) = ψ.app b (Quot.mk _ ⟨_, P.lmap f p, x⟩)
    exact congrArg (ψ.app b) (Quot.sound (SetTensorRel.step f p x)).symm)

private def q53 {A B : SmallCat.{u}} (P : Profunctor A B)
    (F : Copsh A) (G : Copsh B) (α : CopshHom F (q112 P G)) :
    CopshHom ((q38 P).obj F) G where
  app b := Quot.lift (fun ⟨a, p, x⟩ => (α.app a x).app b p) (by
    intro _ _ h
    cases h with
    | step f p x =>
      dsimp only
      have hn := congrArg (fun k => k.app b p) (α.naturality f x)
      exact hn.symm)
  naturality g q := by
    refine Quot.inductionOn q ?_
    rintro ⟨a, p, x⟩
    exact (α.app a x).naturality g p

private lemma q80 {A B : SmallCat.{u}} (P : Profunctor A B)
    (F : Copsh A) (G : Copsh B) (ψ : CopshHom ((q38 P).obj F) G) :
    q53 P F G (q48 P F G ψ) = ψ :=
  q33 (fun b q => by
    refine Quot.inductionOn q ?_
    rintro ⟨a, p, x⟩; rfl)

private lemma q119 {A B : SmallCat.{u}} (P : Profunctor A B)
    (F : Copsh A) (G : Copsh B) (α : CopshHom F (q112 P G)) :
    q48 P F G (q53 P F G α) = α :=
  q33 (fun _ _ => q33 (fun _ _ => rfl))

private lemma q98 {A B : SmallCat.{u}} (P : Profunctor A B)
    {F₁ F₂ : Copsh A} (φ : CopshHom F₁ F₂) (G : Copsh B)
    (ψ : CopshHom ((q38 P).obj F₂) G) :
    q48 P F₁ G (CopshHom.comp ((q38 P).map φ) ψ) =
      CopshHom.comp φ (q48 P F₂ G ψ) :=
  q33 (fun _ _ => q33 (fun _ _ => rfl))

private lemma q67 {A B : SmallCat.{u}} (P : Profunctor A B) :
    IsCocontinuous (q38 P) := by
  constructor
  · intro I F S ι hS T g
    obtain ⟨h, hh, huniq⟩ := hS (q112 P T) (fun i => q48 P (F i) T (g i))
    refine ⟨q53 P S T h, ?_, ?_⟩
    · intro i
      have h1 : q48 P (F i) T
          (CopshHom.comp ((q38 P).map (ι i)) (q53 P S T h)) =
          q48 P (F i) T (g i) := by
        rw [q98, q119, hh i]
      calc
        CopshHom.comp ((q38 P).map (ι i)) (q53 P S T h)
          = q53 P (F i) T (q48 P (F i) T
              (CopshHom.comp ((q38 P).map (ι i)) (q53 P S T h))) :=
            (q80 P (F i) T _).symm
        _ = q53 P (F i) T (q48 P (F i) T (g i)) := by rw [h1]
        _ = g i := q80 P (F i) T (g i)
    · intro k hk
      have hk' : q48 P S T k = h := by
        apply huniq
        intro i
        rw [← q98, hk i]
      rw [← hk', q80]
  · intro F G φ ψ Q q ⟨hcomm, hQ⟩
    refine ⟨?_, ?_⟩
    · rw [← (q38 P).map_comp, hcomm, (q38 P).map_comp]
    · intro T h hh
      have h' : CopshHom.comp φ (q48 P G T h) =
          CopshHom.comp ψ (q48 P G T h) := by
        rw [← q98, ← q98, hh]
      obtain ⟨u, hu, huniq⟩ := hQ (q112 P T) (q48 P G T h) h'
      refine ⟨q53 P Q T u, ?_, ?_⟩
      · have h1 : q48 P G T
            (CopshHom.comp ((q38 P).map q) (q53 P Q T u)) =
            q48 P G T h := by
          rw [q98, q119, hu]
        calc
          CopshHom.comp ((q38 P).map q) (q53 P Q T u)
            = q53 P G T (q48 P G T
                (CopshHom.comp ((q38 P).map q) (q53 P Q T u))) :=
              (q80 P G T _).symm
          _ = q53 P G T (q48 P G T h) := by rw [h1]
          _ = h := q80 P G T h
      · intro r hr
        have hr' : q48 P Q T r = u := by
          apply huniq
          rw [← q98, hr]
        rw [← hr', q80]

private def q74 {A B : SmallCat.{u}} (P : Profunctor A B) :
    ProfIso (evalYonedaSet (q38 P)) P where
  hom :=
    { app := fun a b => Quot.lift (fun ⟨_, p, f⟩ => P.lmap f p) (by
        intro _ _ h
        cases h with
        | step g p f =>
          dsimp only [yonedaCopsh] at f ⊢
          exact (P.lmap_comp f g p).symm)
      nat_left := fun f q => by
        refine Quot.inductionOn q ?_
        rintro ⟨a', p, g⟩
        exact P.lmap_comp f g p
      nat_right := fun g q => by
        refine Quot.inductionOn q ?_
        rintro ⟨a', p, f⟩
        exact P.lr_comm f g p }
  inv :=
    { app := fun a b p => Quot.mk _ ⟨a, p, A.id a⟩
      nat_left := fun {a' a b} f p => by
        change Quot.mk (SetTensorRel P (yonedaCopsh A a') b) ⟨a', P.lmap f p, A.id a'⟩ =
          Quot.mk (SetTensorRel P (yonedaCopsh A a') b) ⟨a, p, A.comp f (A.id a)⟩
        rw [A.comp_id]
        have h := Quot.sound (SetTensorRel.step (P := P) (F := yonedaCopsh A a') (b := b) f p (A.id a'))
        dsimp only [yonedaCopsh] at h
        rw [A.id_comp] at h
        exact h
      nat_right := fun _ _ => rfl }
  hom_inv_id := fun a b q => by
    refine Quot.inductionOn q ?_
    rintro ⟨a', p, f⟩
    change Quot.mk (SetTensorRel P (yonedaCopsh A a) b) ⟨a, P.lmap f p, A.id a⟩ =
      Quot.mk (SetTensorRel P (yonedaCopsh A a) b) ⟨a', p, f⟩
    dsimp only [yonedaCopsh] at f
    have h := Quot.sound (SetTensorRel.step (P := P) (F := yonedaCopsh A a) (b := b) f p (A.id a))
    change Quot.mk (SetTensorRel P (yonedaCopsh A a) b) ⟨a, P.lmap f p, A.id a⟩ =
      Quot.mk (SetTensorRel P (yonedaCopsh A a) b) ⟨a', p, A.comp (A.id a) f⟩ at h
    rw [A.id_comp] at h
    exact h
  inv_hom_id := fun a b p => P.lmap_id a b p

private lemma q134 {A B : SmallCat.{u}} (P : Profunctor A B) :
    IsLeftKanOf P (q38 P) :=
  ⟨q67 P, ⟨q74 P⟩⟩

private def q69 {A : SmallCat.{u}} {I : Type u} (G : I → Copsh A) : Copsh A where
  obj a := Σ i : I, (G i).obj a
  map f x := ⟨x.1, (G x.1).map f x.2⟩
  map_id a x := by
    cases x with
    | mk i y => simp only [(G i).map_id]
  map_comp f g x := by
    cases x with
    | mk i y => simp only [(G i).map_comp]

private def q102 {A : SmallCat.{u}} {I : Type u} (G : I → Copsh A) (i : I) :
    CopshHom (G i) (q69 G) where
  app _ x := ⟨i, x⟩
  naturality _ _ := rfl

private lemma q87 {A : SmallCat.{u}} {I : Type u} (G : I → Copsh A) :
    IsCopshCoproduct G (q69 G) (q102 G) := by
  intro T g
  refine ⟨{ app := fun a ⟨i, x⟩ => (g i).app a x
            naturality := fun f ⟨i, x⟩ => (g i).naturality f x }, ?_, ?_⟩
  · intro i; exact q33 (fun _ _ => rfl)
  · intro h hh
    exact q33 (fun a ⟨i, x⟩ => congrArg (fun k => k.app a x) (hh i))

private def q56 {A B : SmallCat.{u}} {L M : CopshFunctor A B}
    (η : CopshNatTrans L M) : ProfHom (evalYonedaSet L) (evalYonedaSet M) where
  app a b x := (η.app (yonedaCopsh A a)).app b x
  nat_left f x := congrArg (fun k => k.app _ x) (η.naturality (yonedaCopshMap f))
  nat_right g x := (η.app _).naturality g x

private def q46 {A : SmallCat.{u}} (F : Copsh A) (a : A.Obj) (x : F.obj a) :
    CopshHom (yonedaCopsh A a) F where
  app _ f := F.map f x
  naturality g f := F.map_comp f g x

private lemma q124 {A : SmallCat.{u}} {F G : Copsh A} (φ : CopshHom F G)
    (a : A.Obj) (x : F.obj a) :
    CopshHom.comp (q46 F a x) φ = q46 G a (φ.app a x) :=
  q33 (fun _ f => φ.naturality f x)

private lemma q159 {A : SmallCat.{u}} (F : Copsh A) {a a' : A.Obj}
    (f : A.Hom a a') (x : F.obj a) :
    CopshHom.comp (yonedaCopshMap f) (q46 F a x) = q46 F a' (F.map f x) :=
  q33 (fun _ g => F.map_comp f g x)

private lemma q94 {A B : SmallCat.{u}} {L M : CopshFunctor A B}
    (hL : IsCocontinuous L) (α : ProfHom (evalYonedaSet L) (evalYonedaSet M)) :
    ∃! η : CopshNatTrans L M, q56 η = α := by
  have hq_coeq : ∀ F : Copsh A,
      let S1 := q69 (fun (p : Σ a : A.Obj, F.obj a) => yonedaCopsh A p.1)
      let S0 := q69 (fun (p : Σ (a a' : A.Obj), A.Hom a a' × F.obj a) => yonedaCopsh A p.2.1)
      let φ0 : CopshHom S0 S1 :=
        { app := fun _ ⟨⟨a, _, f, x⟩, g⟩ => ⟨⟨a, x⟩, A.comp f g⟩
          naturality := fun h ⟨⟨a, _, f, x⟩, g⟩ => by
            dsimp only [q69, yonedaCopsh] at g ⊢
            exact congrArg (fun k => (⟨⟨a, x⟩, k⟩ : S1.obj _)) (A.comp_assoc f g h).symm }
      let ψ0 : CopshHom S0 S1 :=
        { app := fun _ ⟨⟨_, a', f, x⟩, g⟩ => ⟨⟨a', F.map f x⟩, g⟩
          naturality := fun _ _ => rfl }
      let q0 : CopshHom S1 F :=
        { app := fun _ ⟨⟨_, x⟩, g⟩ => F.map g x
          naturality := fun h ⟨⟨_, x⟩, g⟩ => F.map_comp g h x }
      IsCopshCoequalizer φ0 ψ0 F q0 := by
    intro F
    refine ⟨q33 (fun _ ⟨⟨a, a', f, x⟩, g⟩ => F.map_comp f g x), ?_⟩
    intro T h hh
    refine ⟨{ app := fun a x => h.app a ⟨⟨a, x⟩, A.id a⟩
              naturality := fun {a a'} f x => by
                have h1 := congrArg (fun k => k.app a' ⟨⟨a, a', f, x⟩, A.id a'⟩) hh
                dsimp only [CopshHom.comp] at h1
                rw [A.comp_id] at h1
                rw [← h1]
                have h2 := h.naturality f ⟨⟨a, x⟩, A.id a⟩
                dsimp only [q69, yonedaCopsh] at h2
                rw [A.id_comp] at h2
                exact h2 }, ?_, ?_⟩
    · refine q33 (fun c ⟨⟨a, x⟩, g⟩ => ?_)
      dsimp only [yonedaCopsh] at g
      have h1 := congrArg (fun k => k.app c ⟨⟨a, c, g, x⟩, A.id c⟩) hh
      dsimp only [CopshHom.comp] at h1
      rw [A.comp_id] at h1
      exact h1.symm
    · intro u hu
      refine q33 (fun a x => ?_)
      have h1 := congrArg (fun k => k.app a ⟨⟨a, x⟩, A.id a⟩) hu
      dsimp only [CopshHom.comp] at h1
      rw [F.map_id] at h1
      exact h1
  have hcomp_exists : ∀ F : Copsh A,
      ∃! u : CopshHom (L.obj F) (M.obj F),
        ∀ (a : A.Obj) (x : F.obj a),
          CopshHom.comp (L.map (q46 F a x)) u =
            CopshHom.comp
              ({ app := fun b y => α.app a b y
                 naturality := fun g y => α.nat_right g y } :
                CopshHom (L.obj (yonedaCopsh A a)) (M.obj (yonedaCopsh A a)))
              (M.map (q46 F a x)) := by
    intro F
    let I1 := Σ a : A.Obj, F.obj a
    let G1 : I1 → Copsh A := fun ⟨a, _⟩ => yonedaCopsh A a
    let S1 := q69 G1
    let ι1 := q102 G1
    let I0 := Σ (a a' : A.Obj), A.Hom a a' × F.obj a
    let G0 : I0 → Copsh A := fun ⟨_, a', _, _⟩ => yonedaCopsh A a'
    let S0 := q69 G0
    let ι0 := q102 G0
    let φ0 : CopshHom S0 S1 :=
      { app := fun _ ⟨⟨a, _, f, x⟩, g⟩ => ⟨⟨a, x⟩, A.comp f g⟩
        naturality := fun h ⟨⟨a, _, f, x⟩, g⟩ => by
          dsimp only [G0, q69, yonedaCopsh] at g ⊢
          exact congrArg (fun k => (⟨⟨a, x⟩, k⟩ : S1.obj _)) (A.comp_assoc f g h).symm }
    let ψ0 : CopshHom S0 S1 :=
      { app := fun _ ⟨⟨_, a', f, x⟩, g⟩ => ⟨⟨a', F.map f x⟩, g⟩
        naturality := fun _ _ => rfl }
    let q0 : CopshHom S1 F :=
      { app := fun _ ⟨⟨_, x⟩, g⟩ => F.map g x
        naturality := fun h ⟨⟨_, x⟩, g⟩ => F.map_comp g h x }
    have hS1 := hL.1 I1 G1 S1 ι1 (q87 G1)
    have hS0 := hL.1 I0 G0 S0 ι0 (q87 G0)
    have hcoeq := hL.2 S0 S1 φ0 ψ0 F q0 (hq_coeq F)
    let α_hom (a : A.Obj) : CopshHom (L.obj (yonedaCopsh A a)) (M.obj (yonedaCopsh A a)) :=
      { app := fun b y => α.app a b y
        naturality := fun g y => α.nat_right g y }
    obtain ⟨hS1_map, hhS1, hhS1_uniq⟩ :=
      hS1 (M.obj F) (fun ⟨a, x⟩ => CopshHom.comp (α_hom a) (M.map (q46 F a x)))
    have hEq : CopshHom.comp (L.map φ0) hS1_map = CopshHom.comp (L.map ψ0) hS1_map := by
      obtain ⟨w0, _, h0_uniq⟩ := hS0 (M.obj F) (fun i =>
        CopshHom.comp (L.map (ι0 i)) (CopshHom.comp (L.map ψ0) hS1_map))
      have h_rhs : CopshHom.comp (L.map ψ0) hS1_map = w0 := h0_uniq _ (fun _ => rfl)
      rw [h_rhs]
      apply h0_uniq
      rintro ⟨a, a', f, x⟩
      have hφ_in : CopshHom.comp (ι0 ⟨a, a', f, x⟩) φ0 =
          CopshHom.comp (yonedaCopshMap f) (ι1 ⟨a, x⟩) :=
        q33 (fun _ _ => rfl)
      have hψ_in : CopshHom.comp (ι0 ⟨a, a', f, x⟩) ψ0 = ι1 ⟨a', F.map f x⟩ :=
        q33 (fun _ _ => rfl)
      have hα_nat : CopshHom.comp (L.map (yonedaCopshMap f)) (α_hom a) =
          CopshHom.comp (α_hom a') (M.map (yonedaCopshMap f)) :=
        q33 (fun b y => α.nat_left f y)
      calc
        CopshHom.comp (L.map (ι0 ⟨a, a', f, x⟩)) (CopshHom.comp (L.map φ0) hS1_map)
          = CopshHom.comp (L.map (CopshHom.comp (ι0 ⟨a, a', f, x⟩) φ0)) hS1_map := by
              rw [L.map_comp]; rfl
        _ = CopshHom.comp (L.map (CopshHom.comp (yonedaCopshMap f) (ι1 ⟨a, x⟩))) hS1_map := by
              rw [hφ_in]
        _ = CopshHom.comp (L.map (yonedaCopshMap f)) (CopshHom.comp (L.map (ι1 ⟨a, x⟩)) hS1_map) := by
              rw [L.map_comp]; rfl
        _ = CopshHom.comp (L.map (yonedaCopshMap f)) (CopshHom.comp (α_hom a) (M.map (q46 F a x))) := by
              rw [hhS1 ⟨a, x⟩]
        _ = CopshHom.comp (CopshHom.comp (L.map (yonedaCopshMap f)) (α_hom a)) (M.map (q46 F a x)) := rfl
        _ = CopshHom.comp (CopshHom.comp (α_hom a') (M.map (yonedaCopshMap f))) (M.map (q46 F a x)) := by
              rw [hα_nat]
        _ = CopshHom.comp (α_hom a') (M.map (CopshHom.comp (yonedaCopshMap f) (q46 F a x))) := by
              rw [M.map_comp]; rfl
        _ = CopshHom.comp (α_hom a') (M.map (q46 F a' (F.map f x))) := by rw [q159]
        _ = CopshHom.comp (L.map (ι1 ⟨a', F.map f x⟩)) hS1_map := (hhS1 ⟨a', F.map f x⟩).symm
        _ = CopshHom.comp (L.map (CopshHom.comp (ι0 ⟨a, a', f, x⟩) ψ0)) hS1_map := by rw [hψ_in]
        _ = CopshHom.comp (L.map (ι0 ⟨a, a', f, x⟩)) (CopshHom.comp (L.map ψ0) hS1_map) := by
              rw [L.map_comp]; rfl
    obtain ⟨u, hu, hu_uniq⟩ := hcoeq.2 (M.obj F) hS1_map hEq
    refine ⟨u, ?_, ?_⟩
    · intro a x
      have hq_in : CopshHom.comp (ι1 ⟨a, x⟩) q0 = q46 F a x :=
        q33 (fun _ _ => rfl)
      calc
        CopshHom.comp (L.map (q46 F a x)) u
          = CopshHom.comp (L.map (CopshHom.comp (ι1 ⟨a, x⟩) q0)) u := by rw [hq_in]
        _ = CopshHom.comp (L.map (ι1 ⟨a, x⟩)) (CopshHom.comp (L.map q0) u) := by
              rw [L.map_comp]; rfl
        _ = CopshHom.comp (L.map (ι1 ⟨a, x⟩)) hS1_map := by rw [hu]
        _ = CopshHom.comp (α_hom a) (M.map (q46 F a x)) := hhS1 ⟨a, x⟩
    · intro u' hu'
      apply hu_uniq
      apply hhS1_uniq
      rintro ⟨a, x⟩
      have hq_in : CopshHom.comp (ι1 ⟨a, x⟩) q0 = q46 F a x :=
        q33 (fun _ _ => rfl)
      change CopshHom.comp (L.map (ι1 ⟨a, x⟩)) (CopshHom.comp (L.map q0) u') = _
      have h_assoc : CopshHom.comp (L.map (ι1 ⟨a, x⟩)) (CopshHom.comp (L.map q0) u') =
          CopshHom.comp (CopshHom.comp (L.map (ι1 ⟨a, x⟩)) (L.map q0)) u' := rfl
      rw [h_assoc, ← L.map_comp, hq_in, hu' a x]
  let η_app (F : Copsh A) : CopshHom (L.obj F) (M.obj F) := (hcomp_exists F).choose
  have hη_spec (F : Copsh A) := (hcomp_exists F).choose_spec.1
  have hη_uniq (F : Copsh A) := (hcomp_exists F).choose_spec.2
  have hη_nat : ∀ {F G : Copsh A} (φ : CopshHom F G),
      CopshHom.comp (L.map φ) (η_app G) = CopshHom.comp (η_app F) (M.map φ) := by
    intro F G φ
    let I1 := Σ a : A.Obj, F.obj a
    let G1 : I1 → Copsh A := fun ⟨a, _⟩ => yonedaCopsh A a
    let S1 := q69 G1
    let ι1 := q102 G1
    let I0 := Σ (a a' : A.Obj), A.Hom a a' × F.obj a
    let G0 : I0 → Copsh A := fun ⟨_, a', _, _⟩ => yonedaCopsh A a'
    let S0 := q69 G0
    let φ0 : CopshHom S0 S1 :=
      { app := fun _ ⟨⟨a, _, f, x⟩, g⟩ => ⟨⟨a, x⟩, A.comp f g⟩
        naturality := fun h ⟨⟨a, _, f, x⟩, g⟩ => by
          dsimp only [G0, q69, yonedaCopsh] at g ⊢
          exact congrArg (fun k => (⟨⟨a, x⟩, k⟩ : S1.obj _)) (A.comp_assoc f g h).symm }
    let ψ0 : CopshHom S0 S1 :=
      { app := fun _ ⟨⟨_, a', f, x⟩, g⟩ => ⟨⟨a', F.map f x⟩, g⟩
        naturality := fun _ _ => rfl }
    let q0 : CopshHom S1 F :=
      { app := fun _ ⟨⟨_, x⟩, g⟩ => F.map g x
        naturality := fun h ⟨⟨_, x⟩, g⟩ => F.map_comp g h x }
    have hS1 := hL.1 I1 G1 S1 ι1 (q87 G1)
    have hcoeq := hL.2 S0 S1 φ0 ψ0 F q0 (hq_coeq F)
    have h_on_S1 : CopshHom.comp (L.map q0) (CopshHom.comp (L.map φ) (η_app G)) =
        CopshHom.comp (L.map q0) (CopshHom.comp (η_app F) (M.map φ)) := by
      obtain ⟨_, _, h1_uniq⟩ := hS1 (M.obj G) (fun i =>
        CopshHom.comp (L.map (ι1 i)) (CopshHom.comp (L.map q0) (CopshHom.comp (η_app F) (M.map φ))))
      have h_rhs : CopshHom.comp (L.map q0) (CopshHom.comp (η_app F) (M.map φ)) = _ :=
        h1_uniq _ (fun _ => rfl)
      rw [h_rhs]
      apply h1_uniq
      rintro ⟨a, x⟩
      have hq_in : CopshHom.comp (ι1 ⟨a, x⟩) q0 = q46 F a x :=
        q33 (fun _ _ => rfl)
      calc
        CopshHom.comp (L.map (ι1 ⟨a, x⟩)) (CopshHom.comp (L.map q0) (CopshHom.comp (L.map φ) (η_app G)))
          = CopshHom.comp (L.map (CopshHom.comp (ι1 ⟨a, x⟩) q0)) (CopshHom.comp (L.map φ) (η_app G)) := by
              rw [L.map_comp]; rfl
        _ = CopshHom.comp (L.map (q46 F a x)) (CopshHom.comp (L.map φ) (η_app G)) := by rw [hq_in]
        _ = CopshHom.comp (L.map (CopshHom.comp (q46 F a x) φ)) (η_app G) := by
              rw [L.map_comp]; rfl
        _ = CopshHom.comp (L.map (q46 G a (φ.app a x))) (η_app G) := by rw [q124]
        _ = CopshHom.comp
              ({ app := fun b y => α.app a b y
                 naturality := fun g y => α.nat_right g y } :
                CopshHom (L.obj (yonedaCopsh A a)) (M.obj (yonedaCopsh A a)))
              (M.map (q46 G a (φ.app a x))) := hη_spec G a (φ.app a x)
        _ = CopshHom.comp
              ({ app := fun b y => α.app a b y
                 naturality := fun g y => α.nat_right g y } :
                CopshHom (L.obj (yonedaCopsh A a)) (M.obj (yonedaCopsh A a)))
              (M.map (CopshHom.comp (q46 F a x) φ)) := by rw [q124]
        _ = CopshHom.comp
              (CopshHom.comp
                ({ app := fun b y => α.app a b y
                   naturality := fun g y => α.nat_right g y } :
                  CopshHom (L.obj (yonedaCopsh A a)) (M.obj (yonedaCopsh A a)))
                (M.map (q46 F a x)))
              (M.map φ) := by rw [M.map_comp]; rfl
        _ = CopshHom.comp (CopshHom.comp (L.map (q46 F a x)) (η_app F)) (M.map φ) := by
              rw [hη_spec F a x]
        _ = CopshHom.comp (L.map (q46 F a x)) (CopshHom.comp (η_app F) (M.map φ)) := rfl
        _ = CopshHom.comp (L.map (CopshHom.comp (ι1 ⟨a, x⟩) q0)) (CopshHom.comp (η_app F) (M.map φ)) := by
              rw [hq_in]
        _ = CopshHom.comp (L.map (ι1 ⟨a, x⟩)) (CopshHom.comp (L.map q0) (CopshHom.comp (η_app F) (M.map φ))) := by
              rw [L.map_comp]; rfl
    obtain ⟨_, _, hq_uniq⟩ := hcoeq.2 (M.obj G)
      (CopshHom.comp (L.map q0) (CopshHom.comp (η_app F) (M.map φ))) (by
        have h1 : CopshHom.comp (L.map φ0) (CopshHom.comp (L.map q0) (CopshHom.comp (η_app F) (M.map φ))) =
            CopshHom.comp (CopshHom.comp (L.map φ0) (L.map q0)) (CopshHom.comp (η_app F) (M.map φ)) := rfl
        have h2 : CopshHom.comp (L.map ψ0) (CopshHom.comp (L.map q0) (CopshHom.comp (η_app F) (M.map φ))) =
            CopshHom.comp (CopshHom.comp (L.map ψ0) (L.map q0)) (CopshHom.comp (η_app F) (M.map φ)) := rfl
        rw [h1, h2, hcoeq.1])
    rw [hq_uniq _ h_on_S1, ← hq_uniq _ rfl]
  let η : CopshNatTrans L M := ⟨η_app, hη_nat⟩
  refine ⟨η, ?_, ?_⟩
  · refine q90 (fun a b y => ?_)
    have hid : q46 (yonedaCopsh A a) a (A.id a) = CopshHom.id (yonedaCopsh A a) :=
      q33 (fun _ f => A.id_comp f)
    have h1 := hη_spec (yonedaCopsh A a) a (A.id a)
    rw [hid, L.map_id, M.map_id] at h1
    exact congrArg (fun k => k.app b y) h1
  · intro θ hθ
    refine q146 (fun F b y => ?_)
    have hθ_eq : θ.app F = η_app F := by
      apply hη_uniq F
      intro a x
      rw [θ.naturality (q46 F a x)]
      congr 1
      refine q33 (fun c z => ?_)
      exact congrArg (fun k => k.app a c z) hθ
    exact congrArg (fun k => k.app b y) hθ_eq

private lemma q78 {A B : SmallCat.{u}} {L M : CopshFunctor A B}
    (hL : IsCocontinuous L) (hM : IsCocontinuous M)
    (e : ProfIso (evalYonedaSet L) (evalYonedaSet M)) :
    Nonempty (CopshNatIso L M) := by
  obtain ⟨η, hη, _⟩ := q94 hL e.hom
  obtain ⟨θ, hθ, _⟩ := q94 hM e.inv
  have hidL : ∀ F : Copsh A, CopshHom.comp (η.app F) (θ.app F) = CopshHom.id (L.obj F) := by
    let ηθ : CopshNatTrans L L :=
      { app := fun F => CopshHom.comp (η.app F) (θ.app F)
        naturality := fun φ => by
          have h1 := η.naturality φ
          have h2 := θ.naturality φ
          exact q33 (fun b x => by
            change (θ.app _).app b ((η.app _).app b ((L.map φ).app b x)) =
              (L.map φ).app b ((θ.app _).app b ((η.app _).app b x))
            have h1' := congrArg (fun k => k.app b x) h1
            have h2' := congrArg (fun k => k.app b ((η.app _).app b x)) h2
            dsimp only [CopshHom.comp] at h1' h2'
            rw [h1', h2']) }
    let idL : CopshNatTrans L L :=
      { app := fun F => CopshHom.id (L.obj F)
        naturality := fun _ => q33 (fun _ _ => rfl) }
    have heq : q56 ηθ = q56 idL := q90 (fun a b x => by
      change (θ.app (yonedaCopsh A a)).app b ((η.app (yonedaCopsh A a)).app b x) = x
      have h1 := congrArg (fun k => k.app a b x) hη
      have h2 := congrArg (fun k => k.app a b (e.hom.app a b x)) hθ
      change (η.app (yonedaCopsh A a)).app b x = e.hom.app a b x at h1
      change (θ.app (yonedaCopsh A a)).app b (e.hom.app a b x) = e.inv.app a b (e.hom.app a b x) at h2
      rw [h1, h2, e.hom_inv_id])
    obtain ⟨_, _, huniq⟩ := q94 hL (q56 idL)
    have hηθ : ηθ = idL := (huniq ηθ heq).trans (huniq idL rfl).symm
    intro F
    exact congrArg (fun k => k.app F) hηθ
  have hidM : ∀ F : Copsh A, CopshHom.comp (θ.app F) (η.app F) = CopshHom.id (M.obj F) := by
    let θη : CopshNatTrans M M :=
      { app := fun F => CopshHom.comp (θ.app F) (η.app F)
        naturality := fun φ => by
          have h1 := θ.naturality φ
          have h2 := η.naturality φ
          exact q33 (fun b x => by
            change (η.app _).app b ((θ.app _).app b ((M.map φ).app b x)) =
              (M.map φ).app b ((η.app _).app b ((θ.app _).app b x))
            have h1' := congrArg (fun k => k.app b x) h1
            have h2' := congrArg (fun k => k.app b ((θ.app _).app b x)) h2
            dsimp only [CopshHom.comp] at h1' h2'
            rw [h1', h2']) }
    let idM : CopshNatTrans M M :=
      { app := fun F => CopshHom.id (M.obj F)
        naturality := fun _ => q33 (fun _ _ => rfl) }
    have heq : q56 θη = q56 idM := q90 (fun a b x => by
      change (η.app (yonedaCopsh A a)).app b ((θ.app (yonedaCopsh A a)).app b x) = x
      have h1 := congrArg (fun k => k.app a b x) hθ
      have h2 := congrArg (fun k => k.app a b (e.inv.app a b x)) hη
      change (θ.app (yonedaCopsh A a)).app b x = e.inv.app a b x at h1
      change (η.app (yonedaCopsh A a)).app b (e.inv.app a b x) = e.hom.app a b (e.inv.app a b x) at h2
      rw [h1, h2, e.inv_hom_id])
    obtain ⟨_, _, huniq⟩ := q94 hM (q56 idM)
    have hθη : θη = idM := (huniq θη heq).trans (huniq idM rfl).symm
    intro F
    exact congrArg (fun k => k.app F) hθη
  exact ⟨⟨η, θ, hidL, hidM⟩⟩

private def q166 {A B : SmallCat.{u}} {P Q : Profunctor A B}
    (e : ProfIso P Q) : ProfIso Q P where
  hom := e.inv
  inv := e.hom
  hom_inv_id := e.inv_hom_id
  inv_hom_id := e.hom_inv_id

private def q118 {A B : SmallCat.{u}} {P Q R : Profunctor A B}
    (e₁ : ProfIso P Q) (e₂ : ProfIso Q R) : ProfIso P R where
  hom :=
    { app := fun a b x => e₂.hom.app a b (e₁.hom.app a b x)
      nat_left := fun f x => by rw [e₁.hom.nat_left, e₂.hom.nat_left]
      nat_right := fun g x => by rw [e₁.hom.nat_right, e₂.hom.nat_right] }
  inv :=
    { app := fun a b z => e₁.inv.app a b (e₂.inv.app a b z)
      nat_left := fun f z => by rw [e₂.inv.nat_left, e₁.inv.nat_left]
      nat_right := fun g z => by rw [e₂.inv.nat_right, e₁.inv.nat_right] }
  hom_inv_id := fun a b x => by dsimp only; rw [e₂.hom_inv_id, e₁.hom_inv_id]
  inv_hom_id := fun a b z => by dsimp only; rw [e₁.inv_hom_id, e₂.inv_hom_id]

private lemma q139 {A B C : SmallCat.{u}}
    {L : CopshFunctor A B} {M : CopshFunctor B C}
    (hL : IsCocontinuous L) (hM : IsCocontinuous M) :
    IsCocontinuous (CopshFunctor.comp L M) :=
  ⟨fun I F S ι hS => hM.1 I _ _ _ (hL.1 I F S ι hS),
   fun F G φ ψ Q q hQ => hM.2 _ _ _ _ _ _ (hL.2 F G φ ψ Q q hQ)⟩

private lemma q128 {A B : SmallCat.{u}} (P Q : Profunctor A B) :
    Function.Bijective (@q95 A B P Q) := by
  let eP := q74 P
  let eQ := q74 Q
  have hcomp_eval : ∀ α : ProfHom P Q,
      q56 (q95 α) =
        { app := fun a b x => eQ.inv.app a b (α.app a b (eP.hom.app a b x))
          nat_left := fun f x => by rw [eP.hom.nat_left, α.nat_left, eQ.inv.nat_left]
          nat_right := fun g x => by rw [eP.hom.nat_right, α.nat_right, eQ.inv.nat_right] } := by
    intro α
    refine q90 (fun a b q => ?_)
    refine Quot.inductionOn q ?_
    rintro ⟨a', p, f⟩
    dsimp only [yonedaCopsh] at f
    change Quot.mk (SetTensorRel Q (yonedaCopsh A a) b) ⟨a', α.app a' b p, f⟩ =
      Quot.mk (SetTensorRel Q (yonedaCopsh A a) b) ⟨a, α.app a b (P.lmap f p), A.id a⟩
    rw [α.nat_left]
    have h := Quot.sound (SetTensorRel.step (P := Q) (F := yonedaCopsh A a) (b := b)
      f (α.app a' b p) (A.id a))
    change Quot.mk (SetTensorRel Q (yonedaCopsh A a) b) ⟨a, Q.lmap f (α.app a' b p), A.id a⟩ =
      Quot.mk (SetTensorRel Q (yonedaCopsh A a) b) ⟨a', α.app a' b p, A.comp (A.id a) f⟩ at h
    rw [A.id_comp] at h
    exact h.symm
  constructor
  · intro α β h
    have h' := congrArg q56 h
    rw [hcomp_eval α, hcomp_eval β] at h'
    refine q90 (fun a b p => ?_)
    have h1 := congrArg (fun k => eQ.hom.app a b (k.app a b (eP.inv.app a b p))) h'
    dsimp only at h1
    rw [eP.inv_hom_id, eQ.inv_hom_id, eQ.inv_hom_id] at h1
    exact h1
  · intro η
    let α : ProfHom P Q :=
      { app := fun a b p => eQ.hom.app a b ((q56 η).app a b (eP.inv.app a b p))
        nat_left := fun f p => by
          rw [eP.inv.nat_left, (q56 η).nat_left, eQ.hom.nat_left]
        nat_right := fun g p => by
          rw [eP.inv.nat_right, (q56 η).nat_right, eQ.hom.nat_right] }
    refine ⟨α, ?_⟩
    obtain ⟨_, _, huniq⟩ := q94 (q67 P) (q56 η)
    have h1 : q56 (q95 α) = q56 η := by
      rw [hcomp_eval α]
      refine q90 (fun a b x => ?_)
      dsimp only [α]
      rw [eP.hom_inv_id, eQ.hom_inv_id]
    exact (huniq (q95 α) h1).trans (huniq η rfl).symm

private def q145 {A B C : SmallCat.{u}}
    (P : Profunctor A B) (Q : Profunctor B C) :
    ProfIso (profComp Q P) (evalYonedaSet (CopshFunctor.comp (q38 P) (q38 Q))) where
  hom :=
    { app := fun a c => Quot.lift (fun ⟨b, q, p⟩ =>
          Quot.mk _ ⟨b, q, Quot.mk _ ⟨a, p, A.id a⟩⟩) (by
        intro _ _ h
        cases h with
        | step g q p =>
          exact Quot.sound (SetTensorRel.step (P := Q)
            (F := (q38 P).obj (yonedaCopsh A a)) (b := c)
            g q (Quot.mk (SetTensorRel P (yonedaCopsh A a) _) ⟨a, p, A.id a⟩)))
      nat_left := fun {a' a c} f x => by
        refine Quot.inductionOn x ?_
        rintro ⟨b, q, p⟩
        change Quot.mk (SetTensorRel Q ((q38 P).obj (yonedaCopsh A a')) c)
            ⟨b, q, Quot.mk _ ⟨a', P.lmap f p, A.id a'⟩⟩ =
          Quot.mk (SetTensorRel Q ((q38 P).obj (yonedaCopsh A a')) c)
            ⟨b, q, Quot.mk _ ⟨a, p, A.comp f (A.id a)⟩⟩
        rw [A.comp_id]
        have h := Quot.sound (SetTensorRel.step (P := P) (F := yonedaCopsh A a') (b := b)
          f p (A.id a'))
        change Quot.mk (SetTensorRel P (yonedaCopsh A a') b) ⟨a', P.lmap f p, A.id a'⟩ =
          Quot.mk (SetTensorRel P (yonedaCopsh A a') b) ⟨a, p, A.comp (A.id a') f⟩ at h
        rw [A.id_comp] at h
        rw [h]
      nat_right := fun h x => by
        refine Quot.inductionOn x ?_
        rintro ⟨b, q, p⟩; rfl }
  inv :=
    { app := fun a c => Quot.lift (fun ⟨b, q, y⟩ =>
          Quot.lift (fun ⟨_, p, f⟩ => Quot.mk _ ⟨b, q, P.lmap f p⟩) (by
            intro _ _ h
            cases h with
            | step k p f =>
              dsimp only [yonedaCopsh] at f ⊢
              rw [P.lmap_comp]) y) (by
        intro _ _ h
        cases h with
        | step g q y =>
          refine Quot.inductionOn y ?_
          rintro ⟨a', p, f⟩
          dsimp only [q38, q105, yonedaCopsh] at f ⊢
          rw [P.lr_comm]
          exact Quot.sound (ProfCompRel.step g q (P.lmap f p)))
      nat_left := fun f x => by
        refine Quot.inductionOn x ?_
        rintro ⟨b, q, y⟩
        refine Quot.inductionOn y ?_
        rintro ⟨a', p, g⟩
        dsimp only [yonedaCopsh] at g
        change Quot.mk (ProfCompRel Q P _ _) ⟨b, q, P.lmap (A.comp f g) p⟩ =
          Quot.mk (ProfCompRel Q P _ _) ⟨b, q, P.lmap f (P.lmap g p)⟩
        rw [P.lmap_comp]
      nat_right := fun h x => by
        refine Quot.inductionOn x ?_
        rintro ⟨b, q, y⟩
        refine Quot.inductionOn y ?_
        rintro ⟨a', p, g⟩; rfl }
  hom_inv_id := fun a c x => by
    refine Quot.inductionOn x ?_
    rintro ⟨b, q, p⟩
    change Quot.mk (ProfCompRel Q P a c) ⟨b, q, P.lmap (A.id a) p⟩ =
      Quot.mk (ProfCompRel Q P a c) ⟨b, q, p⟩
    rw [P.lmap_id]
  inv_hom_id := fun a c x => by
    refine Quot.inductionOn x ?_
    rintro ⟨b, q, y⟩
    refine Quot.inductionOn y ?_
    rintro ⟨a', p, f⟩
    change Quot.mk (SetTensorRel Q ((q38 P).obj (yonedaCopsh A a)) c)
        ⟨b, q, Quot.mk _ ⟨a, P.lmap f p, A.id a⟩⟩ =
      Quot.mk (SetTensorRel Q ((q38 P).obj (yonedaCopsh A a)) c)
        ⟨b, q, Quot.mk _ ⟨a', p, f⟩⟩
    dsimp only [yonedaCopsh] at f
    have h := Quot.sound (SetTensorRel.step (P := P) (F := yonedaCopsh A a) (b := b)
      f p (A.id a))
    change Quot.mk (SetTensorRel P (yonedaCopsh A a) b) ⟨a, P.lmap f p, A.id a⟩ =
      Quot.mk (SetTensorRel P (yonedaCopsh A a) b) ⟨a', p, A.comp (A.id a) f⟩ at h
    rw [A.id_comp] at h
    rw [h]

private lemma q169 :
    ∀ (A B : SmallCat.{u}),
      Function.Bijective (@curryProf A B) ∧
      (∀ P Q : Profunctor A B, Function.Bijective (@curryProfHom A B P Q)) ∧
      (∃ (Φ : Profunctor A B → CopshFunctor A B)
         (Φ_map : ∀ {P Q : Profunctor A B}, ProfHom P Q → CopshNatTrans (Φ P) (Φ Q)),
        (∀ P : Profunctor A B, IsLeftKanOf P (Φ P)) ∧
        (∀ (L : CopshFunctor A B), IsCocontinuous L →
          Nonempty (CopshNatIso (Φ (evalYonedaSet L)) L)) ∧
        (∀ (P Q : Profunctor A B), Function.Bijective (@Φ_map P Q)) ∧
        (∀ (C : SmallCat.{u}) (ΦBC : Profunctor B C → CopshFunctor B C)
           (ΦAC : Profunctor A C → CopshFunctor A C),
          (∀ Q : Profunctor B C, IsLeftKanOf Q (ΦBC Q)) →
          (∀ R : Profunctor A C, IsLeftKanOf R (ΦAC R)) →
          ∀ (P : Profunctor A B) (Q : Profunctor B C),
            Nonempty (CopshNatIso (ΦAC (profComp Q P)) (CopshFunctor.comp (Φ P) (ΦBC Q))))) := by
  intro A B
  refine ⟨q143 A B, q132 A B,
    q38, @q95 A B, q134, ?_, q128, ?_⟩
  · intro L hL
    exact q78 (q67 _) hL
      (q74 (evalYonedaSet L))
  · intro C ΦBC ΦAC hΦBC hΦAC P Q
    have hQ_cc := (hΦBC Q).1
    obtain ⟨eQ⟩ := (hΦBC Q).2
    have hQP_cc := (hΦAC (profComp Q P)).1
    obtain ⟨eQP⟩ := (hΦAC (profComp Q P)).2
    obtain ⟨isoQ⟩ := q78 (q67 Q) hQ_cc
      (q118 (q74 Q) (q166 eQ))
    let eMid : ProfIso
        (evalYonedaSet (CopshFunctor.comp (q38 P) (q38 Q)))
        (evalYonedaSet (CopshFunctor.comp (q38 P) (ΦBC Q))) :=
      { hom :=
          { app := fun a c x => (isoQ.hom.app ((q38 P).obj (yonedaCopsh A a))).app c x
            nat_left := fun f x =>
              congrArg (fun k => k.app _ x)
                (isoQ.hom.naturality ((q38 P).map (yonedaCopshMap f)))
            nat_right := fun g x => (isoQ.hom.app _).naturality g x }
        inv :=
          { app := fun a c x => (isoQ.inv.app ((q38 P).obj (yonedaCopsh A a))).app c x
            nat_left := fun f x =>
              congrArg (fun k => k.app _ x)
                (isoQ.inv.naturality ((q38 P).map (yonedaCopshMap f)))
            nat_right := fun g x => (isoQ.inv.app _).naturality g x }
        hom_inv_id := fun a c x =>
          congrArg (fun k => k.app c x) (isoQ.hom_inv_id ((q38 P).obj (yonedaCopsh A a)))
        inv_hom_id := fun a c x =>
          congrArg (fun k => k.app c x) (isoQ.inv_hom_id ((q38 P).obj (yonedaCopsh A a))) }
    exact q78 hQP_cc
      (q139 (q67 P) hQ_cc)
      (q118 eQP (q118 (q145 P Q) eMid))

private def q113 : SetProdFunctor.{u} where
  obj X := (X.2, X.1)
  map f := (f.2, f.1)
  map_id _ := rfl
  map_comp _ _ := rfl

private lemma q168 :
    ∃ F : SetProdFunctor.{u},
      IsSetProdLeftAdjoint F ∧ ∀ P : Type u × Type u, IsEmpty (SetProdNatIso F (setProdTensor P)) := by
  refine ⟨q113, ?_, ?_⟩
  · refine ⟨q113, fun X Y =>
      ⟨{ toFun := fun (a, b) => (b, a)
         invFun := fun (b, a) => (a, b)
         left_inv := fun _ => rfl
         right_inv := fun _ => rfl }⟩⟩
  · intro P
    refine ⟨fun e => ?_⟩
    exact PEmpty.elim ((e.hom (PUnit.{u + 1}, PEmpty.{u + 1})).2 PUnit.unit).2

private def q108 {E : BaseCat.{u}} {A B : InternalCat E}
    (D : InternalOpDiagramInCopsh E A B) : InternalProf E A B where
  val := D.copsh.val
  s := D.s
  t := D.copsh.proj
  ract := D.ract
  lact := D.copsh.act
  ract_s := D.ract_s
  ract_t := D.ract_proj
  lact_s := D.s_inv
  lact_t := D.copsh.act_proj
  ract_id := D.ract_id
  ract_comp := D.ract_comp
  lact_id := D.copsh.act_id
  lact_comp := D.copsh.act_comp
  lr_comm := D.ract_equiv

private lemma q109 (E : BaseCat.{u}) (A B : InternalCat E) :
    Function.Bijective (@internalProfToOpDiag E A B) := by
  constructor
  · intro P Q h
    have h1 := congrArg q108 h
    cases P; cases Q
    exact h1
  · intro D
    refine ⟨q108 D, ?_⟩
    cases D with
    | mk copsh s s_inv ract ract_s ract_proj ract_id ract_comp ract_equiv =>
      cases copsh
      rfl

private lemma q136 {E : BaseCat.{u}} {A : InternalCat E}
    {F G : InternalCopsh E A} {φ ψ : InternalCopshHom F G}
    (h : φ.hom = ψ.hom) : φ = ψ := by
  cases φ; cases ψ; cases h; rfl

private lemma q14 {E : BaseCat.{u}} {A : InternalCat E} {I : E.Obj}
    {F G : IndexedCopsh E A I} {φ ψ : IndexedCopshHom F G}
    (h : φ.toCopshHom.hom = ψ.toCopshHom.hom) : φ = ψ := by
  cases φ; cases ψ
  congr 1
  exact q136 h

private lemma q110 {E : BaseCat.{u}} {A B : InternalCat E}
    {P Q : InternalProf E A B} {α β : InternalProfHom P Q}
    (h : α.hom = β.hom) : α = β := by
  cases α; cases β; cases h; rfl

private lemma q142 {E : BaseCat.{u}} {A B : InternalCat E}
    {Φ Ψ : IndexedCoCont E A B} {η θ : IndexedNatTrans Φ Ψ}
    (h : ∀ I F, (η.app I F).toCopshHom.hom = (θ.app I F).toCopshHom.hom) : η = θ := by
  cases η; cases θ
  congr 1; funext I F; exact q14 (h I F)

private def q91 (E : BaseCat.{u}) {X Y Q : E.Obj}
    (f g : E.Hom X Y) (q : E.Hom Y Q) : Prop :=
  E.comp f q = E.comp g q ∧
  ∀ (T : E.Obj) (k : E.Hom Y T), E.comp f k = E.comp g k → ∃! r : E.Hom Q T, E.comp q r = k

private lemma q57 (E : BaseCat.{u}) {X Y : E.Obj} (f g : E.Hom X Y) :
    q91 E f g (E.coeqPi f g) :=
  ⟨E.coeqComm f g, fun _ k hk =>
    ⟨E.coeqDesc k hk, E.coeqPi_desc k hk,
      fun r hr => E.coeq_ext r (E.coeqDesc k hk) (hr.trans (E.coeqPi_desc k hk).symm)⟩⟩

private lemma q60 {E : BaseCat.{u}} {X Y Q T : E.Obj}
    {f g : E.Hom X Y} {q : E.Hom Y Q} (hq : q91 E f g q)
    {r₁ r₂ : E.Hom Q T} (h : E.comp q r₁ = E.comp q r₂) : r₁ = r₂ := by
  have hk : E.comp f (E.comp q r₂) = E.comp g (E.comp q r₂) := by
    rw [← E.comp_assoc, ← E.comp_assoc, hq.1]
  obtain ⟨u, _, huniq⟩ := hq.2 T (E.comp q r₂) hk
  exact (huniq r₁ h).trans (huniq r₂ rfl).symm

private lemma q165 {E : BaseCat.{u}} {X Y Q : E.Obj}
    {f g : E.Hom X Y} {q : E.Hom Y Q} (hfg : E.comp f q = E.comp g q)
    (s : E.Hom Q Y) (t : E.Hom Y X)
    (hsq : E.comp s q = E.id Q) (htg : E.comp t g = E.id Y)
    (htf : E.comp t f = E.comp q s) : q91 E f g q := by
  refine ⟨hfg, fun T k hk => ?_⟩
  refine ⟨E.comp s k, ?_, ?_⟩
  · calc
      E.comp q (E.comp s k) = E.comp (E.comp q s) k := (E.comp_assoc _ _ _).symm
      _ = E.comp (E.comp t f) k := by rw [htf]
      _ = E.comp t (E.comp f k) := E.comp_assoc _ _ _
      _ = E.comp t (E.comp g k) := by rw [hk]
      _ = E.comp (E.comp t g) k := (E.comp_assoc _ _ _).symm
      _ = E.comp (E.id Y) k := by rw [htg]
      _ = k := E.id_comp k
  · intro r hr
    calc
      r = E.comp (E.id Q) r := (E.id_comp r).symm
      _ = E.comp (E.comp s q) r := by rw [hsq]
      _ = E.comp s (E.comp q r) := E.comp_assoc _ _ _
      _ = E.comp s k := by rw [hr]

private lemma q58 {E : BaseCat.{u}} {X Y Q Z W : E.Obj}
    {f g : E.Hom X Y} {q : E.Hom Y Q} (hq : q91 E f g q)
    (h : E.Hom Q Z) (u : E.Hom W Z) :
    q91 E
      (E.pbLift (E.pbFst u (E.comp f (E.comp q h))) (E.comp (E.pbSnd u (E.comp f (E.comp q h))) f)
        (by rw [E.pbComm, E.comp_assoc]))
      (E.pbLift (E.pbFst u (E.comp f (E.comp q h))) (E.comp (E.pbSnd u (E.comp f (E.comp q h))) g)
        (by rw [E.pbComm, E.comp_assoc, ← E.comp_assoc f q h, hq.1, E.comp_assoc]))
      (E.pbLift (E.pbFst u (E.comp q h)) (E.comp (E.pbSnd u (E.comp q h)) q)
        (by rw [E.pbComm, E.comp_assoc])) := by
  refine ⟨?_, E.coeq_stable f g q h u hq.1 hq.2⟩
  apply E.pb_ext
  · simp only [E.comp_assoc, E.pbLift_fst]
  · simp only [E.comp_assoc, E.pbLift_snd]
    rw [← E.comp_assoc _ (E.pbSnd u (E.comp q h)), E.pbLift_snd,
      ← E.comp_assoc _ (E.pbSnd u (E.comp q h)), E.pbLift_snd,
      E.comp_assoc, E.comp_assoc, hq.1]

private def q9 {E : BaseCat.{u}} {X Y Z : E.Obj} (f : E.Hom X Z) (g : E.Hom Y Z) :
    E.Hom (E.pb f g) (E.pb g f) :=
  E.pbLift (E.pbSnd f g) (E.pbFst f g) (E.pbComm f g).symm

private lemma q27 {E : BaseCat.{u}} {X Y Z : E.Obj} (f : E.Hom X Z) (g : E.Hom Y Z) :
    E.comp (q9 f g) (E.pbFst g f) = E.pbSnd f g :=
  E.pbLift_fst _ _ _

private lemma q31 {E : BaseCat.{u}} {X Y Z : E.Obj} (f : E.Hom X Z) (g : E.Hom Y Z) :
    E.comp (q9 f g) (E.pbSnd g f) = E.pbFst f g :=
  E.pbLift_snd _ _ _

private lemma q148 {E : BaseCat.{u}} {X Y Z : E.Obj} (f : E.Hom X Z) (g : E.Hom Y Z) :
    E.comp (q9 f g) (q9 g f) = E.id (E.pb f g) := by
  apply E.pb_ext
  · simp only [q9, E.comp_assoc, E.pbLift_fst, E.pbLift_snd, E.id_comp]
  · simp only [q9, E.comp_assoc, E.pbLift_fst, E.pbLift_snd, E.id_comp]

private lemma q161 {E : BaseCat.{u}} {X Y Q Z W : E.Obj}
    {f g : E.Hom X Y} {q : E.Hom Y Q} (hq : q91 E f g q)
    (h : E.Hom Q Z) (u : E.Hom W Z) :
    q91 E
      (E.pbLift (E.comp (E.pbFst (E.comp f (E.comp q h)) u) f) (E.pbSnd (E.comp f (E.comp q h)) u)
        (by rw [E.comp_assoc, E.pbComm]))
      (E.pbLift (E.comp (E.pbFst (E.comp f (E.comp q h)) u) g) (E.pbSnd (E.comp f (E.comp q h)) u)
        (by rw [E.comp_assoc, ← E.comp_assoc g q h, ← hq.1, E.comp_assoc, E.pbComm]))
      (E.pbLift (E.comp (E.pbFst (E.comp q h) u) q) (E.pbSnd (E.comp q h) u)
        (by rw [E.comp_assoc, E.pbComm])) := by
  have hpb := q58 hq h u
  refine ⟨?_, ?_⟩
  · apply E.pb_ext
    · simp only [E.comp_assoc, E.pbLift_fst]
      rw [← E.comp_assoc _ (E.pbFst (E.comp q h) u), E.pbLift_fst,
        ← E.comp_assoc _ (E.pbFst (E.comp q h) u), E.pbLift_fst,
        E.comp_assoc, E.comp_assoc, hq.1]
    · simp only [E.comp_assoc, E.pbLift_snd]
  · intro T k hk
    have hk' : E.comp
        (E.pbLift (E.pbFst u (E.comp f (E.comp q h))) (E.comp (E.pbSnd u (E.comp f (E.comp q h))) f)
          (by rw [E.pbComm, E.comp_assoc]))
        (E.comp (q9 u (E.comp q h)) k) =
      E.comp
        (E.pbLift (E.pbFst u (E.comp f (E.comp q h))) (E.comp (E.pbSnd u (E.comp f (E.comp q h))) g)
          (by rw [E.pbComm, E.comp_assoc, ← E.comp_assoc f q h, hq.1, E.comp_assoc]))
        (E.comp (q9 u (E.comp q h)) k) := by
      have hf : E.comp
          (E.pbLift (E.pbFst u (E.comp f (E.comp q h))) (E.comp (E.pbSnd u (E.comp f (E.comp q h))) f)
            (by rw [E.pbComm, E.comp_assoc]))
          (q9 u (E.comp q h)) =
        E.comp (q9 u (E.comp f (E.comp q h)))
          (E.pbLift (E.comp (E.pbFst (E.comp f (E.comp q h)) u) f) (E.pbSnd (E.comp f (E.comp q h)) u)
            (by rw [E.comp_assoc, E.pbComm])) := by
        apply E.pb_ext
        · simp only [q9, E.comp_assoc, E.pbLift_fst, E.pbLift_snd]
          rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbFst _ _), E.pbLift_fst]
        · simp only [q9, E.comp_assoc, E.pbLift_fst, E.pbLift_snd]
      have hg : E.comp
          (E.pbLift (E.pbFst u (E.comp f (E.comp q h))) (E.comp (E.pbSnd u (E.comp f (E.comp q h))) g)
            (by rw [E.pbComm, E.comp_assoc, ← E.comp_assoc f q h, hq.1, E.comp_assoc]))
          (q9 u (E.comp q h)) =
        E.comp (q9 u (E.comp f (E.comp q h)))
          (E.pbLift (E.comp (E.pbFst (E.comp f (E.comp q h)) u) g) (E.pbSnd (E.comp f (E.comp q h)) u)
            (by rw [E.comp_assoc, ← E.comp_assoc g q h, ← hq.1, E.comp_assoc, E.pbComm])) := by
        apply E.pb_ext
        · simp only [q9, E.comp_assoc, E.pbLift_fst, E.pbLift_snd]
          rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbFst _ _), E.pbLift_fst]
        · simp only [q9, E.comp_assoc, E.pbLift_fst, E.pbLift_snd]
      calc
        E.comp _ (E.comp (q9 u (E.comp q h)) k)
          = E.comp (E.comp _ (q9 u (E.comp q h))) k := (E.comp_assoc _ _ _).symm
        _ = E.comp (E.comp (q9 u (E.comp f (E.comp q h))) _) k := by rw [hf]
        _ = E.comp (q9 u (E.comp f (E.comp q h))) (E.comp _ k) := E.comp_assoc _ _ _
        _ = E.comp (q9 u (E.comp f (E.comp q h)))
              (E.comp (E.pbLift (E.comp (E.pbFst (E.comp f (E.comp q h)) u) g) (E.pbSnd (E.comp f (E.comp q h)) u)
                (by rw [E.comp_assoc, ← E.comp_assoc g q h, ← hq.1, E.comp_assoc, E.pbComm])) k) :=
              congrArg (E.comp _) hk
        _ = E.comp (E.comp (q9 u (E.comp f (E.comp q h))) _) k := (E.comp_assoc _ _ _).symm
        _ = E.comp (E.comp _ (q9 u (E.comp q h))) k := by rw [← hg]
        _ = E.comp _ (E.comp (q9 u (E.comp q h)) k) := E.comp_assoc _ _ _
    obtain ⟨r', hr', huniq'⟩ := hpb.2 T (E.comp (q9 u (E.comp q h)) k) hk'
    have hq_swap : E.comp
        (E.pbLift (E.comp (E.pbFst (E.comp q h) u) q) (E.pbSnd (E.comp q h) u)
          (by rw [E.comp_assoc, E.pbComm]))
        (q9 h u) =
      E.comp (q9 (E.comp q h) u)
        (E.pbLift (E.pbFst u (E.comp q h)) (E.comp (E.pbSnd u (E.comp q h)) q)
          (by rw [E.pbComm, E.comp_assoc])) := by
      apply E.pb_ext
      · simp only [q9, E.comp_assoc, E.pbLift_fst, E.pbLift_snd]
      · simp only [q9, E.comp_assoc, E.pbLift_fst, E.pbLift_snd]
        rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbSnd _ _), E.pbLift_snd]
    refine ⟨E.comp (q9 h u) r', ?_, ?_⟩
    · dsimp only
      calc
        E.comp _ (E.comp (q9 h u) r')
          = E.comp (E.comp _ (q9 h u)) r' := (E.comp_assoc _ _ _).symm
        _ = E.comp (E.comp (q9 (E.comp q h) u) _) r' := by rw [hq_swap]
        _ = E.comp (q9 (E.comp q h) u) (E.comp _ r') := E.comp_assoc _ _ _
        _ = E.comp (q9 (E.comp q h) u) (E.comp (q9 u (E.comp q h)) k) := by rw [hr']
        _ = E.comp (E.comp (q9 (E.comp q h) u) (q9 u (E.comp q h))) k := (E.comp_assoc _ _ _).symm
        _ = E.comp (E.id _) k := by rw [q148]
        _ = k := E.id_comp k
    · intro r hr
      have h1 : E.comp (q9 u h) r = r' := by
        apply huniq'
        have hq_swap2 : E.comp
            (E.pbLift (E.pbFst u (E.comp q h)) (E.comp (E.pbSnd u (E.comp q h)) q)
              (by rw [E.pbComm, E.comp_assoc]))
            (q9 u h) =
          E.comp (q9 u (E.comp q h))
            (E.pbLift (E.comp (E.pbFst (E.comp q h) u) q) (E.pbSnd (E.comp q h) u)
              (by rw [E.comp_assoc, E.pbComm])) := by
          apply E.pb_ext
          · simp only [q9, E.comp_assoc, E.pbLift_fst, E.pbLift_snd]
            rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbFst _ _), E.pbLift_fst]
          · simp only [q9, E.comp_assoc, E.pbLift_fst, E.pbLift_snd]
        rw [← E.comp_assoc, hq_swap2, E.comp_assoc, hr]
      calc
        r = E.comp (E.id (E.pb h u)) r := (E.id_comp r).symm
        _ = E.comp (E.comp (q9 h u) (q9 u h)) r := by rw [q148]
        _ = E.comp (q9 h u) (E.comp (q9 u h) r) := E.comp_assoc _ _ _
        _ = E.comp (q9 h u) r' := by rw [h1]

private lemma q72 {E : BaseCat.{u}} {A : InternalCat E} {I : E.Obj}
    {K F Q : IndexedCopsh E A I} (φ ψ : IndexedCopshHom K F) (q : IndexedCopshHom F Q)
    (hcomm : IndexedCopshHom.comp φ q = IndexedCopshHom.comp ψ q)
    (hcoeq : q91 E φ.toCopshHom.hom ψ.toCopshHom.hom q.toCopshHom.hom) :
    IsIndexedCoequalizer φ ψ q := by
  refine ⟨hcomm, fun T h hh => ?_⟩
  have hk : E.comp φ.toCopshHom.hom h.toCopshHom.hom =
      E.comp ψ.toCopshHom.hom h.toCopshHom.hom :=
    congrArg (fun m => m.toCopshHom.hom) hh
  obtain ⟨r, hr, huniq⟩ := hcoeq.2 T.copsh.val h.toCopshHom.hom hk
  have hr_proj : E.comp r T.copsh.proj = Q.copsh.proj := by
    apply q60 hcoeq
    rw [← E.comp_assoc, hr, h.toCopshHom.proj_comm, q.toCopshHom.proj_comm]
  have hr_idx : E.comp r T.idx = Q.idx := by
    apply q60 hcoeq
    rw [← E.comp_assoc, hr, h.idx_comm, q.idx_comm]
  have hr_act : E.comp Q.copsh.act r =
      E.comp (E.pbLift (E.pbFst A.dom Q.copsh.proj) (E.comp (E.pbSnd A.dom Q.copsh.proj) r)
        (by rw [E.comp_assoc, hr_proj, E.pbComm])) T.copsh.act := by
    have hpb := q58 hcoeq Q.copsh.proj A.dom
    apply q60 hpb
    let castF : E.Hom (E.pb A.dom (E.comp q.toCopshHom.hom Q.copsh.proj)) (E.pb A.dom F.copsh.proj) :=
      E.pbLift (E.pbFst A.dom (E.comp q.toCopshHom.hom Q.copsh.proj))
        (E.pbSnd A.dom (E.comp q.toCopshHom.hom Q.copsh.proj))
        (by rw [← q.toCopshHom.proj_comm, E.pbComm])
    have h1 : E.pbLift (E.pbFst A.dom (E.comp q.toCopshHom.hom Q.copsh.proj))
        (E.comp (E.pbSnd A.dom (E.comp q.toCopshHom.hom Q.copsh.proj)) q.toCopshHom.hom)
        (by rw [E.pbComm, E.comp_assoc]) =
      E.comp castF
        (E.pbLift (E.pbFst A.dom F.copsh.proj) (E.comp (E.pbSnd A.dom F.copsh.proj) q.toCopshHom.hom)
          (by rw [E.comp_assoc, q.toCopshHom.proj_comm, E.pbComm])) := by
      apply E.pb_ext
      · simp only [castF, E.comp_assoc, E.pbLift_fst]
      · simp only [castF, E.comp_assoc, E.pbLift_snd]
        rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbSnd _ _), E.pbLift_snd]
    have h2 : E.comp
        (E.pbLift (E.pbFst A.dom (E.comp q.toCopshHom.hom Q.copsh.proj))
          (E.comp (E.pbSnd A.dom (E.comp q.toCopshHom.hom Q.copsh.proj)) q.toCopshHom.hom)
          (by rw [E.pbComm, E.comp_assoc]))
        (E.pbLift (E.pbFst A.dom Q.copsh.proj) (E.comp (E.pbSnd A.dom Q.copsh.proj) r)
          (by rw [E.comp_assoc, hr_proj, E.pbComm])) =
      E.comp castF
        (E.pbLift (E.pbFst A.dom F.copsh.proj) (E.comp (E.pbSnd A.dom F.copsh.proj) h.toCopshHom.hom)
          (by rw [E.comp_assoc, h.toCopshHom.proj_comm, E.pbComm])) := by
      apply E.pb_ext
      · simp only [castF, E.comp_assoc, E.pbLift_fst]
      · simp only [castF, E.comp_assoc, E.pbLift_snd]
        rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbSnd _ _), E.pbLift_snd, E.comp_assoc, hr]
        rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbSnd _ _), E.pbLift_snd]
    calc
      E.comp _ (E.comp Q.copsh.act r)
        = E.comp (E.comp _ Q.copsh.act) r := (E.comp_assoc _ _ _).symm
      _ = E.comp (E.comp (E.comp castF _) Q.copsh.act) r := by rw [h1]
      _ = E.comp castF (E.comp (E.pbLift (E.pbFst A.dom F.copsh.proj)
            (E.comp (E.pbSnd A.dom F.copsh.proj) q.toCopshHom.hom)
            (by rw [E.comp_assoc, q.toCopshHom.proj_comm, E.pbComm])) (E.comp Q.copsh.act r)) := by
            simp only [E.comp_assoc]
      _ = E.comp castF (E.comp (E.comp (E.pbLift (E.pbFst A.dom F.copsh.proj)
            (E.comp (E.pbSnd A.dom F.copsh.proj) q.toCopshHom.hom)
            (by rw [E.comp_assoc, q.toCopshHom.proj_comm, E.pbComm])) Q.copsh.act) r) :=
            congrArg (E.comp castF) (E.comp_assoc _ _ _).symm
      _ = E.comp castF (E.comp (E.comp F.copsh.act q.toCopshHom.hom) r) := by rw [← q.toCopshHom.act_comm]
      _ = E.comp castF (E.comp F.copsh.act (E.comp q.toCopshHom.hom r)) := by rw [E.comp_assoc]
      _ = E.comp castF (E.comp F.copsh.act h.toCopshHom.hom) := by rw [hr]
      _ = E.comp castF (E.comp _ T.copsh.act) := by rw [h.toCopshHom.act_comm]
      _ = E.comp (E.comp castF _) T.copsh.act := (E.comp_assoc _ _ _).symm
      _ = E.comp (E.comp _ _) T.copsh.act := by rw [← h2]
      _ = E.comp _ (E.comp _ T.copsh.act) := E.comp_assoc _ _ _
  refine ⟨{ toCopshHom := { hom := r, proj_comm := hr_proj, act_comm := hr_act },
            idx_comm := hr_idx },
    q14 hr,
    fun r' hr' => q14 (huniq r'.toCopshHom.hom (congrArg (fun m => m.toCopshHom.hom) hr'))⟩

private lemma q137 {E : BaseCat.{u}} {A : InternalCat E} {I : E.Obj}
    {K F : IndexedCopsh E A I} {φ ψ : IndexedCopshHom K F}
    {Q0 : E.Obj} (π : E.Hom F.copsh.val Q0)
    (hπ : q91 E φ.toCopshHom.hom ψ.toCopshHom.hom π)
    (proj0 : E.Hom Q0 A.obj) (hproj0 : E.comp π proj0 = F.copsh.proj)
    (act0 : E.Hom (E.pb A.dom proj0) Q0)
    (hact0_spec : E.comp
        (E.pbLift (E.pbFst A.dom (E.comp π proj0)) (E.comp (E.pbSnd A.dom (E.comp π proj0)) π)
          (by rw [E.pbComm, E.comp_assoc])) act0 =
      E.comp
        (E.pbLift (E.pbFst A.dom (E.comp π proj0)) (E.pbSnd A.dom (E.comp π proj0))
          (by rw [← hproj0, E.pbComm]))
        (E.comp F.copsh.act π))
    (hact0_proj : E.comp act0 proj0 = E.comp (E.pbFst A.dom proj0) A.cod) :
    E.comp
        (E.pbLift
          (E.pbFst A.dom (E.comp (E.pbFst A.dom proj0) A.cod))
          (E.comp (E.pbSnd A.dom (E.comp (E.pbFst A.dom proj0) A.cod)) act0)
          (by rw [E.comp_assoc, hact0_proj, ← E.pbComm]))
        act0 =
      E.comp
        (E.pbLift
          (E.comp
            (E.pbLift
              (E.pbFst A.dom (E.comp (E.pbFst A.dom proj0) A.cod))
              (E.comp (E.pbSnd A.dom (E.comp (E.pbFst A.dom proj0) A.cod)) (E.pbFst A.dom proj0))
              (by rw [E.comp_assoc, ← E.pbComm]))
            A.comp)
          (E.comp (E.pbSnd A.dom (E.comp (E.pbFst A.dom proj0) A.cod)) (E.pbSnd A.dom proj0))
          (by rw [E.comp_assoc, A.comp_dom, ← E.comp_assoc, E.pbLift_snd, E.comp_assoc, E.pbComm, E.comp_assoc]))
        act0 := by
  have hpb1 := q58 hπ proj0 A.dom
  let π1 : E.Hom (E.pb A.dom (E.comp π proj0)) (E.pb A.dom proj0) :=
    E.pbLift (E.pbFst A.dom (E.comp π proj0)) (E.comp (E.pbSnd A.dom (E.comp π proj0)) π)
      (by rw [E.pbComm, E.comp_assoc])
  let castF : E.Hom (E.pb A.dom (E.comp π proj0)) (E.pb A.dom F.copsh.proj) :=
    E.pbLift (E.pbFst A.dom (E.comp π proj0)) (E.pbSnd A.dom (E.comp π proj0))
      (by rw [← hproj0, E.pbComm])
  have hpb2 := q58 hpb1 (E.comp (E.pbFst A.dom proj0) A.cod) A.dom
  apply q60 hpb2
  let p2 := E.pb A.dom (E.comp π1 (E.comp (E.pbFst A.dom proj0) A.cod))
  let π2 : E.Hom p2 (E.pb A.dom (E.comp (E.pbFst A.dom proj0) A.cod)) :=
    E.pbLift (E.pbFst A.dom (E.comp π1 (E.comp (E.pbFst A.dom proj0) A.cod)))
      (E.comp (E.pbSnd A.dom (E.comp π1 (E.comp (E.pbFst A.dom proj0) A.cod))) π1)
      (by rw [E.pbComm, E.comp_assoc])
  let toF2 : E.Hom p2 (E.pb A.dom (E.comp (E.pbFst A.dom F.copsh.proj) A.cod)) :=
    E.pbLift (E.pbFst A.dom _) (E.comp (E.pbSnd A.dom _) castF)
      (by
        rw [E.comp_assoc, ← E.comp_assoc castF (E.pbFst A.dom F.copsh.proj), E.pbLift_fst]
        have h1 : E.comp π1 (E.comp (E.pbFst A.dom proj0) A.cod) =
            E.comp (E.pbFst A.dom (E.comp π proj0)) A.cod := by
          simp only [π1, ← E.comp_assoc, E.pbLift_fst]
        rw [← h1, E.pbComm])
  have hL1 : E.comp π2
      (E.pbLift
        (E.pbFst A.dom (E.comp (E.pbFst A.dom proj0) A.cod))
        (E.comp (E.pbSnd A.dom (E.comp (E.pbFst A.dom proj0) A.cod)) act0)
        (by rw [E.comp_assoc, hact0_proj, ← E.pbComm])) =
    E.comp
      (E.pbLift (E.pbFst A.dom _) (E.comp (E.pbSnd A.dom _) (E.comp castF F.copsh.act))
        (by
          have h1 : E.comp π1 (E.comp (E.pbFst A.dom proj0) A.cod) =
              E.comp (E.pbFst A.dom (E.comp π proj0)) A.cod := by
            simp only [π1, ← E.comp_assoc, E.pbLift_fst]
          calc
            E.comp (E.pbFst A.dom (E.comp π1 (E.comp (E.pbFst A.dom proj0) A.cod))) A.dom
              = E.comp (E.pbSnd A.dom (E.comp π1 (E.comp (E.pbFst A.dom proj0) A.cod)))
                  (E.comp π1 (E.comp (E.pbFst A.dom proj0) A.cod)) := E.pbComm _ _
            _ = E.comp (E.pbSnd A.dom _) (E.comp (E.pbFst A.dom (E.comp π proj0)) A.cod) := by rw [h1]
            _ = E.comp (E.pbSnd A.dom _) (E.comp (E.comp castF (E.pbFst A.dom F.copsh.proj)) A.cod) := by
                  simp only [castF, E.pbLift_fst]
            _ = E.comp (E.pbSnd A.dom _) (E.comp castF (E.comp (E.pbFst A.dom F.copsh.proj) A.cod)) := by
                  rw [E.comp_assoc]
            _ = E.comp (E.pbSnd A.dom _) (E.comp castF (E.comp F.copsh.act F.copsh.proj)) := by
                  rw [← F.copsh.act_proj]
            _ = E.comp (E.pbSnd A.dom _) (E.comp castF (E.comp F.copsh.act (E.comp π proj0))) :=
                  congrArg (E.comp (E.pbSnd A.dom _))
                    (congrArg (E.comp castF) (congrArg (E.comp F.copsh.act) hproj0.symm))
            _ = E.comp (E.comp (E.pbSnd A.dom _) (E.comp castF F.copsh.act)) (E.comp π proj0) := by
                  simp only [E.comp_assoc]))
      π1 := by
    apply E.pb_ext
    · simp only [π2, π1, E.comp_assoc, E.pbLift_fst]
    · simp only [π2, π1, E.comp_assoc, E.pbLift_snd]
      rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbSnd _ _), E.pbLift_snd, E.comp_assoc]
      calc
        E.comp (E.pbSnd A.dom _) (E.comp π1 act0)
          = E.comp (E.pbSnd A.dom _) (E.comp castF (E.comp F.copsh.act π)) := by rw [hact0_spec]
        _ = E.comp (E.comp (E.pbSnd A.dom _) (E.comp castF F.copsh.act)) π := by
              simp only [E.comp_assoc]
        _ = E.comp (E.comp (E.pbLift _ _ _) (E.pbSnd _ _)) π := by rw [E.pbLift_snd]
        _ = E.comp (E.pbLift _ _ _) (E.comp (E.pbSnd _ _) π) := E.comp_assoc _ _ _
  have hR1 : E.comp π2
      (E.pbLift
        (E.comp
          (E.pbLift
            (E.pbFst A.dom (E.comp (E.pbFst A.dom proj0) A.cod))
            (E.comp (E.pbSnd A.dom (E.comp (E.pbFst A.dom proj0) A.cod)) (E.pbFst A.dom proj0))
            (by rw [E.comp_assoc, ← E.pbComm]))
          A.comp)
        (E.comp (E.pbSnd A.dom (E.comp (E.pbFst A.dom proj0) A.cod)) (E.pbSnd A.dom proj0))
        (by rw [E.comp_assoc, A.comp_dom, ← E.comp_assoc, E.pbLift_snd, E.comp_assoc, E.pbComm, E.comp_assoc])) =
    E.comp
      (E.pbLift
        (E.comp
          (E.pbLift (E.pbFst A.dom _) (E.comp (E.pbSnd A.dom _) (E.pbFst A.dom (E.comp π proj0)))
            (by
              have h1 : E.comp π1 (E.comp (E.pbFst A.dom proj0) A.cod) =
                  E.comp (E.pbFst A.dom (E.comp π proj0)) A.cod := by
                simp only [π1, ← E.comp_assoc, E.pbLift_fst]
              rw [E.comp_assoc, ← h1, E.pbComm]))
          A.comp)
        (E.comp (E.pbSnd A.dom _) (E.pbSnd A.dom (E.comp π proj0)))
        (by rw [E.comp_assoc, A.comp_dom, ← E.comp_assoc (E.pbLift _ _ _) (E.pbSnd _ _),
          E.pbLift_snd, E.comp_assoc, E.pbComm, E.comp_assoc]))
      π1 := by
    apply E.pb_ext
    · simp only [π2, π1, E.comp_assoc, E.pbLift_fst]
      rw [← E.comp_assoc _ (E.pbLift _ _ _)]
      congr 1
      apply E.pb_ext
      · simp only [E.comp_assoc, E.pbLift_fst]
      · simp only [E.comp_assoc, E.pbLift_snd]
        rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbSnd _ _), E.pbLift_snd, E.comp_assoc, E.pbLift_fst]
    · simp only [π2, π1, E.comp_assoc, E.pbLift_snd]
      rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbSnd _ _), E.pbLift_snd, E.comp_assoc]
      calc
        E.comp (E.pbSnd A.dom _) (E.comp π1 (E.pbSnd A.dom proj0))
          = E.comp (E.pbSnd A.dom _) (E.comp (E.pbSnd A.dom (E.comp π proj0)) π) := by
              rw [E.pbLift_snd]
        _ = E.comp (E.comp (E.pbSnd A.dom _) (E.pbSnd A.dom (E.comp π proj0))) π :=
              (E.comp_assoc _ _ _).symm
        _ = E.comp (E.comp (E.pbLift _ _ _) (E.pbSnd _ _)) π := by rw [E.pbLift_snd]
        _ = E.comp (E.pbLift _ _ _) (E.comp (E.pbSnd _ _) π) := E.comp_assoc _ _ _
  have hL2 : E.comp
      (E.pbLift (E.pbFst A.dom _) (E.comp (E.pbSnd A.dom _) (E.comp castF F.copsh.act))
        (by
          calc
            E.comp (E.pbFst A.dom _) A.dom
              = E.comp (E.pbSnd A.dom _) (E.comp π1 (E.comp (E.pbFst A.dom proj0) A.cod)) := E.pbComm _ _
            _ = E.comp (E.pbSnd A.dom _) (E.comp (E.comp π1 (E.pbFst A.dom proj0)) A.cod) :=
                  congrArg (E.comp (E.pbSnd A.dom _)) (E.comp_assoc _ _ _).symm
            _ = E.comp (E.pbSnd A.dom _) (E.comp (E.pbFst A.dom (E.comp π proj0)) A.cod) := by
                  simp only [π1, E.pbLift_fst]
            _ = E.comp (E.pbSnd A.dom _) (E.comp (E.comp castF (E.pbFst A.dom F.copsh.proj)) A.cod) := by
                  simp only [castF, E.pbLift_fst]
            _ = E.comp (E.pbSnd A.dom _) (E.comp castF (E.comp (E.pbFst A.dom F.copsh.proj) A.cod)) :=
                  congrArg (E.comp (E.pbSnd A.dom _)) (E.comp_assoc _ _ _)
            _ = E.comp (E.pbSnd A.dom _) (E.comp castF (E.comp F.copsh.act F.copsh.proj)) := by
                  rw [← F.copsh.act_proj]
            _ = E.comp (E.pbSnd A.dom _) (E.comp castF (E.comp F.copsh.act (E.comp π proj0))) :=
                  congrArg (E.comp (E.pbSnd A.dom _))
                    (congrArg (E.comp castF) (congrArg (E.comp F.copsh.act) hproj0.symm))
            _ = E.comp (E.comp (E.pbSnd A.dom _) (E.comp castF F.copsh.act)) (E.comp π proj0) := by
                  simp only [E.comp_assoc]))
      castF =
    E.comp toF2
      (E.pbLift
        (E.pbFst A.dom (E.comp (E.pbFst A.dom F.copsh.proj) A.cod))
        (E.comp (E.pbSnd A.dom (E.comp (E.pbFst A.dom F.copsh.proj) A.cod)) F.copsh.act)
        (by rw [E.comp_assoc, F.copsh.act_proj, ← E.pbComm])) := by
    apply E.pb_ext
    · simp only [castF, toF2, E.comp_assoc, E.pbLift_fst]
    · simp only [castF, toF2, E.comp_assoc, E.pbLift_snd]
      rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbSnd _ _), E.pbLift_snd, E.comp_assoc]
  have hR2 : E.comp
      (E.pbLift
        (E.comp
          (E.pbLift (E.pbFst A.dom _) (E.comp (E.pbSnd A.dom _) (E.pbFst A.dom (E.comp π proj0)))
            (by
              calc
                E.comp (E.pbFst A.dom _) A.dom
                  = E.comp (E.pbSnd A.dom _) (E.comp π1 (E.comp (E.pbFst A.dom proj0) A.cod)) := E.pbComm _ _
                _ = E.comp (E.pbSnd A.dom _) (E.comp (E.comp π1 (E.pbFst A.dom proj0)) A.cod) :=
                      congrArg (E.comp (E.pbSnd A.dom _)) (E.comp_assoc _ _ _).symm
                _ = E.comp (E.pbSnd A.dom _) (E.comp (E.pbFst A.dom (E.comp π proj0)) A.cod) := by
                      rw [E.pbLift_fst]
                _ = E.comp (E.comp (E.pbSnd A.dom _) (E.pbFst A.dom (E.comp π proj0))) A.cod :=
                      (E.comp_assoc _ _ _).symm))
          A.comp)
        (E.comp (E.pbSnd A.dom _) (E.pbSnd A.dom (E.comp π proj0)))
        (by
          calc
            E.comp (E.comp (E.pbLift _ _ _) A.comp) A.dom
              = E.comp (E.pbLift _ _ _) (E.comp A.comp A.dom) := E.comp_assoc _ _ _
            _ = E.comp (E.pbLift _ _ _) (E.comp (E.pbSnd A.dom A.cod) A.dom) :=
                  congrArg (E.comp _) A.comp_dom
            _ = E.comp (E.comp (E.pbLift _ _ _) (E.pbSnd A.dom A.cod)) A.dom := (E.comp_assoc _ _ _).symm
            _ = E.comp (E.comp (E.pbSnd A.dom _) (E.pbFst A.dom (E.comp π proj0))) A.dom :=
                  congrArg (fun m => E.comp m A.dom) (E.pbLift_snd _ _ _)
            _ = E.comp (E.pbSnd A.dom _) (E.comp (E.pbFst A.dom (E.comp π proj0)) A.dom) := E.comp_assoc _ _ _
            _ = E.comp (E.pbSnd A.dom _) (E.comp (E.pbSnd A.dom (E.comp π proj0)) (E.comp π proj0)) :=
                  congrArg (E.comp (E.pbSnd A.dom _)) (E.pbComm _ _)
            _ = E.comp (E.comp (E.pbSnd A.dom _) (E.pbSnd A.dom (E.comp π proj0))) (E.comp π proj0) :=
                  (E.comp_assoc _ _ _).symm))
      castF =
    E.comp toF2
      (E.pbLift
        (E.comp
          (E.pbLift
            (E.pbFst A.dom (E.comp (E.pbFst A.dom F.copsh.proj) A.cod))
            (E.comp (E.pbSnd A.dom (E.comp (E.pbFst A.dom F.copsh.proj) A.cod)) (E.pbFst A.dom F.copsh.proj))
            (by rw [E.comp_assoc, ← E.pbComm]))
          A.comp)
        (E.comp (E.pbSnd A.dom (E.comp (E.pbFst A.dom F.copsh.proj) A.cod)) (E.pbSnd A.dom F.copsh.proj))
        (by rw [E.comp_assoc, A.comp_dom, ← E.comp_assoc, E.pbLift_snd, E.comp_assoc, E.pbComm, E.comp_assoc])) := by
    apply E.pb_ext
    · simp only [castF, toF2, E.comp_assoc, E.pbLift_fst]
      rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbLift _ _ _)]
      congr 1
      apply E.pb_ext
      · simp only [E.comp_assoc, E.pbLift_fst]
      · simp only [E.comp_assoc, E.pbLift_snd]
        rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbSnd _ _), E.pbLift_snd, E.comp_assoc, E.pbLift_fst]
    · simp only [castF, toF2, E.comp_assoc, E.pbLift_snd]
      rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbSnd _ _), E.pbLift_snd, E.comp_assoc, E.pbLift_snd]
  have h1 := congrArg (fun m => E.comp m act0) hL1
  have h2 := congrArg (fun m => E.comp m (E.comp F.copsh.act π)) hL2
  have h3 := congrArg (fun m => E.comp m (E.comp F.copsh.act π)) hR2
  have h4 := congrArg (fun m => E.comp m act0) hR1
  have hF := congrArg (fun m => E.comp toF2 (E.comp m π)) F.copsh.act_comp
  exact (E.comp_assoc _ _ _).symm.trans (h1.trans ((E.comp_assoc _ _ _).trans (
    (congrArg (E.comp _) hact0_spec).trans ((E.comp_assoc _ _ _).symm.trans (h2.trans (
      (E.comp_assoc _ _ _).trans ((congrArg (E.comp toF2) (E.comp_assoc _ _ _).symm).trans (
        hF.trans ((congrArg (E.comp toF2) (E.comp_assoc _ _ _)).trans (
          (E.comp_assoc _ _ _).symm.trans (h3.symm.trans ((E.comp_assoc _ _ _).trans (
            (congrArg (E.comp _) hact0_spec.symm).trans ((E.comp_assoc _ _ _).symm.trans (
              h4.symm.trans (E.comp_assoc _ _ _))))))))))))))))

private lemma q103 {E : BaseCat.{u}} {A : InternalCat E} {I : E.Obj}
    {K F Q : IndexedCopsh E A I} {φ ψ : IndexedCopshHom K F} {q : IndexedCopshHom F Q}
    (hQ : IsIndexedCoequalizer φ ψ q) :
    q91 E φ.toCopshHom.hom ψ.toCopshHom.hom q.toCopshHom.hom := by
  let f := φ.toCopshHom.hom
  let g := ψ.toCopshHom.hom
  let Q0 := E.coeq f g
  let π := E.coeqPi f g
  have hπ : q91 E f g π := q57 E f g
  have hf_proj : E.comp f F.copsh.proj = E.comp g F.copsh.proj := by
    rw [φ.toCopshHom.proj_comm, ψ.toCopshHom.proj_comm]
  let proj0 : E.Hom Q0 A.obj := E.coeqDesc F.copsh.proj hf_proj
  have hproj0 : E.comp π proj0 = F.copsh.proj := E.coeqPi_desc F.copsh.proj hf_proj
  have hf_idx : E.comp f F.idx = E.comp g F.idx := by rw [φ.idx_comm, ψ.idx_comm]
  let idx0 : E.Hom Q0 I := E.coeqDesc F.idx hf_idx
  have hidx0 : E.comp π idx0 = F.idx := E.coeqPi_desc F.idx hf_idx
  have hpb1 := q58 hπ proj0 A.dom
  let π1 : E.Hom (E.pb A.dom (E.comp π proj0)) (E.pb A.dom proj0) :=
    E.pbLift (E.pbFst A.dom (E.comp π proj0)) (E.comp (E.pbSnd A.dom (E.comp π proj0)) π)
      (by rw [E.pbComm, E.comp_assoc])
  let castF : E.Hom (E.pb A.dom (E.comp π proj0)) (E.pb A.dom F.copsh.proj) :=
    E.pbLift (E.pbFst A.dom (E.comp π proj0)) (E.pbSnd A.dom (E.comp π proj0))
      (by rw [← hproj0, E.pbComm])
  have hact_eq :
      E.comp
        (E.pbLift (E.pbFst A.dom (E.comp f (E.comp π proj0)))
          (E.comp (E.pbSnd A.dom (E.comp f (E.comp π proj0))) f)
          (by rw [E.pbComm, E.comp_assoc]))
        (E.comp castF (E.comp F.copsh.act π)) =
      E.comp
        (E.pbLift (E.pbFst A.dom (E.comp f (E.comp π proj0)))
          (E.comp (E.pbSnd A.dom (E.comp f (E.comp π proj0))) g)
          (by rw [E.pbComm, E.comp_assoc, ← E.comp_assoc f π proj0, hπ.1, E.comp_assoc]))
        (E.comp castF (E.comp F.copsh.act π)) := by
    let castK : E.Hom (E.pb A.dom (E.comp f (E.comp π proj0))) (E.pb A.dom K.copsh.proj) :=
      E.pbLift (E.pbFst A.dom (E.comp f (E.comp π proj0)))
        (E.pbSnd A.dom (E.comp f (E.comp π proj0)))
        (by rw [← φ.toCopshHom.proj_comm, ← hproj0, E.pbComm])
    have hL : E.comp
        (E.pbLift (E.pbFst A.dom (E.comp f (E.comp π proj0)))
          (E.comp (E.pbSnd A.dom (E.comp f (E.comp π proj0))) f)
          (by rw [E.pbComm, E.comp_assoc])) castF =
      E.comp castK
        (E.pbLift (E.pbFst A.dom K.copsh.proj) (E.comp (E.pbSnd A.dom K.copsh.proj) f)
          (by rw [E.comp_assoc, φ.toCopshHom.proj_comm, E.pbComm])) := by
      apply E.pb_ext
      · simp only [castF, castK, E.comp_assoc, E.pbLift_fst]
      · simp only [castF, castK, E.comp_assoc, E.pbLift_snd]
        rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbSnd _ _), E.pbLift_snd]
    have hR : E.comp
        (E.pbLift (E.pbFst A.dom (E.comp f (E.comp π proj0)))
          (E.comp (E.pbSnd A.dom (E.comp f (E.comp π proj0))) g)
          (by rw [E.pbComm, E.comp_assoc, ← E.comp_assoc f π proj0, hπ.1, E.comp_assoc])) castF =
      E.comp castK
        (E.pbLift (E.pbFst A.dom K.copsh.proj) (E.comp (E.pbSnd A.dom K.copsh.proj) g)
          (by rw [E.comp_assoc, ψ.toCopshHom.proj_comm, E.pbComm])) := by
      apply E.pb_ext
      · simp only [castF, castK, E.comp_assoc, E.pbLift_fst]
      · simp only [castF, castK, E.comp_assoc, E.pbLift_snd]
        rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbSnd _ _), E.pbLift_snd]
    let liftF := E.pbLift (E.pbFst A.dom K.copsh.proj) (E.comp (E.pbSnd A.dom K.copsh.proj) f)
      (by rw [E.comp_assoc, φ.toCopshHom.proj_comm, E.pbComm])
    let liftG := E.pbLift (E.pbFst A.dom K.copsh.proj) (E.comp (E.pbSnd A.dom K.copsh.proj) g)
      (by rw [E.comp_assoc, ψ.toCopshHom.proj_comm, E.pbComm])
    calc
      E.comp _ (E.comp castF (E.comp F.copsh.act π))
        = E.comp (E.comp _ castF) (E.comp F.copsh.act π) := (E.comp_assoc _ _ _).symm
      _ = E.comp (E.comp castK liftF) (E.comp F.copsh.act π) := by rw [hL]
      _ = E.comp castK (E.comp liftF (E.comp F.copsh.act π)) := E.comp_assoc _ _ _
      _ = E.comp castK (E.comp (E.comp liftF F.copsh.act) π) :=
            congrArg (E.comp castK) (E.comp_assoc _ _ _).symm
      _ = E.comp castK (E.comp (E.comp K.copsh.act f) π) :=
            congrArg (E.comp castK) (congrArg (fun m => E.comp m π) φ.toCopshHom.act_comm.symm)
      _ = E.comp castK (E.comp K.copsh.act (E.comp f π)) :=
            congrArg (E.comp castK) (E.comp_assoc _ _ _)
      _ = E.comp castK (E.comp K.copsh.act (E.comp g π)) :=
            congrArg (E.comp castK) (congrArg (E.comp K.copsh.act) hπ.1)
      _ = E.comp castK (E.comp (E.comp K.copsh.act g) π) :=
            congrArg (E.comp castK) (E.comp_assoc _ _ _).symm
      _ = E.comp castK (E.comp (E.comp liftG F.copsh.act) π) :=
            congrArg (E.comp castK) (congrArg (fun m => E.comp m π) ψ.toCopshHom.act_comm)
      _ = E.comp castK (E.comp liftG (E.comp F.copsh.act π)) :=
            congrArg (E.comp castK) (E.comp_assoc _ _ _)
      _ = E.comp (E.comp castK liftG) (E.comp F.copsh.act π) := (E.comp_assoc _ _ _).symm
      _ = E.comp (E.comp _ castF) (E.comp F.copsh.act π) := by rw [← hR]
      _ = E.comp _ (E.comp castF (E.comp F.copsh.act π)) := E.comp_assoc _ _ _
  have hact_ex := hpb1.2 Q0 (E.comp castF (E.comp F.copsh.act π)) hact_eq
  let act0 : E.Hom (E.pb A.dom proj0) Q0 := hact_ex.choose
  have hact0_spec : E.comp π1 act0 = E.comp castF (E.comp F.copsh.act π) := hact_ex.choose_spec.1
  have hact0_proj : E.comp act0 proj0 = E.comp (E.pbFst A.dom proj0) A.cod := by
    apply q60 hpb1
    calc
      E.comp π1 (E.comp act0 proj0)
        = E.comp (E.comp π1 act0) proj0 := (E.comp_assoc _ _ _).symm
      _ = E.comp (E.comp castF (E.comp F.copsh.act π)) proj0 := by rw [hact0_spec]
      _ = E.comp castF (E.comp F.copsh.act (E.comp π proj0)) := by rw [E.comp_assoc, E.comp_assoc]
      _ = E.comp castF (E.comp F.copsh.act F.copsh.proj) :=
            congrArg (E.comp castF) (congrArg (E.comp F.copsh.act) hproj0)
      _ = E.comp castF (E.comp (E.pbFst A.dom F.copsh.proj) A.cod) := by rw [F.copsh.act_proj]
      _ = E.comp (E.comp castF (E.pbFst A.dom F.copsh.proj)) A.cod := (E.comp_assoc _ _ _).symm
      _ = E.comp (E.pbFst A.dom (E.comp π proj0)) A.cod := by simp only [castF, E.pbLift_fst]
      _ = E.comp (E.comp π1 (E.pbFst A.dom proj0)) A.cod := by simp only [π1, E.pbLift_fst]
      _ = E.comp π1 (E.comp (E.pbFst A.dom proj0) A.cod) := E.comp_assoc _ _ _
  have hact0_idx : E.comp act0 idx0 = E.comp (E.pbSnd A.dom proj0) idx0 := by
    apply q60 hpb1
    calc
      E.comp π1 (E.comp act0 idx0)
        = E.comp (E.comp π1 act0) idx0 := (E.comp_assoc _ _ _).symm
      _ = E.comp (E.comp castF (E.comp F.copsh.act π)) idx0 := by rw [hact0_spec]
      _ = E.comp castF (E.comp F.copsh.act (E.comp π idx0)) := by rw [E.comp_assoc, E.comp_assoc]
      _ = E.comp castF (E.comp F.copsh.act F.idx) := by rw [hidx0]
      _ = E.comp castF (E.comp (E.pbSnd A.dom F.copsh.proj) F.idx) := by rw [F.idx_act]
      _ = E.comp (E.comp castF (E.pbSnd A.dom F.copsh.proj)) F.idx := (E.comp_assoc _ _ _).symm
      _ = E.comp (E.pbSnd A.dom (E.comp π proj0)) (E.comp π idx0) := by
            simp only [castF, E.pbLift_snd, hidx0]
      _ = E.comp (E.comp (E.pbSnd A.dom (E.comp π proj0)) π) idx0 := (E.comp_assoc _ _ _).symm
      _ = E.comp (E.comp π1 (E.pbSnd A.dom proj0)) idx0 := by simp only [π1, E.pbLift_snd]
      _ = E.comp π1 (E.comp (E.pbSnd A.dom proj0) idx0) := E.comp_assoc _ _ _
  have hact0_id : E.comp (E.pbLift (E.comp proj0 A.id) (E.id Q0)
      (by rw [E.comp_assoc, A.id_dom, E.comp_id, E.id_comp])) act0 = E.id Q0 := by
    apply q60 hπ
    have hlift : E.comp π (E.pbLift (E.comp proj0 A.id) (E.id Q0)
        (by rw [E.comp_assoc, A.id_dom, E.comp_id, E.id_comp])) =
      E.comp (E.pbLift (E.comp (E.comp π proj0) A.id) (E.id F.copsh.val)
        (by rw [E.comp_assoc, A.id_dom, E.comp_id, E.id_comp])) π1 := by
      apply E.pb_ext
      · simp only [π1, E.comp_assoc, E.pbLift_fst]
      · simp only [π1, E.comp_assoc, E.pbLift_snd]
        rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbSnd _ _), E.pbLift_snd, E.id_comp, E.comp_id]
    have hcast : E.comp (E.pbLift (E.comp (E.comp π proj0) A.id) (E.id F.copsh.val)
        (by rw [E.comp_assoc, A.id_dom, E.comp_id, E.id_comp])) castF =
      E.pbLift (E.comp F.copsh.proj A.id) (E.id F.copsh.val)
        (by rw [E.comp_assoc, A.id_dom, E.comp_id, E.id_comp]) := by
      apply E.pb_ext
      · simp only [castF, E.comp_assoc, E.pbLift_fst, hproj0]
      · simp only [castF, E.comp_assoc, E.pbLift_snd]
    calc
      E.comp π (E.comp (E.pbLift _ _ _) act0)
        = E.comp (E.comp π (E.pbLift _ _ _)) act0 := (E.comp_assoc _ _ _).symm
      _ = E.comp (E.comp (E.pbLift _ _ _) π1) act0 := by rw [hlift]
      _ = E.comp (E.pbLift _ _ _) (E.comp π1 act0) := E.comp_assoc _ _ _
      _ = E.comp (E.pbLift _ _ _) (E.comp castF (E.comp F.copsh.act π)) := by rw [hact0_spec]
      _ = E.comp (E.comp (E.pbLift _ _ _) castF) (E.comp F.copsh.act π) := (E.comp_assoc _ _ _).symm
      _ = E.comp (E.pbLift (E.comp F.copsh.proj A.id) (E.id F.copsh.val) _) (E.comp F.copsh.act π) := by
            rw [hcast]
      _ = E.comp (E.comp (E.pbLift (E.comp F.copsh.proj A.id) (E.id F.copsh.val) _) F.copsh.act) π :=
            (E.comp_assoc _ _ _).symm
      _ = E.comp (E.id F.copsh.val) π := by rw [F.copsh.act_id]
      _ = π := E.id_comp π
      _ = E.comp π (E.id Q0) := (E.comp_id π).symm
  have hact0_comp := q137 π hπ proj0 hproj0 act0 hact0_spec hact0_proj
  let Q_ind : IndexedCopsh E A I :=
    { copsh :=
        { val := Q0
          proj := proj0
          act := act0
          act_proj := hact0_proj
          act_id := hact0_id
          act_comp := hact0_comp }
      idx := idx0
      idx_act := hact0_idx }
  let q_ind : IndexedCopshHom F Q_ind :=
    { toCopshHom :=
        { hom := π
          proj_comm := hproj0
          act_comm := by
            let castF' : E.Hom (E.pb A.dom F.copsh.proj) (E.pb A.dom (E.comp π proj0)) :=
              E.pbLift (E.pbFst A.dom F.copsh.proj) (E.pbSnd A.dom F.copsh.proj)
                (by rw [hproj0, E.pbComm])
            have hc1 : E.comp castF' castF = E.id (E.pb A.dom F.copsh.proj) := by
              apply E.pb_ext
              · simp only [castF', castF, E.comp_assoc, E.pbLift_fst, E.id_comp]
              · simp only [castF', castF, E.comp_assoc, E.pbLift_snd, E.id_comp]
            have hc2 : E.comp castF' π1 =
                E.pbLift (E.pbFst A.dom F.copsh.proj) (E.comp (E.pbSnd A.dom F.copsh.proj) π)
                  (by rw [E.comp_assoc, hproj0, E.pbComm]) := by
              apply E.pb_ext
              · simp only [castF', π1, E.comp_assoc, E.pbLift_fst]
              · simp only [castF', π1, E.comp_assoc, E.pbLift_snd]
                rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbSnd _ _), E.pbLift_snd]
            calc
              E.comp F.copsh.act π
                = E.comp (E.id _) (E.comp F.copsh.act π) := (E.id_comp _).symm
              _ = E.comp (E.comp castF' castF) (E.comp F.copsh.act π) := by rw [hc1]
              _ = E.comp castF' (E.comp castF (E.comp F.copsh.act π)) := E.comp_assoc _ _ _
              _ = E.comp castF' (E.comp π1 act0) := by rw [← hact0_spec]
              _ = E.comp (E.comp castF' π1) act0 := (E.comp_assoc _ _ _).symm
              _ = E.comp _ act0 := by rw [hc2] }
      idx_comm := hidx0 }
  have hQ_ind : IsIndexedCoequalizer φ ψ q_ind :=
    q72 φ ψ q_ind (q14 hπ.1) hπ
  obtain ⟨u, hu, _⟩ := hQ.2 Q_ind q_ind hQ_ind.1
  obtain ⟨v, hv, _⟩ := hQ_ind.2 Q q hQ.1
  obtain ⟨_, _, hQ_uniq⟩ := hQ.2 Q q hQ.1
  have huv : IndexedCopshHom.comp u v = IndexedCopshHom.id Q := by
    have h1 : IndexedCopshHom.comp q (IndexedCopshHom.comp u v) = q := by
      have hass : IndexedCopshHom.comp q (IndexedCopshHom.comp u v) =
          IndexedCopshHom.comp (IndexedCopshHom.comp q u) v :=
        q14 (E.comp_assoc _ _ _).symm
      rw [hass, hu, hv]
    exact (hQ_uniq _ h1).trans (hQ_uniq (IndexedCopshHom.id Q) (q14 (E.comp_id _))).symm
  obtain ⟨_, _, hQind_uniq⟩ := hQ_ind.2 Q_ind q_ind hQ_ind.1
  have hvu : IndexedCopshHom.comp v u = IndexedCopshHom.id Q_ind := by
    have h1 : IndexedCopshHom.comp q_ind (IndexedCopshHom.comp v u) = q_ind := by
      have hass : IndexedCopshHom.comp q_ind (IndexedCopshHom.comp v u) =
          IndexedCopshHom.comp (IndexedCopshHom.comp q_ind v) u :=
        q14 (E.comp_assoc _ _ _).symm
      rw [hass, hv, hu]
    exact (hQind_uniq _ h1).trans (hQind_uniq (IndexedCopshHom.id Q_ind) (q14 (E.comp_id _))).symm
  have huv_hom : E.comp u.toCopshHom.hom v.toCopshHom.hom = E.id Q.copsh.val :=
    congrArg (fun m => m.toCopshHom.hom) huv
  have hvu_hom : E.comp v.toCopshHom.hom u.toCopshHom.hom = E.id Q0 :=
    congrArg (fun m => m.toCopshHom.hom) hvu
  have hqu_hom : E.comp q.toCopshHom.hom u.toCopshHom.hom = π :=
    congrArg (fun m => m.toCopshHom.hom) hu
  have hπv_hom : E.comp π v.toCopshHom.hom = q.toCopshHom.hom :=
    congrArg (fun m => m.toCopshHom.hom) hv
  refine ⟨congrArg (fun m => m.toCopshHom.hom) hQ.1, fun T k hk => ?_⟩
  obtain ⟨r0, hr0, hr0_uniq⟩ := hπ.2 T k hk
  refine ⟨E.comp u.toCopshHom.hom r0, ?_, ?_⟩
  · dsimp only; rw [← E.comp_assoc, hqu_hom, hr0]
  · intro r hr
    have hvr : E.comp v.toCopshHom.hom r = r0 :=
      hr0_uniq _ (by dsimp only; rw [← E.comp_assoc, hπv_hom, hr])
    calc
      r = E.comp (E.id Q.copsh.val) r := (E.id_comp r).symm
      _ = E.comp (E.comp u.toCopshHom.hom v.toCopshHom.hom) r := by rw [huv_hom]
      _ = E.comp u.toCopshHom.hom (E.comp v.toCopshHom.hom r) := E.comp_assoc _ _ _
      _ = E.comp u.toCopshHom.hom r0 := by rw [hvr]

private abbrev q22 {E : BaseCat.{u}} {A B : InternalCat E}
    (P : InternalProf E A B) (F : InternalCopsh E A) : E.Obj :=
  E.pb P.s F.proj

private abbrev q32 {E : BaseCat.{u}} {A B : InternalCat E}
    (P : InternalProf E A B) (F : InternalCopsh E A) : E.Obj :=
  E.pb (E.comp (E.pbSnd P.s A.cod) A.dom) F.proj

private def q7 {E : BaseCat.{u}} {A B : InternalCat E}
    (P : InternalProf E A B) (F : InternalCopsh E A) :
    E.Hom (q32 P F) (q22 P F) :=
  E.pbLift
    (E.comp (E.pbFst (E.comp (E.pbSnd P.s A.cod) A.dom) F.proj) P.ract)
    (E.pbSnd (E.comp (E.pbSnd P.s A.cod) A.dom) F.proj)
    (by rw [E.comp_assoc, P.ract_s, E.pbComm])

private def q8 {E : BaseCat.{u}} {A B : InternalCat E}
    (P : InternalProf E A B) (F : InternalCopsh E A) :
    E.Hom (q32 P F) (q22 P F) :=
  E.pbLift
    (E.comp (E.pbFst (E.comp (E.pbSnd P.s A.cod) A.dom) F.proj) (E.pbFst P.s A.cod))
    (E.comp
      (E.pbLift
        (E.comp (E.pbFst (E.comp (E.pbSnd P.s A.cod) A.dom) F.proj) (E.pbSnd P.s A.cod))
        (E.pbSnd (E.comp (E.pbSnd P.s A.cod) A.dom) F.proj)
        (by rw [E.comp_assoc, E.pbComm]))
      F.act)
    (by
      rw [E.comp_assoc, E.comp_assoc, F.act_proj, ← E.comp_assoc (E.pbLift _ _ _) (E.pbFst _ _),
        E.pbLift_fst, E.comp_assoc, E.pbComm])

private abbrev q44 {E : BaseCat.{u}} {A B : InternalCat E}
    (P : InternalProf E A B) (F : InternalCopsh E A) : E.Obj :=
  E.coeq (q7 P F) (q8 P F)

private abbrev q1 {E : BaseCat.{u}} {A B : InternalCat E}
    (P : InternalProf E A B) (F : InternalCopsh E A) :
    E.Hom (q22 P F) (q44 P F) :=
  E.coeqPi (q7 P F) (q8 P F)

private lemma q151 {E : BaseCat.{u}} {A B : InternalCat E}
    (P : InternalProf E A B) (F : InternalCopsh E A) :
    E.comp (q7 P F) (E.comp (E.pbFst P.s F.proj) P.t) =
    E.comp (q8 P F) (E.comp (E.pbFst P.s F.proj) P.t) := by
  simp only [q7, q8, ← E.comp_assoc, E.pbLift_fst]
  rw [E.comp_assoc, P.ract_t, ← E.comp_assoc]

private def q2 {E : BaseCat.{u}} {A B : InternalCat E}
    (P : InternalProf E A B) (F : InternalCopsh E A) :
    E.Hom (q44 P F) B.obj :=
  E.coeqDesc (E.comp (E.pbFst P.s F.proj) P.t) (q151 P F)

private lemma q20 {E : BaseCat.{u}} {A B : InternalCat E}
    (P : InternalProf E A B) (F : InternalCopsh E A) :
    E.comp (q1 P F) (q2 P F) = E.comp (E.pbFst P.s F.proj) P.t :=
  E.coeqPi_desc _ _

private lemma q157 {E : BaseCat.{u}} {A B : InternalCat E} {I : E.Obj}
    (P : InternalProf E A B) (F : IndexedCopsh E A I) :
    E.comp (q7 P F.copsh) (E.comp (E.pbSnd P.s F.copsh.proj) F.idx) =
    E.comp (q8 P F.copsh) (E.comp (E.pbSnd P.s F.copsh.proj) F.idx) := by
  simp only [q7, q8, ← E.comp_assoc, E.pbLift_snd]
  rw [E.comp_assoc, F.idx_act, ← E.comp_assoc, E.pbLift_snd]

private def q4 {E : BaseCat.{u}} {A B : InternalCat E} {I : E.Obj}
    (P : InternalProf E A B) (F : IndexedCopsh E A I) :
    E.Hom (q44 P F.copsh) I :=
  E.coeqDesc (E.comp (E.pbSnd P.s F.copsh.proj) F.idx) (q157 P F)

private lemma q36 {E : BaseCat.{u}} {A B : InternalCat E} {I : E.Obj}
    (P : InternalProf E A B) (F : IndexedCopsh E A I) :
    E.comp (q1 P F.copsh) (q4 P F) = E.comp (E.pbSnd P.s F.copsh.proj) F.idx :=
  E.coeqPi_desc _ _

private def q3 {E : BaseCat.{u}} {A B : InternalCat E}
    (P : InternalProf E A B) (F : InternalCopsh E A) :
    E.Hom (E.pb B.dom (E.comp (q1 P F) (q2 P F))) (q22 P F) :=
  E.pbLift
    (E.comp
      (E.pbLift
        (E.pbFst B.dom (E.comp (q1 P F) (q2 P F)))
        (E.comp (E.pbSnd B.dom (E.comp (q1 P F) (q2 P F))) (E.pbFst P.s F.proj))
        (by rw [E.comp_assoc, ← q20 P F, E.pbComm]))
      P.lact)
    (E.comp (E.pbSnd B.dom (E.comp (q1 P F) (q2 P F))) (E.pbSnd P.s F.proj))
    (by
      rw [E.comp_assoc, P.lact_s, ← E.comp_assoc (E.pbLift _ _ _) (E.pbSnd _ _), E.pbLift_snd,
        E.comp_assoc, E.pbComm, E.comp_assoc])

private lemma q63 {E : BaseCat.{u}} {A B : InternalCat E}
    (P : InternalProf E A B) (F : InternalCopsh E A) :
    E.comp (q7 P F) (E.pbFst P.s F.proj) =
    E.comp (E.pbFst (E.comp (E.pbSnd P.s A.cod) A.dom) F.proj) P.ract :=
  E.pbLift_fst _ _ _

private lemma q55 {E : BaseCat.{u}} {A B : InternalCat E}
    (P : InternalProf E A B) (F : InternalCopsh E A) :
    E.comp (q7 P F) (E.pbSnd P.s F.proj) =
    E.pbSnd (E.comp (E.pbSnd P.s A.cod) A.dom) F.proj :=
  E.pbLift_snd _ _ _

private lemma q65 {E : BaseCat.{u}} {A B : InternalCat E}
    (P : InternalProf E A B) (F : InternalCopsh E A) :
    E.comp (q8 P F) (E.pbFst P.s F.proj) =
    E.comp (E.pbFst (E.comp (E.pbSnd P.s A.cod) A.dom) F.proj) (E.pbFst P.s A.cod) :=
  E.pbLift_fst _ _ _

private lemma q54 {E : BaseCat.{u}} {A B : InternalCat E}
    (P : InternalProf E A B) (F : InternalCopsh E A) :
    E.comp (q8 P F) (E.pbSnd P.s F.proj) =
    E.comp
      (E.pbLift
        (E.comp (E.pbFst (E.comp (E.pbSnd P.s A.cod) A.dom) F.proj) (E.pbSnd P.s A.cod))
        (E.pbSnd (E.comp (E.pbSnd P.s A.cod) A.dom) F.proj)
        (by rw [E.comp_assoc, E.pbComm]))
      F.act :=
  E.pbLift_snd _ _ _

private lemma q40 {E : BaseCat.{u}} {A B : InternalCat E}
    (P : InternalProf E A B) (F : InternalCopsh E A) :
    E.comp (q3 P F) (E.pbFst P.s F.proj) =
    E.comp
      (E.pbLift
        (E.pbFst B.dom (E.comp (q1 P F) (q2 P F)))
        (E.comp (E.pbSnd B.dom (E.comp (q1 P F) (q2 P F))) (E.pbFst P.s F.proj))
        (by rw [E.comp_assoc, ← q20 P F, E.pbComm]))
      P.lact :=
  E.pbLift_fst _ _ _

private lemma q42 {E : BaseCat.{u}} {A B : InternalCat E}
    (P : InternalProf E A B) (F : InternalCopsh E A) :
    E.comp (q3 P F) (E.pbSnd P.s F.proj) =
    E.comp (E.pbSnd B.dom (E.comp (q1 P F) (q2 P F))) (E.pbSnd P.s F.proj) :=
  E.pbLift_snd _ _ _

private lemma q115 {E : BaseCat.{u}} {A B : InternalCat E}
    (P : InternalProf E A B) (F : InternalCopsh E A) :
    E.comp
      (E.pbLift
        (E.pbFst B.dom (E.comp (q7 P F) (E.comp (q1 P F) (q2 P F))))
        (E.comp (E.pbSnd B.dom (E.comp (q7 P F) (E.comp (q1 P F) (q2 P F))))
          (q7 P F))
        (by rw [E.pbComm, E.comp_assoc]))
      (E.comp (q3 P F) (q1 P F)) =
    E.comp
      (E.pbLift
        (E.pbFst B.dom (E.comp (q7 P F) (E.comp (q1 P F) (q2 P F))))
        (E.comp (E.pbSnd B.dom (E.comp (q7 P F) (E.comp (q1 P F) (q2 P F))))
          (q8 P F))
        (by rw [E.pbComm, E.comp_assoc, ← E.comp_assoc (q7 P F) (q1 P F),
          E.coeqComm, E.comp_assoc]))
      (E.comp (q3 P F) (q1 P F)) := by
  let W := E.pb B.dom (E.comp (q7 P F) (E.comp (q1 P F) (q2 P F)))
  let wFst : E.Hom W B.mor := E.pbFst B.dom _
  let wSnd : E.Hom W (q32 P F) := E.pbSnd B.dom _
  let liftD0 : E.Hom W (E.pb B.dom (E.comp (q1 P F) (q2 P F))) :=
    E.pbLift wFst (E.comp wSnd (q7 P F)) (by rw [E.pbComm, E.comp_assoc])
  let liftD1 : E.Hom W (E.pb B.dom (E.comp (q1 P F) (q2 P F))) :=
    E.pbLift wFst (E.comp wSnd (q8 P F))
      (by
        calc
          E.comp wFst B.dom
            = E.comp wSnd (E.comp (q7 P F) (E.comp (q1 P F) (q2 P F))) :=
              E.pbComm _ _
          _ = E.comp wSnd (E.comp (E.comp (q7 P F) (q1 P F)) (q2 P F)) :=
              congrArg (E.comp wSnd) (E.comp_assoc _ _ _).symm
          _ = E.comp wSnd (E.comp (E.comp (q8 P F) (q1 P F)) (q2 P F)) :=
              congrArg (E.comp wSnd) (congrArg (fun m => E.comp m (q2 P F)) (E.coeqComm _ _))
          _ = E.comp wSnd (E.comp (q8 P F) (E.comp (q1 P F) (q2 P F))) :=
              congrArg (E.comp wSnd) (E.comp_assoc _ _ _)
          _ = E.comp (E.comp wSnd (q8 P F)) (E.comp (q1 P F) (q2 P F)) :=
              (E.comp_assoc _ _ _).symm)
  let pafFst : E.Hom (q32 P F) (E.pb P.s A.cod) :=
    E.pbFst (E.comp (E.pbSnd P.s A.cod) A.dom) F.proj
  let pafSnd : E.Hom (q32 P F) F.val :=
    E.pbSnd (E.comp (E.pbSnd P.s A.cod) A.dom) F.proj
  let toBP : E.Hom W (E.pb B.dom P.t) :=
    E.pbLift wFst (E.comp wSnd (E.comp pafFst (E.pbFst P.s A.cod)))
      (by
        have h1 : E.comp (q7 P F) (E.comp (q1 P F) (q2 P F)) =
            E.comp pafFst (E.comp (E.pbFst P.s A.cod) P.t) := by
          rw [q20, ← E.comp_assoc, q63, E.comp_assoc, P.ract_t]
        calc
          E.comp wFst B.dom = E.comp wSnd (E.comp (q7 P F) (E.comp (q1 P F) (q2 P F))) :=
            E.pbComm _ _
          _ = E.comp wSnd (E.comp pafFst (E.comp (E.pbFst P.s A.cod) P.t)) := by rw [h1]
          _ = E.comp (E.comp wSnd (E.comp pafFst (E.pbFst P.s A.cod))) P.t := by
                simp only [E.comp_assoc])
  have hBPA_cond : E.comp toBP (E.comp (E.pbSnd B.dom P.t) P.s) =
      E.comp (E.comp wSnd (E.comp pafFst (E.pbSnd P.s A.cod))) A.cod := by
    calc
      E.comp toBP (E.comp (E.pbSnd B.dom P.t) P.s)
        = E.comp (E.comp toBP (E.pbSnd B.dom P.t)) P.s := (E.comp_assoc _ _ _).symm
      _ = E.comp (E.comp wSnd (E.comp pafFst (E.pbFst P.s A.cod))) P.s := by
            simp only [toBP, E.pbLift_snd]
      _ = E.comp wSnd (E.comp pafFst (E.comp (E.pbFst P.s A.cod) P.s)) := by
            simp only [E.comp_assoc]
      _ = E.comp wSnd (E.comp pafFst (E.comp (E.pbSnd P.s A.cod) A.cod)) := by
            rw [E.pbComm P.s A.cod]
      _ = E.comp (E.comp wSnd (E.comp pafFst (E.pbSnd P.s A.cod))) A.cod := by
            simp only [E.comp_assoc]
  let toBPA : E.Hom W (E.pb (E.comp (E.pbSnd B.dom P.t) P.s) A.cod) :=
    E.pbLift toBP (E.comp wSnd (E.comp pafFst (E.pbSnd P.s A.cod))) hBPA_cond
  have hmidPA_cond : E.comp (E.comp toBP P.lact) P.s =
      E.comp (E.comp wSnd (E.comp pafFst (E.pbSnd P.s A.cod))) A.cod := by
    rw [E.comp_assoc, P.lact_s, hBPA_cond]
  let midPA : E.Hom W (E.pb P.s A.cod) :=
    E.pbLift (E.comp toBP P.lact) (E.comp wSnd (E.comp pafFst (E.pbSnd P.s A.cod))) hmidPA_cond
  let mid : E.Hom W (q32 P F) :=
    E.pbLift midPA (E.comp wSnd pafSnd)
      (by
        calc
          E.comp midPA (E.comp (E.pbSnd P.s A.cod) A.dom)
            = E.comp (E.comp midPA (E.pbSnd P.s A.cod)) A.dom := (E.comp_assoc _ _ _).symm
          _ = E.comp (E.comp wSnd (E.comp pafFst (E.pbSnd P.s A.cod))) A.dom := by
                simp only [midPA, E.pbLift_snd]
          _ = E.comp wSnd (E.comp pafFst (E.comp (E.pbSnd P.s A.cod) A.dom)) := by
                simp only [E.comp_assoc]
          _ = E.comp wSnd (E.comp pafSnd F.proj) := by rw [E.pbComm]
          _ = E.comp (E.comp wSnd pafSnd) F.proj := (E.comp_assoc _ _ _).symm)
  let actToBP : E.Hom (E.pb B.dom (E.comp (q1 P F) (q2 P F))) (E.pb B.dom P.t) :=
    E.pbLift
      (E.pbFst B.dom (E.comp (q1 P F) (q2 P F)))
      (E.comp (E.pbSnd B.dom (E.comp (q1 P F) (q2 P F))) (E.pbFst P.s F.proj))
      (by rw [E.comp_assoc, ← q20 P F, E.pbComm])
  have hL : E.comp liftD0 (q3 P F) = E.comp mid (q7 P F) := by
    apply E.pb_ext
    · have hcomm : E.comp toBPA
          (E.pbLift
            (E.comp (E.pbFst (E.comp (E.pbSnd B.dom P.t) P.s) A.cod) P.lact)
            (E.pbSnd (E.comp (E.pbSnd B.dom P.t) P.s) A.cod)
            (by rw [E.comp_assoc, P.lact_s, E.pbComm])) = midPA := by
        apply E.pb_ext
        · calc
            E.comp (E.comp toBPA _) (E.pbFst P.s A.cod)
              = E.comp toBPA (E.comp _ (E.pbFst P.s A.cod)) := E.comp_assoc _ _ _
            _ = E.comp toBPA (E.comp (E.pbFst _ A.cod) P.lact) := by rw [E.pbLift_fst]
            _ = E.comp (E.comp toBPA (E.pbFst _ A.cod)) P.lact := (E.comp_assoc _ _ _).symm
            _ = E.comp toBP P.lact := by simp only [toBPA, E.pbLift_fst]
            _ = E.comp midPA (E.pbFst P.s A.cod) := by simp only [midPA, E.pbLift_fst]
        · calc
            E.comp (E.comp toBPA _) (E.pbSnd P.s A.cod)
              = E.comp toBPA (E.comp _ (E.pbSnd P.s A.cod)) := E.comp_assoc _ _ _
            _ = E.comp toBPA (E.pbSnd _ A.cod) := by rw [E.pbLift_snd]
            _ = E.comp wSnd (E.comp pafFst (E.pbSnd P.s A.cod)) := by simp only [toBPA, E.pbLift_snd]
            _ = E.comp midPA (E.pbSnd P.s A.cod) := by simp only [midPA, E.pbLift_snd]
      have hcomm2 : E.comp toBPA
          (E.pbLift
            (E.comp (E.pbFst (E.comp (E.pbSnd B.dom P.t) P.s) A.cod) (E.pbFst B.dom P.t))
            (E.comp
              (E.pbLift
                (E.comp (E.pbFst (E.comp (E.pbSnd B.dom P.t) P.s) A.cod) (E.pbSnd B.dom P.t))
                (E.pbSnd (E.comp (E.pbSnd B.dom P.t) P.s) A.cod)
                (by rw [E.comp_assoc, E.pbComm]))
              P.ract)
            (by rw [E.comp_assoc, E.comp_assoc, P.ract_t, ← E.comp_assoc (E.pbLift _ _ _), E.pbLift_fst, E.comp_assoc, E.pbComm])) =
          E.comp liftD0 actToBP := by
        apply E.pb_ext
        · calc
            E.comp (E.comp toBPA _) (E.pbFst B.dom P.t)
              = E.comp toBPA (E.comp _ (E.pbFst B.dom P.t)) := E.comp_assoc _ _ _
            _ = E.comp toBPA (E.comp (E.pbFst _ A.cod) (E.pbFst B.dom P.t)) := by rw [E.pbLift_fst]
            _ = E.comp (E.comp toBPA (E.pbFst _ A.cod)) (E.pbFst B.dom P.t) := (E.comp_assoc _ _ _).symm
            _ = E.comp toBP (E.pbFst B.dom P.t) := by simp only [toBPA, E.pbLift_fst]
            _ = wFst := by simp only [toBP, E.pbLift_fst]
            _ = E.comp liftD0 (E.pbFst B.dom _) := by simp only [liftD0, E.pbLift_fst]
            _ = E.comp liftD0 (E.comp actToBP (E.pbFst B.dom P.t)) := by simp only [actToBP, E.pbLift_fst]
            _ = E.comp (E.comp liftD0 actToBP) (E.pbFst B.dom P.t) := (E.comp_assoc _ _ _).symm
        · have hInner : E.comp toBPA
              (E.pbLift
                (E.comp (E.pbFst (E.comp (E.pbSnd B.dom P.t) P.s) A.cod) (E.pbSnd B.dom P.t))
                (E.pbSnd (E.comp (E.pbSnd B.dom P.t) P.s) A.cod)
                (by rw [E.comp_assoc, E.pbComm])) = E.comp wSnd pafFst := by
            apply E.pb_ext
            · calc
                E.comp (E.comp toBPA _) (E.pbFst P.s A.cod)
                  = E.comp toBPA (E.comp _ (E.pbFst P.s A.cod)) := E.comp_assoc _ _ _
                _ = E.comp toBPA (E.comp (E.pbFst _ A.cod) (E.pbSnd B.dom P.t)) := by rw [E.pbLift_fst]
                _ = E.comp (E.comp toBPA (E.pbFst _ A.cod)) (E.pbSnd B.dom P.t) := (E.comp_assoc _ _ _).symm
                _ = E.comp toBP (E.pbSnd B.dom P.t) := by simp only [toBPA, E.pbLift_fst]
                _ = E.comp wSnd (E.comp pafFst (E.pbFst P.s A.cod)) := by simp only [toBP, E.pbLift_snd]
                _ = E.comp (E.comp wSnd pafFst) (E.pbFst P.s A.cod) := (E.comp_assoc _ _ _).symm
            · calc
                E.comp (E.comp toBPA _) (E.pbSnd P.s A.cod)
                  = E.comp toBPA (E.comp _ (E.pbSnd P.s A.cod)) := E.comp_assoc _ _ _
                _ = E.comp toBPA (E.pbSnd _ A.cod) := by rw [E.pbLift_snd]
                _ = E.comp wSnd (E.comp pafFst (E.pbSnd P.s A.cod)) := by simp only [toBPA, E.pbLift_snd]
                _ = E.comp (E.comp wSnd pafFst) (E.pbSnd P.s A.cod) := (E.comp_assoc _ _ _).symm
          calc
            E.comp (E.comp toBPA _) (E.pbSnd B.dom P.t)
              = E.comp toBPA (E.comp _ (E.pbSnd B.dom P.t)) := E.comp_assoc _ _ _
            _ = E.comp toBPA (E.comp _ P.ract) := by rw [E.pbLift_snd]
            _ = E.comp (E.comp toBPA _) P.ract := (E.comp_assoc _ _ _).symm
            _ = E.comp (E.comp wSnd pafFst) P.ract := by rw [hInner]
            _ = E.comp wSnd (E.comp pafFst P.ract) := E.comp_assoc _ _ _
            _ = E.comp wSnd (E.comp (q7 P F) (E.pbFst P.s F.proj)) := by rw [← q63]
            _ = E.comp (E.comp wSnd (q7 P F)) (E.pbFst P.s F.proj) := (E.comp_assoc _ _ _).symm
            _ = E.comp (E.comp liftD0 (E.pbSnd B.dom _)) (E.pbFst P.s F.proj) := by simp only [liftD0, E.pbLift_snd]
            _ = E.comp liftD0 (E.comp (E.pbSnd B.dom _) (E.pbFst P.s F.proj)) := E.comp_assoc _ _ _
            _ = E.comp liftD0 (E.comp actToBP (E.pbSnd B.dom P.t)) := by simp only [actToBP, E.pbLift_snd]
            _ = E.comp (E.comp liftD0 actToBP) (E.pbSnd B.dom P.t) := (E.comp_assoc _ _ _).symm
      calc
        E.comp (E.comp liftD0 (q3 P F)) (E.pbFst P.s F.proj)
          = E.comp liftD0 (E.comp (q3 P F) (E.pbFst P.s F.proj)) := E.comp_assoc _ _ _
        _ = E.comp liftD0 (E.comp actToBP P.lact) := by rw [q40]
        _ = E.comp (E.comp liftD0 actToBP) P.lact := (E.comp_assoc _ _ _).symm
        _ = E.comp (E.comp toBPA _) P.lact := by rw [← hcomm2]
        _ = E.comp toBPA (E.comp _ P.lact) := E.comp_assoc _ _ _
        _ = E.comp toBPA (E.comp _ P.ract) := by rw [← P.lr_comm]
        _ = E.comp (E.comp toBPA _) P.ract := (E.comp_assoc _ _ _).symm
        _ = E.comp midPA P.ract := by rw [hcomm]
        _ = E.comp (E.comp mid pafFst) P.ract := by simp only [mid, pafFst, E.pbLift_fst]
        _ = E.comp mid (E.comp pafFst P.ract) := E.comp_assoc _ _ _
        _ = E.comp mid (E.comp (q7 P F) (E.pbFst P.s F.proj)) := by rw [← q63]
        _ = E.comp (E.comp mid (q7 P F)) (E.pbFst P.s F.proj) := (E.comp_assoc _ _ _).symm
    · calc
        E.comp (E.comp liftD0 (q3 P F)) (E.pbSnd P.s F.proj)
          = E.comp liftD0 (E.comp (q3 P F) (E.pbSnd P.s F.proj)) := E.comp_assoc _ _ _
        _ = E.comp liftD0 (E.comp (E.pbSnd B.dom _) (E.pbSnd P.s F.proj)) := by rw [q42]
        _ = E.comp (E.comp liftD0 (E.pbSnd B.dom _)) (E.pbSnd P.s F.proj) := (E.comp_assoc _ _ _).symm
        _ = E.comp (E.comp wSnd (q7 P F)) (E.pbSnd P.s F.proj) := by simp only [liftD0, E.pbLift_snd]
        _ = E.comp wSnd (E.comp (q7 P F) (E.pbSnd P.s F.proj)) := E.comp_assoc _ _ _
        _ = E.comp wSnd pafSnd := by rw [q55]
        _ = E.comp mid pafSnd := by simp only [mid, pafSnd, E.pbLift_snd]
        _ = E.comp mid (E.comp (q7 P F) (E.pbSnd P.s F.proj)) := by simp only [pafSnd, q55]
        _ = E.comp (E.comp mid (q7 P F)) (E.pbSnd P.s F.proj) := (E.comp_assoc _ _ _).symm
  have hR : E.comp liftD1 (q3 P F) = E.comp mid (q8 P F) := by
    apply E.pb_ext
    · have h1 : E.comp liftD1 actToBP = toBP := by
        apply E.pb_ext
        · calc
            E.comp (E.comp liftD1 actToBP) (E.pbFst B.dom P.t)
              = E.comp liftD1 (E.comp actToBP (E.pbFst B.dom P.t)) := E.comp_assoc _ _ _
            _ = E.comp liftD1 (E.pbFst B.dom _) := by simp only [actToBP, E.pbLift_fst]
            _ = wFst := by simp only [liftD1, E.pbLift_fst]
            _ = E.comp toBP (E.pbFst B.dom P.t) := by simp only [toBP, E.pbLift_fst]
        · calc
            E.comp (E.comp liftD1 actToBP) (E.pbSnd B.dom P.t)
              = E.comp liftD1 (E.comp actToBP (E.pbSnd B.dom P.t)) := E.comp_assoc _ _ _
            _ = E.comp liftD1 (E.comp (E.pbSnd B.dom _) (E.pbFst P.s F.proj)) := by
                  simp only [actToBP, E.pbLift_snd]
            _ = E.comp (E.comp liftD1 (E.pbSnd B.dom _)) (E.pbFst P.s F.proj) := (E.comp_assoc _ _ _).symm
            _ = E.comp (E.comp wSnd (q8 P F)) (E.pbFst P.s F.proj) := by
                  simp only [liftD1, E.pbLift_snd]
            _ = E.comp wSnd (E.comp (q8 P F) (E.pbFst P.s F.proj)) := E.comp_assoc _ _ _
            _ = E.comp wSnd (E.comp pafFst (E.pbFst P.s A.cod)) := by rw [q65]
            _ = E.comp toBP (E.pbSnd B.dom P.t) := by simp only [toBP, E.pbLift_snd]
      calc
        E.comp (E.comp liftD1 (q3 P F)) (E.pbFst P.s F.proj)
          = E.comp liftD1 (E.comp (q3 P F) (E.pbFst P.s F.proj)) := E.comp_assoc _ _ _
        _ = E.comp liftD1 (E.comp actToBP P.lact) := by rw [q40]
        _ = E.comp (E.comp liftD1 actToBP) P.lact := (E.comp_assoc _ _ _).symm
        _ = E.comp toBP P.lact := by rw [h1]
        _ = E.comp midPA (E.pbFst P.s A.cod) := by simp only [midPA, E.pbLift_fst]
        _ = E.comp (E.comp mid pafFst) (E.pbFst P.s A.cod) := by simp only [mid, pafFst, E.pbLift_fst]
        _ = E.comp mid (E.comp pafFst (E.pbFst P.s A.cod)) := E.comp_assoc _ _ _
        _ = E.comp mid (E.comp (q8 P F) (E.pbFst P.s F.proj)) := by rw [← q65]
        _ = E.comp (E.comp mid (q8 P F)) (E.pbFst P.s F.proj) := (E.comp_assoc _ _ _).symm
    · have h2 : E.comp wSnd
          (E.pbLift (E.comp pafFst (E.pbSnd P.s A.cod)) pafSnd (by rw [E.comp_assoc, E.pbComm])) =
        E.comp mid
          (E.pbLift (E.comp pafFst (E.pbSnd P.s A.cod)) pafSnd (by rw [E.comp_assoc, E.pbComm])) := by
        apply E.pb_ext
        · calc
            E.comp (E.comp wSnd _) (E.pbFst A.dom F.proj)
              = E.comp wSnd (E.comp _ (E.pbFst A.dom F.proj)) := E.comp_assoc _ _ _
            _ = E.comp wSnd (E.comp pafFst (E.pbSnd P.s A.cod)) := by rw [E.pbLift_fst]
            _ = E.comp midPA (E.pbSnd P.s A.cod) := by simp only [midPA, E.pbLift_snd]
            _ = E.comp (E.comp mid pafFst) (E.pbSnd P.s A.cod) := by simp only [mid, pafFst, E.pbLift_fst]
            _ = E.comp mid (E.comp pafFst (E.pbSnd P.s A.cod)) := E.comp_assoc _ _ _
            _ = E.comp mid (E.comp _ (E.pbFst A.dom F.proj)) := by rw [E.pbLift_fst]
            _ = E.comp (E.comp mid _) (E.pbFst A.dom F.proj) := (E.comp_assoc _ _ _).symm
        · calc
            E.comp (E.comp wSnd _) (E.pbSnd A.dom F.proj)
              = E.comp wSnd (E.comp _ (E.pbSnd A.dom F.proj)) := E.comp_assoc _ _ _
            _ = E.comp wSnd pafSnd := by rw [E.pbLift_snd]
            _ = E.comp mid pafSnd := by simp only [mid, pafSnd, E.pbLift_snd]
            _ = E.comp mid (E.comp _ (E.pbSnd A.dom F.proj)) := by simp only [E.pbLift_snd]
            _ = E.comp (E.comp mid _) (E.pbSnd A.dom F.proj) := (E.comp_assoc _ _ _).symm
      calc
        E.comp (E.comp liftD1 (q3 P F)) (E.pbSnd P.s F.proj)
          = E.comp liftD1 (E.comp (q3 P F) (E.pbSnd P.s F.proj)) := E.comp_assoc _ _ _
        _ = E.comp liftD1 (E.comp (E.pbSnd B.dom _) (E.pbSnd P.s F.proj)) := by rw [q42]
        _ = E.comp (E.comp liftD1 (E.pbSnd B.dom _)) (E.pbSnd P.s F.proj) := (E.comp_assoc _ _ _).symm
        _ = E.comp (E.comp wSnd (q8 P F)) (E.pbSnd P.s F.proj) := by simp only [liftD1, E.pbLift_snd]
        _ = E.comp wSnd (E.comp (q8 P F) (E.pbSnd P.s F.proj)) := E.comp_assoc _ _ _
        _ = E.comp wSnd (E.comp _ F.act) := by rw [q54]
        _ = E.comp (E.comp wSnd _) F.act := (E.comp_assoc _ _ _).symm
        _ = E.comp (E.comp mid _) F.act := by rw [h2]
        _ = E.comp mid (E.comp _ F.act) := E.comp_assoc _ _ _
        _ = E.comp mid (E.comp (q8 P F) (E.pbSnd P.s F.proj)) := by rw [← q54]
        _ = E.comp (E.comp mid (q8 P F)) (E.pbSnd P.s F.proj) := (E.comp_assoc _ _ _).symm
  calc
    E.comp liftD0 (E.comp (q3 P F) (q1 P F))
      = E.comp (E.comp liftD0 (q3 P F)) (q1 P F) := (E.comp_assoc _ _ _).symm
    _ = E.comp (E.comp mid (q7 P F)) (q1 P F) := by rw [hL]
    _ = E.comp mid (E.comp (q7 P F) (q1 P F)) := E.comp_assoc _ _ _
    _ = E.comp mid (E.comp (q8 P F) (q1 P F)) := by rw [E.coeqComm]
    _ = E.comp (E.comp mid (q8 P F)) (q1 P F) := (E.comp_assoc _ _ _).symm
    _ = E.comp (E.comp liftD1 (q3 P F)) (q1 P F) := by rw [← hR]
    _ = E.comp liftD1 (E.comp (q3 P F) (q1 P F)) := E.comp_assoc _ _ _

private noncomputable def q16 {E : BaseCat.{u}} {A B : InternalCat E}
    (P : InternalProf E A B) (F : InternalCopsh E A) :
    E.Hom (E.pb B.dom (q2 P F)) (q44 P F) :=
  ((q58 (q57 E (q7 P F) (q8 P F)) (q2 P F) B.dom).2
    (q44 P F) (E.comp (q3 P F) (q1 P F)) (q115 P F)).choose

private lemma q47 {E : BaseCat.{u}} {A B : InternalCat E}
    (P : InternalProf E A B) (F : InternalCopsh E A) :
    E.comp
      (E.pbLift
        (E.pbFst B.dom (E.comp (q1 P F) (q2 P F)))
        (E.comp (E.pbSnd B.dom (E.comp (q1 P F) (q2 P F))) (q1 P F))
        (by rw [E.pbComm, E.comp_assoc]))
      (q16 P F) =
    E.comp (q3 P F) (q1 P F) :=
  ((q58 (q57 E (q7 P F) (q8 P F)) (q2 P F) B.dom).2
    (q44 P F) (E.comp (q3 P F) (q1 P F)) (q115 P F)).choose_spec.1

private lemma q99 {E : BaseCat.{u}} {A B : InternalCat E}
    (P : InternalProf E A B) (F : InternalCopsh E A) :
    E.comp (q16 P F) (q2 P F) =
    E.comp (E.pbFst B.dom (q2 P F)) B.cod := by
  have hpb := q58 (q57 E (q7 P F) (q8 P F)) (q2 P F) B.dom
  apply q60 hpb
  let actToBP : E.Hom (E.pb B.dom (E.comp (q1 P F) (q2 P F))) (E.pb B.dom P.t) :=
    E.pbLift
      (E.pbFst B.dom (E.comp (q1 P F) (q2 P F)))
      (E.comp (E.pbSnd B.dom (E.comp (q1 P F) (q2 P F))) (E.pbFst P.s F.proj))
      (by rw [E.comp_assoc, ← q20 P F, E.pbComm])
  calc
    E.comp _ (E.comp (q16 P F) (q2 P F))
      = E.comp (E.comp _ (q16 P F)) (q2 P F) := (E.comp_assoc _ _ _).symm
    _ = E.comp (E.comp (q3 P F) (q1 P F)) (q2 P F) := by
          rw [q47]
    _ = E.comp (q3 P F) (E.comp (q1 P F) (q2 P F)) := E.comp_assoc _ _ _
    _ = E.comp (q3 P F) (E.comp (E.pbFst P.s F.proj) P.t) :=
          congrArg (E.comp (q3 P F)) (q20 P F)
    _ = E.comp (E.comp (q3 P F) (E.pbFst P.s F.proj)) P.t := (E.comp_assoc _ _ _).symm
    _ = E.comp (E.comp actToBP P.lact) P.t := by rw [q40]
    _ = E.comp actToBP (E.comp P.lact P.t) := E.comp_assoc _ _ _
    _ = E.comp actToBP (E.comp (E.pbFst B.dom P.t) B.cod) := by rw [P.lact_t]
    _ = E.comp (E.comp actToBP (E.pbFst B.dom P.t)) B.cod := (E.comp_assoc _ _ _).symm
    _ = E.comp (E.pbFst B.dom (E.comp (q1 P F) (q2 P F))) B.cod := by
          simp only [actToBP, E.pbLift_fst]
    _ = E.comp (E.comp _ (E.pbFst B.dom (q2 P F))) B.cod := by rw [E.pbLift_fst]
    _ = E.comp _ (E.comp (E.pbFst B.dom (q2 P F)) B.cod) := E.comp_assoc _ _ _

private lemma q120 {E : BaseCat.{u}} {A B : InternalCat E} {I : E.Obj}
    (P : InternalProf E A B) (F : IndexedCopsh E A I) :
    E.comp (q16 P F.copsh) (q4 P F) =
    E.comp (E.pbSnd B.dom (q2 P F.copsh)) (q4 P F) := by
  have hpb := q58 (q57 E (q7 P F.copsh) (q8 P F.copsh))
    (q2 P F.copsh) B.dom
  apply q60 hpb
  calc
    E.comp _ (E.comp (q16 P F.copsh) (q4 P F))
      = E.comp (E.comp _ (q16 P F.copsh)) (q4 P F) := (E.comp_assoc _ _ _).symm
    _ = E.comp (E.comp (q3 P F.copsh) (q1 P F.copsh)) (q4 P F) := by
          rw [q47]
    _ = E.comp (q3 P F.copsh) (E.comp (q1 P F.copsh) (q4 P F)) :=
          E.comp_assoc _ _ _
    _ = E.comp (q3 P F.copsh) (E.comp (E.pbSnd P.s F.copsh.proj) F.idx) :=
          congrArg (E.comp (q3 P F.copsh)) (q36 P F)
    _ = E.comp (E.comp (q3 P F.copsh) (E.pbSnd P.s F.copsh.proj)) F.idx :=
          (E.comp_assoc _ _ _).symm
    _ = E.comp (E.comp (E.pbSnd B.dom _) (E.pbSnd P.s F.copsh.proj)) F.idx := by
          rw [q42]
    _ = E.comp (E.pbSnd B.dom _) (E.comp (E.pbSnd P.s F.copsh.proj) F.idx) := E.comp_assoc _ _ _
    _ = E.comp (E.pbSnd B.dom _) (E.comp (q1 P F.copsh) (q4 P F)) :=
          congrArg (E.comp (E.pbSnd B.dom _)) (q36 P F).symm
    _ = E.comp (E.comp (E.pbSnd B.dom _) (q1 P F.copsh)) (q4 P F) :=
          (E.comp_assoc _ _ _).symm
    _ = E.comp (E.comp _ (E.pbSnd B.dom (q2 P F.copsh))) (q4 P F) := by
          rw [E.pbLift_snd]
    _ = E.comp _ (E.comp (E.pbSnd B.dom (q2 P F.copsh)) (q4 P F)) :=
          E.comp_assoc _ _ _

private lemma q158 {E : BaseCat.{u}} {A B : InternalCat E}
    (P : InternalProf E A B) (F : InternalCopsh E A) :
    E.comp (E.pbLift (E.comp (q2 P F) B.id) (E.id (q44 P F))
      (by rw [E.comp_assoc, B.id_dom, E.comp_id, E.id_comp])) (q16 P F) =
    E.id (q44 P F) := by
  apply E.coeq_ext
  let liftUp : E.Hom (q22 P F) (E.pb B.dom (E.comp (q1 P F) (q2 P F))) :=
    E.pbLift (E.comp (E.comp (q1 P F) (q2 P F)) B.id) (E.id (q22 P F))
      (by rw [E.comp_assoc, B.id_dom, E.comp_id, E.id_comp])
  have h1 : E.comp (q1 P F)
      (E.pbLift (E.comp (q2 P F) B.id) (E.id (q44 P F))
        (by rw [E.comp_assoc, B.id_dom, E.comp_id, E.id_comp])) =
    E.comp liftUp
      (E.pbLift (E.pbFst B.dom (E.comp (q1 P F) (q2 P F)))
        (E.comp (E.pbSnd B.dom (E.comp (q1 P F) (q2 P F))) (q1 P F))
        (by rw [E.pbComm, E.comp_assoc])) := by
    apply E.pb_ext
    · simp only [liftUp, E.comp_assoc, E.pbLift_fst]
    · simp only [liftUp, E.comp_assoc, E.pbLift_snd]
      rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbSnd _ _), E.pbLift_snd, E.id_comp, E.comp_id]
  have h2 : E.comp liftUp (q3 P F) = E.id (q22 P F) := by
    apply E.pb_ext
    · have h3 : E.comp liftUp
          (E.pbLift (E.pbFst B.dom (E.comp (q1 P F) (q2 P F)))
            (E.comp (E.pbSnd B.dom (E.comp (q1 P F) (q2 P F))) (E.pbFst P.s F.proj))
            (by rw [E.comp_assoc, ← q20 P F, E.pbComm])) =
        E.comp (E.pbFst P.s F.proj)
          (E.pbLift (E.comp P.t B.id) (E.id P.val)
            (by rw [E.comp_assoc, B.id_dom, E.comp_id, E.id_comp])) := by
        apply E.pb_ext
        · calc
            E.comp (E.comp liftUp _) (E.pbFst B.dom P.t)
              = E.comp liftUp (E.comp _ (E.pbFst B.dom P.t)) := E.comp_assoc _ _ _
            _ = E.comp liftUp (E.pbFst B.dom _) := by rw [E.pbLift_fst]
            _ = E.comp (E.comp (q1 P F) (q2 P F)) B.id := by simp only [liftUp, E.pbLift_fst]
            _ = E.comp (E.comp (E.pbFst P.s F.proj) P.t) B.id := by rw [q20]
            _ = E.comp (E.pbFst P.s F.proj) (E.comp P.t B.id) := E.comp_assoc _ _ _
            _ = E.comp (E.pbFst P.s F.proj) (E.comp _ (E.pbFst B.dom P.t)) := by rw [E.pbLift_fst]
            _ = E.comp (E.comp (E.pbFst P.s F.proj) _) (E.pbFst B.dom P.t) := (E.comp_assoc _ _ _).symm
        · calc
            E.comp (E.comp liftUp _) (E.pbSnd B.dom P.t)
              = E.comp liftUp (E.comp _ (E.pbSnd B.dom P.t)) := E.comp_assoc _ _ _
            _ = E.comp liftUp (E.comp (E.pbSnd B.dom _) (E.pbFst P.s F.proj)) := by rw [E.pbLift_snd]
            _ = E.comp (E.comp liftUp (E.pbSnd B.dom _)) (E.pbFst P.s F.proj) := (E.comp_assoc _ _ _).symm
            _ = E.comp (E.id (q22 P F)) (E.pbFst P.s F.proj) := by simp only [liftUp, E.pbLift_snd]
            _ = E.pbFst P.s F.proj := E.id_comp _
            _ = E.comp (E.pbFst P.s F.proj) (E.id P.val) := (E.comp_id _).symm
            _ = E.comp (E.pbFst P.s F.proj) (E.comp _ (E.pbSnd B.dom P.t)) := by rw [E.pbLift_snd]
            _ = E.comp (E.comp (E.pbFst P.s F.proj) _) (E.pbSnd B.dom P.t) := (E.comp_assoc _ _ _).symm
      calc
        E.comp (E.comp liftUp (q3 P F)) (E.pbFst P.s F.proj)
          = E.comp liftUp (E.comp (q3 P F) (E.pbFst P.s F.proj)) := E.comp_assoc _ _ _
        _ = E.comp liftUp (E.comp _ P.lact) := by rw [q40]
        _ = E.comp (E.comp liftUp _) P.lact := (E.comp_assoc _ _ _).symm
        _ = E.comp (E.comp (E.pbFst P.s F.proj) _) P.lact := by rw [h3]
        _ = E.comp (E.pbFst P.s F.proj) (E.comp _ P.lact) := E.comp_assoc _ _ _
        _ = E.comp (E.pbFst P.s F.proj) (E.id P.val) := by rw [P.lact_id]
        _ = E.pbFst P.s F.proj := E.comp_id _
        _ = E.comp (E.id (q22 P F)) (E.pbFst P.s F.proj) := (E.id_comp _).symm
    · calc
        E.comp (E.comp liftUp (q3 P F)) (E.pbSnd P.s F.proj)
          = E.comp liftUp (E.comp (q3 P F) (E.pbSnd P.s F.proj)) := E.comp_assoc _ _ _
        _ = E.comp liftUp (E.comp (E.pbSnd B.dom _) (E.pbSnd P.s F.proj)) := by rw [q42]
        _ = E.comp (E.comp liftUp (E.pbSnd B.dom _)) (E.pbSnd P.s F.proj) := (E.comp_assoc _ _ _).symm
        _ = E.comp (E.id (q22 P F)) (E.pbSnd P.s F.proj) := by simp only [liftUp, E.pbLift_snd]
  calc
    E.comp (q1 P F) (E.comp _ (q16 P F))
      = E.comp (E.comp (q1 P F) _) (q16 P F) := (E.comp_assoc _ _ _).symm
    _ = E.comp (E.comp liftUp _) (q16 P F) := by rw [h1]
    _ = E.comp liftUp (E.comp _ (q16 P F)) := E.comp_assoc _ _ _
    _ = E.comp liftUp (E.comp (q3 P F) (q1 P F)) := by rw [q47]
    _ = E.comp (E.comp liftUp (q3 P F)) (q1 P F) := (E.comp_assoc _ _ _).symm
    _ = E.comp (E.id (q22 P F)) (q1 P F) := by rw [h2]
    _ = q1 P F := E.id_comp _
    _ = E.comp (q1 P F) (E.id (q44 P F)) := (E.comp_id _).symm

private lemma q144 {E : BaseCat.{u}} {A B : InternalCat E}
    (P : InternalProf E A B) (F : InternalCopsh E A) :
    E.comp
      (E.pbLift
        (E.pbFst B.dom (E.comp (E.pbFst B.dom (q2 P F)) B.cod))
        (E.comp (E.pbSnd B.dom (E.comp (E.pbFst B.dom (q2 P F)) B.cod)) (q16 P F))
        (by rw [E.comp_assoc, q99, ← E.pbComm]))
      (q16 P F) =
    E.comp
      (E.pbLift
        (E.comp
          (E.pbLift
            (E.pbFst B.dom (E.comp (E.pbFst B.dom (q2 P F)) B.cod))
            (E.comp (E.pbSnd B.dom (E.comp (E.pbFst B.dom (q2 P F)) B.cod))
              (E.pbFst B.dom (q2 P F)))
            (by rw [E.comp_assoc, ← E.pbComm]))
          B.comp)
        (E.comp (E.pbSnd B.dom (E.comp (E.pbFst B.dom (q2 P F)) B.cod))
          (E.pbSnd B.dom (q2 P F)))
        (by rw [E.comp_assoc, B.comp_dom, ← E.comp_assoc, E.pbLift_snd, E.comp_assoc, E.pbComm, E.comp_assoc]))
      (q16 P F) := by
  have hpb1 := q58 (q57 E (q7 P F) (q8 P F)) (q2 P F) B.dom
  have hpb2 := q58 hpb1 (E.comp (E.pbFst B.dom (q2 P F)) B.cod) B.dom
  apply q60 hpb2
  let π1 : E.Hom (E.pb B.dom (E.comp (q1 P F) (q2 P F)))
      (E.pb B.dom (q2 P F)) :=
    E.pbLift
      (E.pbFst B.dom (E.comp (q1 P F) (q2 P F)))
      (E.comp (E.pbSnd B.dom (E.comp (q1 P F) (q2 P F))) (q1 P F))
      (by rw [E.pbComm, E.comp_assoc])
  let p2 := E.pb B.dom (E.comp π1 (E.comp (E.pbFst B.dom (q2 P F)) B.cod))
  let π2 : E.Hom p2 (E.pb B.dom (E.comp (E.pbFst B.dom (q2 P F)) B.cod)) :=
    E.pbLift (E.pbFst B.dom _) (E.comp (E.pbSnd B.dom _) π1) (by rw [E.pbComm, E.comp_assoc])
  let b1 : E.Hom p2 B.mor := E.pbFst B.dom _
  let s2 : E.Hom p2 (E.pb B.dom (E.comp (q1 P F) (q2 P F))) := E.pbSnd B.dom _
  let actToBP : E.Hom (E.pb B.dom (E.comp (q1 P F) (q2 P F))) (E.pb B.dom P.t) :=
    E.pbLift (E.pbFst B.dom (E.comp (q1 P F) (q2 P F)))
      (E.comp (E.pbSnd B.dom (E.comp (q1 P F) (q2 P F))) (E.pbFst P.s F.proj))
      (by rw [E.comp_assoc, ← q20 P F, E.pbComm])
  have hb1_comm : E.comp b1 B.dom = E.comp s2 (E.comp (E.pbFst B.dom (E.comp (q1 P F) (q2 P F))) B.cod) := by
    have h1 : E.comp π1 (E.comp (E.pbFst B.dom (q2 P F)) B.cod) =
        E.comp (E.pbFst B.dom (E.comp (q1 P F) (q2 P F))) B.cod := by
      simp only [π1, ← E.comp_assoc, E.pbLift_fst]
    rw [← h1]; exact E.pbComm _ _
  let toBBP : E.Hom p2 (E.pb B.dom (E.comp (E.pbFst B.dom P.t) B.cod)) :=
    E.pbLift b1 (E.comp s2 actToBP)
      (by
        calc
          E.comp b1 B.dom
            = E.comp s2 (E.comp (E.pbFst B.dom (E.comp (q1 P F) (q2 P F))) B.cod) := hb1_comm
          _ = E.comp s2 (E.comp (E.comp actToBP (E.pbFst B.dom P.t)) B.cod) := by
                simp only [actToBP, E.pbLift_fst]
          _ = E.comp s2 (E.comp actToBP (E.comp (E.pbFst B.dom P.t) B.cod)) :=
                congrArg (E.comp s2) (E.comp_assoc _ _ _)
          _ = E.comp (E.comp s2 actToBP) (E.comp (E.pbFst B.dom P.t) B.cod) := (E.comp_assoc _ _ _).symm)
  let liftL : E.Hom p2 (E.pb B.dom (E.comp (q1 P F) (q2 P F))) :=
    E.pbLift b1 (E.comp s2 (q3 P F))
      (by
        calc
          E.comp b1 B.dom
            = E.comp s2 (E.comp (E.pbFst B.dom (E.comp (q1 P F) (q2 P F))) B.cod) := hb1_comm
          _ = E.comp s2 (E.comp (E.comp actToBP (E.pbFst B.dom P.t)) B.cod) := by
                simp only [actToBP, E.pbLift_fst]
          _ = E.comp s2 (E.comp actToBP (E.comp (E.pbFst B.dom P.t) B.cod)) :=
                congrArg (E.comp s2) (E.comp_assoc _ _ _)
          _ = E.comp s2 (E.comp actToBP (E.comp P.lact P.t)) := by rw [← P.lact_t]
          _ = E.comp s2 (E.comp (E.comp actToBP P.lact) P.t) :=
                congrArg (E.comp s2) (E.comp_assoc _ _ _).symm
          _ = E.comp s2 (E.comp (E.comp (q3 P F) (E.pbFst P.s F.proj)) P.t) := by
                rw [← q40]
          _ = E.comp s2 (E.comp (q3 P F) (E.comp (E.pbFst P.s F.proj) P.t)) :=
                congrArg (E.comp s2) (E.comp_assoc _ _ _)
          _ = E.comp s2 (E.comp (q3 P F) (E.comp (q1 P F) (q2 P F))) :=
                congrArg (E.comp s2) (congrArg (E.comp (q3 P F)) (q20 P F).symm)
          _ = E.comp (E.comp s2 (q3 P F)) (E.comp (q1 P F) (q2 P F)) :=
                (E.comp_assoc _ _ _).symm)
  let liftR : E.Hom p2 (E.pb B.dom (E.comp (q1 P F) (q2 P F))) :=
    E.pbLift
      (E.comp (E.pbLift b1 (E.comp s2 (E.pbFst B.dom _)) (by rw [E.comp_assoc, hb1_comm])) B.comp)
      (E.comp s2 (E.pbSnd B.dom _))
      (by
        rw [E.comp_assoc, B.comp_dom, ← E.comp_assoc (E.pbLift _ _ _) (E.pbSnd _ _), E.pbLift_snd,
          E.comp_assoc, E.pbComm, E.comp_assoc])
  have hL1 : E.comp π2
      (E.pbLift
        (E.pbFst B.dom (E.comp (E.pbFst B.dom (q2 P F)) B.cod))
        (E.comp (E.pbSnd B.dom (E.comp (E.pbFst B.dom (q2 P F)) B.cod)) (q16 P F))
        (by rw [E.comp_assoc, q99, ← E.pbComm])) =
    E.comp liftL π1 := by
    apply E.pb_ext
    · simp only [π2, liftL, π1, E.comp_assoc, E.pbLift_fst]; rfl
    · simp only [π2, liftL, π1, E.comp_assoc, E.pbLift_snd]
      rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbSnd _ _), E.pbLift_snd, E.comp_assoc]
      calc
        E.comp s2 (E.comp π1 (q16 P F))
          = E.comp s2 (E.comp (q3 P F) (q1 P F)) := by rw [q47]
        _ = E.comp (E.comp s2 (q3 P F)) (q1 P F) := (E.comp_assoc _ _ _).symm
        _ = E.comp (E.comp (E.pbLift b1 (E.comp s2 (q3 P F)) _) (E.pbSnd _ _))
              (q1 P F) := by rw [E.pbLift_snd]
        _ = E.comp (E.pbLift b1 (E.comp s2 (q3 P F)) _)
              (E.comp (E.pbSnd _ _) (q1 P F)) := E.comp_assoc _ _ _
  have hR1 : E.comp π2
      (E.pbLift
        (E.comp
          (E.pbLift
            (E.pbFst B.dom (E.comp (E.pbFst B.dom (q2 P F)) B.cod))
            (E.comp (E.pbSnd B.dom (E.comp (E.pbFst B.dom (q2 P F)) B.cod))
              (E.pbFst B.dom (q2 P F)))
            (by rw [E.comp_assoc, ← E.pbComm]))
          B.comp)
        (E.comp (E.pbSnd B.dom (E.comp (E.pbFst B.dom (q2 P F)) B.cod))
          (E.pbSnd B.dom (q2 P F)))
        (by rw [E.comp_assoc, B.comp_dom, ← E.comp_assoc, E.pbLift_snd, E.comp_assoc, E.pbComm, E.comp_assoc])) =
    E.comp liftR π1 := by
    apply E.pb_ext
    · simp only [π2, liftR, π1, E.comp_assoc, E.pbLift_fst]
      rw [← E.comp_assoc _ (E.pbLift _ _ _)]
      congr 1
      apply E.pb_ext
      · simp only [E.comp_assoc, E.pbLift_fst]; rfl
      · simp only [E.comp_assoc, E.pbLift_snd]
        rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbSnd _ _), E.pbLift_snd, E.comp_assoc, E.pbLift_fst]
    · simp only [π2, liftR, π1, E.comp_assoc, E.pbLift_snd]
      rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbSnd _ _), E.pbLift_snd, E.comp_assoc]
      calc
        E.comp s2 (E.comp π1 (E.pbSnd B.dom (q2 P F)))
          = E.comp s2 (E.comp (E.pbSnd B.dom _) (q1 P F)) := by simp only [π1, E.pbLift_snd]
        _ = E.comp (E.comp s2 (E.pbSnd B.dom _)) (q1 P F) := (E.comp_assoc _ _ _).symm
        _ = E.comp (E.comp (E.pbLift _ (E.comp s2 (E.pbSnd B.dom _)) _) (E.pbSnd _ _))
              (q1 P F) := by rw [E.pbLift_snd]
        _ = E.comp (E.pbLift _ (E.comp s2 (E.pbSnd B.dom _)) _)
              (E.comp (E.pbSnd _ _) (q1 P F)) := E.comp_assoc _ _ _
  have hLR : E.comp liftL (q3 P F) = E.comp liftR (q3 P F) := by
    apply E.pb_ext
    · have hL2 : E.comp liftL actToBP =
        E.comp toBBP
          (E.pbLift
            (E.pbFst B.dom (E.comp (E.pbFst B.dom P.t) B.cod))
            (E.comp (E.pbSnd B.dom (E.comp (E.pbFst B.dom P.t) B.cod)) P.lact)
            (by rw [E.comp_assoc, P.lact_t, ← E.pbComm])) := by
        apply E.pb_ext
        · calc
            E.comp (E.comp liftL actToBP) (E.pbFst B.dom P.t)
              = E.comp liftL (E.comp actToBP (E.pbFst B.dom P.t)) := E.comp_assoc _ _ _
            _ = E.comp liftL (E.pbFst B.dom _) := by simp only [actToBP, E.pbLift_fst]
            _ = b1 := by simp only [liftL, E.pbLift_fst]
            _ = E.comp toBBP (E.pbFst B.dom (E.comp (E.pbFst B.dom P.t) B.cod)) := by simp only [toBBP, E.pbLift_fst]
            _ = E.comp toBBP (E.comp _ (E.pbFst B.dom P.t)) := by simp only [E.pbLift_fst]
            _ = E.comp (E.comp toBBP _) (E.pbFst B.dom P.t) := (E.comp_assoc _ _ _).symm
        · calc
            E.comp (E.comp liftL actToBP) (E.pbSnd B.dom P.t)
              = E.comp liftL (E.comp actToBP (E.pbSnd B.dom P.t)) := E.comp_assoc _ _ _
            _ = E.comp liftL (E.comp (E.pbSnd B.dom _) (E.pbFst P.s F.proj)) := by
                  simp only [actToBP, E.pbLift_snd]
            _ = E.comp (E.comp liftL (E.pbSnd B.dom _)) (E.pbFst P.s F.proj) := (E.comp_assoc _ _ _).symm
            _ = E.comp (E.comp s2 (q3 P F)) (E.pbFst P.s F.proj) := by
                  simp only [liftL, E.pbLift_snd]
            _ = E.comp s2 (E.comp (q3 P F) (E.pbFst P.s F.proj)) := E.comp_assoc _ _ _
            _ = E.comp s2 (E.comp actToBP P.lact) := by rw [q40]
            _ = E.comp (E.comp s2 actToBP) P.lact := (E.comp_assoc _ _ _).symm
            _ = E.comp (E.comp toBBP (E.pbSnd B.dom _)) P.lact := by simp only [toBBP, E.pbLift_snd]
            _ = E.comp toBBP (E.comp (E.pbSnd B.dom _) P.lact) := E.comp_assoc _ _ _
            _ = E.comp toBBP (E.comp _ (E.pbSnd B.dom P.t)) := by rw [E.pbLift_snd]
            _ = E.comp (E.comp toBBP _) (E.pbSnd B.dom P.t) := (E.comp_assoc _ _ _).symm
      have hR2 : E.comp liftR actToBP =
        E.comp toBBP
          (E.pbLift
            (E.comp
              (E.pbLift
                (E.pbFst B.dom (E.comp (E.pbFst B.dom P.t) B.cod))
                (E.comp (E.pbSnd B.dom (E.comp (E.pbFst B.dom P.t) B.cod)) (E.pbFst B.dom P.t))
                (by rw [E.comp_assoc, ← E.pbComm]))
              B.comp)
            (E.comp (E.pbSnd B.dom (E.comp (E.pbFst B.dom P.t) B.cod)) (E.pbSnd B.dom P.t))
            (by rw [E.comp_assoc, B.comp_dom, ← E.comp_assoc, E.pbLift_snd, E.comp_assoc, E.pbComm, E.comp_assoc])) := by
        apply E.pb_ext
        · have hCompInner :
              E.pbLift b1 (E.comp s2 (E.pbFst B.dom _)) (by rw [E.comp_assoc, hb1_comm]) =
              E.comp toBBP
                (E.pbLift
                  (E.pbFst B.dom (E.comp (E.pbFst B.dom P.t) B.cod))
                  (E.comp (E.pbSnd B.dom (E.comp (E.pbFst B.dom P.t) B.cod)) (E.pbFst B.dom P.t))
                  (by rw [E.comp_assoc, ← E.pbComm])) := by
            apply E.pb_ext
            · calc
                E.comp (E.pbLift b1 _ _) (E.pbFst B.dom B.cod) = b1 := E.pbLift_fst _ _ _
                _ = E.comp toBBP (E.pbFst B.dom (E.comp (E.pbFst B.dom P.t) B.cod)) := by simp only [toBBP, E.pbLift_fst]
                _ = E.comp toBBP (E.comp _ (E.pbFst B.dom B.cod)) := by simp only [E.pbLift_fst]
                _ = E.comp (E.comp toBBP _) (E.pbFst B.dom B.cod) := (E.comp_assoc _ _ _).symm
            · calc
                E.comp (E.pbLift b1 _ _) (E.pbSnd B.dom B.cod)
                  = E.comp s2 (E.pbFst B.dom _) := E.pbLift_snd _ _ _
                _ = E.comp s2 (E.comp actToBP (E.pbFst B.dom P.t)) := by simp only [actToBP, E.pbLift_fst]
                _ = E.comp (E.comp s2 actToBP) (E.pbFst B.dom P.t) := (E.comp_assoc _ _ _).symm
                _ = E.comp (E.comp toBBP (E.pbSnd B.dom _)) (E.pbFst B.dom P.t) := by
                      simp only [toBBP, E.pbLift_snd]
                _ = E.comp toBBP (E.comp (E.pbSnd B.dom _) (E.pbFst B.dom P.t)) := E.comp_assoc _ _ _
                _ = E.comp toBBP (E.comp _ (E.pbSnd B.dom B.cod)) := by rw [E.pbLift_snd]
                _ = E.comp (E.comp toBBP _) (E.pbSnd B.dom B.cod) := (E.comp_assoc _ _ _).symm
          calc
            E.comp (E.comp liftR actToBP) (E.pbFst B.dom P.t)
              = E.comp liftR (E.comp actToBP (E.pbFst B.dom P.t)) := E.comp_assoc _ _ _
            _ = E.comp liftR (E.pbFst B.dom _) := by simp only [actToBP, E.pbLift_fst]
            _ = E.comp (E.pbLift b1 (E.comp s2 (E.pbFst B.dom _)) _) B.comp := by
                  simp only [liftR, E.pbLift_fst]
            _ = E.comp (E.comp toBBP _) B.comp := by rw [hCompInner]
            _ = E.comp toBBP (E.comp _ B.comp) := E.comp_assoc _ _ _
            _ = E.comp toBBP (E.comp _ (E.pbFst B.dom P.t)) := by rw [E.pbLift_fst]
            _ = E.comp (E.comp toBBP _) (E.pbFst B.dom P.t) := (E.comp_assoc _ _ _).symm
        · calc
            E.comp (E.comp liftR actToBP) (E.pbSnd B.dom P.t)
              = E.comp liftR (E.comp actToBP (E.pbSnd B.dom P.t)) := E.comp_assoc _ _ _
            _ = E.comp liftR (E.comp (E.pbSnd B.dom _) (E.pbFst P.s F.proj)) := by
                  simp only [actToBP, E.pbLift_snd]
            _ = E.comp (E.comp liftR (E.pbSnd B.dom _)) (E.pbFst P.s F.proj) := (E.comp_assoc _ _ _).symm
            _ = E.comp (E.comp s2 (E.pbSnd B.dom _)) (E.pbFst P.s F.proj) := by
                  simp only [liftR, E.pbLift_snd]
            _ = E.comp s2 (E.comp (E.pbSnd B.dom _) (E.pbFst P.s F.proj)) := E.comp_assoc _ _ _
            _ = E.comp s2 (E.comp actToBP (E.pbSnd B.dom P.t)) := by simp only [actToBP, E.pbLift_snd]
            _ = E.comp (E.comp s2 actToBP) (E.pbSnd B.dom P.t) := (E.comp_assoc _ _ _).symm
            _ = E.comp (E.comp toBBP (E.pbSnd B.dom _)) (E.pbSnd B.dom P.t) := by
                  simp only [toBBP, E.pbLift_snd]
            _ = E.comp toBBP (E.comp (E.pbSnd B.dom _) (E.pbSnd B.dom P.t)) := E.comp_assoc _ _ _
            _ = E.comp toBBP (E.comp _ (E.pbSnd B.dom P.t)) := by rw [E.pbLift_snd]
            _ = E.comp (E.comp toBBP _) (E.pbSnd B.dom P.t) := (E.comp_assoc _ _ _).symm
      calc
        E.comp (E.comp liftL (q3 P F)) (E.pbFst P.s F.proj)
          = E.comp liftL (E.comp (q3 P F) (E.pbFst P.s F.proj)) := E.comp_assoc _ _ _
        _ = E.comp liftL (E.comp actToBP P.lact) := by rw [q40]
        _ = E.comp (E.comp liftL actToBP) P.lact := (E.comp_assoc _ _ _).symm
        _ = E.comp (E.comp toBBP _) P.lact := by rw [hL2]
        _ = E.comp toBBP (E.comp _ P.lact) := E.comp_assoc _ _ _
        _ = E.comp toBBP (E.comp _ P.lact) := congrArg (E.comp toBBP) P.lact_comp
        _ = E.comp (E.comp toBBP _) P.lact := (E.comp_assoc _ _ _).symm
        _ = E.comp (E.comp liftR actToBP) P.lact := by rw [← hR2]
        _ = E.comp liftR (E.comp actToBP P.lact) := E.comp_assoc _ _ _
        _ = E.comp liftR (E.comp (q3 P F) (E.pbFst P.s F.proj)) := by rw [← q40]
        _ = E.comp (E.comp liftR (q3 P F)) (E.pbFst P.s F.proj) := (E.comp_assoc _ _ _).symm
    · calc
        E.comp (E.comp liftL (q3 P F)) (E.pbSnd P.s F.proj)
          = E.comp liftL (E.comp (q3 P F) (E.pbSnd P.s F.proj)) := E.comp_assoc _ _ _
        _ = E.comp liftL (E.comp (E.pbSnd B.dom _) (E.pbSnd P.s F.proj)) := by rw [q42]
        _ = E.comp (E.comp liftL (E.pbSnd B.dom _)) (E.pbSnd P.s F.proj) := (E.comp_assoc _ _ _).symm
        _ = E.comp (E.comp s2 (q3 P F)) (E.pbSnd P.s F.proj) := by simp only [liftL, E.pbLift_snd]
        _ = E.comp s2 (E.comp (q3 P F) (E.pbSnd P.s F.proj)) := E.comp_assoc _ _ _
        _ = E.comp s2 (E.comp (E.pbSnd B.dom _) (E.pbSnd P.s F.proj)) := by rw [q42]
        _ = E.comp (E.comp s2 (E.pbSnd B.dom _)) (E.pbSnd P.s F.proj) := (E.comp_assoc _ _ _).symm
        _ = E.comp (E.comp liftR (E.pbSnd B.dom _)) (E.pbSnd P.s F.proj) := by simp only [liftR, E.pbLift_snd]
        _ = E.comp liftR (E.comp (E.pbSnd B.dom _) (E.pbSnd P.s F.proj)) := E.comp_assoc _ _ _
        _ = E.comp liftR (E.comp (q3 P F) (E.pbSnd P.s F.proj)) := by rw [← q42]
        _ = E.comp (E.comp liftR (q3 P F)) (E.pbSnd P.s F.proj) := (E.comp_assoc _ _ _).symm
  calc
    E.comp π2 (E.comp _ (q16 P F))
      = E.comp (E.comp π2 _) (q16 P F) := (E.comp_assoc _ _ _).symm
    _ = E.comp (E.comp liftL π1) (q16 P F) := by rw [hL1]
    _ = E.comp liftL (E.comp π1 (q16 P F)) := E.comp_assoc _ _ _
    _ = E.comp liftL (E.comp (q3 P F) (q1 P F)) := by rw [q47]
    _ = E.comp (E.comp liftL (q3 P F)) (q1 P F) := (E.comp_assoc _ _ _).symm
    _ = E.comp (E.comp liftR (q3 P F)) (q1 P F) := by rw [hLR]
    _ = E.comp liftR (E.comp (q3 P F) (q1 P F)) := E.comp_assoc _ _ _
    _ = E.comp liftR (E.comp π1 (q16 P F)) := by rw [← q47]
    _ = E.comp (E.comp liftR π1) (q16 P F) := (E.comp_assoc _ _ _).symm
    _ = E.comp (E.comp π2 _) (q16 P F) := by rw [← hR1]
    _ = E.comp π2 (E.comp _ (q16 P F)) := E.comp_assoc _ _ _

private noncomputable abbrev q23 {E : BaseCat.{u}} {A B : InternalCat E}
    (P : InternalProf E A B) (I : E.Obj) (F : IndexedCopsh E A I) : IndexedCopsh E B I where
  copsh :=
    { val := q44 P F.copsh
      proj := q2 P F.copsh
      act := q16 P F.copsh
      act_proj := q99 P F.copsh
      act_id := q158 P F.copsh
      act_comp := q144 P F.copsh }
  idx := q4 P F
  idx_act := q120 P F

private def q6 {E : BaseCat.{u}} {A B : InternalCat E}
    (P : InternalProf E A B) {F G : InternalCopsh E A} (φ : InternalCopshHom F G) :
    E.Hom (q22 P F) (q22 P G) :=
  E.pbLift (E.pbFst P.s F.proj) (E.comp (E.pbSnd P.s F.proj) φ.hom)
    (by rw [E.comp_assoc, φ.proj_comm, E.pbComm])

private def q37 {E : BaseCat.{u}} {A B : InternalCat E}
    (P : InternalProf E A B) {F G : InternalCopsh E A} (φ : InternalCopshHom F G) :
    E.Hom (q32 P F) (q32 P G) :=
  E.pbLift
    (E.pbFst (E.comp (E.pbSnd P.s A.cod) A.dom) F.proj)
    (E.comp (E.pbSnd (E.comp (E.pbSnd P.s A.cod) A.dom) F.proj) φ.hom)
    (by rw [E.comp_assoc, φ.proj_comm, E.pbComm])

private lemma q127 {E : BaseCat.{u}} {A B : InternalCat E}
    (P : InternalProf E A B) {F G : InternalCopsh E A} (φ : InternalCopshHom F G) :
    E.comp (q7 P F) (q6 P φ) =
    E.comp (q37 P φ) (q7 P G) := by
  apply E.pb_ext
  · simp only [q6, q37, E.comp_assoc, E.pbLift_fst, q63]
    rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbFst _ _), E.pbLift_fst]
  · simp only [q6, q37, E.comp_assoc, E.pbLift_snd]
    rw [← E.comp_assoc (q7 P F) (E.pbSnd _ _), q55, q55, E.pbLift_snd]

private lemma q126 {E : BaseCat.{u}} {A B : InternalCat E}
    (P : InternalProf E A B) {F G : InternalCopsh E A} (φ : InternalCopshHom F G) :
    E.comp (q8 P F) (q6 P φ) =
    E.comp (q37 P φ) (q8 P G) := by
  apply E.pb_ext
  · simp only [q6, q37, E.comp_assoc, E.pbLift_fst, q65]
    rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbFst _ _), E.pbLift_fst]
  · let toAF : E.Hom (q32 P F) (E.pb A.dom F.proj) :=
      E.pbLift
        (E.comp (E.pbFst (E.comp (E.pbSnd P.s A.cod) A.dom) F.proj) (E.pbSnd P.s A.cod))
        (E.pbSnd (E.comp (E.pbSnd P.s A.cod) A.dom) F.proj)
        (by rw [E.comp_assoc, E.pbComm])
    let toAG : E.Hom (q32 P G) (E.pb A.dom G.proj) :=
      E.pbLift
        (E.comp (E.pbFst (E.comp (E.pbSnd P.s A.cod) A.dom) G.proj) (E.pbSnd P.s A.cod))
        (E.pbSnd (E.comp (E.pbSnd P.s A.cod) A.dom) G.proj)
        (by rw [E.comp_assoc, E.pbComm])
    let mapA : E.Hom (E.pb A.dom F.proj) (E.pb A.dom G.proj) :=
      E.pbLift (E.pbFst A.dom F.proj) (E.comp (E.pbSnd A.dom F.proj) φ.hom)
        (by rw [E.comp_assoc, φ.proj_comm, E.pbComm])
    calc
      E.comp (E.comp (q8 P F) (q6 P φ)) (E.pbSnd P.s G.proj)
        = E.comp (q8 P F) (E.comp (q6 P φ) (E.pbSnd P.s G.proj)) := E.comp_assoc _ _ _
      _ = E.comp (q8 P F) (E.comp (E.pbSnd P.s F.proj) φ.hom) := by simp only [q6, E.pbLift_snd]
      _ = E.comp (E.comp (q8 P F) (E.pbSnd P.s F.proj)) φ.hom := (E.comp_assoc _ _ _).symm
      _ = E.comp (E.comp toAF F.act) φ.hom := by rw [q54]
      _ = E.comp toAF (E.comp F.act φ.hom) := E.comp_assoc _ _ _
      _ = E.comp toAF (E.comp mapA G.act) := by rw [φ.act_comm]
      _ = E.comp (E.comp toAF mapA) G.act := (E.comp_assoc _ _ _).symm
      _ = E.comp (E.comp (q37 P φ) toAG) G.act := by
            congr 1
            apply E.pb_ext
            · simp only [toAF, toAG, mapA, q37, E.comp_assoc, E.pbLift_fst]
              rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbFst _ _), E.pbLift_fst]
            · simp only [toAF, toAG, mapA, q37, E.comp_assoc, E.pbLift_snd]
              rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbSnd _ _), E.pbLift_snd]
      _ = E.comp (q37 P φ) (E.comp toAG G.act) := E.comp_assoc _ _ _
      _ = E.comp (q37 P φ) (E.comp (q8 P G) (E.pbSnd P.s G.proj)) := by
            rw [← q54]
      _ = E.comp (E.comp (q37 P φ) (q8 P G)) (E.pbSnd P.s G.proj) := (E.comp_assoc _ _ _).symm

private def q17 {E : BaseCat.{u}} {A B : InternalCat E}
    (P : InternalProf E A B) {F G : InternalCopsh E A} (φ : InternalCopshHom F G) :
    E.Hom (q44 P F) (q44 P G) :=
  E.coeqDesc (E.comp (q6 P φ) (q1 P G))
    (by
      rw [← E.comp_assoc, q127, E.comp_assoc, E.coeqComm, ← E.comp_assoc,
        ← q126, E.comp_assoc])

private lemma q34 {E : BaseCat.{u}} {A B : InternalCat E}
    (P : InternalProf E A B) {F G : InternalCopsh E A} (φ : InternalCopshHom F G) :
    E.comp (q1 P F) (q17 P φ) =
    E.comp (q6 P φ) (q1 P G) :=
  E.coeqPi_desc _ _

private lemma q93 {E : BaseCat.{u}} {A B : InternalCat E}
    (P : InternalProf E A B) {F G : InternalCopsh E A} (φ : InternalCopshHom F G) :
    E.comp (q17 P φ) (q2 P G) = q2 P F := by
  apply E.coeq_ext
  calc
    E.comp (q1 P F) (E.comp (q17 P φ) (q2 P G))
      = E.comp (E.comp (q1 P F) (q17 P φ)) (q2 P G) := (E.comp_assoc _ _ _).symm
    _ = E.comp (E.comp (q6 P φ) (q1 P G)) (q2 P G) := by rw [q34]
    _ = E.comp (q6 P φ) (E.comp (q1 P G) (q2 P G)) := E.comp_assoc _ _ _
    _ = E.comp (q6 P φ) (E.comp (E.pbFst P.s G.proj) P.t) := by rw [q20]
    _ = E.comp (E.comp (q6 P φ) (E.pbFst P.s G.proj)) P.t := (E.comp_assoc _ _ _).symm
    _ = E.comp (E.pbFst P.s F.proj) P.t := by simp only [q6, E.pbLift_fst]
    _ = E.comp (q1 P F) (q2 P F) := (q20 P F).symm

private lemma q140 {E : BaseCat.{u}} {A B : InternalCat E} {I : E.Obj}
    (P : InternalProf E A B) {F G : IndexedCopsh E A I} (φ : IndexedCopshHom F G) :
    E.comp (q17 P φ.toCopshHom) (q4 P G) = q4 P F := by
  apply E.coeq_ext
  calc
    E.comp (q1 P F.copsh) (E.comp (q17 P φ.toCopshHom) (q4 P G))
      = E.comp (E.comp (q1 P F.copsh) (q17 P φ.toCopshHom)) (q4 P G) :=
          (E.comp_assoc _ _ _).symm
    _ = E.comp (E.comp (q6 P φ.toCopshHom) (q1 P G.copsh)) (q4 P G) := by
          rw [q34]
    _ = E.comp (q6 P φ.toCopshHom) (E.comp (q1 P G.copsh) (q4 P G)) :=
          E.comp_assoc _ _ _
    _ = E.comp (q6 P φ.toCopshHom) (E.comp (E.pbSnd P.s G.copsh.proj) G.idx) := by
          rw [q36]
    _ = E.comp (E.comp (q6 P φ.toCopshHom) (E.pbSnd P.s G.copsh.proj)) G.idx :=
          (E.comp_assoc _ _ _).symm
    _ = E.comp (E.comp (E.pbSnd P.s F.copsh.proj) φ.toCopshHom.hom) G.idx := by
          simp only [q6, E.pbLift_snd]
    _ = E.comp (E.pbSnd P.s F.copsh.proj) (E.comp φ.toCopshHom.hom G.idx) := E.comp_assoc _ _ _
    _ = E.comp (E.pbSnd P.s F.copsh.proj) F.idx := by rw [φ.idx_comm]
    _ = E.comp (q1 P F.copsh) (q4 P F) := (q36 P F).symm

private lemma q141 {E : BaseCat.{u}} {A B : InternalCat E}
    (P : InternalProf E A B) {F G : InternalCopsh E A} (φ : InternalCopshHom F G) :
    E.comp (q16 P F) (q17 P φ) =
    E.comp
      (E.pbLift (E.pbFst B.dom (q2 P F))
        (E.comp (E.pbSnd B.dom (q2 P F)) (q17 P φ))
        (by rw [E.comp_assoc, q93, E.pbComm]))
      (q16 P G) := by
  have hpb := q58 (q57 E (q7 P F) (q8 P F)) (q2 P F) B.dom
  apply q60 hpb
  let πF := E.pbLift (E.pbFst B.dom (E.comp (q1 P F) (q2 P F)))
    (E.comp (E.pbSnd B.dom (E.comp (q1 P F) (q2 P F))) (q1 P F))
    (by rw [E.pbComm, E.comp_assoc])
  let πG := E.pbLift (E.pbFst B.dom (E.comp (q1 P G) (q2 P G)))
    (E.comp (E.pbSnd B.dom (E.comp (q1 P G) (q2 P G))) (q1 P G))
    (by rw [E.pbComm, E.comp_assoc])
  let liftPF : E.Hom (E.pb B.dom (E.comp (q1 P F) (q2 P F)))
      (E.pb B.dom (E.comp (q1 P G) (q2 P G))) :=
    E.pbLift (E.pbFst B.dom (E.comp (q1 P F) (q2 P F)))
      (E.comp (E.pbSnd B.dom (E.comp (q1 P F) (q2 P F))) (q6 P φ))
      (by
        calc
          E.comp (E.pbFst B.dom _) B.dom
            = E.comp (E.pbSnd B.dom _) (E.comp (q1 P F) (q2 P F)) := E.pbComm _ _
          _ = E.comp (E.pbSnd B.dom _) (E.comp (E.pbFst P.s F.proj) P.t) :=
                congrArg (E.comp (E.pbSnd B.dom _)) (q20 P F)
          _ = E.comp (E.pbSnd B.dom _) (E.comp (E.comp (q6 P φ) (E.pbFst P.s G.proj)) P.t) := by
                simp only [q6, E.pbLift_fst]
          _ = E.comp (E.pbSnd B.dom _) (E.comp (q6 P φ) (E.comp (E.pbFst P.s G.proj) P.t)) :=
                congrArg (E.comp (E.pbSnd B.dom _)) (E.comp_assoc _ _ _)
          _ = E.comp (E.pbSnd B.dom _) (E.comp (q6 P φ) (E.comp (q1 P G) (q2 P G))) :=
                congrArg (E.comp (E.pbSnd B.dom _))
                  (congrArg (E.comp (q6 P φ)) (q20 P G).symm)
          _ = E.comp (E.comp (E.pbSnd B.dom _) (q6 P φ)) (E.comp (q1 P G) (q2 P G)) :=
                (E.comp_assoc _ _ _).symm)
  have h1 : E.comp πF
      (E.pbLift (E.pbFst B.dom (q2 P F))
        (E.comp (E.pbSnd B.dom (q2 P F)) (q17 P φ))
        (by rw [E.comp_assoc, q93, E.pbComm])) = E.comp liftPF πG := by
    apply E.pb_ext
    · simp only [πF, πG, liftPF, E.comp_assoc, E.pbLift_fst]
    · simp only [πF, πG, liftPF, E.comp_assoc, E.pbLift_snd]
      rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbSnd _ _), E.pbLift_snd, E.comp_assoc,
        q34, ← E.comp_assoc (E.pbLift _ _ _) (E.pbSnd _ _), E.pbLift_snd, E.comp_assoc]
  have h2 : E.comp (q3 P F) (q6 P φ) = E.comp liftPF (q3 P G) := by
    apply E.pb_ext
    · calc
        E.comp (E.comp (q3 P F) (q6 P φ)) (E.pbFst P.s G.proj)
          = E.comp (q3 P F) (E.comp (q6 P φ) (E.pbFst P.s G.proj)) := E.comp_assoc _ _ _
        _ = E.comp (q3 P F) (E.pbFst P.s F.proj) := by simp only [q6, E.pbLift_fst]
        _ = E.comp
              (E.pbLift (E.pbFst B.dom (E.comp (q1 P F) (q2 P F)))
                (E.comp (E.pbSnd B.dom (E.comp (q1 P F) (q2 P F))) (E.pbFst P.s F.proj))
                (by rw [E.comp_assoc, ← q20, E.pbComm])) P.lact := q40 P F
        _ = E.comp
              (E.comp liftPF
                (E.pbLift (E.pbFst B.dom (E.comp (q1 P G) (q2 P G)))
                  (E.comp (E.pbSnd B.dom (E.comp (q1 P G) (q2 P G))) (E.pbFst P.s G.proj))
                  (by rw [E.comp_assoc, ← q20, E.pbComm]))) P.lact := by
              congr 1
              apply E.pb_ext
              · simp only [liftPF, E.comp_assoc, E.pbLift_fst]
              · simp only [liftPF, E.comp_assoc, E.pbLift_snd]
                rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbSnd _ _), E.pbLift_snd, E.comp_assoc]
                simp only [q6, E.pbLift_fst]
        _ = E.comp liftPF
              (E.comp
                (E.pbLift (E.pbFst B.dom (E.comp (q1 P G) (q2 P G)))
                  (E.comp (E.pbSnd B.dom (E.comp (q1 P G) (q2 P G))) (E.pbFst P.s G.proj))
                  (by rw [E.comp_assoc, ← q20, E.pbComm])) P.lact) := E.comp_assoc _ _ _
        _ = E.comp liftPF (E.comp (q3 P G) (E.pbFst P.s G.proj)) := by rw [← q40]
        _ = E.comp (E.comp liftPF (q3 P G)) (E.pbFst P.s G.proj) := (E.comp_assoc _ _ _).symm
    · calc
        E.comp (E.comp (q3 P F) (q6 P φ)) (E.pbSnd P.s G.proj)
          = E.comp (q3 P F) (E.comp (q6 P φ) (E.pbSnd P.s G.proj)) := E.comp_assoc _ _ _
        _ = E.comp (q3 P F) (E.comp (E.pbSnd P.s F.proj) φ.hom) := by simp only [q6, E.pbLift_snd]
        _ = E.comp (E.comp (q3 P F) (E.pbSnd P.s F.proj)) φ.hom := (E.comp_assoc _ _ _).symm
        _ = E.comp (E.comp (E.pbSnd B.dom _) (E.pbSnd P.s F.proj)) φ.hom := by rw [q42]
        _ = E.comp (E.pbSnd B.dom _) (E.comp (E.pbSnd P.s F.proj) φ.hom) := E.comp_assoc _ _ _
        _ = E.comp (E.pbSnd B.dom _) (E.comp (q6 P φ) (E.pbSnd P.s G.proj)) := by
              simp only [q6, E.pbLift_snd]
        _ = E.comp (E.comp (E.pbSnd B.dom _) (q6 P φ)) (E.pbSnd P.s G.proj) := (E.comp_assoc _ _ _).symm
        _ = E.comp (E.comp liftPF (E.pbSnd B.dom _)) (E.pbSnd P.s G.proj) := by simp only [liftPF, E.pbLift_snd]
        _ = E.comp liftPF (E.comp (E.pbSnd B.dom _) (E.pbSnd P.s G.proj)) := E.comp_assoc _ _ _
        _ = E.comp liftPF (E.comp (q3 P G) (E.pbSnd P.s G.proj)) := by rw [← q42]
        _ = E.comp (E.comp liftPF (q3 P G)) (E.pbSnd P.s G.proj) := (E.comp_assoc _ _ _).symm
  calc
    E.comp πF (E.comp (q16 P F) (q17 P φ))
      = E.comp (E.comp πF (q16 P F)) (q17 P φ) := (E.comp_assoc _ _ _).symm
    _ = E.comp (E.comp (q3 P F) (q1 P F)) (q17 P φ) := by rw [q47]
    _ = E.comp (q3 P F) (E.comp (q1 P F) (q17 P φ)) := E.comp_assoc _ _ _
    _ = E.comp (q3 P F) (E.comp (q6 P φ) (q1 P G)) := by rw [q34]
    _ = E.comp (E.comp (q3 P F) (q6 P φ)) (q1 P G) := (E.comp_assoc _ _ _).symm
    _ = E.comp (E.comp liftPF (q3 P G)) (q1 P G) := by rw [h2]
    _ = E.comp liftPF (E.comp (q3 P G) (q1 P G)) := E.comp_assoc _ _ _
    _ = E.comp liftPF (E.comp πG (q16 P G)) := by rw [← q47]
    _ = E.comp (E.comp liftPF πG) (q16 P G) := (E.comp_assoc _ _ _).symm
    _ = E.comp (E.comp πF _) (q16 P G) := by rw [← h1]
    _ = E.comp πF (E.comp _ (q16 P G)) := E.comp_assoc _ _ _

private noncomputable def q49 {E : BaseCat.{u}} {A B : InternalCat E}
    (P : InternalProf E A B) {I : E.Obj} {F G : IndexedCopsh E A I}
    (φ : IndexedCopshHom F G) :
    IndexedCopshHom (q23 P I F) (q23 P I G) where
  toCopshHom :=
    { hom := q17 P φ.toCopshHom
      proj_comm := q93 P φ.toCopshHom
      act_comm := q141 P φ.toCopshHom }
  idx_comm := q140 P φ

private lemma q156 {E : BaseCat.{u}} {A B : InternalCat E}
    (P : InternalProf E A B) {I : E.Obj} (F : IndexedCopsh E A I) :
    q49 P (IndexedCopshHom.id F) = IndexedCopshHom.id (q23 P I F) := by
  apply q14
  apply E.coeq_ext
  show E.comp (q1 P F.copsh) (q17 P (IndexedCopshHom.id F).toCopshHom) =
    E.comp (q1 P F.copsh) (E.id (q44 P F.copsh))
  rw [q34, E.comp_id]
  have h : q6 P (IndexedCopshHom.id F).toCopshHom = E.id (q22 P F.copsh) := by
    apply E.pb_ext
    · simp only [q6, E.pbLift_fst, E.id_comp]
    · simp only [q6, IndexedCopshHom.id, E.pbLift_snd, E.comp_id, E.id_comp]
  rw [h, E.id_comp]

private lemma q81 {E : BaseCat.{u}} {A B : InternalCat E}
    (P : InternalProf E A B) {I : E.Obj} {F G H : IndexedCopsh E A I}
    (φ : IndexedCopshHom F G) (ψ : IndexedCopshHom G H) :
    q49 P (IndexedCopshHom.comp φ ψ) =
    IndexedCopshHom.comp (q49 P φ) (q49 P ψ) := by
  apply q14
  apply E.coeq_ext
  show E.comp (q1 P F.copsh) (q17 P (IndexedCopshHom.comp φ ψ).toCopshHom) =
    E.comp (q1 P F.copsh) (E.comp (q17 P φ.toCopshHom) (q17 P ψ.toCopshHom))
  rw [q34, ← E.comp_assoc, q34, E.comp_assoc, q34,
    ← E.comp_assoc]
  congr 1
  apply E.pb_ext
  · simp only [q6, E.comp_assoc, E.pbLift_fst]
  · simp only [q6, IndexedCopshHom.comp, E.comp_assoc, E.pbLift_snd]
    rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbSnd _ _), E.pbLift_snd, E.comp_assoc]

private noncomputable def q114 {E : BaseCat.{u}} {A B : InternalCat E}
    (P : InternalProf E A B) {I J : E.Obj} (u : E.Hom I J) (F : IndexedCopsh E A I) :
    IndexedCopshIso (q23 P J (indexedSigma u F)) (indexedSigma u (q23 P I F)) :=
  have hidx : q4 P (indexedSigma u F) = E.comp (q4 P F) u := by
    apply E.coeq_ext
    show E.comp (q1 P (indexedSigma u F).copsh) (q4 P (indexedSigma u F)) =
      E.comp (q1 P F.copsh) (E.comp (q4 P F) u)
    rw [q36]
    rw [← E.comp_assoc (q1 P F.copsh), q36, E.comp_assoc]
  { hom :=
      { toCopshHom := (IndexedCopshHom.id (q23 P I F)).toCopshHom
        idx_comm := by show E.comp (E.id _) (E.comp (q4 P F) u) = q4 P (indexedSigma u F); rw [E.id_comp, hidx] }
    inv :=
      { toCopshHom := (IndexedCopshHom.id (q23 P I F)).toCopshHom
        idx_comm := by show E.comp (E.id _) (q4 P (indexedSigma u F)) = E.comp (q4 P F) u; rw [E.id_comp, hidx] }
    hom_inv_id := E.comp_id _
    inv_hom_id := E.comp_id _ }

private def q12 {E : BaseCat.{u}} {A B : InternalCat E}
    (P : InternalProf E A B) {I J : E.Obj} (u : E.Hom I J) (G : IndexedCopsh E A J) :
    E.Hom (q22 P (indexedReindex u G).copsh) (E.pb u (q4 P G)) :=
  E.pbLift
    (E.comp (E.pbSnd P.s (indexedReindex u G).copsh.proj) (E.pbFst u G.idx))
    (E.comp
      (E.pbLift
        (E.pbFst P.s (indexedReindex u G).copsh.proj)
        (E.comp (E.pbSnd P.s (indexedReindex u G).copsh.proj) (E.pbSnd u G.idx))
        (by rw [E.comp_assoc, E.pbComm]))
      (q1 P G.copsh))
    (by
      let toPFG : E.Hom (q22 P (indexedReindex u G).copsh) (q22 P G.copsh) :=
        E.pbLift
          (E.pbFst P.s (indexedReindex u G).copsh.proj)
          (E.comp (E.pbSnd P.s (indexedReindex u G).copsh.proj) (E.pbSnd u G.idx))
          (by rw [E.comp_assoc, E.pbComm])
      calc
        E.comp (E.comp (E.pbSnd P.s (indexedReindex u G).copsh.proj) (E.pbFst u G.idx)) u
          = E.comp (E.pbSnd P.s (indexedReindex u G).copsh.proj) (E.comp (E.pbFst u G.idx) u) := E.comp_assoc _ _ _
        _ = E.comp (E.pbSnd P.s (indexedReindex u G).copsh.proj) (E.comp (E.pbSnd u G.idx) G.idx) :=
              congrArg (E.comp _) (E.pbComm u G.idx)
        _ = E.comp (E.comp (E.pbSnd P.s (indexedReindex u G).copsh.proj) (E.pbSnd u G.idx)) G.idx :=
              (E.comp_assoc _ _ _).symm
        _ = E.comp (E.comp toPFG (E.pbSnd P.s G.copsh.proj)) G.idx := by simp only [toPFG, E.pbLift_snd]
        _ = E.comp toPFG (E.comp (E.pbSnd P.s G.copsh.proj) G.idx) := E.comp_assoc _ _ _
        _ = E.comp toPFG (E.comp (q1 P G.copsh) (q4 P G)) := by
              rw [← q36]
        _ = E.comp (E.comp toPFG (q1 P G.copsh)) (q4 P G) :=
              (E.comp_assoc _ _ _).symm)

private lemma q122 {E : BaseCat.{u}} {A B : InternalCat E}
    (P : InternalProf E A B) {I J : E.Obj} (u : E.Hom I J) (G : IndexedCopsh E A J) :
    E.comp (q7 P (indexedReindex u G).copsh) (q12 P u G) =
    E.comp (q8 P (indexedReindex u G).copsh) (q12 P u G) := by
  let toPAFG : E.Hom (q32 P (indexedReindex u G).copsh) (q32 P G.copsh) :=
    E.pbLift
      (E.pbFst (E.comp (E.pbSnd P.s A.cod) A.dom) (indexedReindex u G).copsh.proj)
      (E.comp (E.pbSnd (E.comp (E.pbSnd P.s A.cod) A.dom) (indexedReindex u G).copsh.proj) (E.pbSnd u G.idx))
      (by rw [E.comp_assoc, E.pbComm])
  apply E.pb_ext
  · simp only [q12, E.comp_assoc, E.pbLift_fst]
    rw [← E.comp_assoc (q7 _ _) (E.pbSnd _ _), q55,
      ← E.comp_assoc (q8 _ _) (E.pbSnd _ _), q54, E.comp_assoc]
    show E.comp (E.pbSnd _ _) (E.pbFst u G.idx) =
      E.comp (E.pbLift _ _ _) (E.comp (indexedReindex u G).copsh.act (indexedReindex u G).idx)
    rw [(indexedReindex u G).idx_act, ← E.comp_assoc, E.pbLift_snd]
  · have hD0 : E.comp (q7 P (indexedReindex u G).copsh)
        (E.pbLift (E.pbFst P.s (indexedReindex u G).copsh.proj)
          (E.comp (E.pbSnd P.s (indexedReindex u G).copsh.proj) (E.pbSnd u G.idx))
          (by rw [E.comp_assoc, E.pbComm])) =
        E.comp toPAFG (q7 P G.copsh) := by
      let G' := (indexedReindex u G).copsh
      apply E.pb_ext
      · calc
          E.comp (E.comp (q7 P G') _) (E.pbFst P.s G.copsh.proj)
            = E.comp (q7 P G') (E.pbFst P.s G'.proj) := by rw [E.comp_assoc, E.pbLift_fst]
          _ = E.comp (E.pbFst _ G'.proj) P.ract := q63 P G'
          _ = E.comp (E.comp toPAFG (E.pbFst _ G.copsh.proj)) P.ract := by simp only [G', toPAFG, E.pbLift_fst]
          _ = E.comp toPAFG (E.comp (E.pbFst _ G.copsh.proj) P.ract) := E.comp_assoc _ _ _
          _ = E.comp toPAFG (E.comp (q7 P G.copsh) (E.pbFst P.s G.copsh.proj)) := by rw [← q63]
          _ = E.comp (E.comp toPAFG (q7 P G.copsh)) (E.pbFst P.s G.copsh.proj) := (E.comp_assoc _ _ _).symm
      · calc
          E.comp (E.comp (q7 P G') _) (E.pbSnd P.s G.copsh.proj)
            = E.comp (q7 P G') (E.comp (E.pbSnd P.s G'.proj) (E.pbSnd u G.idx)) := by
                rw [E.comp_assoc, E.pbLift_snd]
          _ = E.comp (E.comp (q7 P G') (E.pbSnd P.s G'.proj)) (E.pbSnd u G.idx) := (E.comp_assoc _ _ _).symm
          _ = E.comp (E.pbSnd _ G'.proj) (E.pbSnd u G.idx) := by rw [q55]
          _ = E.comp toPAFG (E.pbSnd _ G.copsh.proj) := by simp only [G', toPAFG, E.pbLift_snd]
          _ = E.comp toPAFG (E.comp (q7 P G.copsh) (E.pbSnd P.s G.copsh.proj)) := by rw [← q55]
          _ = E.comp (E.comp toPAFG (q7 P G.copsh)) (E.pbSnd P.s G.copsh.proj) := (E.comp_assoc _ _ _).symm
    have hD1 : E.comp (q8 P (indexedReindex u G).copsh)
        (E.pbLift (E.pbFst P.s (indexedReindex u G).copsh.proj)
          (E.comp (E.pbSnd P.s (indexedReindex u G).copsh.proj) (E.pbSnd u G.idx))
          (by rw [E.comp_assoc, E.pbComm])) =
        E.comp toPAFG (q8 P G.copsh) := by
      let G' := (indexedReindex u G).copsh
      let toAG' : E.Hom (q32 P G') (E.pb A.dom G'.proj) :=
        E.pbLift
          (E.comp (E.pbFst (E.comp (E.pbSnd P.s A.cod) A.dom) G'.proj) (E.pbSnd P.s A.cod))
          (E.pbSnd (E.comp (E.pbSnd P.s A.cod) A.dom) G'.proj)
          (by rw [E.comp_assoc, E.pbComm])
      let toAG : E.Hom (q32 P G.copsh) (E.pb A.dom G.copsh.proj) :=
        E.pbLift
          (E.comp (E.pbFst (E.comp (E.pbSnd P.s A.cod) A.dom) G.copsh.proj) (E.pbSnd P.s A.cod))
          (E.pbSnd (E.comp (E.pbSnd P.s A.cod) A.dom) G.copsh.proj)
          (by rw [E.comp_assoc, E.pbComm])
      let actProj : E.Hom (E.pb A.dom G'.proj) (E.pb A.dom G.copsh.proj) :=
        E.pbLift (E.pbFst A.dom G'.proj) (E.comp (E.pbSnd A.dom G'.proj) (E.pbSnd u G.idx))
          (by rw [E.comp_assoc, E.pbComm])
      apply E.pb_ext
      · calc
          E.comp (E.comp (q8 P G') _) (E.pbFst P.s G.copsh.proj)
            = E.comp (q8 P G') (E.pbFst P.s G'.proj) := by rw [E.comp_assoc, E.pbLift_fst]
          _ = E.comp (E.pbFst _ G'.proj) (E.pbFst P.s A.cod) := q65 P G'
          _ = E.comp (E.comp toPAFG (E.pbFst _ G.copsh.proj)) (E.pbFst P.s A.cod) := by simp only [G', toPAFG, E.pbLift_fst]
          _ = E.comp toPAFG (E.comp (E.pbFst _ G.copsh.proj) (E.pbFst P.s A.cod)) := E.comp_assoc _ _ _
          _ = E.comp toPAFG (E.comp (q8 P G.copsh) (E.pbFst P.s G.copsh.proj)) := by rw [← q65]
          _ = E.comp (E.comp toPAFG (q8 P G.copsh)) (E.pbFst P.s G.copsh.proj) := (E.comp_assoc _ _ _).symm
      · calc
          E.comp (E.comp (q8 P G') _) (E.pbSnd P.s G.copsh.proj)
            = E.comp (q8 P G') (E.comp _ (E.pbSnd P.s G.copsh.proj)) :=
                E.comp_assoc _ _ _
          _ = E.comp (q8 P G')
                (E.comp (E.pbSnd P.s G'.proj) (E.pbSnd u G.idx)) := by rw [E.pbLift_snd]
          _ = E.comp (E.comp (q8 P G')
                (E.pbSnd P.s G'.proj)) (E.pbSnd u G.idx) := (E.comp_assoc _ _ _).symm
          _ = E.comp (E.comp toAG' G'.act) (E.pbSnd u G.idx) := by rw [q54]
          _ = E.comp toAG' (E.comp G'.act (E.pbSnd u G.idx)) := E.comp_assoc _ _ _
          _ = E.comp toAG' (E.comp actProj G.copsh.act) := by
                show E.comp toAG' (E.comp (E.pbLift _ (E.comp actProj G.copsh.act) _) (E.pbSnd u G.idx)) = _
                rw [E.pbLift_snd]
          _ = E.comp (E.comp toAG' actProj) G.copsh.act := (E.comp_assoc _ _ _).symm
          _ = E.comp (E.comp toPAFG toAG) G.copsh.act := by
                congr 1
                apply E.pb_ext
                · simp only [toAG', toAG, actProj, toPAFG, E.comp_assoc, E.pbLift_fst]
                  rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbFst _ _), E.pbLift_fst]
                · simp only [toAG', toAG, actProj, toPAFG, E.comp_assoc, E.pbLift_snd]
                  rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbSnd _ _), E.pbLift_snd]
          _ = E.comp toPAFG (E.comp toAG G.copsh.act) := E.comp_assoc _ _ _
          _ = E.comp toPAFG (E.comp (q8 P G.copsh) (E.pbSnd P.s G.copsh.proj)) := by
                rw [← q54]
          _ = E.comp (E.comp toPAFG (q8 P G.copsh)) (E.pbSnd P.s G.copsh.proj) :=
                (E.comp_assoc _ _ _).symm
    simp only [q12, E.comp_assoc, E.pbLift_snd]
    rw [← E.comp_assoc (q7 _ _) (E.pbLift _ _ _), hD0, E.comp_assoc, E.coeqComm,
      ← E.comp_assoc, ← hD1, E.comp_assoc]

private def q10 {E : BaseCat.{u}} {A B : InternalCat E}
    (P : InternalProf E A B) {I J : E.Obj} (u : E.Hom I J) (G : IndexedCopsh E A J) :
    E.Hom (q44 P (indexedReindex u G).copsh) (E.pb u (q4 P G)) :=
  E.coeqDesc (q12 P u G) (q122 P u G)

private lemma q30 {E : BaseCat.{u}} {A B : InternalCat E}
    (P : InternalProf E A B) {I J : E.Obj} (u : E.Hom I J) (G : IndexedCopsh E A J) :
    E.comp (q1 P (indexedReindex u G).copsh) (q10 P u G) =
    q12 P u G :=
  E.coeqPi_desc _ _

private def q13 {E : BaseCat.{u}} {A B : InternalCat E}
    (P : InternalProf E A B) {I J : E.Obj} (u : E.Hom I J) (G : IndexedCopsh E A J) :
    E.Hom (E.pb u (E.comp (q1 P G.copsh) (q4 P G)))
      (q22 P (indexedReindex u G).copsh) :=
  E.pbLift
    (E.comp (E.pbSnd u (E.comp (q1 P G.copsh) (q4 P G))) (E.pbFst P.s G.copsh.proj))
    (E.pbLift
      (E.pbFst u (E.comp (q1 P G.copsh) (q4 P G)))
      (E.comp (E.pbSnd u (E.comp (q1 P G.copsh) (q4 P G))) (E.pbSnd P.s G.copsh.proj))
      (by
        calc
          E.comp (E.pbFst u _) u
            = E.comp (E.pbSnd u _) (E.comp (q1 P G.copsh) (q4 P G)) := E.pbComm _ _
          _ = E.comp (E.pbSnd u _) (E.comp (E.pbSnd P.s G.copsh.proj) G.idx) :=
                congrArg (E.comp (E.pbSnd u _)) (q36 P G)
          _ = E.comp (E.comp (E.pbSnd u _) (E.pbSnd P.s G.copsh.proj)) G.idx := (E.comp_assoc _ _ _).symm))
    (by
      show E.comp (E.comp (E.pbSnd u _) (E.pbFst P.s G.copsh.proj)) P.s =
        E.comp (E.pbLift _ _ _) (E.comp (E.pbSnd u G.idx) G.copsh.proj)
      rw [← E.comp_assoc, E.pbLift_snd, E.comp_assoc, E.comp_assoc, E.pbComm])

private lemma q97 {E : BaseCat.{u}} {A B : InternalCat E}
    (P : InternalProf E A B) {I J : E.Obj} (u : E.Hom I J) (G : IndexedCopsh E A J) :
    E.comp
      (E.pbLift
        (E.pbFst u (E.comp (q7 P G.copsh) (E.comp (q1 P G.copsh) (q4 P G))))
        (E.comp (E.pbSnd u (E.comp (q7 P G.copsh) (E.comp (q1 P G.copsh) (q4 P G))))
          (q7 P G.copsh))
        (by rw [E.pbComm, E.comp_assoc]))
      (E.comp (q13 P u G) (q1 P (indexedReindex u G).copsh)) =
    E.comp
      (E.pbLift
        (E.pbFst u (E.comp (q7 P G.copsh) (E.comp (q1 P G.copsh) (q4 P G))))
        (E.comp (E.pbSnd u (E.comp (q7 P G.copsh) (E.comp (q1 P G.copsh) (q4 P G))))
          (q8 P G.copsh))
        (by rw [E.pbComm, E.comp_assoc, ← E.comp_assoc (q7 P G.copsh) (q1 P G.copsh),
          E.coeqComm, E.comp_assoc]))
      (E.comp (q13 P u G) (q1 P (indexedReindex u G).copsh)) := by
  let W := E.pb u (E.comp (q7 P G.copsh) (E.comp (q1 P G.copsh) (q4 P G)))
  let wFst : E.Hom W I := E.pbFst u _
  let wSnd : E.Hom W (q32 P G.copsh) := E.pbSnd u _
  let mid : E.Hom W (q32 P (indexedReindex u G).copsh) :=
    E.pbLift
      (E.comp wSnd (E.pbFst (E.comp (E.pbSnd P.s A.cod) A.dom) G.copsh.proj))
      (E.pbLift wFst (E.comp wSnd (E.pbSnd (E.comp (E.pbSnd P.s A.cod) A.dom) G.copsh.proj))
        (by
          have h1 : E.comp (q7 P G.copsh) (E.comp (q1 P G.copsh) (q4 P G)) =
              E.comp (E.pbSnd (E.comp (E.pbSnd P.s A.cod) A.dom) G.copsh.proj) G.idx := by
            rw [q36, ← E.comp_assoc, q55]
          calc
            E.comp wFst u = E.comp wSnd (E.comp (q7 P G.copsh) (E.comp (q1 P G.copsh) (q4 P G))) :=
              E.pbComm _ _
            _ = E.comp wSnd (E.comp (E.pbSnd _ G.copsh.proj) G.idx) := by rw [h1]
            _ = E.comp (E.comp wSnd (E.pbSnd _ G.copsh.proj)) G.idx := (E.comp_assoc _ _ _).symm))
      (by
        show E.comp (E.comp wSnd (E.pbFst _ G.copsh.proj)) (E.comp (E.pbSnd P.s A.cod) A.dom) =
          E.comp (E.pbLift _ _ _) (E.comp (E.pbSnd u G.idx) G.copsh.proj)
        rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbSnd u G.idx), E.pbLift_snd, E.comp_assoc, E.comp_assoc, E.pbComm])
  let G' := (indexedReindex u G).copsh
  let wD0 : E.Hom W (E.pb u (E.comp (q1 P G.copsh) (q4 P G))) :=
    E.pbLift wFst (E.comp wSnd (q7 P G.copsh)) (by rw [E.pbComm, E.comp_assoc])
  have hL : E.comp wD0 (q13 P u G) = E.comp mid (q7 P G') := by
    apply E.pb_ext
    · calc
        E.comp (E.comp wD0 (q13 P u G)) (E.pbFst P.s G'.proj)
          = E.comp wD0 (E.comp (q13 P u G) (E.pbFst P.s G'.proj)) := E.comp_assoc _ _ _
        _ = E.comp wD0 (E.comp (E.pbSnd u _) (E.pbFst P.s G.copsh.proj)) := by
              simp only [G', q13, E.pbLift_fst]
        _ = E.comp (E.comp wD0 (E.pbSnd u _)) (E.pbFst P.s G.copsh.proj) := (E.comp_assoc _ _ _).symm
        _ = E.comp (E.comp wSnd (q7 P G.copsh)) (E.pbFst P.s G.copsh.proj) := by
              simp only [wD0, E.pbLift_snd]
        _ = E.comp wSnd (E.comp (q7 P G.copsh) (E.pbFst P.s G.copsh.proj)) := E.comp_assoc _ _ _
        _ = E.comp wSnd (E.comp (E.pbFst _ G.copsh.proj) P.ract) := by rw [q63]
        _ = E.comp (E.comp wSnd (E.pbFst _ G.copsh.proj)) P.ract := (E.comp_assoc _ _ _).symm
        _ = E.comp (E.comp mid (E.pbFst _ G'.proj)) P.ract := by simp only [G', mid, E.pbLift_fst]
        _ = E.comp mid (E.comp (E.pbFst _ G'.proj) P.ract) := E.comp_assoc _ _ _
        _ = E.comp mid (E.comp (q7 P G') (E.pbFst P.s G'.proj)) := by rw [← q63]
        _ = E.comp (E.comp mid (q7 P G')) (E.pbFst P.s G'.proj) := (E.comp_assoc _ _ _).symm
    · apply E.pb_ext
      · calc
          E.comp (E.comp (E.comp wD0 (q13 P u G)) (E.pbSnd P.s G'.proj)) (E.pbFst u G.idx)
            = E.comp wD0 (E.comp (E.comp (q13 P u G) (E.pbSnd P.s G'.proj)) (E.pbFst u G.idx)) := by
                simp only [E.comp_assoc]
          _ = E.comp wD0 (E.pbFst u _) := by
                simp only [G', q13, E.pbLift_snd, E.pbLift_fst]
          _ = wFst := E.pbLift_fst _ _ _
          _ = E.comp (E.comp mid (E.pbSnd _ G'.proj)) (E.pbFst u G.idx) := by
                simp only [G', mid, E.pbLift_snd, E.pbLift_fst]
          _ = E.comp (E.comp mid (E.comp (q7 P G') (E.pbSnd P.s G'.proj))) (E.pbFst u G.idx) := by
                rw [q55]
          _ = E.comp (E.comp (E.comp mid (q7 P G')) (E.pbSnd P.s G'.proj)) (E.pbFst u G.idx) := by
                simp only [E.comp_assoc]
      · calc
          E.comp (E.comp (E.comp wD0 (q13 P u G)) (E.pbSnd P.s G'.proj)) (E.pbSnd u G.idx)
            = E.comp wD0 (E.comp (E.comp (q13 P u G) (E.pbSnd P.s G'.proj)) (E.pbSnd u G.idx)) := by
                simp only [E.comp_assoc]
          _ = E.comp wD0 (E.comp (E.pbSnd u _) (E.pbSnd P.s G.copsh.proj)) := by
                simp only [G', q13, E.pbLift_snd]
          _ = E.comp (E.comp wD0 (E.pbSnd u _)) (E.pbSnd P.s G.copsh.proj) := (E.comp_assoc _ _ _).symm
          _ = E.comp (E.comp wSnd (q7 P G.copsh)) (E.pbSnd P.s G.copsh.proj) := by
                simp only [wD0, E.pbLift_snd]
          _ = E.comp wSnd (E.comp (q7 P G.copsh) (E.pbSnd P.s G.copsh.proj)) := E.comp_assoc _ _ _
          _ = E.comp wSnd (E.pbSnd _ G.copsh.proj) := by rw [q55]
          _ = E.comp (E.comp mid (E.pbSnd _ G'.proj)) (E.pbSnd u G.idx) := by
                simp only [G', mid, E.pbLift_snd]
          _ = E.comp (E.comp mid (E.comp (q7 P G') (E.pbSnd P.s G'.proj))) (E.pbSnd u G.idx) := by
                rw [q55]
          _ = E.comp (E.comp (E.comp mid (q7 P G')) (E.pbSnd P.s G'.proj)) (E.pbSnd u G.idx) := by
                simp only [E.comp_assoc]
  let wD1 : E.Hom W (E.pb u (E.comp (q1 P G.copsh) (q4 P G))) :=
    E.pbLift wFst (E.comp wSnd (q8 P G.copsh))
      (by
        calc
          E.comp wFst u
            = E.comp wSnd (E.comp (q7 P G.copsh) (E.comp (q1 P G.copsh) (q4 P G))) :=
              E.pbComm _ _
          _ = E.comp wSnd (E.comp (E.comp (q7 P G.copsh) (q1 P G.copsh)) (q4 P G)) :=
              congrArg (E.comp wSnd) (E.comp_assoc _ _ _).symm
          _ = E.comp wSnd (E.comp (E.comp (q8 P G.copsh) (q1 P G.copsh)) (q4 P G)) :=
              congrArg (E.comp wSnd) (congrArg (fun m => E.comp m (q4 P G)) (E.coeqComm _ _))
          _ = E.comp wSnd (E.comp (q8 P G.copsh) (E.comp (q1 P G.copsh) (q4 P G))) :=
              congrArg (E.comp wSnd) (E.comp_assoc _ _ _)
          _ = E.comp (E.comp wSnd (q8 P G.copsh)) (E.comp (q1 P G.copsh) (q4 P G)) :=
              (E.comp_assoc _ _ _).symm)
  have hR : E.comp wD1 (q13 P u G) = E.comp mid (q8 P G') := by
    apply E.pb_ext
    · calc
        E.comp (E.comp wD1 (q13 P u G)) (E.pbFst P.s G'.proj)
          = E.comp wD1 (E.comp (q13 P u G) (E.pbFst P.s G'.proj)) := E.comp_assoc _ _ _
        _ = E.comp wD1 (E.comp (E.pbSnd u _) (E.pbFst P.s G.copsh.proj)) := by
              simp only [G', q13, E.pbLift_fst]
        _ = E.comp (E.comp wD1 (E.pbSnd u _)) (E.pbFst P.s G.copsh.proj) := (E.comp_assoc _ _ _).symm
        _ = E.comp (E.comp wSnd (q8 P G.copsh)) (E.pbFst P.s G.copsh.proj) := by
              simp only [wD1, E.pbLift_snd]
        _ = E.comp wSnd (E.comp (q8 P G.copsh) (E.pbFst P.s G.copsh.proj)) := E.comp_assoc _ _ _
        _ = E.comp wSnd (E.comp (E.pbFst _ G.copsh.proj) (E.pbFst P.s A.cod)) := by rw [q65]
        _ = E.comp (E.comp wSnd (E.pbFst _ G.copsh.proj)) (E.pbFst P.s A.cod) := (E.comp_assoc _ _ _).symm
        _ = E.comp (E.comp mid (E.pbFst _ G'.proj)) (E.pbFst P.s A.cod) := by simp only [G', mid, E.pbLift_fst]
        _ = E.comp mid (E.comp (E.pbFst _ G'.proj) (E.pbFst P.s A.cod)) := E.comp_assoc _ _ _
        _ = E.comp mid (E.comp (q8 P G') (E.pbFst P.s G'.proj)) := by rw [← q65]
        _ = E.comp (E.comp mid (q8 P G')) (E.pbFst P.s G'.proj) := (E.comp_assoc _ _ _).symm
    · let toAG' : E.Hom (q32 P G') (E.pb A.dom G'.proj) :=
        E.pbLift
          (E.comp (E.pbFst (E.comp (E.pbSnd P.s A.cod) A.dom) G'.proj) (E.pbSnd P.s A.cod))
          (E.pbSnd (E.comp (E.pbSnd P.s A.cod) A.dom) G'.proj)
          (by rw [E.comp_assoc, E.pbComm])
      let toAG : E.Hom (q32 P G.copsh) (E.pb A.dom G.copsh.proj) :=
        E.pbLift
          (E.comp (E.pbFst (E.comp (E.pbSnd P.s A.cod) A.dom) G.copsh.proj) (E.pbSnd P.s A.cod))
          (E.pbSnd (E.comp (E.pbSnd P.s A.cod) A.dom) G.copsh.proj)
          (by rw [E.comp_assoc, E.pbComm])
      let actProj : E.Hom (E.pb A.dom G'.proj) (E.pb A.dom G.copsh.proj) :=
        E.pbLift (E.pbFst A.dom G'.proj) (E.comp (E.pbSnd A.dom G'.proj) (E.pbSnd u G.idx))
          (by rw [E.comp_assoc, E.pbComm])
      apply E.pb_ext
      · calc
          E.comp (E.comp (E.comp wD1 (q13 P u G)) (E.pbSnd P.s G'.proj)) (E.pbFst u G.idx)
            = E.comp wD1 (E.comp (E.comp (q13 P u G) (E.pbSnd P.s G'.proj)) (E.pbFst u G.idx)) := by
                simp only [E.comp_assoc]
          _ = E.comp wD1 (E.pbFst u _) := by
                simp only [G', q13, E.pbLift_snd, E.pbLift_fst]
          _ = wFst := E.pbLift_fst _ _ _
          _ = E.comp (E.comp mid (E.pbSnd _ G'.proj)) (E.pbFst u G.idx) := by
                simp only [G', mid, E.pbLift_snd, E.pbLift_fst]
          _ = E.comp mid (E.comp (E.pbSnd _ G'.proj) (E.pbFst u G.idx)) := E.comp_assoc _ _ _
          _ = E.comp mid (E.comp (E.comp toAG' (E.pbSnd A.dom G'.proj)) (E.pbFst u G.idx)) := by
                simp only [toAG', E.pbLift_snd]
          _ = E.comp mid (E.comp toAG' (E.comp (E.pbSnd A.dom G'.proj) (E.pbFst u G.idx))) :=
                congrArg (E.comp mid) (E.comp_assoc _ _ _)
          _ = E.comp mid (E.comp toAG' (E.comp G'.act (E.pbFst u G.idx))) := by
                show _ = E.comp mid (E.comp toAG' (E.comp (E.pbLift (E.comp (E.pbSnd A.dom G'.proj) (E.pbFst u G.idx)) _ _) (E.pbFst u G.idx)))
                rw [E.pbLift_fst]
          _ = E.comp mid (E.comp (E.comp toAG' G'.act) (E.pbFst u G.idx)) :=
                congrArg (E.comp mid) (E.comp_assoc _ _ _).symm
          _ = E.comp mid (E.comp (E.comp (q8 P G') (E.pbSnd P.s G'.proj)) (E.pbFst u G.idx)) := by
                rw [← q54]
          _ = E.comp (E.comp (E.comp mid (q8 P G')) (E.pbSnd P.s G'.proj)) (E.pbFst u G.idx) := by
                simp only [E.comp_assoc]
      · calc
          E.comp (E.comp (E.comp wD1 (q13 P u G)) (E.pbSnd P.s G'.proj)) (E.pbSnd u G.idx)
            = E.comp wD1 (E.comp (E.comp (q13 P u G) (E.pbSnd P.s G'.proj)) (E.pbSnd u G.idx)) := by
                simp only [E.comp_assoc]
          _ = E.comp wD1 (E.comp (E.pbSnd u _) (E.pbSnd P.s G.copsh.proj)) := by
                simp only [G', q13, E.pbLift_snd]
          _ = E.comp (E.comp wD1 (E.pbSnd u _)) (E.pbSnd P.s G.copsh.proj) := (E.comp_assoc _ _ _).symm
          _ = E.comp (E.comp wSnd (q8 P G.copsh)) (E.pbSnd P.s G.copsh.proj) := by rw [E.pbLift_snd]
          _ = E.comp wSnd (E.comp (q8 P G.copsh) (E.pbSnd P.s G.copsh.proj)) := E.comp_assoc _ _ _
          _ = E.comp wSnd (E.comp toAG G.copsh.act) := by rw [q54]
          _ = E.comp (E.comp wSnd toAG) G.copsh.act := (E.comp_assoc _ _ _).symm
          _ = E.comp (E.comp mid (E.comp toAG' actProj)) G.copsh.act := by
                congr 1
                apply E.pb_ext
                · simp only [G', mid, toAG, toAG', actProj, E.comp_assoc, E.pbLift_fst]
                  rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbFst _ _), E.pbLift_fst]
                  exact (E.comp_assoc _ _ _).symm
                · calc
                    E.comp (E.comp wSnd toAG) (E.pbSnd A.dom G.copsh.proj)
                      = E.comp wSnd (E.pbSnd _ G.copsh.proj) := by simp only [toAG, E.comp_assoc, E.pbLift_snd]
                    _ = E.comp (E.comp mid (E.pbSnd _ G'.proj)) (E.pbSnd u G.idx) := by simp only [G', mid, E.pbLift_snd]
                    _ = E.comp (E.comp mid (E.comp toAG' (E.pbSnd A.dom G'.proj))) (E.pbSnd u G.idx) := by
                          simp only [toAG', E.pbLift_snd]
                    _ = E.comp (E.comp mid toAG') (E.comp (E.pbSnd A.dom G'.proj) (E.pbSnd u G.idx)) := by
                          simp only [E.comp_assoc]
                    _ = E.comp (E.comp mid (E.comp toAG' actProj)) (E.pbSnd A.dom G.copsh.proj) := by
                          simp only [actProj, E.comp_assoc, E.pbLift_snd]
          _ = E.comp mid (E.comp toAG' (E.comp actProj G.copsh.act)) := by simp only [E.comp_assoc]
          _ = E.comp mid (E.comp toAG' (E.comp G'.act (E.pbSnd u G.idx))) := by
                show _ = E.comp mid (E.comp toAG' (E.comp (E.pbLift _ (E.comp actProj G.copsh.act) _) (E.pbSnd u G.idx)))
                rw [E.pbLift_snd]
          _ = E.comp mid (E.comp (E.comp toAG' G'.act) (E.pbSnd u G.idx)) :=
                congrArg (E.comp mid) (E.comp_assoc _ _ _).symm
          _ = E.comp mid (E.comp (E.comp (q8 P G') (E.pbSnd P.s G'.proj)) (E.pbSnd u G.idx)) := by
                rw [← q54]
          _ = E.comp (E.comp (E.comp mid (q8 P G')) (E.pbSnd P.s G'.proj)) (E.pbSnd u G.idx) := by
                simp only [E.comp_assoc]
  calc
    E.comp _ (E.comp (q13 P u G) (q1 P (indexedReindex u G).copsh))
      = E.comp (E.comp _ (q13 P u G)) (q1 P (indexedReindex u G).copsh) :=
          (E.comp_assoc _ _ _).symm
    _ = E.comp (E.comp mid (q7 P (indexedReindex u G).copsh)) (q1 P (indexedReindex u G).copsh) := by
          rw [hL]
    _ = E.comp mid (E.comp (q7 P (indexedReindex u G).copsh) (q1 P (indexedReindex u G).copsh)) :=
          E.comp_assoc _ _ _
    _ = E.comp mid (E.comp (q8 P (indexedReindex u G).copsh) (q1 P (indexedReindex u G).copsh)) := by
          rw [E.coeqComm]
    _ = E.comp (E.comp mid (q8 P (indexedReindex u G).copsh)) (q1 P (indexedReindex u G).copsh) :=
          (E.comp_assoc _ _ _).symm
    _ = E.comp (E.comp _ (q13 P u G)) (q1 P (indexedReindex u G).copsh) := by
          rw [← hR]
    _ = E.comp _ (E.comp (q13 P u G) (q1 P (indexedReindex u G).copsh)) :=
          E.comp_assoc _ _ _

private noncomputable def q28 {E : BaseCat.{u}} {A B : InternalCat E}
    (P : InternalProf E A B) {I J : E.Obj} (u : E.Hom I J) (G : IndexedCopsh E A J) :
    E.Hom (E.pb u (q4 P G)) (q44 P (indexedReindex u G).copsh) :=
  ((q58 (q57 E (q7 P G.copsh) (q8 P G.copsh)) (q4 P G) u).2
    (q44 P (indexedReindex u G).copsh)
    (E.comp (q13 P u G) (q1 P (indexedReindex u G).copsh))
    (q97 P u G)).choose

private lemma q96 {E : BaseCat.{u}} {A B : InternalCat E}
    (P : InternalProf E A B) {I J : E.Obj} (u : E.Hom I J) (G : IndexedCopsh E A J) :
    E.comp
      (E.pbLift
        (E.pbFst u (E.comp (q1 P G.copsh) (q4 P G)))
        (E.comp (E.pbSnd u (E.comp (q1 P G.copsh) (q4 P G))) (q1 P G.copsh))
        (by rw [E.pbComm, E.comp_assoc]))
      (q28 P u G) =
    E.comp (q13 P u G) (q1 P (indexedReindex u G).copsh) :=
  ((q58 (q57 E (q7 P G.copsh) (q8 P G.copsh)) (q4 P G) u).2
    (q44 P (indexedReindex u G).copsh)
    (E.comp (q13 P u G) (q1 P (indexedReindex u G).copsh))
    (q97 P u G)).choose_spec.1

private lemma q85 {E : BaseCat.{u}} {A B : InternalCat E}
    (P : InternalProf E A B) {I J : E.Obj} (u : E.Hom I J) (G : IndexedCopsh E A J) :
    E.comp (q10 P u G) (q28 P u G) =
    E.id (q44 P (indexedReindex u G).copsh) := by
  apply E.coeq_ext
  let toUp : E.Hom (q22 P (indexedReindex u G).copsh)
      (E.pb u (E.comp (q1 P G.copsh) (q4 P G))) :=
    E.pbLift
      (E.comp (E.pbSnd P.s (indexedReindex u G).copsh.proj) (E.pbFst u G.idx))
      (E.pbLift
        (E.pbFst P.s (indexedReindex u G).copsh.proj)
        (E.comp (E.pbSnd P.s (indexedReindex u G).copsh.proj) (E.pbSnd u G.idx))
        (by rw [E.comp_assoc, E.pbComm]))
      (by
        let toPFG : E.Hom (q22 P (indexedReindex u G).copsh) (q22 P G.copsh) :=
          E.pbLift
            (E.pbFst P.s (indexedReindex u G).copsh.proj)
            (E.comp (E.pbSnd P.s (indexedReindex u G).copsh.proj) (E.pbSnd u G.idx))
            (by rw [E.comp_assoc, E.pbComm])
        calc
          E.comp (E.comp (E.pbSnd P.s (indexedReindex u G).copsh.proj) (E.pbFst u G.idx)) u
            = E.comp (E.pbSnd P.s (indexedReindex u G).copsh.proj) (E.comp (E.pbFst u G.idx) u) := E.comp_assoc _ _ _
          _ = E.comp (E.pbSnd P.s (indexedReindex u G).copsh.proj) (E.comp (E.pbSnd u G.idx) G.idx) :=
                congrArg (E.comp _) (E.pbComm u G.idx)
          _ = E.comp (E.comp (E.pbSnd P.s (indexedReindex u G).copsh.proj) (E.pbSnd u G.idx)) G.idx :=
                (E.comp_assoc _ _ _).symm
          _ = E.comp (E.comp toPFG (E.pbSnd P.s G.copsh.proj)) G.idx := by simp only [toPFG, E.pbLift_snd]
          _ = E.comp toPFG (E.comp (E.pbSnd P.s G.copsh.proj) G.idx) := E.comp_assoc _ _ _
          _ = E.comp toPFG (E.comp (q1 P G.copsh) (q4 P G)) := by
                rw [← q36])
  have h1 : q12 P u G =
      E.comp toUp
        (E.pbLift (E.pbFst u (E.comp (q1 P G.copsh) (q4 P G)))
          (E.comp (E.pbSnd u (E.comp (q1 P G.copsh) (q4 P G))) (q1 P G.copsh))
          (by rw [E.pbComm, E.comp_assoc])) := by
    apply E.pb_ext
    · simp only [q12, toUp, E.comp_assoc, E.pbLift_fst]
    · simp only [q12, toUp, E.comp_assoc, E.pbLift_snd]
      rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbSnd _ _), E.pbLift_snd]
  have h2 : E.comp toUp (q13 P u G) = E.id (q22 P (indexedReindex u G).copsh) := by
    apply E.pb_ext
    · simp only [toUp, q13, E.comp_assoc, E.pbLift_fst, E.id_comp]
      rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbSnd _ _), E.pbLift_snd, E.pbLift_fst]
    · apply E.pb_ext
      · simp only [toUp, q13, E.comp_assoc, E.pbLift_snd, E.pbLift_fst, E.id_comp]
      · simp only [toUp, q13, E.comp_assoc, E.pbLift_snd, E.id_comp]
        rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbSnd _ _), E.pbLift_snd, E.pbLift_snd]
  calc
    E.comp (q1 P (indexedReindex u G).copsh)
        (E.comp (q10 P u G) (q28 P u G))
      = E.comp (E.comp (q1 P (indexedReindex u G).copsh) (q10 P u G))
          (q28 P u G) := (E.comp_assoc _ _ _).symm
    _ = E.comp (q12 P u G) (q28 P u G) := by rw [q30]
    _ = E.comp (E.comp toUp _) (q28 P u G) := by rw [h1]
    _ = E.comp toUp (E.comp _ (q28 P u G)) := E.comp_assoc _ _ _
    _ = E.comp toUp (E.comp (q13 P u G) (q1 P (indexedReindex u G).copsh)) := by
          rw [q96]
    _ = E.comp (E.comp toUp (q13 P u G)) (q1 P (indexedReindex u G).copsh) :=
          (E.comp_assoc _ _ _).symm
    _ = E.comp (E.id _) (q1 P (indexedReindex u G).copsh) := by rw [h2]
    _ = q1 P (indexedReindex u G).copsh := E.id_comp _
    _ = E.comp (q1 P (indexedReindex u G).copsh) (E.id _) := (E.comp_id _).symm

private lemma q68 {E : BaseCat.{u}} {A B : InternalCat E}
    (P : InternalProf E A B) {I J : E.Obj} (u : E.Hom I J) (G : IndexedCopsh E A J) :
    E.comp (q28 P u G) (q10 P u G) =
    E.id (E.pb u (q4 P G)) := by
  have hpb := q58 (q57 E (q7 P G.copsh) (q8 P G.copsh)) (q4 P G) u
  apply q60 hpb
  have h1 : E.comp (q13 P u G) (q12 P u G) =
      E.pbLift
        (E.pbFst u (E.comp (q1 P G.copsh) (q4 P G)))
        (E.comp (E.pbSnd u (E.comp (q1 P G.copsh) (q4 P G))) (q1 P G.copsh))
        (by rw [E.pbComm, E.comp_assoc]) := by
    apply E.pb_ext
    · simp only [q13, q12, E.comp_assoc, E.pbLift_fst]
      rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbSnd _ _), E.pbLift_snd, E.pbLift_fst]
    · simp only [q13, q12, E.comp_assoc, E.pbLift_snd]
      rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbLift _ _ _)]
      congr 1
      apply E.pb_ext
      · simp only [E.comp_assoc, E.pbLift_fst]
      · simp only [E.comp_assoc, E.pbLift_snd]
        rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbSnd _ _), E.pbLift_snd, E.pbLift_snd]
  calc
    E.comp _ (E.comp (q28 P u G) (q10 P u G))
      = E.comp (E.comp _ (q28 P u G)) (q10 P u G) := (E.comp_assoc _ _ _).symm
    _ = E.comp (E.comp (q13 P u G) (q1 P (indexedReindex u G).copsh))
          (q10 P u G) := by rw [q96]
    _ = E.comp (q13 P u G)
          (E.comp (q1 P (indexedReindex u G).copsh) (q10 P u G)) := E.comp_assoc _ _ _
    _ = E.comp (q13 P u G) (q12 P u G) := by rw [q30]
    _ = E.pbLift _ _ _ := h1
    _ = E.comp _ (E.id _) := (E.comp_id _).symm

private noncomputable abbrev q50 {E : BaseCat.{u}} {A B : InternalCat E}
    (P : InternalProf E A B) {I J : E.Obj} (u : E.Hom I J) (G : IndexedCopsh E A J) :
    IndexedCopshIso (q23 P I (indexedReindex u G)) (indexedReindex u (q23 P J G)) :=
  have hproj : E.comp (q10 P u G) (indexedReindex u (q23 P J G)).copsh.proj =
      q2 P (indexedReindex u G).copsh := by
    apply E.coeq_ext
    show E.comp (q1 P (indexedReindex u G).copsh)
        (E.comp (q10 P u G) (E.comp (E.pbSnd u (q4 P G)) (q2 P G.copsh))) =
      E.comp (q1 P (indexedReindex u G).copsh) (q2 P (indexedReindex u G).copsh)
    rw [← E.comp_assoc, q30, q20, q12,
      ← E.comp_assoc, E.pbLift_snd, E.comp_assoc, q20, ← E.comp_assoc, E.pbLift_fst]
  have hidx : E.comp (q10 P u G) (indexedReindex u (q23 P J G)).idx =
      q4 P (indexedReindex u G) := by
    apply E.coeq_ext
    show E.comp (q1 P (indexedReindex u G).copsh)
        (E.comp (q10 P u G) (E.pbFst u (q4 P G))) =
      E.comp (q1 P (indexedReindex u G).copsh) (q4 P (indexedReindex u G))
    rw [← E.comp_assoc, q30, q36, q12, E.pbLift_fst]
  have hact : E.comp (q16 P (indexedReindex u G).copsh) (q10 P u G) =
      E.comp
        (E.pbLift (E.pbFst B.dom (q2 P (indexedReindex u G).copsh))
          (E.comp (E.pbSnd B.dom (q2 P (indexedReindex u G).copsh)) (q10 P u G))
          (by rw [E.comp_assoc, hproj, E.pbComm]))
        (indexedReindex u (q23 P J G)).copsh.act := by
    have hpb := q58
      (q57 E (q7 P (indexedReindex u G).copsh) (q8 P (indexedReindex u G).copsh))
      (q2 P (indexedReindex u G).copsh) B.dom
    apply q60 hpb
    let πu := E.pbLift (E.pbFst B.dom (E.comp (q1 P (indexedReindex u G).copsh)
          (q2 P (indexedReindex u G).copsh)))
      (E.comp (E.pbSnd B.dom (E.comp (q1 P (indexedReindex u G).copsh)
          (q2 P (indexedReindex u G).copsh))) (q1 P (indexedReindex u G).copsh))
      (by rw [E.pbComm, E.comp_assoc])
    let liftHom : E.Hom (E.pb B.dom (q2 P (indexedReindex u G).copsh))
        (E.pb B.dom (indexedReindex u (q23 P J G)).copsh.proj) :=
      E.pbLift (E.pbFst B.dom (q2 P (indexedReindex u G).copsh))
        (E.comp (E.pbSnd B.dom (q2 P (indexedReindex u G).copsh)) (q10 P u G))
        (by rw [E.comp_assoc, hproj, E.pbComm])
    apply E.pb_ext
    · calc
        E.comp (E.comp πu (E.comp (q16 P (indexedReindex u G).copsh) (q10 P u G)))
            (E.pbFst u (q4 P G))
          = E.comp (E.comp πu (q16 P (indexedReindex u G).copsh))
              (E.comp (q10 P u G) (E.pbFst u (q4 P G))) := by simp only [E.comp_assoc]
        _ = E.comp (E.comp πu (q16 P (indexedReindex u G).copsh))
              (q4 P (indexedReindex u G)) := by rw [hidx]
        _ = E.comp πu (E.comp (q16 P (indexedReindex u G).copsh)
              (q4 P (indexedReindex u G))) := E.comp_assoc _ _ _
        _ = E.comp πu (E.comp (E.pbSnd B.dom _) (q4 P (indexedReindex u G))) := by
              rw [q120]
        _ = E.comp πu (E.comp (E.pbSnd B.dom _)
              (E.comp (q10 P u G) (E.pbFst u (q4 P G)))) := by rw [← hidx]
        _ = E.comp πu (E.comp (E.comp (E.pbSnd B.dom _) (q10 P u G))
              (E.pbFst u (q4 P G))) := congrArg (E.comp πu) (E.comp_assoc _ _ _).symm
        _ = E.comp πu (E.comp (E.comp liftHom (E.pbSnd B.dom _)) (E.pbFst u (q4 P G))) := by
              simp only [liftHom, E.pbLift_snd]
        _ = E.comp πu (E.comp liftHom (E.comp (E.pbSnd B.dom _) (E.pbFst u (q4 P G)))) :=
              congrArg (E.comp πu) (E.comp_assoc _ _ _)
        _ = E.comp πu (E.comp liftHom
              (E.comp (indexedReindex u (q23 P J G)).copsh.act (E.pbFst u (q4 P G)))) := by
              show _ = E.comp πu (E.comp liftHom (E.comp (E.pbLift (E.comp (E.pbSnd B.dom _) (E.pbFst u (q4 P G))) _ _) (E.pbFst u (q4 P G))))
              rw [E.pbLift_fst]
        _ = E.comp (E.comp πu (E.comp liftHom (indexedReindex u (q23 P J G)).copsh.act))
              (E.pbFst u (q4 P G)) := by simp only [E.comp_assoc]
    · let toPFG : E.Hom (q22 P (indexedReindex u G).copsh) (q22 P G.copsh) :=
        E.pbLift (E.pbFst P.s (indexedReindex u G).copsh.proj)
          (E.comp (E.pbSnd P.s (indexedReindex u G).copsh.proj) (E.pbSnd u G.idx))
          (by rw [E.comp_assoc, E.pbComm])
      let liftToG : E.Hom
          (E.pb B.dom (E.comp (q1 P (indexedReindex u G).copsh) (q2 P (indexedReindex u G).copsh)))
          (E.pb B.dom (E.comp (q1 P G.copsh) (q2 P G.copsh))) :=
        E.pbLift
          (E.pbFst B.dom _)
          (E.comp (E.pbSnd B.dom _) toPFG)
          (by
            calc
              E.comp (E.pbFst B.dom _) B.dom
                = E.comp (E.pbSnd B.dom _) (E.comp (q1 P (indexedReindex u G).copsh)
                    (q2 P (indexedReindex u G).copsh)) := E.pbComm _ _
              _ = E.comp (E.pbSnd B.dom _) (E.comp (E.pbFst P.s _) P.t) :=
                    congrArg (E.comp (E.pbSnd B.dom _)) (q20 P (indexedReindex u G).copsh)
              _ = E.comp (E.pbSnd B.dom _) (E.comp (E.comp toPFG (E.pbFst P.s G.copsh.proj)) P.t) := by
                    simp only [toPFG, E.pbLift_fst]
              _ = E.comp (E.pbSnd B.dom _) (E.comp toPFG (E.comp (E.pbFst P.s G.copsh.proj) P.t)) :=
                    congrArg (E.comp (E.pbSnd B.dom _)) (E.comp_assoc _ _ _)
              _ = E.comp (E.pbSnd B.dom _) (E.comp toPFG (E.comp (q1 P G.copsh) (q2 P G.copsh))) :=
                    congrArg (E.comp (E.pbSnd B.dom _))
                      (congrArg (E.comp toPFG) (q20 P G.copsh).symm)
              _ = E.comp (E.comp (E.pbSnd B.dom _) toPFG) (E.comp (q1 P G.copsh) (q2 P G.copsh)) :=
                    (E.comp_assoc _ _ _).symm)
      let πG := E.pbLift (E.pbFst B.dom (E.comp (q1 P G.copsh) (q2 P G.copsh)))
        (E.comp (E.pbSnd B.dom (E.comp (q1 P G.copsh) (q2 P G.copsh))) (q1 P G.copsh))
        (by rw [E.pbComm, E.comp_assoc])
      have hActUp : E.comp (q3 P (indexedReindex u G).copsh) toPFG =
          E.comp liftToG (q3 P G.copsh) := by
        apply E.pb_ext
        · calc
            E.comp (E.comp (q3 P (indexedReindex u G).copsh) toPFG) (E.pbFst P.s G.copsh.proj)
              = E.comp (q3 P (indexedReindex u G).copsh) (E.comp toPFG (E.pbFst P.s G.copsh.proj)) :=
                  E.comp_assoc _ _ _
            _ = E.comp (q3 P (indexedReindex u G).copsh) (E.pbFst P.s _) := by
                  simp only [toPFG, E.pbLift_fst]
            _ = E.comp
                  (E.pbLift (E.pbFst B.dom (E.comp (q1 P (indexedReindex u G).copsh) (q2 P (indexedReindex u G).copsh)))
                    (E.comp (E.pbSnd B.dom (E.comp (q1 P (indexedReindex u G).copsh) (q2 P (indexedReindex u G).copsh)))
                      (E.pbFst P.s (indexedReindex u G).copsh.proj))
                    (by rw [E.comp_assoc, ← q20, E.pbComm])) P.lact := q40 P (indexedReindex u G).copsh
            _ = E.comp
                  (E.comp liftToG
                    (E.pbLift (E.pbFst B.dom (E.comp (q1 P G.copsh) (q2 P G.copsh)))
                      (E.comp (E.pbSnd B.dom (E.comp (q1 P G.copsh) (q2 P G.copsh)))
                        (E.pbFst P.s G.copsh.proj))
                      (by rw [E.comp_assoc, ← q20, E.pbComm]))) P.lact := by
                  congr 1
                  apply E.pb_ext
                  · simp only [liftToG, E.comp_assoc, E.pbLift_fst]
                  · simp only [liftToG, toPFG, E.comp_assoc, E.pbLift_snd]
                    rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbSnd _ _), E.pbLift_snd, E.comp_assoc, E.pbLift_fst]
            _ = E.comp liftToG
                  (E.comp
                    (E.pbLift (E.pbFst B.dom (E.comp (q1 P G.copsh) (q2 P G.copsh)))
                      (E.comp (E.pbSnd B.dom (E.comp (q1 P G.copsh) (q2 P G.copsh)))
                        (E.pbFst P.s G.copsh.proj))
                      (by rw [E.comp_assoc, ← q20, E.pbComm])) P.lact) := E.comp_assoc _ _ _
            _ = E.comp liftToG (E.comp (q3 P G.copsh) (E.pbFst P.s G.copsh.proj)) := by
                  rw [← q40]
            _ = E.comp (E.comp liftToG (q3 P G.copsh)) (E.pbFst P.s G.copsh.proj) :=
                  (E.comp_assoc _ _ _).symm
        · calc
            E.comp (E.comp (q3 P (indexedReindex u G).copsh) toPFG) (E.pbSnd P.s G.copsh.proj)
              = E.comp (q3 P (indexedReindex u G).copsh) (E.comp toPFG (E.pbSnd P.s G.copsh.proj)) :=
                  E.comp_assoc _ _ _
            _ = E.comp (q3 P (indexedReindex u G).copsh) (E.comp (E.pbSnd P.s _) (E.pbSnd u G.idx)) := by
                  simp only [toPFG, E.pbLift_snd]
            _ = E.comp (E.comp (q3 P (indexedReindex u G).copsh) (E.pbSnd P.s _)) (E.pbSnd u G.idx) :=
                  (E.comp_assoc _ _ _).symm
            _ = E.comp (E.comp (E.pbSnd B.dom _) (E.pbSnd P.s _)) (E.pbSnd u G.idx) := by rw [q42]
            _ = E.comp (E.pbSnd B.dom _) (E.comp (E.pbSnd P.s _) (E.pbSnd u G.idx)) := E.comp_assoc _ _ _
            _ = E.comp (E.pbSnd B.dom _) (E.comp toPFG (E.pbSnd P.s G.copsh.proj)) := by
                  simp only [toPFG, E.pbLift_snd]
            _ = E.comp (E.comp (E.pbSnd B.dom _) toPFG) (E.pbSnd P.s G.copsh.proj) := (E.comp_assoc _ _ _).symm
            _ = E.comp (E.comp liftToG (E.pbSnd B.dom _)) (E.pbSnd P.s G.copsh.proj) := by
                  simp only [liftToG, E.pbLift_snd]
            _ = E.comp liftToG (E.comp (E.pbSnd B.dom _) (E.pbSnd P.s G.copsh.proj)) := E.comp_assoc _ _ _
            _ = E.comp liftToG (E.comp (q3 P G.copsh) (E.pbSnd P.s G.copsh.proj)) := by
                  rw [← q42]
            _ = E.comp (E.comp liftToG (q3 P G.copsh)) (E.pbSnd P.s G.copsh.proj) :=
                  (E.comp_assoc _ _ _).symm
      let actProjB : E.Hom (E.pb B.dom (indexedReindex u (q23 P J G)).copsh.proj)
          (E.pb B.dom (q2 P G.copsh)) :=
        E.pbLift (E.pbFst B.dom (indexedReindex u (q23 P J G)).copsh.proj)
          (E.comp (E.pbSnd B.dom (indexedReindex u (q23 P J G)).copsh.proj) (E.pbSnd u (q4 P G)))
          (by rw [E.comp_assoc, E.pbComm])
      have hLift : E.comp (E.comp πu liftHom) actProjB = E.comp liftToG πG := by
        apply E.pb_ext
        · simp only [πu, liftHom, actProjB, liftToG, πG, E.comp_assoc, E.pbLift_fst]
        · calc
            E.comp (E.comp (E.comp πu liftHom) actProjB) (E.pbSnd B.dom (q2 P G.copsh))
              = E.comp πu (E.comp liftHom (E.comp actProjB (E.pbSnd B.dom (q2 P G.copsh)))) := by
                  simp only [E.comp_assoc]
            _ = E.comp πu (E.comp liftHom (E.comp (E.pbSnd B.dom _) (E.pbSnd u (q4 P G)))) := by
                  simp only [actProjB, E.pbLift_snd]
            _ = E.comp πu (E.comp (E.comp liftHom (E.pbSnd B.dom _)) (E.pbSnd u (q4 P G))) :=
                  congrArg (E.comp πu) (E.comp_assoc _ _ _).symm
            _ = E.comp πu (E.comp (E.comp (E.pbSnd B.dom _) (q10 P u G)) (E.pbSnd u (q4 P G))) := by
                  simp only [liftHom, E.pbLift_snd]
            _ = E.comp (E.comp πu (E.pbSnd B.dom _)) (E.comp (q10 P u G) (E.pbSnd u (q4 P G))) := by
                  simp only [E.comp_assoc]
            _ = E.comp (E.comp (E.pbSnd B.dom _) (q1 P (indexedReindex u G).copsh))
                  (E.comp (q10 P u G) (E.pbSnd u (q4 P G))) := by
                  simp only [πu, E.pbLift_snd]
            _ = E.comp (E.pbSnd B.dom _) (E.comp (E.comp (q1 P (indexedReindex u G).copsh) (q10 P u G))
                  (E.pbSnd u (q4 P G))) := by simp only [E.comp_assoc]
            _ = E.comp (E.pbSnd B.dom _) (E.comp (q12 P u G) (E.pbSnd u (q4 P G))) := by
                  rw [q30]
            _ = E.comp (E.pbSnd B.dom _) (E.comp toPFG (q1 P G.copsh)) := by
                  simp only [q12, toPFG, E.pbLift_snd]
            _ = E.comp (E.comp (E.pbSnd B.dom _) toPFG) (q1 P G.copsh) := (E.comp_assoc _ _ _).symm
            _ = E.comp (E.comp liftToG (E.pbSnd B.dom _)) (q1 P G.copsh) := by
                  simp only [liftToG, E.pbLift_snd]
            _ = E.comp liftToG (E.comp (E.pbSnd B.dom _) (q1 P G.copsh)) := E.comp_assoc _ _ _
            _ = E.comp (E.comp liftToG πG) (E.pbSnd B.dom (q2 P G.copsh)) := by
                  simp only [πG, E.comp_assoc, E.pbLift_snd]
      calc
        E.comp (E.comp πu (E.comp (q16 P (indexedReindex u G).copsh) (q10 P u G)))
            (E.pbSnd u (q4 P G))
          = E.comp (E.comp πu (q16 P (indexedReindex u G).copsh))
              (E.comp (q10 P u G) (E.pbSnd u (q4 P G))) := by simp only [E.comp_assoc]
        _ = E.comp (E.comp (q3 P (indexedReindex u G).copsh) (q1 P (indexedReindex u G).copsh))
              (E.comp (q10 P u G) (E.pbSnd u (q4 P G))) := by rw [q47]
        _ = E.comp (q3 P (indexedReindex u G).copsh)
              (E.comp (E.comp (q1 P (indexedReindex u G).copsh) (q10 P u G))
                (E.pbSnd u (q4 P G))) := by simp only [E.comp_assoc]
        _ = E.comp (q3 P (indexedReindex u G).copsh)
              (E.comp (q12 P u G) (E.pbSnd u (q4 P G))) := by
                rw [q30]
        _ = E.comp (q3 P (indexedReindex u G).copsh) (E.comp toPFG (q1 P G.copsh)) := by
              simp only [q12, toPFG, E.pbLift_snd]
        _ = E.comp (E.comp (q3 P (indexedReindex u G).copsh) toPFG) (q1 P G.copsh) :=
              (E.comp_assoc _ _ _).symm
        _ = E.comp (E.comp liftToG (q3 P G.copsh)) (q1 P G.copsh) := by rw [hActUp]
        _ = E.comp liftToG (E.comp (q3 P G.copsh) (q1 P G.copsh)) := E.comp_assoc _ _ _
        _ = E.comp liftToG (E.comp πG (q16 P G.copsh)) := by rw [← q47]
        _ = E.comp (E.comp liftToG πG) (q16 P G.copsh) := (E.comp_assoc _ _ _).symm
        _ = E.comp (E.comp (E.comp πu liftHom) actProjB) (q16 P G.copsh) := by rw [← hLift]
        _ = E.comp πu (E.comp liftHom (E.comp actProjB (q16 P G.copsh))) := by simp only [E.comp_assoc]
        _ = E.comp πu (E.comp liftHom (E.comp (indexedReindex u (q23 P J G)).copsh.act (E.pbSnd u (q4 P G)))) := by
              show _ = E.comp πu (E.comp liftHom (E.comp (E.pbLift _ (E.comp actProjB (q16 P G.copsh)) _) (E.pbSnd u (q4 P G))))
              rw [E.pbLift_snd]
        _ = E.comp (E.comp πu (E.comp liftHom (indexedReindex u (q23 P J G)).copsh.act))
              (E.pbSnd u (q4 P G)) := by simp only [E.comp_assoc]
  let homH : IndexedCopshHom (q23 P I (indexedReindex u G)) (indexedReindex u (q23 P J G)) :=
    { toCopshHom := { hom := q10 P u G, proj_comm := hproj, act_comm := hact }
      idx_comm := hidx }
  let invH : IndexedCopshHom (indexedReindex u (q23 P J G)) (q23 P I (indexedReindex u G)) :=
    { toCopshHom :=
        { hom := q28 P u G
          proj_comm := by
            calc
              E.comp (q28 P u G) (q2 P (indexedReindex u G).copsh)
                = E.comp (q28 P u G) (E.comp (q10 P u G)
                    (indexedReindex u (q23 P J G)).copsh.proj) := by rw [hproj]
              _ = E.comp (E.comp (q28 P u G) (q10 P u G))
                    (indexedReindex u (q23 P J G)).copsh.proj := (E.comp_assoc _ _ _).symm
              _ = E.comp (E.id _) (indexedReindex u (q23 P J G)).copsh.proj := by
                    rw [q68]
              _ = (indexedReindex u (q23 P J G)).copsh.proj := E.id_comp _
          act_comm := by
            let liftInv : E.Hom (E.pb B.dom (indexedReindex u (q23 P J G)).copsh.proj)
                (E.pb B.dom (q2 P (indexedReindex u G).copsh)) :=
              E.pbLift (E.pbFst B.dom (indexedReindex u (q23 P J G)).copsh.proj)
                (E.comp (E.pbSnd B.dom (indexedReindex u (q23 P J G)).copsh.proj) (q28 P u G))
                (by
                  rw [E.comp_assoc]
                  have hp : E.comp (q28 P u G) (q2 P (indexedReindex u G).copsh) =
                      (indexedReindex u (q23 P J G)).copsh.proj := by
                    rw [← hproj, ← E.comp_assoc, q68, E.id_comp]
                  rw [hp, E.pbComm])
            let liftHom : E.Hom (E.pb B.dom (q2 P (indexedReindex u G).copsh))
                (E.pb B.dom (indexedReindex u (q23 P J G)).copsh.proj) :=
              E.pbLift (E.pbFst B.dom (q2 P (indexedReindex u G).copsh))
                (E.comp (E.pbSnd B.dom (q2 P (indexedReindex u G).copsh)) (q10 P u G))
                (by rw [E.comp_assoc, hproj, E.pbComm])
            have hL : E.comp liftInv liftHom = E.id _ := by
              apply E.pb_ext
              · simp only [liftInv, liftHom, E.comp_assoc, E.pbLift_fst, E.id_comp]
              · simp only [liftInv, liftHom, E.comp_assoc, E.pbLift_snd, E.id_comp]
                rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbSnd _ _), E.pbLift_snd, E.comp_assoc,
                  q68, E.comp_id]
            calc
              E.comp (indexedReindex u (q23 P J G)).copsh.act (q28 P u G)
                = E.comp (E.comp (E.id _) (indexedReindex u (q23 P J G)).copsh.act)
                    (q28 P u G) := by rw [E.id_comp]
              _ = E.comp (E.comp (E.comp liftInv liftHom) (indexedReindex u (q23 P J G)).copsh.act)
                    (q28 P u G) := by rw [← hL]
              _ = E.comp liftInv (E.comp (E.comp liftHom (indexedReindex u (q23 P J G)).copsh.act)
                    (q28 P u G)) := by simp only [E.comp_assoc]
              _ = E.comp liftInv (E.comp (E.comp (q16 P (indexedReindex u G).copsh) (q10 P u G))
                    (q28 P u G)) := by rw [← hact]
              _ = E.comp liftInv (E.comp (q16 P (indexedReindex u G).copsh)
                    (E.comp (q10 P u G) (q28 P u G))) := by simp only [E.comp_assoc]
              _ = E.comp liftInv (E.comp (q16 P (indexedReindex u G).copsh) (E.id _)) := by
                    rw [q85]
              _ = E.comp liftInv (q16 P (indexedReindex u G).copsh) := by rw [E.comp_id] }
      idx_comm := by
        change E.comp (q28 P u G) (q4 P (indexedReindex u G)) =
          E.pbFst u (q4 P G)
        rw [← hidx, ← E.comp_assoc, q68, E.id_comp] }
  { hom := homH
    inv := invH
    hom_inv_id := q85 P u G
    inv_hom_id := q68 P u G }

private lemma q123 {E : BaseCat.{u}} {A B : InternalCat E}
    (P : InternalProf E A B) {I J : E.Obj} (u : E.Hom I J)
    {F G : IndexedCopsh E A J} (φ : IndexedCopshHom F G) :
    IndexedCopshHom.comp (q49 P (indexedReindexMap u φ)) (q50 P u G).hom =
    IndexedCopshHom.comp (q50 P u F).hom (indexedReindexMap u (q49 P φ)) := by
  apply q14
  apply E.coeq_ext
  show E.comp (q1 P (indexedReindex u F).copsh)
      (E.comp (q17 P (indexedReindexMap u φ).toCopshHom) (q10 P u G)) =
    E.comp (q1 P (indexedReindex u F).copsh)
      (E.comp (q10 P u F) (indexedReindexMap u (q49 P φ)).toCopshHom.hom)
  rw [← E.comp_assoc, q34, E.comp_assoc, q30,
    ← E.comp_assoc, q30]
  apply E.pb_ext
  · simp only [q12, q6, indexedReindexMap, E.comp_assoc, E.pbLift_fst]
    rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbSnd _ _), E.pbLift_snd, E.comp_assoc, E.pbLift_fst]
  · let toPF_F : E.Hom (q22 P (indexedReindex u F).copsh) (q22 P F.copsh) :=
      E.pbLift (E.pbFst P.s (indexedReindex u F).copsh.proj)
        (E.comp (E.pbSnd P.s (indexedReindex u F).copsh.proj) (E.pbSnd u F.idx))
        (by rw [E.comp_assoc, E.pbComm])
    let toPF_G : E.Hom (q22 P (indexedReindex u G).copsh) (q22 P G.copsh) :=
      E.pbLift (E.pbFst P.s (indexedReindex u G).copsh.proj)
        (E.comp (E.pbSnd P.s (indexedReindex u G).copsh.proj) (E.pbSnd u G.idx))
        (by rw [E.comp_assoc, E.pbComm])
    calc
      E.comp (E.comp (q6 P (indexedReindexMap u φ).toCopshHom) (q12 P u G))
          (E.pbSnd u (q4 P G))
        = E.comp (q6 P (indexedReindexMap u φ).toCopshHom) (E.comp toPF_G (q1 P G.copsh)) := by
            simp only [q12, toPF_G, E.comp_assoc, E.pbLift_snd]
      _ = E.comp (E.comp (q6 P (indexedReindexMap u φ).toCopshHom) toPF_G) (q1 P G.copsh) :=
            (E.comp_assoc _ _ _).symm
      _ = E.comp (E.comp toPF_F (q6 P φ.toCopshHom)) (q1 P G.copsh) := by
            congr 1
            apply E.pb_ext
            · simp only [toPF_F, toPF_G, q6, E.comp_assoc, E.pbLift_fst]
            · simp only [toPF_F, toPF_G, q6, indexedReindexMap, E.comp_assoc, E.pbLift_snd]
              rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbSnd _ _), E.pbLift_snd, E.comp_assoc, E.pbLift_snd,
                ← E.comp_assoc (E.pbLift _ _ _) (E.pbSnd _ _), E.pbLift_snd, E.comp_assoc]
      _ = E.comp toPF_F (E.comp (q6 P φ.toCopshHom) (q1 P G.copsh)) := E.comp_assoc _ _ _
      _ = E.comp toPF_F (E.comp (q1 P F.copsh) (q17 P φ.toCopshHom)) := by
            rw [← q34]
      _ = E.comp (E.comp toPF_F (q1 P F.copsh)) (q17 P φ.toCopshHom) := (E.comp_assoc _ _ _).symm
      _ = E.comp (E.comp (q12 P u F) (E.pbSnd u (q4 P F)))
            (q17 P φ.toCopshHom) := by
            simp only [q12, toPF_F, E.pbLift_snd]
      _ = E.comp (q12 P u F)
            (E.comp (E.pbSnd u (q4 P F)) (q17 P φ.toCopshHom)) := E.comp_assoc _ _ _
      _ = E.comp (E.comp (q12 P u F) (indexedReindexMap u (q49 P φ)).toCopshHom.hom)
            (E.pbSnd u (q4 P G)) := by
            simp only [indexedReindexMap, q49, E.comp_assoc, E.pbLift_snd]

private lemma q129 {E : BaseCat.{u}} {A B : InternalCat E}
    (P : InternalProf E A B) {I : E.Obj} (F : IndexedCopsh E A I) :
    E.comp (q50 P (E.id I) F).hom.toCopshHom.hom
      (E.pbSnd (E.id I) (q23 P I F).idx) =
    (q49 P
      { toCopshHom :=
          { hom := E.pbSnd (E.id I) F.idx
            proj_comm := rfl
            act_comm := by rw [E.pbLift_snd] }
        idx_comm := by rw [← E.pbComm, E.comp_id] }).toCopshHom.hom := by
  apply E.coeq_ext
  show E.comp (q1 P (indexedReindex (E.id I) F).copsh)
      (E.comp (q10 P (E.id I) F) (E.pbSnd (E.id I) (q4 P F))) =
    E.comp (q1 P (indexedReindex (E.id I) F).copsh) (q17 P _)
  rw [← E.comp_assoc, q30, q34]
  simp only [q12, q6, E.pbLift_snd]

private lemma q121 {E : BaseCat.{u}} {A B : InternalCat E}
    (P : InternalProf E A B) {I J K : E.Obj} (u : E.Hom I J) (v : E.Hom J K)
    (G : IndexedCopsh E A K) :
    let α : IndexedCopshHom (indexedReindex u (indexedReindex v G))
        (indexedReindex (E.comp u v) G) :=
      { toCopshHom :=
          { hom := E.pbLift (E.pbFst u _) (E.comp (E.pbSnd u _) (E.pbSnd v G.idx))
              (by rw [E.comp_assoc, ← E.pbComm v G.idx, ← E.comp_assoc, ← E.comp_assoc, E.pbComm u _, E.comp_assoc])
            proj_comm := by
              show E.comp (E.pbLift _ _ _) (E.comp (E.pbSnd (E.comp u v) G.idx) G.copsh.proj) =
                E.comp (E.pbSnd u (indexedReindex v G).idx) (E.comp (E.pbSnd v G.idx) G.copsh.proj)
              rw [← E.comp_assoc, E.pbLift_snd, E.comp_assoc]
            act_comm := by
              apply E.pb_ext
              · simp only [indexedReindex, E.comp_assoc, E.pbLift_fst]
                rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbSnd _ _), E.pbLift_snd,
                  E.comp_assoc, E.pbLift_fst]
              · simp only [indexedReindex, E.comp_assoc, E.pbLift_snd]
                calc
                  E.comp (E.pbLift _ _ _) (E.comp (E.pbSnd u _) (E.pbSnd v G.idx))
                    = E.comp (E.comp (E.pbLift _ _ _) (E.pbSnd u _)) (E.pbSnd v G.idx) := (E.comp_assoc _ _ _).symm
                  _ = E.comp (E.comp (E.pbLift _ _ _) (E.pbLift _ _ _)) (E.pbSnd v G.idx) := by rw [E.pbLift_snd]
                  _ = E.comp (E.pbLift _ _ _) (E.comp (E.pbLift _ _ _) (E.pbSnd v G.idx)) := E.comp_assoc _ _ _
                  _ = E.comp (E.pbLift _ _ _) (E.comp (E.pbLift _ _ _) G.copsh.act) := by rw [E.pbLift_snd]
                  _ = E.comp (E.comp (E.pbLift _ _ _) (E.pbLift _ _ _)) G.copsh.act := (E.comp_assoc _ _ _).symm
                  _ = E.comp (E.comp (E.pbLift _ _ _) (E.pbLift _ _ _)) G.copsh.act := by
                        congr 1
                        apply E.pb_ext
                        · simp only [E.comp_assoc, E.pbLift_fst]
                        · simp only [E.comp_assoc, E.pbLift_snd]
                          symm
                          calc
                            E.comp (E.pbLift _ _ _) (E.comp (E.pbSnd _ _) (E.pbSnd (E.comp u v) G.idx))
                              = E.comp (E.comp (E.pbLift _ _ _) (E.pbSnd _ _)) (E.pbSnd (E.comp u v) G.idx) := (E.comp_assoc _ _ _).symm
                            _ = E.comp (E.comp (E.pbSnd _ _) (E.pbLift _ _ _)) (E.pbSnd (E.comp u v) G.idx) := by rw [E.pbLift_snd]
                            _ = E.comp (E.pbSnd _ _) (E.comp (E.pbLift _ _ _) (E.pbSnd (E.comp u v) G.idx)) := E.comp_assoc _ _ _
                            _ = E.comp (E.pbSnd _ _) (E.comp (E.pbSnd u _) (E.pbSnd v G.idx)) := by rw [E.pbLift_snd]
                            _ = E.comp (E.comp (E.pbSnd _ _) (E.pbSnd u _)) (E.pbSnd v G.idx) := (E.comp_assoc _ _ _).symm
                            _ = E.comp (E.comp (E.pbLift _ _ _) (E.pbSnd A.dom (E.comp (E.pbSnd v G.idx) G.copsh.proj))) (E.pbSnd v G.idx) := by rw [E.pbLift_snd]
                            _ = E.comp (E.pbLift _ _ _) (E.comp (E.pbSnd A.dom (E.comp (E.pbSnd v G.idx) G.copsh.proj)) (E.pbSnd v G.idx)) := E.comp_assoc _ _ _
                  _ = E.comp (E.pbLift _ _ _) (E.comp (E.pbLift _ _ _) G.copsh.act) := E.comp_assoc _ _ _ }
        idx_comm := E.pbLift_fst _ _ _ }
    E.comp
      (E.comp (q49 P α).toCopshHom.hom (q50 P (E.comp u v) G).hom.toCopshHom.hom)
      (E.pbSnd (E.comp u v) (q23 P K G).idx) =
    E.comp
      (E.comp (q50 P u (indexedReindex v G)).hom.toCopshHom.hom
        (indexedReindexMap u (q50 P v G).hom).toCopshHom.hom)
      (E.comp (E.pbSnd u _) (E.pbSnd v (q23 P K G).idx)) := by
  intro α
  apply E.coeq_ext
  show E.comp (q1 P (indexedReindex u (indexedReindex v G)).copsh)
      (E.comp (E.comp (q17 P α.toCopshHom) (q10 P (E.comp u v) G))
        (E.pbSnd (E.comp u v) (q4 P G))) =
    E.comp (q1 P (indexedReindex u (indexedReindex v G)).copsh)
      (E.comp (E.comp (q10 P u (indexedReindex v G))
        (indexedReindexMap u (q50 P v G).hom).toCopshHom.hom)
        (E.comp (E.pbSnd u _) (E.pbSnd v (q4 P G))))
  let toPF_uv : E.Hom (q22 P (indexedReindex (E.comp u v) G).copsh) (q22 P G.copsh) :=
    E.pbLift (E.pbFst P.s (indexedReindex (E.comp u v) G).copsh.proj)
      (E.comp (E.pbSnd P.s (indexedReindex (E.comp u v) G).copsh.proj) (E.pbSnd (E.comp u v) G.idx))
      (by rw [E.comp_assoc, E.pbComm])
  let toPF_u : E.Hom (q22 P (indexedReindex u (indexedReindex v G)).copsh)
      (q22 P (indexedReindex v G).copsh) :=
    E.pbLift (E.pbFst P.s (indexedReindex u (indexedReindex v G)).copsh.proj)
      (E.comp (E.pbSnd P.s (indexedReindex u (indexedReindex v G)).copsh.proj)
        (E.pbSnd u (indexedReindex v G).idx))
      (by rw [E.comp_assoc, E.pbComm])
  let toPF_v : E.Hom (q22 P (indexedReindex v G).copsh) (q22 P G.copsh) :=
    E.pbLift (E.pbFst P.s (indexedReindex v G).copsh.proj)
      (E.comp (E.pbSnd P.s (indexedReindex v G).copsh.proj) (E.pbSnd v G.idx))
      (by rw [E.comp_assoc, E.pbComm])
  calc
    E.comp (q1 P _) (E.comp (E.comp (q17 P α.toCopshHom) (q10 P (E.comp u v) G))
        (E.pbSnd (E.comp u v) (q4 P G)))
      = E.comp (E.comp (E.comp (q1 P _) (q17 P α.toCopshHom))
          (q10 P (E.comp u v) G)) (E.pbSnd (E.comp u v) (q4 P G)) := by
            simp only [E.comp_assoc]
    _ = E.comp (q6 P α.toCopshHom)
          (E.comp (E.comp (q1 P _) (q10 P (E.comp u v) G))
            (E.pbSnd (E.comp u v) (q4 P G))) := by
            rw [q34]; simp only [E.comp_assoc]
    _ = E.comp (q6 P α.toCopshHom)
          (E.comp (q12 P (E.comp u v) G) (E.pbSnd (E.comp u v) (q4 P G))) := by
            rw [q30]
    _ = E.comp (E.comp (q6 P α.toCopshHom) toPF_uv) (q1 P G.copsh) := by
          simp only [q12, toPF_uv, E.pbLift_snd, E.comp_assoc]
    _ = E.comp (E.comp toPF_u toPF_v) (q1 P G.copsh) := by
          congr 1
          apply E.pb_ext
          · simp only [q6, toPF_uv, toPF_u, toPF_v, E.comp_assoc, E.pbLift_fst]
          · simp only [q6, toPF_uv, toPF_u, toPF_v, α, E.comp_assoc, E.pbLift_snd]
            rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbSnd _ _), E.pbLift_snd, E.comp_assoc, E.pbLift_snd,
              ← E.comp_assoc (E.pbLift _ _ _) (E.pbSnd _ _), E.pbLift_snd, E.comp_assoc]
    _ = E.comp toPF_u (E.comp (q12 P v G) (E.pbSnd v (q4 P G))) := by
          simp only [q12, toPF_v, E.pbLift_snd, E.comp_assoc]
    _ = E.comp toPF_u (E.comp (E.comp (q1 P _) (q10 P v G))
          (E.pbSnd v (q4 P G))) := by rw [← q30]
    _ = E.comp (E.comp toPF_u (q1 P _))
          (E.comp (q10 P v G) (E.pbSnd v (q4 P G))) := by simp only [E.comp_assoc]
    _ = E.comp (E.comp (q12 P u (indexedReindex v G)) (E.pbSnd u _))
          (E.comp (q10 P v G) (E.pbSnd v (q4 P G))) := by
            simp only [q12, toPF_u, E.pbLift_snd]
    _ = E.comp (q12 P u (indexedReindex v G))
          (E.comp (E.comp (E.pbSnd u _) (q10 P v G)) (E.pbSnd v (q4 P G))) := by
            simp only [E.comp_assoc]
    _ = E.comp (E.comp (q1 P _) (q10 P u (indexedReindex v G)))
          (E.comp (E.comp (indexedReindexMap u (q50 P v G).hom).toCopshHom.hom (E.pbSnd u _))
            (E.pbSnd v (q4 P G))) := by
            rw [← q30]; simp only [indexedReindexMap, E.pbLift_snd]
    _ = E.comp (q1 P _)
          (E.comp (E.comp (q10 P u (indexedReindex v G))
            (indexedReindexMap u (q50 P v G).hom).toCopshHom.hom)
            (E.comp (E.pbSnd u _) (E.pbSnd v (q4 P G)))) := by simp only [E.comp_assoc]

private lemma q130 {E : BaseCat.{u}} {A B : InternalCat E}
    (P : InternalProf E A B) {I : E.Obj} {K F Q : IndexedCopsh E A I}
    (φ ψ : IndexedCopshHom K F) (q : IndexedCopshHom F Q)
    (hQ : IsIndexedCoequalizer φ ψ q) :
    IsIndexedCoequalizer (q49 P φ) (q49 P ψ) (q49 P q) := by
  have hqU : q91 E φ.toCopshHom.hom ψ.toCopshHom.hom q.toCopshHom.hom :=
    q103 hQ
  apply q72
  · rw [← q81, ← q81, hQ.1]
  have hPF : q91 E (q6 P φ.toCopshHom) (q6 P ψ.toCopshHom) (q6 P q.toCopshHom) := by
    have hpb := q58 hqU Q.copsh.proj P.s
    let castF : E.Hom (q22 P F.copsh) (E.pb P.s (E.comp q.toCopshHom.hom Q.copsh.proj)) :=
      E.pbLift (E.pbFst P.s F.copsh.proj) (E.pbSnd P.s F.copsh.proj)
        (by
          calc
            E.comp (E.pbFst P.s F.copsh.proj) P.s = E.comp (E.pbSnd P.s F.copsh.proj) F.copsh.proj := E.pbComm _ _
            _ = E.comp (E.pbSnd P.s F.copsh.proj) (E.comp q.toCopshHom.hom Q.copsh.proj) :=
                  congrArg (E.comp (E.pbSnd P.s F.copsh.proj)) q.toCopshHom.proj_comm.symm)
    let castFInv : E.Hom (E.pb P.s (E.comp q.toCopshHom.hom Q.copsh.proj)) (q22 P F.copsh) :=
      E.pbLift (E.pbFst P.s _) (E.pbSnd P.s _)
        (by
          calc
            E.comp (E.pbFst P.s _) P.s = E.comp (E.pbSnd P.s _) (E.comp q.toCopshHom.hom Q.copsh.proj) := E.pbComm _ _
            _ = E.comp (E.pbSnd P.s _) F.copsh.proj :=
                  congrArg (E.comp (E.pbSnd P.s _)) q.toCopshHom.proj_comm)
    let castK : E.Hom (q22 P K.copsh)
        (E.pb P.s (E.comp φ.toCopshHom.hom (E.comp q.toCopshHom.hom Q.copsh.proj))) :=
      E.pbLift (E.pbFst P.s K.copsh.proj) (E.pbSnd P.s K.copsh.proj)
        (by
          calc
            E.comp (E.pbFst P.s K.copsh.proj) P.s = E.comp (E.pbSnd P.s K.copsh.proj) K.copsh.proj := E.pbComm _ _
            _ = E.comp (E.pbSnd P.s K.copsh.proj) (E.comp φ.toCopshHom.hom F.copsh.proj) :=
                  congrArg (E.comp (E.pbSnd P.s K.copsh.proj)) φ.toCopshHom.proj_comm.symm
            _ = E.comp (E.pbSnd P.s K.copsh.proj) (E.comp φ.toCopshHom.hom (E.comp q.toCopshHom.hom Q.copsh.proj)) :=
                  congrArg (E.comp (E.pbSnd P.s K.copsh.proj))
                    (congrArg (E.comp φ.toCopshHom.hom) q.toCopshHom.proj_comm.symm))
    let castKInv : E.Hom (E.pb P.s (E.comp φ.toCopshHom.hom (E.comp q.toCopshHom.hom Q.copsh.proj)))
        (q22 P K.copsh) :=
      E.pbLift (E.pbFst P.s _) (E.pbSnd P.s _)
        (by
          calc
            E.comp (E.pbFst P.s _) P.s = E.comp (E.pbSnd P.s _) (E.comp φ.toCopshHom.hom (E.comp q.toCopshHom.hom Q.copsh.proj)) :=
                  E.pbComm _ _
            _ = E.comp (E.pbSnd P.s _) (E.comp φ.toCopshHom.hom F.copsh.proj) :=
                  congrArg (E.comp (E.pbSnd P.s _)) (congrArg (E.comp φ.toCopshHom.hom) q.toCopshHom.proj_comm)
            _ = E.comp (E.pbSnd P.s _) K.copsh.proj :=
                  congrArg (E.comp (E.pbSnd P.s _)) φ.toCopshHom.proj_comm)
    have hF1 : E.comp castF castFInv = E.id _ := by
      apply E.pb_ext <;> simp only [castF, castFInv, E.comp_assoc, E.pbLift_fst, E.pbLift_snd, E.id_comp]
    have hF2 : E.comp castFInv castF = E.id _ := by
      apply E.pb_ext <;> simp only [castF, castFInv, E.comp_assoc, E.pbLift_fst, E.pbLift_snd, E.id_comp]
    let qPF : E.Hom (E.pb P.s (E.comp q.toCopshHom.hom Q.copsh.proj)) (q22 P Q.copsh) :=
      E.pbLift (E.pbFst P.s _) (E.comp (E.pbSnd P.s _) q.toCopshHom.hom) (by rw [E.pbComm, E.comp_assoc])
    let φPF : E.Hom (E.pb P.s (E.comp φ.toCopshHom.hom (E.comp q.toCopshHom.hom Q.copsh.proj)))
        (E.pb P.s (E.comp q.toCopshHom.hom Q.copsh.proj)) :=
      E.pbLift (E.pbFst P.s _) (E.comp (E.pbSnd P.s _) φ.toCopshHom.hom) (by rw [E.pbComm, E.comp_assoc])
    let ψPF : E.Hom (E.pb P.s (E.comp φ.toCopshHom.hom (E.comp q.toCopshHom.hom Q.copsh.proj)))
        (E.pb P.s (E.comp q.toCopshHom.hom Q.copsh.proj)) :=
      E.pbLift (E.pbFst P.s _) (E.comp (E.pbSnd P.s _) ψ.toCopshHom.hom)
        (by rw [E.pbComm, E.comp_assoc, ← E.comp_assoc φ.toCopshHom.hom q.toCopshHom.hom, hqU.1, E.comp_assoc])
    have hq_eq : E.comp castF qPF = q6 P q.toCopshHom := by
      apply E.pb_ext
      · simp only [castF, qPF, q6, E.comp_assoc, E.pbLift_fst]
      · simp only [castF, qPF, q6, E.comp_assoc, E.pbLift_snd]
        rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbSnd _ _), E.pbLift_snd]
    have hφ_eq : E.comp castK φPF = E.comp (q6 P φ.toCopshHom) castF := by
      apply E.pb_ext
      · simp only [castK, castF, φPF, q6, E.comp_assoc, E.pbLift_fst]
      · simp only [castK, castF, φPF, q6, E.comp_assoc, E.pbLift_snd]
        rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbSnd _ _), E.pbLift_snd]
    have hψ_eq : E.comp castK ψPF = E.comp (q6 P ψ.toCopshHom) castF := by
      apply E.pb_ext
      · simp only [castK, castF, ψPF, q6, E.comp_assoc, E.pbLift_fst]
      · simp only [castK, castF, ψPF, q6, E.comp_assoc, E.pbLift_snd]
        rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbSnd _ _), E.pbLift_snd]
    have hK2 : E.comp castKInv castK = E.id _ := by
      apply E.pb_ext <;> simp only [castK, castKInv, E.comp_assoc, E.pbLift_fst, E.pbLift_snd, E.id_comp]
    refine ⟨?_, ?_⟩
    · apply E.pb_ext
      · simp only [q6, E.comp_assoc, E.pbLift_fst]
      · simp only [q6, E.comp_assoc, E.pbLift_snd]
        rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbSnd _ _), E.pbLift_snd, E.comp_assoc,
          ← E.comp_assoc (E.pbLift _ _ _) (E.pbSnd _ _), E.pbLift_snd, E.comp_assoc, hqU.1]
    · intro T k hk
      have hk' : E.comp φPF (E.comp castFInv k) = E.comp ψPF (E.comp castFInv k) := by
        calc
          E.comp φPF (E.comp castFInv k)
            = E.comp (E.comp (E.id _) φPF) (E.comp castFInv k) := by rw [E.id_comp]
          _ = E.comp (E.comp (E.comp castKInv castK) φPF) (E.comp castFInv k) := by rw [← hK2]
          _ = E.comp castKInv (E.comp (E.comp castK φPF) (E.comp castFInv k)) := by simp only [E.comp_assoc]
          _ = E.comp castKInv (E.comp (E.comp (q6 P φ.toCopshHom) castF) (E.comp castFInv k)) := by
                rw [hφ_eq]
          _ = E.comp castKInv (E.comp (q6 P φ.toCopshHom) (E.comp (E.comp castF castFInv) k)) := by
                simp only [E.comp_assoc]
          _ = E.comp castKInv (E.comp (q6 P φ.toCopshHom) k) := by rw [hF1, E.id_comp]
          _ = E.comp castKInv (E.comp (q6 P ψ.toCopshHom) k) := by rw [hk]
          _ = E.comp castKInv (E.comp (q6 P ψ.toCopshHom) (E.comp (E.comp castF castFInv) k)) := by
                rw [hF1, E.id_comp]
          _ = E.comp castKInv (E.comp (E.comp (q6 P ψ.toCopshHom) castF) (E.comp castFInv k)) := by
                simp only [E.comp_assoc]
          _ = E.comp castKInv (E.comp (E.comp castK ψPF) (E.comp castFInv k)) := by rw [← hψ_eq]
          _ = E.comp (E.comp (E.comp castKInv castK) ψPF) (E.comp castFInv k) := by simp only [E.comp_assoc]
          _ = E.comp ψPF (E.comp castFInv k) := by rw [hK2, E.id_comp]
      obtain ⟨r, hr, hr_u⟩ := hpb.2 T (E.comp castFInv k) hk'
      refine ⟨r, ?_, ?_⟩
      · calc
          E.comp (q6 P q.toCopshHom) r = E.comp (E.comp castF qPF) r := by rw [← hq_eq]
          _ = E.comp castF (E.comp qPF r) := E.comp_assoc _ _ _
          _ = E.comp castF (E.comp castFInv k) := by rw [hr]
          _ = E.comp (E.comp castF castFInv) k := (E.comp_assoc _ _ _).symm
          _ = k := by rw [hF1, E.id_comp]
      · intro r' hr'
        apply hr_u r'
        calc
          E.comp qPF r' = E.comp (E.id _) (E.comp qPF r') := (E.id_comp _).symm
          _ = E.comp (E.comp castFInv castF) (E.comp qPF r') := by rw [← hF2]
          _ = E.comp castFInv (E.comp (E.comp castF qPF) r') := by simp only [E.comp_assoc]
          _ = E.comp castFInv (E.comp (q6 P q.toCopshHom) r') := by rw [hq_eq]
          _ = E.comp castFInv k := by rw [hr']
  have hPAF_epi : ∀ {T : E.Obj} (r₁ r₂ : E.Hom (q32 P Q.copsh) T),
      E.comp (q37 P q.toCopshHom) r₁ = E.comp (q37 P q.toCopshHom) r₂ → r₁ = r₂ := by
    have hpb := q58 hqU Q.copsh.proj (E.comp (E.pbSnd P.s A.cod) A.dom)
    let castF : E.Hom (q32 P F.copsh)
        (E.pb (E.comp (E.pbSnd P.s A.cod) A.dom) (E.comp q.toCopshHom.hom Q.copsh.proj)) :=
      E.pbLift (E.pbFst _ F.copsh.proj) (E.pbSnd _ F.copsh.proj)
        (by
          calc
            E.comp (E.pbFst _ F.copsh.proj) (E.comp (E.pbSnd P.s A.cod) A.dom)
              = E.comp (E.pbSnd _ F.copsh.proj) F.copsh.proj := E.pbComm _ _
            _ = E.comp (E.pbSnd _ F.copsh.proj) (E.comp q.toCopshHom.hom Q.copsh.proj) :=
                  congrArg (E.comp (E.pbSnd _ F.copsh.proj)) q.toCopshHom.proj_comm.symm)
    let castFInv : E.Hom (E.pb (E.comp (E.pbSnd P.s A.cod) A.dom) (E.comp q.toCopshHom.hom Q.copsh.proj))
        (q32 P F.copsh) :=
      E.pbLift (E.pbFst _ _) (E.pbSnd _ _) (by rw [E.pbComm, q.toCopshHom.proj_comm])
    have hF2 : E.comp castFInv castF = E.id _ := by
      apply E.pb_ext <;> simp only [castF, castFInv, E.comp_assoc, E.pbLift_fst, E.pbLift_snd, E.id_comp]
    let qPAF : E.Hom (E.pb (E.comp (E.pbSnd P.s A.cod) A.dom) (E.comp q.toCopshHom.hom Q.copsh.proj))
        (q32 P Q.copsh) :=
      E.pbLift (E.pbFst _ _) (E.comp (E.pbSnd _ _) q.toCopshHom.hom) (by rw [E.pbComm, E.comp_assoc])
    have hq_eq : E.comp castF qPAF = q37 P q.toCopshHom := by
      apply E.pb_ext
      · simp only [castF, qPAF, q37, E.comp_assoc, E.pbLift_fst]
      · simp only [castF, qPAF, q37, E.comp_assoc, E.pbLift_snd]
        rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbSnd _ _), E.pbLift_snd]
    intro T r₁ r₂ h
    apply q60 hpb
    calc
      E.comp qPAF r₁ = E.comp (E.comp (E.id _) qPAF) r₁ := by rw [E.id_comp]
      _ = E.comp (E.comp (E.comp castFInv castF) qPAF) r₁ := by rw [← hF2]
      _ = E.comp castFInv (E.comp (E.comp castF qPAF) r₁) := by simp only [E.comp_assoc]
      _ = E.comp castFInv (E.comp (q37 P q.toCopshHom) r₁) := by rw [hq_eq]
      _ = E.comp castFInv (E.comp (q37 P q.toCopshHom) r₂) := by rw [h]
      _ = E.comp castFInv (E.comp (E.comp castF qPAF) r₂) := by rw [← hq_eq]
      _ = E.comp (E.comp (E.comp castFInv castF) qPAF) r₂ := by simp only [E.comp_assoc]
      _ = E.comp qPAF r₂ := by rw [hF2, E.id_comp]
  refine ⟨?_, ?_⟩
  · show E.comp (q17 P φ.toCopshHom) (q17 P q.toCopshHom) =
      E.comp (q17 P ψ.toCopshHom) (q17 P q.toCopshHom)
    have hcomp := congrArg (fun m => (q49 P m).toCopshHom.hom) hQ.1
    rw [q81, q81] at hcomp
    exact hcomp
  · intro T h hh
    change E.comp (q17 P φ.toCopshHom) h = E.comp (q17 P ψ.toCopshHom) h at hh
    have hPF_eq : E.comp (q6 P φ.toCopshHom) (E.comp (q1 P F.copsh) h) =
        E.comp (q6 P ψ.toCopshHom) (E.comp (q1 P F.copsh) h) := by
      rw [← E.comp_assoc, ← q34, E.comp_assoc, hh, ← E.comp_assoc,
        q34, E.comp_assoc]
    obtain ⟨k, hk, hk_u⟩ := hPF.2 T (E.comp (q1 P F.copsh) h) hPF_eq
    have hk_coeq : E.comp (q7 P Q.copsh) k = E.comp (q8 P Q.copsh) k := by
      apply hPAF_epi
      calc
        E.comp (q37 P q.toCopshHom) (E.comp (q7 P Q.copsh) k)
          = E.comp (E.comp (q37 P q.toCopshHom) (q7 P Q.copsh)) k := (E.comp_assoc _ _ _).symm
        _ = E.comp (E.comp (q7 P F.copsh) (q6 P q.toCopshHom)) k := by rw [← q127]
        _ = E.comp (q7 P F.copsh) (E.comp (q6 P q.toCopshHom) k) := E.comp_assoc _ _ _
        _ = E.comp (q7 P F.copsh) (E.comp (q1 P F.copsh) h) := by rw [hk]
        _ = E.comp (E.comp (q7 P F.copsh) (q1 P F.copsh)) h := (E.comp_assoc _ _ _).symm
        _ = E.comp (E.comp (q8 P F.copsh) (q1 P F.copsh)) h := by rw [E.coeqComm]
        _ = E.comp (q8 P F.copsh) (E.comp (q1 P F.copsh) h) := E.comp_assoc _ _ _
        _ = E.comp (q8 P F.copsh) (E.comp (q6 P q.toCopshHom) k) := by rw [← hk]
        _ = E.comp (E.comp (q8 P F.copsh) (q6 P q.toCopshHom)) k := (E.comp_assoc _ _ _).symm
        _ = E.comp (E.comp (q37 P q.toCopshHom) (q8 P Q.copsh)) k := by rw [q126]
        _ = E.comp (q37 P q.toCopshHom) (E.comp (q8 P Q.copsh) k) := E.comp_assoc _ _ _
    let r : E.Hom (q44 P Q.copsh) T := E.coeqDesc k hk_coeq
    refine ⟨r, ?_, ?_⟩
    · apply E.coeq_ext
      show E.comp (q1 P F.copsh) (E.comp (q17 P q.toCopshHom) r) =
        E.comp (q1 P F.copsh) h
      rw [← E.comp_assoc, q34, E.comp_assoc, E.coeqPi_desc, hk]
    · intro r' hr'
      apply E.coeq_ext
      rw [E.coeqPi_desc]
      apply hk_u (E.comp (q1 P Q.copsh) r')
      rw [← E.comp_assoc, ← q34, E.comp_assoc]
      exact congrArg (E.comp (q1 P F.copsh)) hr'

private noncomputable abbrev q21 {E : BaseCat.{u}} {A B : InternalCat E}
    (P : InternalProf E A B) : IndexedCoCont E A B where
  obj := q23 P
  map := q49 P
  map_id := q156 P
  map_comp := q81 P
  reindexIso := q50 P
  reindexIso_nat := q123 P
  reindexIso_id := q129 P
  reindexIso_comp := q121 P
  sigmaIso := q114 P
  sigmaIso_nat := fun {I J} u {F G} φ => by
    apply q14
    show E.comp (q17 P φ.toCopshHom) (E.id _) = E.comp (E.id _) (q17 P φ.toCopshHom)
    rw [E.comp_id, E.id_comp]
  sigmaIso_unit := fun {I J} u F => by
    let η : IndexedCopshHom F (indexedReindex u (indexedSigma u F)) :=
      { toCopshHom :=
          { hom := E.pbLift F.idx (E.id F.copsh.val) (E.id_comp _).symm
            proj_comm := by
              show E.comp (E.pbLift F.idx (E.id F.copsh.val) _)
                  (E.comp (E.pbSnd u (E.comp F.idx u)) F.copsh.proj) = F.copsh.proj
              rw [← E.comp_assoc, E.pbLift_snd, E.id_comp]
            act_comm := by
              apply E.pb_ext
              · simp only [indexedReindex, E.comp_assoc, E.pbLift_fst]
                rw [← E.comp_assoc, E.pbLift_snd, E.comp_assoc, E.pbLift_fst, F.idx_act]
              · simp only [indexedReindex, E.comp_assoc, E.pbLift_snd, E.comp_id]
                rw [← E.comp_assoc]
                have hid :
                    E.comp
                      (E.pbLift (E.pbFst A.dom F.copsh.proj)
                        (E.comp (E.pbSnd A.dom F.copsh.proj)
                          (E.pbLift F.idx (E.id F.copsh.val) (E.id_comp _).symm))
                        (by rw [E.comp_assoc, ← E.comp_assoc (E.pbLift _ _ _), E.pbLift_snd, E.id_comp, E.pbComm]))
                      (E.pbLift (E.pbFst A.dom (E.comp (E.pbSnd u (E.comp F.idx u)) F.copsh.proj))
                        (E.comp (E.pbSnd A.dom (E.comp (E.pbSnd u (E.comp F.idx u)) F.copsh.proj))
                          (E.pbSnd u (E.comp F.idx u)))
                        (by rw [E.comp_assoc, E.pbComm])) = E.id (E.pb A.dom F.copsh.proj) := by
                  apply E.pb_ext
                  · rw [E.comp_assoc, E.pbLift_fst, E.pbLift_fst, E.id_comp]
                  · exact
                      (E.comp_assoc _ _ _).trans <|
                      (congrArg (E.comp _) (E.pbLift_snd _ _ _)).trans <|
                      (E.comp_assoc _ _ _).symm.trans <|
                      (congrArg (fun m => E.comp m _) (E.pbLift_snd _ _ _)).trans <|
                      (E.comp_assoc _ _ _).trans <|
                      (congrArg (E.comp _) (E.pbLift_snd _ _ _)).trans <|
                      (E.comp_id _).trans (E.id_comp _).symm
                rw [hid, E.id_comp] }
        idx_comm := E.pbLift_fst _ _ _ }
    show E.comp (E.comp (q17 P η.toCopshHom) (q10 P u (indexedSigma u F)))
        (E.pbSnd u (q4 P (indexedSigma u F))) = E.id (q44 P F.copsh)
    apply E.coeq_ext
    rw [E.comp_id, ← E.comp_assoc, ← E.comp_assoc, q34,
      E.comp_assoc, E.comp_assoc, ← E.comp_assoc (q1 P _), q30,
      q12, E.pbLift_snd, ← E.comp_assoc]
    have hpf : E.comp (q6 P η.toCopshHom)
        (E.pbLift (E.pbFst P.s (indexedReindex u (indexedSigma u F)).copsh.proj)
          (E.comp (E.pbSnd P.s (indexedReindex u (indexedSigma u F)).copsh.proj) (E.pbSnd u (indexedSigma u F).idx))
          (by rw [E.comp_assoc, E.pbComm])) = E.id (q22 P F.copsh) := by
      apply E.pb_ext
      · rw [E.comp_assoc, E.pbLift_fst, q6, E.pbLift_fst, E.id_comp]
      · rw [E.comp_assoc, E.pbLift_snd, ← E.comp_assoc, q6, E.pbLift_snd,
          E.comp_assoc, E.pbLift_snd, E.comp_id, E.id_comp]
    rw [hpf, E.id_comp]
  preservesCoeq := q130 P

private def q15 {E : BaseCat.{u}} {A B : InternalCat E}
    {P Q : InternalProf E A B} (α : InternalProfHom P Q) (F : InternalCopsh E A) :
    E.Hom (q22 P F) (q22 Q F) :=
  E.pbLift (E.comp (E.pbFst P.s F.proj) α.hom) (E.pbSnd P.s F.proj)
    (by rw [E.comp_assoc, α.s_comm, E.pbComm])

private def q41 {E : BaseCat.{u}} {A B : InternalCat E}
    {P Q : InternalProf E A B} (α : InternalProfHom P Q) (F : InternalCopsh E A) :
    E.Hom (q32 P F) (q32 Q F) :=
  E.pbLift
    (E.pbLift
      (E.comp (E.comp (E.pbFst (E.comp (E.pbSnd P.s A.cod) A.dom) F.proj) (E.pbFst P.s A.cod)) α.hom)
      (E.comp (E.pbFst (E.comp (E.pbSnd P.s A.cod) A.dom) F.proj) (E.pbSnd P.s A.cod))
      (by rw [E.comp_assoc, α.s_comm, E.comp_assoc, E.pbComm, E.comp_assoc]))
    (E.pbSnd (E.comp (E.pbSnd P.s A.cod) A.dom) F.proj)
    (by
      rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbSnd _ _), E.pbLift_snd, E.comp_assoc, E.pbComm])

private def q29 {E : BaseCat.{u}} {A B : InternalCat E}
    {P Q : InternalProf E A B} (α : InternalProfHom P Q) (F : InternalCopsh E A) :
    E.Hom (q44 P F) (q44 Q F) :=
  E.coeqDesc (E.comp (q15 α F) (q1 Q F))
    (by
      have h0 : E.comp (q7 P F) (q15 α F) =
          E.comp (q41 α F) (q7 Q F) := by
        apply E.pb_ext
        · calc
            E.comp (E.comp (q7 P F) (q15 α F)) (E.pbFst Q.s F.proj)
              = E.comp (q7 P F) (E.comp (q15 α F) (E.pbFst Q.s F.proj)) := E.comp_assoc _ _ _
            _ = E.comp (q7 P F) (E.comp (E.pbFst P.s F.proj) α.hom) := by
                  simp only [q15, E.pbLift_fst]
            _ = E.comp (E.comp (q7 P F) (E.pbFst P.s F.proj)) α.hom := (E.comp_assoc _ _ _).symm
            _ = E.comp (E.comp (E.pbFst _ F.proj) P.ract) α.hom := by rw [q63]
            _ = E.comp (E.pbFst _ F.proj) (E.comp P.ract α.hom) := E.comp_assoc _ _ _
            _ = E.comp (E.pbFst _ F.proj) (E.comp _ Q.ract) := by rw [α.ract_comm]
            _ = E.comp (E.comp (E.pbFst _ F.proj) _) Q.ract := (E.comp_assoc _ _ _).symm
            _ = E.comp (E.comp (q41 α F) (E.pbFst _ F.proj)) Q.ract := by
                  congr 1
                  apply E.pb_ext
                  · simp only [q41, E.comp_assoc, E.pbLift_fst]
                  · simp only [q41, E.comp_assoc, E.pbLift_snd]
                    rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbFst _ _), E.pbLift_fst, E.pbLift_snd]
            _ = E.comp (q41 α F) (E.comp (E.pbFst _ F.proj) Q.ract) := E.comp_assoc _ _ _
            _ = E.comp (q41 α F) (E.comp (q7 Q F) (E.pbFst Q.s F.proj)) := by
                  rw [← q63]
            _ = E.comp (E.comp (q41 α F) (q7 Q F)) (E.pbFst Q.s F.proj) :=
                  (E.comp_assoc _ _ _).symm
        · simp only [q15, q41, E.comp_assoc, E.pbLift_snd, q55]
      have h1 : E.comp (q8 P F) (q15 α F) =
          E.comp (q41 α F) (q8 Q F) := by
        let toAP : E.Hom (q32 P F) (E.pb A.dom F.proj) :=
          E.pbLift
            (E.comp (E.pbFst (E.comp (E.pbSnd P.s A.cod) A.dom) F.proj) (E.pbSnd P.s A.cod))
            (E.pbSnd (E.comp (E.pbSnd P.s A.cod) A.dom) F.proj)
            (by rw [E.comp_assoc, E.pbComm])
        let toAQ : E.Hom (q32 Q F) (E.pb A.dom F.proj) :=
          E.pbLift
            (E.comp (E.pbFst (E.comp (E.pbSnd Q.s A.cod) A.dom) F.proj) (E.pbSnd Q.s A.cod))
            (E.pbSnd (E.comp (E.pbSnd Q.s A.cod) A.dom) F.proj)
            (by rw [E.comp_assoc, E.pbComm])
        apply E.pb_ext
        · calc
            E.comp (E.comp (q8 P F) (q15 α F)) (E.pbFst Q.s F.proj)
              = E.comp (q8 P F) (E.comp (q15 α F) (E.pbFst Q.s F.proj)) := E.comp_assoc _ _ _
            _ = E.comp (q8 P F) (E.comp (E.pbFst P.s F.proj) α.hom) := by
                  simp only [q15, E.pbLift_fst]
            _ = E.comp (E.comp (q8 P F) (E.pbFst P.s F.proj)) α.hom := (E.comp_assoc _ _ _).symm
            _ = E.comp (E.comp (E.pbFst _ F.proj) (E.pbFst P.s A.cod)) α.hom := by rw [q65]
            _ = E.comp (E.comp (q41 α F) (E.pbFst _ F.proj)) (E.pbFst Q.s A.cod) := by
                  simp only [q41, E.comp_assoc, E.pbLift_fst]
            _ = E.comp (q41 α F) (E.comp (E.pbFst _ F.proj) (E.pbFst Q.s A.cod)) := E.comp_assoc _ _ _
            _ = E.comp (q41 α F) (E.comp (q8 Q F) (E.pbFst Q.s F.proj)) := by
                  rw [← q65]
            _ = E.comp (E.comp (q41 α F) (q8 Q F)) (E.pbFst Q.s F.proj) :=
                  (E.comp_assoc _ _ _).symm
        · calc
            E.comp (E.comp (q8 P F) (q15 α F)) (E.pbSnd Q.s F.proj)
              = E.comp (q8 P F) (E.comp (q15 α F) (E.pbSnd Q.s F.proj)) := E.comp_assoc _ _ _
            _ = E.comp (q8 P F) (E.pbSnd P.s F.proj) := by simp only [q15, E.pbLift_snd]
            _ = E.comp toAP F.act := q54 P F
            _ = E.comp (E.comp (q41 α F) toAQ) F.act := by
                  congr 1
                  apply E.pb_ext
                  · simp only [toAP, toAQ, q41, E.comp_assoc, E.pbLift_fst]
                    rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbFst _ _), E.pbLift_fst, E.pbLift_snd]
                  · simp only [toAP, toAQ, q41, E.comp_assoc, E.pbLift_snd]
            _ = E.comp (q41 α F) (E.comp toAQ F.act) := E.comp_assoc _ _ _
            _ = E.comp (q41 α F) (E.comp (q8 Q F) (E.pbSnd Q.s F.proj)) := by
                  rw [← q54]
            _ = E.comp (E.comp (q41 α F) (q8 Q F)) (E.pbSnd Q.s F.proj) :=
                  (E.comp_assoc _ _ _).symm
      rw [← E.comp_assoc, h0, E.comp_assoc, E.coeqComm, ← E.comp_assoc, ← h1, E.comp_assoc])

private lemma q52 {E : BaseCat.{u}} {A B : InternalCat E}
    {P Q : InternalProf E A B} (α : InternalProfHom P Q) (F : InternalCopsh E A) :
    E.comp (q1 P F) (q29 α F) =
    E.comp (q15 α F) (q1 Q F) :=
  E.coeqPi_desc _ _

private noncomputable def q62 {E : BaseCat.{u}} {A B : InternalCat E}
    {P Q : InternalProf E A B} (α : InternalProfHom P Q) :
    IndexedNatTrans (q21 P) (q21 Q) where
  app := fun I F =>
    { toCopshHom :=
        { hom := q29 α F.copsh
          proj_comm := by
            apply E.coeq_ext
            rw [← E.comp_assoc, q52, E.comp_assoc, q20, q20,
              ← E.comp_assoc, q15, E.pbLift_fst, E.comp_assoc, α.t_comm]
          act_comm := by
            have hpb := q58 (q57 E (q7 P F.copsh) (q8 P F.copsh))
              (q2 P F.copsh) B.dom
            apply q60 hpb
            let πP := E.pbLift (E.pbFst B.dom (E.comp (q1 P F.copsh) (q2 P F.copsh)))
              (E.comp (E.pbSnd B.dom (E.comp (q1 P F.copsh) (q2 P F.copsh))) (q1 P F.copsh))
              (by rw [E.pbComm, E.comp_assoc])
            let πQ := E.pbLift (E.pbFst B.dom (E.comp (q1 Q F.copsh) (q2 Q F.copsh)))
              (E.comp (E.pbSnd B.dom (E.comp (q1 Q F.copsh) (q2 Q F.copsh))) (q1 Q F.copsh))
              (by rw [E.pbComm, E.comp_assoc])
            let liftα : E.Hom (E.pb B.dom (E.comp (q1 P F.copsh) (q2 P F.copsh)))
                (E.pb B.dom (E.comp (q1 Q F.copsh) (q2 Q F.copsh))) :=
              E.pbLift (E.pbFst B.dom _) (E.comp (E.pbSnd B.dom _) (q15 α F.copsh))
                (by
                  calc
                    E.comp (E.pbFst B.dom _) B.dom
                      = E.comp (E.pbSnd B.dom _) (E.comp (q1 P F.copsh) (q2 P F.copsh)) := E.pbComm _ _
                    _ = E.comp (E.pbSnd B.dom _) (E.comp (E.pbFst P.s F.copsh.proj) P.t) :=
                          congrArg (E.comp (E.pbSnd B.dom _)) (q20 P F.copsh)
                    _ = E.comp (E.pbSnd B.dom _) (E.comp (E.pbFst P.s F.copsh.proj) (E.comp α.hom Q.t)) := by
                          rw [← α.t_comm]
                    _ = E.comp (E.pbSnd B.dom _) (E.comp (E.comp (E.pbFst P.s F.copsh.proj) α.hom) Q.t) :=
                          congrArg (E.comp (E.pbSnd B.dom _)) (E.comp_assoc _ _ _).symm
                    _ = E.comp (E.pbSnd B.dom _) (E.comp (E.comp (q15 α F.copsh) (E.pbFst Q.s F.copsh.proj)) Q.t) := by
                          simp only [q15, E.pbLift_fst]
                    _ = E.comp (E.pbSnd B.dom _) (E.comp (q15 α F.copsh) (E.comp (E.pbFst Q.s F.copsh.proj) Q.t)) :=
                          congrArg (E.comp (E.pbSnd B.dom _)) (E.comp_assoc _ _ _)
                    _ = E.comp (E.pbSnd B.dom _) (E.comp (q15 α F.copsh) (E.comp (q1 Q F.copsh) (q2 Q F.copsh))) :=
                          congrArg (E.comp (E.pbSnd B.dom _))
                            (congrArg (E.comp (q15 α F.copsh)) (q20 Q F.copsh).symm)
                    _ = E.comp (E.comp (E.pbSnd B.dom _) (q15 α F.copsh))
                          (E.comp (q1 Q F.copsh) (q2 Q F.copsh)) := (E.comp_assoc _ _ _).symm)
            have h1 : E.comp πP (E.pbLift (E.pbFst B.dom (q2 P F.copsh))
                (E.comp (E.pbSnd B.dom (q2 P F.copsh)) (q29 α F.copsh))
                (by
                  rw [E.comp_assoc]
                  have hp : E.comp (q29 α F.copsh) (q2 Q F.copsh) = q2 P F.copsh := by
                    apply E.coeq_ext
                    rw [← E.comp_assoc, q52, E.comp_assoc, q20, q20,
                      ← E.comp_assoc, q15, E.pbLift_fst, E.comp_assoc, α.t_comm]
                  rw [hp, E.pbComm])) = E.comp liftα πQ := by
              apply E.pb_ext
              · simp only [πP, πQ, liftα, E.comp_assoc, E.pbLift_fst]
              · simp only [πP, πQ, liftα, E.comp_assoc, E.pbLift_snd]
                rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbSnd _ _), E.pbLift_snd, E.comp_assoc,
                  q52, ← E.comp_assoc (E.pbLift _ _ _) (E.pbSnd _ _), E.pbLift_snd, E.comp_assoc]
            have h2 : E.comp (q3 P F.copsh) (q15 α F.copsh) =
                E.comp liftα (q3 Q F.copsh) := by
              apply E.pb_ext
              · calc
                  E.comp (E.comp (q3 P F.copsh) (q15 α F.copsh)) (E.pbFst Q.s F.copsh.proj)
                    = E.comp (q3 P F.copsh) (E.comp (q15 α F.copsh) (E.pbFst Q.s F.copsh.proj)) :=
                        E.comp_assoc _ _ _
                  _ = E.comp (q3 P F.copsh) (E.comp (E.pbFst P.s F.copsh.proj) α.hom) := by
                        simp only [q15, E.pbLift_fst]
                  _ = E.comp (E.comp (q3 P F.copsh) (E.pbFst P.s F.copsh.proj)) α.hom :=
                        (E.comp_assoc _ _ _).symm
                  _ = E.comp
                        (E.comp
                          (E.pbLift (E.pbFst B.dom (E.comp (q1 P F.copsh) (q2 P F.copsh)))
                            (E.comp (E.pbSnd B.dom (E.comp (q1 P F.copsh) (q2 P F.copsh))) (E.pbFst P.s F.copsh.proj))
                            (by rw [E.comp_assoc, ← q20, E.pbComm]))
                          P.lact) α.hom := by rw [q40]
                  _ = E.comp
                        (E.pbLift (E.pbFst B.dom (E.comp (q1 P F.copsh) (q2 P F.copsh)))
                          (E.comp (E.pbSnd B.dom (E.comp (q1 P F.copsh) (q2 P F.copsh))) (E.pbFst P.s F.copsh.proj))
                          (by rw [E.comp_assoc, ← q20, E.pbComm]))
                        (E.comp P.lact α.hom) := E.comp_assoc _ _ _
                  _ = E.comp
                        (E.pbLift (E.pbFst B.dom (E.comp (q1 P F.copsh) (q2 P F.copsh)))
                          (E.comp (E.pbSnd B.dom (E.comp (q1 P F.copsh) (q2 P F.copsh))) (E.pbFst P.s F.copsh.proj))
                          (by rw [E.comp_assoc, ← q20, E.pbComm]))
                        (E.comp
                          (E.pbLift (E.pbFst B.dom P.t) (E.comp (E.pbSnd B.dom P.t) α.hom)
                            (by rw [E.comp_assoc, α.t_comm, E.pbComm]))
                          Q.lact) := by rw [α.lact_comm]
                  _ = E.comp
                        (E.comp
                          (E.pbLift (E.pbFst B.dom (E.comp (q1 P F.copsh) (q2 P F.copsh)))
                            (E.comp (E.pbSnd B.dom (E.comp (q1 P F.copsh) (q2 P F.copsh))) (E.pbFst P.s F.copsh.proj))
                            (by rw [E.comp_assoc, ← q20, E.pbComm]))
                          (E.pbLift (E.pbFst B.dom P.t) (E.comp (E.pbSnd B.dom P.t) α.hom)
                            (by rw [E.comp_assoc, α.t_comm, E.pbComm])))
                        Q.lact := (E.comp_assoc _ _ _).symm
                  _ = E.comp
                        (E.comp liftα
                          (E.pbLift (E.pbFst B.dom (E.comp (q1 Q F.copsh) (q2 Q F.copsh)))
                            (E.comp (E.pbSnd B.dom (E.comp (q1 Q F.copsh) (q2 Q F.copsh))) (E.pbFst Q.s F.copsh.proj))
                            (by rw [E.comp_assoc, ← q20, E.pbComm])))
                        Q.lact := by
                        congr 1
                        apply E.pb_ext
                        · simp only [liftα, E.comp_assoc, E.pbLift_fst]
                        · rw [E.comp_assoc, E.pbLift_snd, ← E.comp_assoc, E.pbLift_snd, E.comp_assoc,
                            E.comp_assoc liftα, E.pbLift_snd, ← E.comp_assoc liftα, E.pbLift_snd,
                            E.comp_assoc, q15, E.pbLift_fst]
                  _ = E.comp liftα
                        (E.comp
                          (E.pbLift (E.pbFst B.dom (E.comp (q1 Q F.copsh) (q2 Q F.copsh)))
                            (E.comp (E.pbSnd B.dom (E.comp (q1 Q F.copsh) (q2 Q F.copsh))) (E.pbFst Q.s F.copsh.proj))
                            (by rw [E.comp_assoc, ← q20, E.pbComm]))
                          Q.lact) := E.comp_assoc _ _ _
                  _ = E.comp liftα (E.comp (q3 Q F.copsh) (E.pbFst Q.s F.copsh.proj)) := by
                        rw [← q40]
                  _ = E.comp (E.comp liftα (q3 Q F.copsh)) (E.pbFst Q.s F.copsh.proj) :=
                        (E.comp_assoc _ _ _).symm
              · calc
                  E.comp (E.comp (q3 P F.copsh) (q15 α F.copsh)) (E.pbSnd Q.s F.copsh.proj)
                    = E.comp (q3 P F.copsh) (E.comp (q15 α F.copsh) (E.pbSnd Q.s F.copsh.proj)) :=
                        E.comp_assoc _ _ _
                  _ = E.comp (q3 P F.copsh) (E.pbSnd P.s F.copsh.proj) := by
                        simp only [q15, E.pbLift_snd]
                  _ = E.comp (E.pbSnd B.dom _) (E.pbSnd P.s F.copsh.proj) := q42 P F.copsh
                  _ = E.comp (E.pbSnd B.dom _) (E.comp (q15 α F.copsh) (E.pbSnd Q.s F.copsh.proj)) := by
                        simp only [q15, E.pbLift_snd]
                  _ = E.comp (E.comp (E.pbSnd B.dom _) (q15 α F.copsh)) (E.pbSnd Q.s F.copsh.proj) :=
                        (E.comp_assoc _ _ _).symm
                  _ = E.comp (E.comp liftα (E.pbSnd B.dom _)) (E.pbSnd Q.s F.copsh.proj) := by
                        simp only [liftα, E.pbLift_snd]
                  _ = E.comp liftα (E.comp (E.pbSnd B.dom _) (E.pbSnd Q.s F.copsh.proj)) := E.comp_assoc _ _ _
                  _ = E.comp liftα (E.comp (q3 Q F.copsh) (E.pbSnd Q.s F.copsh.proj)) := by
                        rw [← q42]
                  _ = E.comp (E.comp liftα (q3 Q F.copsh)) (E.pbSnd Q.s F.copsh.proj) :=
                        (E.comp_assoc _ _ _).symm
            calc
              E.comp πP (E.comp (q16 P F.copsh) (q29 α F.copsh))
                = E.comp (E.comp πP (q16 P F.copsh)) (q29 α F.copsh) := (E.comp_assoc _ _ _).symm
              _ = E.comp (E.comp (q3 P F.copsh) (q1 P F.copsh)) (q29 α F.copsh) := by
                    rw [q47]
              _ = E.comp (q3 P F.copsh) (E.comp (q1 P F.copsh) (q29 α F.copsh)) :=
                    E.comp_assoc _ _ _
              _ = E.comp (q3 P F.copsh) (E.comp (q15 α F.copsh) (q1 Q F.copsh)) := by
                    rw [q52]
              _ = E.comp (E.comp (q3 P F.copsh) (q15 α F.copsh)) (q1 Q F.copsh) :=
                    (E.comp_assoc _ _ _).symm
              _ = E.comp (E.comp liftα (q3 Q F.copsh)) (q1 Q F.copsh) := by rw [h2]
              _ = E.comp liftα (E.comp (q3 Q F.copsh) (q1 Q F.copsh)) := E.comp_assoc _ _ _
              _ = E.comp liftα (E.comp πQ (q16 Q F.copsh)) := by rw [← q47]
              _ = E.comp (E.comp liftα πQ) (q16 Q F.copsh) := (E.comp_assoc _ _ _).symm
              _ = E.comp (E.comp πP _) (q16 Q F.copsh) := by rw [← h1]
              _ = E.comp πP (E.comp _ (q16 Q F.copsh)) := E.comp_assoc _ _ _ }
      idx_comm := by
        apply E.coeq_ext
        rw [← E.comp_assoc, q52, E.comp_assoc, q36, q36,
          ← E.comp_assoc, q15, E.pbLift_snd] }
  naturality := fun φ => by
    apply q14
    apply E.coeq_ext
    show E.comp (q1 P _) (E.comp (q17 P φ.toCopshHom) (q29 α _)) =
      E.comp (q1 P _) (E.comp (q29 α _) (q17 Q φ.toCopshHom))
    have hPF : E.comp (q6 P φ.toCopshHom) (q15 α _) =
        E.comp (q15 α _) (q6 Q φ.toCopshHom) := by
      apply E.pb_ext
      · simp only [q6, q15, E.comp_assoc, E.pbLift_fst]
        rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbFst _ _), E.pbLift_fst]
      · simp only [q6, q15, E.comp_assoc, E.pbLift_snd]
        rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbSnd _ _), E.pbLift_snd]
    calc
      E.comp (q1 P _) (E.comp (q17 P φ.toCopshHom) (q29 α _))
        = E.comp (E.comp (q1 P _) (q17 P φ.toCopshHom)) (q29 α _) :=
            (E.comp_assoc _ _ _).symm
      _ = E.comp (E.comp (q6 P φ.toCopshHom) (q1 P _)) (q29 α _) := by
            rw [q34]
      _ = E.comp (q6 P φ.toCopshHom) (E.comp (q1 P _) (q29 α _)) :=
            E.comp_assoc _ _ _
      _ = E.comp (q6 P φ.toCopshHom) (E.comp (q15 α _) (q1 Q _)) := by
            rw [q52]
      _ = E.comp (E.comp (q6 P φ.toCopshHom) (q15 α _)) (q1 Q _) :=
            (E.comp_assoc _ _ _).symm
      _ = E.comp (E.comp (q15 α _) (q6 Q φ.toCopshHom)) (q1 Q _) := by
            rw [hPF]
      _ = E.comp (q15 α _) (E.comp (q6 Q φ.toCopshHom) (q1 Q _)) :=
            E.comp_assoc _ _ _
      _ = E.comp (q15 α _) (E.comp (q1 Q _) (q17 Q φ.toCopshHom)) := by
            rw [← q34]
      _ = E.comp (E.comp (q15 α _) (q1 Q _)) (q17 Q φ.toCopshHom) :=
            (E.comp_assoc _ _ _).symm
      _ = E.comp (E.comp (q1 P _) (q29 α _)) (q17 Q φ.toCopshHom) := by
            rw [← q52]
      _ = E.comp (q1 P _) (E.comp (q29 α _) (q17 Q φ.toCopshHom)) :=
            E.comp_assoc _ _ _
  reindex_compat := fun u G => by
    apply q14
    apply E.coeq_ext
    have hidx : E.comp (q29 α G.copsh) (q4 Q G) = q4 P G := by
      apply E.coeq_ext
      rw [← E.comp_assoc, q52, E.comp_assoc, q36, q36,
        ← E.comp_assoc, q15, E.pbLift_snd]
    let rMap : E.Hom (E.pb u (q4 P G)) (E.pb u (q4 Q G)) :=
      E.pbLift (E.pbFst u (q4 P G))
        (E.comp (E.pbSnd u (q4 P G)) (q29 α G.copsh))
        (by rw [E.comp_assoc, hidx, E.pbComm])
    change E.comp (q1 P (indexedReindex u G).copsh)
        (E.comp (q29 α (indexedReindex u G).copsh) (q10 Q u G)) =
      E.comp (q1 P (indexedReindex u G).copsh)
        (E.comp (q10 P u G) rMap)
    rw [← E.comp_assoc, q52, E.comp_assoc, q30,
      ← E.comp_assoc, q30]
    let toPFG_P : E.Hom (q22 P (indexedReindex u G).copsh) (q22 P G.copsh) :=
      E.pbLift (E.pbFst P.s (indexedReindex u G).copsh.proj)
        (E.comp (E.pbSnd P.s (indexedReindex u G).copsh.proj) (E.pbSnd u G.idx))
        (by rw [E.comp_assoc, E.pbComm])
    let toPFG_Q : E.Hom (q22 Q (indexedReindex u G).copsh) (q22 Q G.copsh) :=
      E.pbLift (E.pbFst Q.s (indexedReindex u G).copsh.proj)
        (E.comp (E.pbSnd Q.s (indexedReindex u G).copsh.proj) (E.pbSnd u G.idx))
        (by rw [E.comp_assoc, E.pbComm])
    apply E.pb_ext
    · simp only [q12, q15, rMap, E.comp_assoc, E.pbLift_fst]
      rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbSnd _ _), E.pbLift_snd]
    · calc
        E.comp (E.comp (q15 α (indexedReindex u G).copsh) (q12 Q u G))
            (E.pbSnd u (q4 Q G))
          = E.comp (q15 α (indexedReindex u G).copsh) (E.comp toPFG_Q (q1 Q G.copsh)) := by
              simp only [q12, toPFG_Q, E.comp_assoc, E.pbLift_snd]
        _ = E.comp (E.comp (q15 α (indexedReindex u G).copsh) toPFG_Q) (q1 Q G.copsh) :=
              (E.comp_assoc _ _ _).symm
        _ = E.comp (E.comp toPFG_P (q15 α G.copsh)) (q1 Q G.copsh) := by
              congr 1
              apply E.pb_ext
              · simp only [toPFG_P, toPFG_Q, q15, E.comp_assoc, E.pbLift_fst]
                rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbFst _ _), E.pbLift_fst]
              · simp only [toPFG_P, toPFG_Q, q15, E.comp_assoc, E.pbLift_snd]
                rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbSnd _ _), E.pbLift_snd]
        _ = E.comp toPFG_P (E.comp (q15 α G.copsh) (q1 Q G.copsh)) := E.comp_assoc _ _ _
        _ = E.comp toPFG_P (E.comp (q1 P G.copsh) (q29 α G.copsh)) := by
              rw [← q52]
        _ = E.comp (E.comp toPFG_P (q1 P G.copsh)) (q29 α G.copsh) := (E.comp_assoc _ _ _).symm
        _ = E.comp (E.comp (q12 P u G) (E.pbSnd u (q4 P G)))
              (q29 α G.copsh) := by
              simp only [q12, toPFG_P, E.pbLift_snd]
        _ = E.comp (q12 P u G)
              (E.comp (E.pbSnd u (q4 P G)) (q29 α G.copsh)) := E.comp_assoc _ _ _
        _ = E.comp (E.comp (q12 P u G) rMap) (E.pbSnd u (q4 Q G)) := by
              simp only [rMap, E.comp_assoc, E.pbLift_snd]
  sigma_compat := fun u F => by
    apply q14
    show E.comp (q29 α F.copsh) (E.id _) = E.comp (E.id _) (q29 α F.copsh)
    rw [E.comp_id, E.id_comp]

private def q5 {E : BaseCat.{u}} {A : InternalCat E} {I J K : E.Obj}
    (u : E.Hom I J) (v : E.Hom J K) (G : IndexedCopsh E A K) :
    IndexedCopshHom (indexedReindex u (indexedReindex v G)) (indexedReindex (E.comp u v) G) where
  toCopshHom :=
    { hom := E.pbLift (E.pbFst u _) (E.comp (E.pbSnd u _) (E.pbSnd v G.idx))
        (by rw [E.comp_assoc, ← E.pbComm v G.idx, ← E.comp_assoc, ← E.comp_assoc, E.pbComm u _, E.comp_assoc])
      proj_comm := by
        show E.comp (E.pbLift _ _ _) (E.comp (E.pbSnd (E.comp u v) G.idx) G.copsh.proj) =
          E.comp (E.pbSnd u (indexedReindex v G).idx) (E.comp (E.pbSnd v G.idx) G.copsh.proj)
        rw [← E.comp_assoc, E.pbLift_snd, E.comp_assoc]
      act_comm := by
        apply E.pb_ext
        · simp only [indexedReindex, E.comp_assoc, E.pbLift_fst]
          rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbSnd _ _), E.pbLift_snd, E.comp_assoc, E.pbLift_fst]
        · simp only [indexedReindex, E.comp_assoc, E.pbLift_snd]
          calc
            E.comp (E.pbLift _ _ _) (E.comp (E.pbSnd u _) (E.pbSnd v G.idx))
              = E.comp (E.comp (E.pbLift _ _ _) (E.pbSnd u _)) (E.pbSnd v G.idx) := (E.comp_assoc _ _ _).symm
            _ = E.comp (E.comp (E.pbLift _ _ _) (E.pbLift _ _ _)) (E.pbSnd v G.idx) := by rw [E.pbLift_snd]
            _ = E.comp (E.pbLift _ _ _) (E.comp (E.pbLift _ _ _) (E.pbSnd v G.idx)) := E.comp_assoc _ _ _
            _ = E.comp (E.pbLift _ _ _) (E.comp (E.pbLift _ _ _) G.copsh.act) := by rw [E.pbLift_snd]
            _ = E.comp (E.comp (E.pbLift _ _ _) (E.pbLift _ _ _)) G.copsh.act := (E.comp_assoc _ _ _).symm
            _ = E.comp (E.comp (E.pbLift _ _ _) (E.pbLift _ _ _)) G.copsh.act := by
                  congr 1
                  apply E.pb_ext
                  · simp only [E.comp_assoc, E.pbLift_fst]
                  · simp only [E.comp_assoc, E.pbLift_snd]
                    symm
                    calc
                      E.comp (E.pbLift _ _ _) (E.comp (E.pbSnd _ _) (E.pbSnd (E.comp u v) G.idx))
                        = E.comp (E.comp (E.pbLift _ _ _) (E.pbSnd _ _)) (E.pbSnd (E.comp u v) G.idx) := (E.comp_assoc _ _ _).symm
                      _ = E.comp (E.comp (E.pbSnd _ _) (E.pbLift _ _ _)) (E.pbSnd (E.comp u v) G.idx) := by rw [E.pbLift_snd]
                      _ = E.comp (E.pbSnd _ _) (E.comp (E.pbLift _ _ _) (E.pbSnd (E.comp u v) G.idx)) := E.comp_assoc _ _ _
                      _ = E.comp (E.pbSnd _ _) (E.comp (E.pbSnd u _) (E.pbSnd v G.idx)) := by rw [E.pbLift_snd]
                      _ = E.comp (E.comp (E.pbSnd _ _) (E.pbSnd u _)) (E.pbSnd v G.idx) := (E.comp_assoc _ _ _).symm
                      _ = E.comp (E.comp (E.pbLift _ _ _) (E.pbSnd A.dom (E.comp (E.pbSnd v G.idx) G.copsh.proj))) (E.pbSnd v G.idx) := by rw [E.pbLift_snd]
                      _ = E.comp (E.pbLift _ _ _) (E.comp (E.pbSnd A.dom (E.comp (E.pbSnd v G.idx) G.copsh.proj)) (E.pbSnd v G.idx)) := E.comp_assoc _ _ _
            _ = E.comp (E.pbLift _ _ _) (E.comp (E.pbLift _ _ _) G.copsh.act) := E.comp_assoc _ _ _ }
  idx_comm := E.pbLift_fst _ _ _

private def q73 {E : BaseCat.{u}} {A : InternalCat E} {I : E.Obj}
    (G : IndexedCopsh E A I) :
    IndexedCopshHom (indexedReindex (E.id I) G) G where
  toCopshHom :=
    { hom := E.pbSnd (E.id I) G.idx
      proj_comm := rfl
      act_comm := by rw [E.pbLift_snd] }
  idx_comm := by rw [← E.pbComm, E.comp_id]

private def q18 {E : BaseCat.{u}} (A : InternalCat E) :
    IndexedCopshHom (indexedReindex A.cod (genericYoneda E A))
      (indexedReindex A.dom (genericYoneda E A)) where
  toCopshHom :=
    { hom :=
        E.pbLift (E.pbFst A.cod (genericYoneda E A).idx)
          (E.comp (q9 A.cod (genericYoneda E A).idx) A.comp)
          (by
            show E.comp (E.pbFst A.cod A.dom) A.dom = E.comp (E.comp (q9 A.cod A.dom) A.comp) A.dom
            rw [E.comp_assoc, A.comp_dom, ← E.comp_assoc]
            simp only [q9, E.pbLift_snd])
      proj_comm := by
        simp only [indexedReindex, genericYoneda]
        rw [← E.comp_assoc, E.pbLift_snd, E.comp_assoc, A.comp_cod, ← E.comp_assoc]
        simp only [q9, E.pbLift_fst]
      act_comm := by
        let yc : E.Hom (indexedReindex A.cod (genericYoneda E A)).copsh.val
            (indexedReindex A.dom (genericYoneda E A)).copsh.val :=
          E.pbLift (E.pbFst A.cod (genericYoneda E A).idx)
            (E.comp (q9 A.cod (genericYoneda E A).idx) A.comp)
            (by
              show E.comp (E.pbFst A.cod A.dom) A.dom = E.comp (E.comp (q9 A.cod A.dom) A.comp) A.dom
              rw [E.comp_assoc, A.comp_dom, ← E.comp_assoc]
              simp only [q9, E.pbLift_snd])
        have hyc_proj : E.comp yc (indexedReindex A.dom (genericYoneda E A)).copsh.proj =
            (indexedReindex A.cod (genericYoneda E A)).copsh.proj := by
          simp only [yc, indexedReindex, genericYoneda]
          rw [← E.comp_assoc, E.pbLift_snd, E.comp_assoc, A.comp_cod, ← E.comp_assoc]
          simp only [q9, E.pbLift_fst]
        let liftYC : E.Hom (E.pb A.dom (indexedReindex A.cod (genericYoneda E A)).copsh.proj)
            (E.pb A.dom (indexedReindex A.dom (genericYoneda E A)).copsh.proj) :=
          E.pbLift (E.pbFst A.dom _) (E.comp (E.pbSnd A.dom _) yc)
            (by rw [E.comp_assoc, hyc_proj, E.pbComm])
        apply E.pb_ext
        · calc
            E.comp (E.comp (indexedReindex A.cod (genericYoneda E A)).copsh.act yc)
                (E.pbFst A.dom (genericYoneda E A).idx)
              = E.comp (indexedReindex A.cod (genericYoneda E A)).copsh.act
                  (E.comp yc (E.pbFst A.dom (genericYoneda E A).idx)) := E.comp_assoc _ _ _
            _ = E.comp (indexedReindex A.cod (genericYoneda E A)).copsh.act
                  (E.pbFst A.cod (genericYoneda E A).idx) := by simp only [yc, E.pbLift_fst]
            _ = E.comp (E.pbSnd A.dom (indexedReindex A.cod (genericYoneda E A)).copsh.proj)
                  (E.pbFst A.cod (genericYoneda E A).idx) := by simp only [indexedReindex, E.pbLift_fst]
            _ = E.comp (E.pbSnd A.dom (indexedReindex A.cod (genericYoneda E A)).copsh.proj)
                  (E.comp yc (E.pbFst A.dom (genericYoneda E A).idx)) := by simp only [yc, E.pbLift_fst]
            _ = E.comp (E.comp (E.pbSnd A.dom (indexedReindex A.cod (genericYoneda E A)).copsh.proj) yc)
                  (E.pbFst A.dom (genericYoneda E A).idx) := (E.comp_assoc _ _ _).symm
            _ = E.comp (E.comp liftYC (E.pbSnd A.dom (indexedReindex A.dom (genericYoneda E A)).copsh.proj))
                  (E.pbFst A.dom (genericYoneda E A).idx) := by simp only [liftYC, E.pbLift_snd]
            _ = E.comp liftYC (E.comp (E.pbSnd A.dom (indexedReindex A.dom (genericYoneda E A)).copsh.proj)
                  (E.pbFst A.dom (genericYoneda E A).idx)) := E.comp_assoc _ _ _
            _ = E.comp liftYC (E.comp (indexedReindex A.dom (genericYoneda E A)).copsh.act
                  (E.pbFst A.dom (genericYoneda E A).idx)) := by simp only [indexedReindex, E.pbLift_fst]
            _ = E.comp (E.comp liftYC (indexedReindex A.dom (genericYoneda E A)).copsh.act)
                  (E.pbFst A.dom (genericYoneda E A).idx) := (E.comp_assoc _ _ _).symm
        · let toA2 : E.Hom (E.pb A.dom (indexedReindex A.cod (genericYoneda E A)).copsh.proj)
              (E.pb A.dom (E.comp (E.pbFst A.dom A.cod) A.cod)) :=
            E.pbLift (E.pbFst A.dom _)
              (E.comp (E.pbSnd A.dom _) (q9 A.cod (genericYoneda E A).idx))
              (by
                show E.comp (E.pbFst A.dom (E.comp (E.pbSnd A.cod A.dom) A.cod)) A.dom =
                  E.comp (E.comp (E.pbSnd A.dom (E.comp (E.pbSnd A.cod A.dom) A.cod)) (q9 A.cod A.dom))
                    (E.comp (E.pbFst A.dom A.cod) A.cod)
                rw [E.comp_assoc, ← E.comp_assoc (q9 _ _) (E.pbFst _ _)]
                simp only [q9, E.pbLift_fst, E.pbComm])
          let midL : E.Hom (E.pb A.dom (E.comp (E.pbFst A.dom A.cod) A.cod)) (E.pb A.dom A.cod) :=
            E.pbLift
              (E.comp
                (E.pbLift (E.pbFst A.dom (E.comp (E.pbFst A.dom A.cod) A.cod))
                  (E.comp (E.pbSnd A.dom (E.comp (E.pbFst A.dom A.cod) A.cod)) (E.pbFst A.dom A.cod))
                  (by rw [E.comp_assoc, ← E.pbComm]))
                A.comp)
              (E.comp (E.pbSnd A.dom (E.comp (E.pbFst A.dom A.cod) A.cod)) (E.pbSnd A.dom A.cod))
              (by rw [E.comp_assoc, A.comp_dom, ← E.comp_assoc, E.pbLift_snd, E.comp_assoc, E.pbComm, E.comp_assoc])
          let midR : E.Hom (E.pb A.dom (E.comp (E.pbFst A.dom A.cod) A.cod)) (E.pb A.dom A.cod) :=
            E.pbLift (E.pbFst A.dom (E.comp (E.pbFst A.dom A.cod) A.cod))
              (E.comp (E.pbSnd A.dom (E.comp (E.pbFst A.dom A.cod) A.cod)) A.comp)
              (by rw [E.comp_assoc, A.comp_cod, ← E.pbComm])
          have hL : E.comp (E.comp (indexedReindex A.cod (genericYoneda E A)).copsh.act yc)
              (E.pbSnd A.dom (genericYoneda E A).idx) =
              E.comp (E.comp toA2 midL) A.comp := by
            dsimp only [genericYoneda]
            calc
              E.comp (E.comp (indexedReindex A.cod (genericYoneda E A)).copsh.act yc)
                  (E.pbSnd A.dom A.dom)
                = E.comp (indexedReindex A.cod (genericYoneda E A)).copsh.act
                    (E.comp yc (E.pbSnd A.dom A.dom)) := E.comp_assoc _ _ _
              _ = E.comp (indexedReindex A.cod (genericYoneda E A)).copsh.act
                    (E.comp (q9 A.cod A.dom) A.comp) := by simp only [yc, genericYoneda, E.pbLift_snd]
              _ = E.comp (E.comp (indexedReindex A.cod (genericYoneda E A)).copsh.act
                    (q9 A.cod A.dom)) A.comp := (E.comp_assoc _ _ _).symm
              _ = E.comp (E.comp toA2 midL) A.comp := by
                    congr 1
                    apply E.pb_ext
                    · calc
                        E.comp (E.comp (indexedReindex A.cod (genericYoneda E A)).copsh.act
                            (q9 A.cod A.dom)) (E.pbFst A.dom A.cod)
                          = E.comp (indexedReindex A.cod (genericYoneda E A)).copsh.act
                              (E.comp (q9 A.cod A.dom) (E.pbFst A.dom A.cod)) := E.comp_assoc _ _ _
                        _ = E.comp (indexedReindex A.cod (genericYoneda E A)).copsh.act
                              (E.pbSnd A.cod A.dom) := by dsimp only [genericYoneda, indexedReindex]; rw [q27]
                        _ = E.comp (E.comp toA2 (E.pbLift (E.pbFst A.dom (E.comp (E.pbFst A.dom A.cod) A.cod))
                              (E.comp (E.pbSnd A.dom (E.comp (E.pbFst A.dom A.cod) A.cod)) (E.pbFst A.dom A.cod))
                              (by rw [E.comp_assoc, ← E.pbComm]))) A.comp := by
                              let aSnd : E.Hom (E.pb A.dom (indexedReindex A.cod (genericYoneda E A)).copsh.proj)
                                  (E.pb A.dom A.cod) :=
                                E.pbLift (E.pbFst A.dom _)
                                  (E.comp (E.pbSnd A.dom _) (E.pbSnd A.cod A.dom))
                                  (by dsimp only [genericYoneda]; rw [E.comp_assoc, E.pbComm])
                              have hactSnd : E.comp (indexedReindex A.cod (genericYoneda E A)).copsh.act
                                  (E.pbSnd A.cod A.dom) = E.comp aSnd A.comp := by
                                simp only [indexedReindex, genericYoneda, aSnd, E.pbLift_snd]
                              rw [hactSnd]
                              congr 1
                              apply E.pb_ext
                              · simp only [aSnd, toA2, E.comp_assoc, E.pbLift_fst]
                              · calc
                                  E.comp aSnd (E.pbSnd A.dom A.cod)
                                    = E.comp (E.pbSnd A.dom (indexedReindex A.cod (genericYoneda E A)).copsh.proj)
                                        (E.pbSnd A.cod A.dom) := E.pbLift_snd _ _ _
                                  _ = E.comp (E.pbSnd A.dom (indexedReindex A.cod (genericYoneda E A)).copsh.proj)
                                        (E.comp (q9 A.cod A.dom) (E.pbFst A.dom A.cod)) := by
                                        dsimp only [genericYoneda, indexedReindex]; rw [← q27]
                                  _ = E.comp (E.comp (E.pbSnd A.dom (indexedReindex A.cod (genericYoneda E A)).copsh.proj)
                                        (q9 A.cod A.dom)) (E.pbFst A.dom A.cod) :=
                                        (E.comp_assoc _ _ _).symm
                                  _ = E.comp (E.comp toA2 (E.pbSnd A.dom _)) (E.pbFst A.dom A.cod) :=
                                        congrArg (fun m => E.comp m (E.pbFst A.dom A.cod)) (E.pbLift_snd _ _ _).symm
                                  _ = E.comp (E.comp toA2 (E.pbLift _ _ _)) (E.pbSnd A.dom A.cod) := by
                                        rw [E.comp_assoc, E.comp_assoc, E.pbLift_snd]
                        _ = E.comp toA2 (E.comp midL (E.pbFst A.dom A.cod)) := by
                              simp only [midL, E.comp_assoc, E.pbLift_fst]
                        _ = E.comp (E.comp toA2 midL) (E.pbFst A.dom A.cod) := (E.comp_assoc _ _ _).symm
                    · calc
                        E.comp (E.comp (indexedReindex A.cod (genericYoneda E A)).copsh.act
                            (q9 A.cod A.dom)) (E.pbSnd A.dom A.cod)
                          = E.comp (indexedReindex A.cod (genericYoneda E A)).copsh.act
                              (E.comp (q9 A.cod A.dom) (E.pbSnd A.dom A.cod)) := E.comp_assoc _ _ _
                        _ = E.comp (indexedReindex A.cod (genericYoneda E A)).copsh.act
                              (E.pbFst A.cod A.dom) := by dsimp only [genericYoneda, indexedReindex]; rw [q31]
                        _ = E.comp (E.pbSnd A.dom (indexedReindex A.cod (genericYoneda E A)).copsh.proj)
                              (E.pbFst A.cod A.dom) := by
                              simp only [indexedReindex, genericYoneda, E.pbLift_fst]
                        _ = E.comp (E.pbSnd A.dom (indexedReindex A.cod (genericYoneda E A)).copsh.proj)
                              (E.comp (q9 A.cod A.dom) (E.pbSnd A.dom A.cod)) := by
                              dsimp only [genericYoneda, indexedReindex]; rw [← q31]
                        _ = E.comp (E.comp (E.pbSnd A.dom (indexedReindex A.cod (genericYoneda E A)).copsh.proj)
                              (q9 A.cod A.dom)) (E.pbSnd A.dom A.cod) :=
                              (E.comp_assoc _ _ _).symm
                        _ = E.comp (E.comp toA2 (E.pbSnd A.dom _)) (E.pbSnd A.dom A.cod) :=
                              congrArg (fun m => E.comp m (E.pbSnd A.dom A.cod)) (E.pbLift_snd _ _ _).symm
                        _ = E.comp toA2 (E.comp (E.pbSnd A.dom _) (E.pbSnd A.dom A.cod)) := E.comp_assoc _ _ _
                        _ = E.comp toA2 (E.comp midL (E.pbSnd A.dom A.cod)) := by simp only [midL, E.pbLift_snd]
                        _ = E.comp (E.comp toA2 midL) (E.pbSnd A.dom A.cod) := (E.comp_assoc _ _ _).symm
          have hR : E.comp (E.comp liftYC (indexedReindex A.dom (genericYoneda E A)).copsh.act)
              (E.pbSnd A.dom (genericYoneda E A).idx) =
              E.comp (E.comp toA2 midR) A.comp := by
            dsimp only [genericYoneda]
            calc
              E.comp (E.comp liftYC (indexedReindex A.dom (genericYoneda E A)).copsh.act)
                  (E.pbSnd A.dom A.dom)
                = E.comp liftYC (E.comp (indexedReindex A.dom (genericYoneda E A)).copsh.act
                    (E.pbSnd A.dom A.dom)) := E.comp_assoc _ _ _
              _ = E.comp (E.comp toA2 midR) A.comp := by
                    let aSnd : E.Hom (E.pb A.dom (indexedReindex A.dom (genericYoneda E A)).copsh.proj)
                        (E.pb A.dom A.cod) :=
                      E.pbLift (E.pbFst A.dom _)
                        (E.comp (E.pbSnd A.dom _) (E.pbSnd A.dom (genericYoneda E A).idx))
                        (by dsimp only [genericYoneda]; rw [E.comp_assoc, E.pbComm])
                    have hactSnd : E.comp (indexedReindex A.dom (genericYoneda E A)).copsh.act
                        (E.pbSnd A.dom A.dom) = E.comp aSnd A.comp := by
                      simp only [indexedReindex, genericYoneda, aSnd, E.pbLift_snd]
                    rw [hactSnd, ← E.comp_assoc]
                    congr 1
                    apply E.pb_ext
                    · simp only [liftYC, aSnd, toA2, midR, E.comp_assoc, E.pbLift_fst]
                    · exact
                        (E.comp_assoc _ _ _).trans <|
                        (congrArg (E.comp liftYC) (E.pbLift_snd _ _ _)).trans <|
                        (E.comp_assoc _ _ _).symm.trans <|
                        (congrArg (fun m => E.comp m _) (E.pbLift_snd _ _ _)).trans <|
                        (E.comp_assoc _ _ _).trans <|
                        (congrArg (E.comp _) (E.pbLift_snd _ _ _)).trans <|
                        (E.comp_assoc _ _ _).symm.trans <|
                        (congrArg (fun m => E.comp m A.comp) (E.pbLift_snd _ _ _).symm).trans <|
                        (E.comp_assoc _ _ _).trans <|
                        (congrArg (E.comp toA2) (E.pbLift_snd _ _ _).symm).trans <|
                        (E.comp_assoc _ _ _).symm
          show E.comp (E.comp (indexedReindex A.cod (genericYoneda E A)).copsh.act yc)
              (E.pbSnd A.dom (genericYoneda E A).idx) =
            E.comp (E.comp liftYC (indexedReindex A.dom (genericYoneda E A)).copsh.act)
              (E.pbSnd A.dom (genericYoneda E A).idx)
          rw [hL, hR, E.comp_assoc, E.comp_assoc]
          congr 1
          exact A.comp_assoc.symm }
  idx_comm := E.pbLift_fst _ _ _

private lemma q84 {E : BaseCat.{u}} (A : InternalCat E) :
    E.comp (q18 A).toCopshHom.hom (E.pbSnd A.dom (genericYoneda E A).idx) =
      E.comp (q9 A.cod (genericYoneda E A).idx) A.comp :=
  E.pbLift_snd _ _ _

private def q25 {E : BaseCat.{u}} {A B : InternalCat E}
    (F : IndexedCoCont E A B) :
    IndexedCopshHom
      (indexedReindex A.cod (F.obj A.obj (genericYoneda E A)))
      (indexedReindex A.dom (F.obj A.obj (genericYoneda E A))) :=
  IndexedCopshHom.comp (F.reindexIso A.cod (genericYoneda E A)).inv
    (IndexedCopshHom.comp (F.map (q18 A)) (F.reindexIso A.dom (genericYoneda E A)).hom)

private def q39 {E : BaseCat.{u}} {A B : InternalCat E}
    (F : IndexedCoCont E A B) :
    E.Hom (E.pb (F.obj A.obj (genericYoneda E A)).idx A.cod)
      (F.obj A.obj (genericYoneda E A)).copsh.val :=
  E.comp (q9 (F.obj A.obj (genericYoneda E A)).idx A.cod)
    (E.comp (q25 F).toCopshHom.hom
      (E.pbSnd A.dom (F.obj A.obj (genericYoneda E A)).idx))

private lemma q116 {E : BaseCat.{u}} {A B : InternalCat E}
    (F : IndexedCoCont E A B) :
    E.comp (q39 F) (F.obj A.obj (genericYoneda E A)).idx =
    E.comp (E.pbSnd (F.obj A.obj (genericYoneda E A)).idx A.cod) A.dom := by
  let FY := F.obj A.obj (genericYoneda E A)
  calc
    E.comp (q39 F) FY.idx
      = E.comp (q9 FY.idx A.cod) (E.comp (q25 F).toCopshHom.hom (E.comp (E.pbSnd A.dom FY.idx) FY.idx)) := by
          simp only [FY, q39, E.comp_assoc]
    _ = E.comp (q9 FY.idx A.cod) (E.comp (q25 F).toCopshHom.hom (E.comp (E.pbFst A.dom FY.idx) A.dom)) := by
          rw [← E.pbComm]
    _ = E.comp (q9 FY.idx A.cod) (E.comp (E.comp (q25 F).toCopshHom.hom (E.pbFst A.dom FY.idx)) A.dom) :=
          congrArg (E.comp _) (E.comp_assoc _ _ _).symm
    _ = E.comp (q9 FY.idx A.cod) (E.comp (E.pbFst A.cod FY.idx) A.dom) := by
          rw [(q25 F).idx_comm]
    _ = E.comp (E.comp (q9 FY.idx A.cod) (E.pbFst A.cod FY.idx)) A.dom := (E.comp_assoc _ _ _).symm
    _ = E.comp (E.pbSnd FY.idx A.cod) A.dom := by simp only [q9, E.pbLift_fst]

private lemma q135 {E : BaseCat.{u}} {A B : InternalCat E}
    (F : IndexedCoCont E A B) :
    E.comp (q39 F) (F.obj A.obj (genericYoneda E A)).copsh.proj =
    E.comp (E.pbFst (F.obj A.obj (genericYoneda E A)).idx A.cod)
      (F.obj A.obj (genericYoneda E A)).copsh.proj := by
  let FY := F.obj A.obj (genericYoneda E A)
  calc
    E.comp (q39 F) FY.copsh.proj
      = E.comp (q9 FY.idx A.cod)
          (E.comp (q25 F).toCopshHom.hom (indexedReindex A.dom FY).copsh.proj) := by
          simp only [FY, q39, E.comp_assoc]
    _ = E.comp (q9 FY.idx A.cod) (E.comp (E.pbSnd A.cod FY.idx) FY.copsh.proj) := by
          rw [(q25 F).toCopshHom.proj_comm]
    _ = E.comp (E.comp (q9 FY.idx A.cod) (E.pbSnd A.cod FY.idx)) FY.copsh.proj := (E.comp_assoc _ _ _).symm
    _ = E.comp (E.pbFst FY.idx A.cod) FY.copsh.proj := by simp only [q9, E.pbLift_snd]

private lemma q153 {E : BaseCat.{u}} {A B : InternalCat E}
    (F : IndexedCoCont E A B) :
    let FY := F.obj A.obj (genericYoneda E A)
    E.comp
      (E.pbLift
        (E.comp (E.pbFst (E.comp (E.pbSnd B.dom FY.copsh.proj) FY.idx) A.cod) FY.copsh.act)
        (E.pbSnd (E.comp (E.pbSnd B.dom FY.copsh.proj) FY.idx) A.cod)
        (by rw [E.comp_assoc, FY.idx_act, E.pbComm]))
      (q39 F) =
    E.comp
      (E.pbLift
        (E.comp (E.pbFst (E.comp (E.pbSnd B.dom FY.copsh.proj) FY.idx) A.cod) (E.pbFst B.dom FY.copsh.proj))
        (E.comp
          (E.pbLift
            (E.comp (E.pbFst (E.comp (E.pbSnd B.dom FY.copsh.proj) FY.idx) A.cod) (E.pbSnd B.dom FY.copsh.proj))
            (E.pbSnd (E.comp (E.pbSnd B.dom FY.copsh.proj) FY.idx) A.cod)
            (by rw [E.comp_assoc, E.pbComm]))
          (q39 F))
        (by rw [E.comp_assoc, E.comp_assoc, q135, ← E.comp_assoc (E.pbLift _ _ _), E.pbLift_fst, E.comp_assoc, E.pbComm]))
      FY.copsh.act := by
  intro FY
  let lhsLift : E.Hom (E.pb (E.comp (E.pbSnd B.dom FY.copsh.proj) FY.idx) A.cod) (E.pb FY.idx A.cod) :=
    E.pbLift
      (E.comp (E.pbFst (E.comp (E.pbSnd B.dom FY.copsh.proj) FY.idx) A.cod) FY.copsh.act)
      (E.pbSnd (E.comp (E.pbSnd B.dom FY.copsh.proj) FY.idx) A.cod)
      (by rw [E.comp_assoc, FY.idx_act, E.pbComm])
  let rhsInner : E.Hom (E.pb (E.comp (E.pbSnd B.dom FY.copsh.proj) FY.idx) A.cod) (E.pb FY.idx A.cod) :=
    E.pbLift
      (E.comp (E.pbFst (E.comp (E.pbSnd B.dom FY.copsh.proj) FY.idx) A.cod) (E.pbSnd B.dom FY.copsh.proj))
      (E.pbSnd (E.comp (E.pbSnd B.dom FY.copsh.proj) FY.idx) A.cod)
      (by rw [E.comp_assoc, E.pbComm])
  let rhsLift : E.Hom (E.pb (E.comp (E.pbSnd B.dom FY.copsh.proj) FY.idx) A.cod) (E.pb B.dom FY.copsh.proj) :=
    E.pbLift
      (E.comp (E.pbFst (E.comp (E.pbSnd B.dom FY.copsh.proj) FY.idx) A.cod) (E.pbFst B.dom FY.copsh.proj))
      (E.comp rhsInner (q39 F))
      (by
        dsimp only [FY]
        rw [E.comp_assoc, E.comp_assoc, q135, ← E.comp_assoc rhsInner, E.pbLift_fst, E.comp_assoc, E.pbComm])
  let toB : E.Hom (E.pb (E.comp (E.pbSnd B.dom FY.copsh.proj) FY.idx) A.cod)
      (E.pb B.dom (indexedReindex A.cod FY).copsh.proj) :=
    E.pbLift
      (E.comp (E.pbFst _ A.cod) (E.pbFst B.dom FY.copsh.proj))
      (E.pbLift (E.pbSnd _ A.cod) (E.comp (E.pbFst _ A.cod) (E.pbSnd B.dom FY.copsh.proj))
        (by rw [E.comp_assoc, ← E.pbComm]))
      (by
        show E.comp (E.comp (E.pbFst _ A.cod) (E.pbFst B.dom FY.copsh.proj)) B.dom =
          E.comp (E.pbLift _ _ _) (E.comp (E.pbSnd A.cod FY.idx) FY.copsh.proj)
        rw [← E.comp_assoc, E.pbLift_snd, E.comp_assoc, E.comp_assoc, E.pbComm])
  let liftTheta : E.Hom (E.pb B.dom (indexedReindex A.cod FY).copsh.proj)
      (E.pb B.dom (indexedReindex A.dom FY).copsh.proj) :=
    E.pbLift (E.pbFst B.dom (indexedReindex A.cod FY).copsh.proj)
      (E.comp (E.pbSnd B.dom (indexedReindex A.cod FY).copsh.proj) (q25 F).toCopshHom.hom)
      (by rw [E.comp_assoc, (q25 F).toCopshHom.proj_comm, E.pbComm])
  let liftSnd : E.Hom (E.pb B.dom (indexedReindex A.dom FY).copsh.proj) (E.pb B.dom FY.copsh.proj) :=
    E.pbLift (E.pbFst B.dom (indexedReindex A.dom FY).copsh.proj)
      (E.comp (E.pbSnd B.dom (indexedReindex A.dom FY).copsh.proj) (E.pbSnd A.dom FY.idx))
      (by rw [E.comp_assoc, E.pbComm])
  have hL : E.comp toB (indexedReindex A.cod FY).copsh.act =
      E.comp lhsLift (q9 FY.idx A.cod) := by
    apply E.pb_ext
    · simp only [toB, lhsLift, q9, indexedReindex, E.comp_assoc, E.pbLift_fst, E.pbLift_snd]
      rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbSnd _ _), E.pbLift_snd, E.pbLift_fst]
    · let liftSndCod : E.Hom (E.pb B.dom (indexedReindex A.cod FY).copsh.proj) (E.pb B.dom FY.copsh.proj) :=
        E.pbLift (E.pbFst B.dom (indexedReindex A.cod FY).copsh.proj)
          (E.comp (E.pbSnd B.dom (indexedReindex A.cod FY).copsh.proj) (E.pbSnd A.cod FY.idx))
          (by rw [E.comp_assoc, E.pbComm])
      calc
        E.comp (E.comp toB (indexedReindex A.cod FY).copsh.act) (E.pbSnd A.cod FY.idx)
          = E.comp toB (E.comp (indexedReindex A.cod FY).copsh.act (E.pbSnd A.cod FY.idx)) := E.comp_assoc _ _ _
        _ = E.comp toB (E.comp liftSndCod FY.copsh.act) := by
              simp only [indexedReindex, liftSndCod, E.pbLift_snd]
        _ = E.comp (E.comp toB liftSndCod) FY.copsh.act := (E.comp_assoc _ _ _).symm
        _ = E.comp (E.pbFst (E.comp (E.pbSnd B.dom FY.copsh.proj) FY.idx) A.cod) FY.copsh.act := by
              congr 1
              apply E.pb_ext
              · simp only [toB, liftSndCod, E.comp_assoc, E.pbLift_fst]
              · calc
                  E.comp (E.comp toB liftSndCod) (E.pbSnd B.dom FY.copsh.proj)
                    = E.comp toB (E.comp liftSndCod (E.pbSnd B.dom FY.copsh.proj)) := E.comp_assoc _ _ _
                  _ = E.comp toB (E.comp (E.pbSnd B.dom _) (E.pbSnd A.cod FY.idx)) := by
                        simp only [liftSndCod, E.pbLift_snd]
                  _ = E.comp (E.comp toB (E.pbSnd B.dom _)) (E.pbSnd A.cod FY.idx) := (E.comp_assoc _ _ _).symm
                  _ = E.comp (E.pbFst _ A.cod) (E.pbSnd B.dom FY.copsh.proj) := by
                        simp only [toB, E.pbLift_snd]
        _ = E.comp lhsLift (E.pbFst FY.idx A.cod) := by simp only [lhsLift, E.pbLift_fst]
        _ = E.comp lhsLift (E.comp (q9 FY.idx A.cod) (E.pbSnd A.cod FY.idx)) := by simp only [q9, E.pbLift_snd]
        _ = E.comp (E.comp lhsLift (q9 FY.idx A.cod)) (E.pbSnd A.cod FY.idx) := (E.comp_assoc _ _ _).symm
  have hR : E.comp (E.comp toB liftTheta) liftSnd = rhsLift := by
    apply E.pb_ext
    · simp only [toB, liftTheta, liftSnd, rhsLift, E.comp_assoc, E.pbLift_fst]
    · calc
        E.comp (E.comp (E.comp toB liftTheta) liftSnd) (E.pbSnd B.dom FY.copsh.proj)
          = E.comp (E.comp toB liftTheta) (E.comp liftSnd (E.pbSnd B.dom FY.copsh.proj)) := E.comp_assoc _ _ _
        _ = E.comp (E.comp toB liftTheta) (E.comp (E.pbSnd B.dom _) (E.pbSnd A.dom FY.idx)) := by
              simp only [liftSnd, E.pbLift_snd]
        _ = E.comp (E.comp (E.comp toB liftTheta) (E.pbSnd B.dom _)) (E.pbSnd A.dom FY.idx) := (E.comp_assoc _ _ _).symm
        _ = E.comp (E.comp toB (E.comp liftTheta (E.pbSnd B.dom _))) (E.pbSnd A.dom FY.idx) :=
              congrArg (fun m => E.comp m (E.pbSnd A.dom FY.idx)) (E.comp_assoc _ _ _)
        _ = E.comp (E.comp toB (E.comp (E.pbSnd B.dom _) (q25 F).toCopshHom.hom)) (E.pbSnd A.dom FY.idx) := by
              simp only [liftTheta, E.pbLift_snd]
        _ = E.comp (E.comp (E.comp toB (E.pbSnd B.dom _)) (q25 F).toCopshHom.hom) (E.pbSnd A.dom FY.idx) :=
              congrArg (fun m => E.comp m (E.pbSnd A.dom FY.idx)) (E.comp_assoc _ _ _).symm
        _ = E.comp (E.comp toB (E.pbSnd B.dom _))
              (E.comp (q25 F).toCopshHom.hom (E.pbSnd A.dom FY.idx)) := E.comp_assoc _ _ _
        _ = E.comp (E.comp rhsInner (q9 FY.idx A.cod))
              (E.comp (q25 F).toCopshHom.hom (E.pbSnd A.dom FY.idx)) := by
              congr 1
              apply E.pb_ext
              · simp only [toB, rhsInner, q9, E.comp_assoc, E.pbLift_fst, E.pbLift_snd]
              · simp only [toB, rhsInner, q9, E.comp_assoc, E.pbLift_snd, E.pbLift_fst]
        _ = E.comp rhsInner (q39 F) := by simp only [FY, q39, E.comp_assoc]
        _ = E.comp rhsLift (E.pbSnd B.dom FY.copsh.proj) := by simp only [rhsLift, E.pbLift_snd]
  have hact := congrArg (fun m => E.comp toB (E.comp m (E.pbSnd A.dom FY.idx))) (q25 F).toCopshHom.act_comm
  show E.comp lhsLift (q39 F) = E.comp rhsLift FY.copsh.act
  calc
    E.comp lhsLift (q39 F)
      = E.comp (E.comp lhsLift (q9 FY.idx A.cod))
          (E.comp (q25 F).toCopshHom.hom (E.pbSnd A.dom FY.idx)) := by
          simp only [FY, q39, E.comp_assoc]
    _ = E.comp (E.comp toB (indexedReindex A.cod FY).copsh.act)
          (E.comp (q25 F).toCopshHom.hom (E.pbSnd A.dom FY.idx)) := by rw [← hL]
    _ = E.comp toB (E.comp (E.comp (indexedReindex A.cod FY).copsh.act (q25 F).toCopshHom.hom)
          (E.pbSnd A.dom FY.idx)) := by simp only [E.comp_assoc]
    _ = E.comp toB (E.comp (E.comp liftTheta (indexedReindex A.dom FY).copsh.act) (E.pbSnd A.dom FY.idx)) := hact
    _ = E.comp (E.comp toB liftTheta) (E.comp (indexedReindex A.dom FY).copsh.act (E.pbSnd A.dom FY.idx)) := by
          simp only [E.comp_assoc]
    _ = E.comp (E.comp toB liftTheta) (E.comp liftSnd FY.copsh.act) := by
          congr 1
          simp only [indexedReindex, liftSnd, E.pbLift_snd]
    _ = E.comp (E.comp (E.comp toB liftTheta) liftSnd) FY.copsh.act := (E.comp_assoc _ _ _).symm
    _ = E.comp rhsLift FY.copsh.act := by rw [hR]

private lemma q82 {E : BaseCat.{u}} {A B : InternalCat E}
    (F : IndexedCoCont E A B) {I : E.Obj} (u : E.Hom I A.mor) :
    E.comp
      (E.comp (F.reindexIso u (indexedReindex A.cod (genericYoneda E A))).hom.toCopshHom.hom
        (indexedReindexMap u (F.reindexIso A.cod (genericYoneda E A)).hom).toCopshHom.hom)
      (E.comp (E.pbSnd u _) (E.comp (q25 F).toCopshHom.hom
        (E.pbSnd A.dom (F.obj A.obj (genericYoneda E A)).idx))) =
    E.comp
      (E.comp (F.map (IndexedCopshHom.comp (indexedReindexMap u (q18 A))
        (q5 u A.dom (genericYoneda E A)))).toCopshHom.hom
        (F.reindexIso (E.comp u A.dom) (genericYoneda E A)).hom.toCopshHom.hom)
      (E.pbSnd (E.comp u A.dom) (F.obj A.obj (genericYoneda E A)).idx) := by
  let Y := genericYoneda E A
  let FY := F.obj A.obj Y
  let αD := q5 u A.dom Y
  have hnat : E.comp (F.map (indexedReindexMap u (q18 A))).toCopshHom.hom
      (F.reindexIso u (indexedReindex A.dom Y)).hom.toCopshHom.hom =
      E.comp (F.reindexIso u (indexedReindex A.cod Y)).hom.toCopshHom.hom
        (indexedReindexMap u (F.map (q18 A))).toCopshHom.hom :=
    congrArg (fun m => m.toCopshHom.hom) (F.reindexIso_nat u (q18 A))
  have hcompD : E.comp (E.comp (F.map αD).toCopshHom.hom (F.reindexIso (E.comp u A.dom) Y).hom.toCopshHom.hom)
      (E.pbSnd (E.comp u A.dom) FY.idx) =
      E.comp
        (E.comp (F.reindexIso u (indexedReindex A.dom Y)).hom.toCopshHom.hom
          (indexedReindexMap u (F.reindexIso A.dom Y).hom).toCopshHom.hom)
        (E.comp (E.pbSnd u (indexedReindex A.dom FY).idx) (E.pbSnd A.dom FY.idx)) :=
    F.reindexIso_comp u A.dom Y
  have hinv := (F.reindexIso A.cod Y).hom_inv_id
  have hre_inv : E.comp (indexedReindexMap u (F.reindexIso A.cod Y).hom).toCopshHom.hom
      (E.comp (E.pbSnd u _) (F.reindexIso A.cod Y).inv.toCopshHom.hom) = E.pbSnd u _ := by
    rw [← E.comp_assoc]
    simp only [indexedReindexMap, E.pbLift_snd]
    rw [E.comp_assoc, hinv, E.comp_id]
  have hre_hom : E.comp (indexedReindexMap u (F.reindexIso A.dom Y).hom).toCopshHom.hom (E.pbSnd u _) =
      E.comp (E.pbSnd u _) (F.reindexIso A.dom Y).hom.toCopshHom.hom := by
    simp only [indexedReindexMap, E.pbLift_snd]
  have hmc : (F.map (IndexedCopshHom.comp (indexedReindexMap u (q18 A)) αD)).toCopshHom.hom =
      E.comp (F.map (indexedReindexMap u (q18 A))).toCopshHom.hom (F.map αD).toCopshHom.hom :=
    congrArg (fun m => m.toCopshHom.hom) (F.map_comp (indexedReindexMap u (q18 A)) αD)
  calc
    E.comp
      (E.comp (F.reindexIso u (indexedReindex A.cod Y)).hom.toCopshHom.hom
        (indexedReindexMap u (F.reindexIso A.cod Y).hom).toCopshHom.hom)
      (E.comp (E.pbSnd u _) (E.comp (q25 F).toCopshHom.hom (E.pbSnd A.dom FY.idx)))
      = E.comp (F.reindexIso u (indexedReindex A.cod Y)).hom.toCopshHom.hom
          (E.comp (E.comp (indexedReindexMap u (F.reindexIso A.cod Y).hom).toCopshHom.hom
            (E.comp (E.pbSnd u _) (F.reindexIso A.cod Y).inv.toCopshHom.hom))
            (E.comp (F.map (q18 A)).toCopshHom.hom
              (E.comp (F.reindexIso A.dom Y).hom.toCopshHom.hom (E.pbSnd A.dom FY.idx)))) := by
          simp only [Y, FY, q25, IndexedCopshHom.comp, E.comp_assoc]
    _ = E.comp (F.reindexIso u (indexedReindex A.cod Y)).hom.toCopshHom.hom
          (E.comp (E.pbSnd u _)
            (E.comp (F.map (q18 A)).toCopshHom.hom
              (E.comp (F.reindexIso A.dom Y).hom.toCopshHom.hom (E.pbSnd A.dom FY.idx)))) := by
          rw [hre_inv]
    _ = E.comp (E.comp (F.reindexIso u (indexedReindex A.cod Y)).hom.toCopshHom.hom
          (indexedReindexMap u (F.map (q18 A))).toCopshHom.hom)
          (E.comp (E.pbSnd u _) (E.comp (F.reindexIso A.dom Y).hom.toCopshHom.hom (E.pbSnd A.dom FY.idx))) := by
          rw [E.comp_assoc]
          congr 1
          rw [← E.comp_assoc (indexedReindexMap u (F.map (q18 A))).toCopshHom.hom]
          simp only [indexedReindexMap, E.pbLift_snd, E.comp_assoc]
          rfl
    _ = E.comp (E.comp (F.map (indexedReindexMap u (q18 A))).toCopshHom.hom
          (F.reindexIso u (indexedReindex A.dom Y)).hom.toCopshHom.hom)
          (E.comp (E.pbSnd u _) (E.comp (F.reindexIso A.dom Y).hom.toCopshHom.hom (E.pbSnd A.dom FY.idx))) := by
          rw [← hnat]
    _ = E.comp (F.map (indexedReindexMap u (q18 A))).toCopshHom.hom
          (E.comp (E.comp (F.reindexIso u (indexedReindex A.dom Y)).hom.toCopshHom.hom
            (indexedReindexMap u (F.reindexIso A.dom Y).hom).toCopshHom.hom)
            (E.comp (E.pbSnd u (indexedReindex A.dom FY).idx) (E.pbSnd A.dom FY.idx))) := by
          simp only [E.comp_assoc]
          congr 2
          rw [← E.comp_assoc (indexedReindexMap u (F.reindexIso A.dom Y).hom).toCopshHom.hom,
            hre_hom, E.comp_assoc]
    _ = E.comp (F.map (indexedReindexMap u (q18 A))).toCopshHom.hom
          (E.comp (E.comp (F.map αD).toCopshHom.hom (F.reindexIso (E.comp u A.dom) Y).hom.toCopshHom.hom)
            (E.pbSnd (E.comp u A.dom) FY.idx)) := by
          rw [← hcompD]
    _ = E.comp (E.comp (F.map (IndexedCopshHom.comp (indexedReindexMap u (q18 A)) αD)).toCopshHom.hom
          (F.reindexIso (E.comp u A.dom) Y).hom.toCopshHom.hom)
          (E.pbSnd (E.comp u A.dom) FY.idx) := by
          rw [hmc]
          simp only [E.comp_assoc]

private def q24 {E : BaseCat.{u}} {A : InternalCat E} {I J : E.Obj}
    {u v : E.Hom I J} (h : u = v) (G : IndexedCopsh E A J) :
    IndexedCopshHom (indexedReindex u G) (indexedReindex v G) :=
  h ▸ IndexedCopshHom.id (indexedReindex u G)

private lemma q59 {E : BaseCat.{u}} {A : InternalCat E} {I J : E.Obj}
    {u v : E.Hom I J} (h : u = v) (G : IndexedCopsh E A J) :
    (q24 h G).toCopshHom.hom =
      E.pbLift (E.pbFst u G.idx) (E.pbSnd u G.idx) (by rw [← h, E.pbComm]) := by
  cases h
  apply E.pb_ext
  · simp only [q24, IndexedCopshHom.id, E.id_comp, E.pbLift_fst]
  · simp only [q24, IndexedCopshHom.id, E.id_comp, E.pbLift_snd]

private lemma q75 {E : BaseCat.{u}} {A B : InternalCat E}
    (F : IndexedCoCont E A B) {I J : E.Obj} {u v : E.Hom I J} (h : u = v)
    (G : IndexedCopsh E A J) :
    E.comp (E.comp (F.map (q24 h G)).toCopshHom.hom (F.reindexIso v G).hom.toCopshHom.hom)
      (E.pbSnd v (F.obj J G).idx) =
    E.comp (F.reindexIso u G).hom.toCopshHom.hom (E.pbSnd u (F.obj J G).idx) := by
  cases h
  have hid : (F.map (q24 rfl G)).toCopshHom.hom = E.id _ :=
    congrArg (fun m => m.toCopshHom.hom) (F.map_id (indexedReindex u G))
  rw [hid, E.id_comp]

private def q35 {E : BaseCat.{u}} {A : InternalCat E} {I J K : E.Obj}
    (u : E.Hom I J) (v : E.Hom J K) (G : IndexedCopsh E A K) :
    IndexedCopshHom (indexedReindex (E.comp u v) G) (indexedReindex u (indexedReindex v G)) where
  toCopshHom :=
    { hom := E.pbLift (E.pbFst (E.comp u v) G.idx)
        (E.pbLift (E.comp (E.pbFst (E.comp u v) G.idx) u) (E.pbSnd (E.comp u v) G.idx)
          (by rw [E.comp_assoc, E.pbComm]))
        (by rw [E.pbLift_fst])
      proj_comm := by
        show E.comp (E.pbLift _ _ _) (E.comp (E.pbSnd u (indexedReindex v G).idx) (E.comp (E.pbSnd v G.idx) G.copsh.proj)) =
          E.comp (E.pbSnd (E.comp u v) G.idx) G.copsh.proj
        rw [← E.comp_assoc, E.pbLift_snd, ← E.comp_assoc, E.pbLift_snd]
      act_comm := by
        apply E.pb_ext
        · simp only [indexedReindex, E.comp_assoc, E.pbLift_fst]
          rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbSnd _ _), E.pbLift_snd, E.comp_assoc, E.pbLift_fst]
        · let ci : E.Hom (indexedReindex (E.comp u v) G).copsh.val (indexedReindex u (indexedReindex v G)).copsh.val :=
            E.pbLift (E.pbFst (E.comp u v) G.idx)
              (E.pbLift (E.comp (E.pbFst (E.comp u v) G.idx) u) (E.pbSnd (E.comp u v) G.idx)
                (by rw [E.comp_assoc, E.pbComm]))
              (by rw [E.pbLift_fst])
          have hci_proj : E.comp ci (indexedReindex u (indexedReindex v G)).copsh.proj =
              (indexedReindex (E.comp u v) G).copsh.proj := by
            show E.comp ci (E.comp (E.pbSnd u (indexedReindex v G).idx) (E.comp (E.pbSnd v G.idx) G.copsh.proj)) =
              E.comp (E.pbSnd (E.comp u v) G.idx) G.copsh.proj
            rw [← E.comp_assoc, E.pbLift_snd, ← E.comp_assoc, E.pbLift_snd]
          let liftCI : E.Hom (E.pb A.dom (indexedReindex (E.comp u v) G).copsh.proj)
              (E.pb A.dom (indexedReindex u (indexedReindex v G)).copsh.proj) :=
            E.pbLift (E.pbFst A.dom _) (E.comp (E.pbSnd A.dom _) ci)
              (by rw [E.comp_assoc, hci_proj, E.pbComm])
          apply E.pb_ext
          · calc
              E.comp (E.comp (E.comp (indexedReindex (E.comp u v) G).copsh.act ci)
                  (E.pbSnd u (indexedReindex v G).idx)) (E.pbFst v G.idx)
                = E.comp (indexedReindex (E.comp u v) G).copsh.act
                    (E.comp (E.comp ci (E.pbSnd u (indexedReindex v G).idx)) (E.pbFst v G.idx)) := by
                    simp only [E.comp_assoc]
              _ = E.comp (indexedReindex (E.comp u v) G).copsh.act (E.comp (E.pbFst (E.comp u v) G.idx) u) := by
                    simp only [ci, E.pbLift_snd, E.pbLift_fst]
              _ = E.comp (E.comp (indexedReindex (E.comp u v) G).copsh.act (E.pbFst (E.comp u v) G.idx)) u :=
                    (E.comp_assoc _ _ _).symm
              _ = E.comp (E.comp (E.pbSnd A.dom _) (E.pbFst (E.comp u v) G.idx)) u := by
                    simp only [indexedReindex, E.pbLift_fst]
              _ = E.comp (E.pbSnd A.dom _) (E.comp (E.pbFst (E.comp u v) G.idx) u) := E.comp_assoc _ _ _
              _ = E.comp (E.pbSnd A.dom _) (E.comp (E.comp ci (E.pbSnd u (indexedReindex v G).idx)) (E.pbFst v G.idx)) := by
                    simp only [ci, E.pbLift_snd, E.pbLift_fst]
              _ = E.comp (E.comp (E.pbSnd A.dom _) ci) (E.comp (E.pbSnd u (indexedReindex v G).idx) (E.pbFst v G.idx)) := by
                    simp only [E.comp_assoc]
              _ = E.comp (E.comp liftCI (E.pbSnd A.dom _)) (E.comp (E.pbSnd u (indexedReindex v G).idx) (E.pbFst v G.idx)) := by
                    simp only [liftCI, E.pbLift_snd]
              _ = E.comp (E.comp (E.comp liftCI (indexedReindex u (indexedReindex v G)).copsh.act)
                    (E.pbSnd u (indexedReindex v G).idx)) (E.pbFst v G.idx) := by
                    simp only [indexedReindex, E.comp_assoc, E.pbLift_snd, E.pbLift_fst]
                    congr 1
                    rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbSnd _ _), E.pbLift_snd, E.comp_assoc]
          · let a1 : E.Hom (E.pb A.dom (indexedReindex (E.comp u v) G).copsh.proj) (E.pb A.dom G.copsh.proj) :=
              E.pbLift (E.pbFst A.dom _) (E.comp (E.pbSnd A.dom _) (E.pbSnd (E.comp u v) G.idx))
                (by rw [E.comp_assoc, E.pbComm])
            let a2 : E.Hom (E.pb A.dom (indexedReindex u (indexedReindex v G)).copsh.proj)
                (E.pb A.dom (indexedReindex v G).copsh.proj) :=
              E.pbLift (E.pbFst A.dom _) (E.comp (E.pbSnd A.dom _) (E.pbSnd u (indexedReindex v G).idx))
                (by rw [E.comp_assoc, E.pbComm])
            let a3 : E.Hom (E.pb A.dom (indexedReindex v G).copsh.proj) (E.pb A.dom G.copsh.proj) :=
              E.pbLift (E.pbFst A.dom _) (E.comp (E.pbSnd A.dom _) (E.pbSnd v G.idx))
                (by rw [E.comp_assoc, E.pbComm])
            have ha : a1 = E.comp liftCI (E.comp a2 a3) := by
              apply E.pb_ext
              · simp only [a1, liftCI, a2, a3, E.comp_assoc, E.pbLift_fst]
              · calc
                  E.comp a1 (E.pbSnd A.dom G.copsh.proj)
                    = E.comp (E.pbSnd A.dom _) (E.pbSnd (E.comp u v) G.idx) := by simp only [a1, E.pbLift_snd]
                  _ = E.comp (E.pbSnd A.dom _) (E.comp (E.comp ci (E.pbSnd u (indexedReindex v G).idx)) (E.pbSnd v G.idx)) := by
                        simp only [ci, E.pbLift_snd]
                  _ = E.comp (E.comp (E.pbSnd A.dom _) ci) (E.comp (E.pbSnd u (indexedReindex v G).idx) (E.pbSnd v G.idx)) := by
                        simp only [E.comp_assoc]
                  _ = E.comp (E.comp liftCI (E.pbSnd A.dom _)) (E.comp (E.pbSnd u (indexedReindex v G).idx) (E.pbSnd v G.idx)) := by
                        simp only [liftCI, E.pbLift_snd]
                  _ = E.comp liftCI (E.comp (E.comp (E.pbSnd A.dom _) (E.pbSnd u (indexedReindex v G).idx)) (E.pbSnd v G.idx)) := by
                        simp only [E.comp_assoc]
                  _ = E.comp liftCI (E.comp (E.comp a2 (E.pbSnd A.dom _)) (E.pbSnd v G.idx)) := by
                        simp only [a2, E.pbLift_snd]
                  _ = E.comp (E.comp liftCI (E.comp a2 a3)) (E.pbSnd A.dom G.copsh.proj) := by
                        simp only [a3, E.comp_assoc, E.pbLift_snd]
            calc
              E.comp (E.comp (E.comp (indexedReindex (E.comp u v) G).copsh.act ci)
                  (E.pbSnd u (indexedReindex v G).idx)) (E.pbSnd v G.idx)
                = E.comp (indexedReindex (E.comp u v) G).copsh.act (E.pbSnd (E.comp u v) G.idx) := by
                    simp only [ci, E.comp_assoc, E.pbLift_snd]
              _ = E.comp a1 G.copsh.act := by simp only [indexedReindex, a1, E.pbLift_snd]
              _ = E.comp liftCI (E.comp a2 (E.comp a3 G.copsh.act)) := by rw [ha]; simp only [E.comp_assoc]
              _ = E.comp (E.comp (E.comp liftCI (indexedReindex u (indexedReindex v G)).copsh.act)
                    (E.pbSnd u (indexedReindex v G).idx)) (E.pbSnd v G.idx) := by
                    simp only [indexedReindex, a2, a3, E.comp_assoc, E.pbLift_snd] }
  idx_comm := E.pbLift_fst _ _ _

private lemma q138 {E : BaseCat.{u}} {A : InternalCat E} {I J K : E.Obj}
    (u : E.Hom I J) (v : E.Hom J K) (G : IndexedCopsh E A K) :
    IndexedCopshHom.comp (q35 u v G) (q5 u v G) =
    IndexedCopshHom.id (indexedReindex (E.comp u v) G) := by
  apply q14
  apply E.pb_ext
  · simp only [IndexedCopshHom.comp, IndexedCopshHom.id, q35, q5,
      E.comp_assoc, E.pbLift_fst, E.id_comp]
  · simp only [IndexedCopshHom.comp, IndexedCopshHom.id, q35, q5,
      E.comp_assoc, E.pbLift_snd, E.id_comp]
    rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbSnd _ _), E.pbLift_snd, E.pbLift_snd]

private lemma q111 {E : BaseCat.{u}} {A B : InternalCat E}
    (F : IndexedCoCont E A B) {I J K : E.Obj} (u : E.Hom I J) (v : E.Hom J K)
    (G : IndexedCopsh E A K) {X : E.Obj}
    {f g : E.Hom (indexedReindex u (indexedReindex v (F.obj K G))).copsh.val X}
    (h : E.comp (E.comp (F.reindexIso u (indexedReindex v G)).hom.toCopshHom.hom
           (indexedReindexMap u (F.reindexIso v G).hom).toCopshHom.hom) f =
         E.comp (E.comp (F.reindexIso u (indexedReindex v G)).hom.toCopshHom.hom
           (indexedReindexMap u (F.reindexIso v G).hom).toCopshHom.hom) g) :
    f = g := by
  let invM := E.comp (indexedReindexMap u (F.reindexIso v G).inv).toCopshHom.hom
    (F.reindexIso u (indexedReindex v G)).inv.toCopshHom.hom
  have hinv : E.comp invM (E.comp (F.reindexIso u (indexedReindex v G)).hom.toCopshHom.hom
      (indexedReindexMap u (F.reindexIso v G).hom).toCopshHom.hom) = E.id _ := by
    calc
      E.comp invM (E.comp (F.reindexIso u (indexedReindex v G)).hom.toCopshHom.hom
          (indexedReindexMap u (F.reindexIso v G).hom).toCopshHom.hom)
        = E.comp (indexedReindexMap u (F.reindexIso v G).inv).toCopshHom.hom
            (E.comp (E.comp (F.reindexIso u (indexedReindex v G)).inv.toCopshHom.hom
              (F.reindexIso u (indexedReindex v G)).hom.toCopshHom.hom)
              (indexedReindexMap u (F.reindexIso v G).hom).toCopshHom.hom) := by simp only [invM, E.comp_assoc]
      _ = E.comp (indexedReindexMap u (F.reindexIso v G).inv).toCopshHom.hom
            (indexedReindexMap u (F.reindexIso v G).hom).toCopshHom.hom := by
            rw [(F.reindexIso u (indexedReindex v G)).inv_hom_id, E.id_comp]
      _ = E.id _ := by
            apply E.pb_ext
            · simp only [indexedReindexMap, E.comp_assoc, E.pbLift_fst, E.id_comp]
            · simp only [indexedReindexMap, E.comp_assoc, E.pbLift_snd, E.id_comp]
              rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbSnd _ _), E.pbLift_snd,
                E.comp_assoc, (F.reindexIso v G).inv_hom_id, E.comp_id]
  calc
    f = E.comp (E.id _) f := (E.id_comp f).symm
    _ = E.comp (E.comp invM _) f := by rw [← hinv]
    _ = E.comp invM (E.comp _ f) := E.comp_assoc _ _ _
    _ = E.comp invM (E.comp _ g) := congrArg (E.comp invM) h
    _ = E.comp (E.comp invM _) g := (E.comp_assoc _ _ _).symm
    _ = E.comp (E.id _) g := by rw [hinv]
    _ = g := E.id_comp g

private lemma q170 {E : BaseCat.{u}} {A B : InternalCat E}
    (F : IndexedCoCont E A B) :
    let FY := F.obj A.obj (genericYoneda E A)
    E.comp
      (E.pbLift (E.id FY.copsh.val) (E.comp FY.idx A.id)
        (by rw [E.id_comp, E.comp_assoc, A.id_cod, E.comp_id]))
      (q39 F) =
    E.id FY.copsh.val := by
  intro FY
  let Y := genericYoneda E A
  let γR : IndexedCopshHom (indexedReindex A.id (indexedReindex A.cod Y)) Y :=
    IndexedCopshHom.comp (q5 A.id A.cod Y)
      (IndexedCopshHom.comp (q24 A.id_cod Y) (q73 Y))
  let γL : IndexedCopshHom (indexedReindex A.id (indexedReindex A.cod Y)) Y :=
    IndexedCopshHom.comp
      (IndexedCopshHom.comp (indexedReindexMap A.id (q18 A)) (q5 A.id A.dom Y))
      (IndexedCopshHom.comp (q24 A.id_dom Y) (q73 Y))
  have hγ : γL = γR := by
    apply q14
    have hL : γL.toCopshHom.hom =
        E.comp (E.pbSnd A.id (indexedReindex A.cod Y).idx) (E.comp (q9 A.cod Y.idx) A.comp) := by
      have hL1 : γL.toCopshHom.hom =
          E.comp (E.pbSnd A.id (indexedReindex A.cod Y).idx)
            (E.comp (q18 A).toCopshHom.hom (E.pbSnd A.dom Y.idx)) := by
        calc
          γL.toCopshHom.hom
            = E.comp (E.comp (indexedReindexMap A.id (q18 A)).toCopshHom.hom
                (q5 A.id A.dom Y).toCopshHom.hom)
                (E.comp (q24 A.id_dom Y).toCopshHom.hom (E.pbSnd (E.id A.obj) Y.idx)) := rfl
          _ = E.comp (E.comp (indexedReindexMap A.id (q18 A)).toCopshHom.hom
                (q5 A.id A.dom Y).toCopshHom.hom)
                (E.pbSnd (E.comp A.id A.dom) Y.idx) := by rw [q59, E.pbLift_snd]
          _ = E.comp (indexedReindexMap A.id (q18 A)).toCopshHom.hom
                (E.comp (E.pbSnd A.id (indexedReindex A.dom Y).idx) (E.pbSnd A.dom Y.idx)) := by
                rw [E.comp_assoc]; simp only [q5, E.pbLift_snd]
          _ = E.comp (E.pbSnd A.id (indexedReindex A.cod Y).idx)
                (E.comp (q18 A).toCopshHom.hom (E.pbSnd A.dom Y.idx)) := by
                rw [← E.comp_assoc]; dsimp only [indexedReindexMap, Y]; rw [E.pbLift_snd, E.comp_assoc]
      rw [hL1]
      exact congrArg (E.comp (E.pbSnd A.id (indexedReindex A.cod Y).idx)) (q84 A)
    have hR : γR.toCopshHom.hom =
        E.comp (E.pbSnd A.id (indexedReindex A.cod Y).idx) (E.pbSnd A.cod Y.idx) := by
      calc
        γR.toCopshHom.hom
          = E.comp (q5 A.id A.cod Y).toCopshHom.hom
              (E.comp (q24 A.id_cod Y).toCopshHom.hom (E.pbSnd (E.id A.obj) Y.idx)) := rfl
        _ = E.comp (q5 A.id A.cod Y).toCopshHom.hom (E.pbSnd (E.comp A.id A.cod) Y.idx) := by
              rw [q59, E.pbLift_snd]
        _ = E.comp (E.pbSnd A.id (indexedReindex A.cod Y).idx) (E.pbSnd A.cod Y.idx) := by
              simp only [q5, E.pbLift_snd]
    rw [hL, hR]
    dsimp only [Y, genericYoneda, indexedReindex]
    have h1 : E.comp (E.pbSnd A.id (E.pbFst A.cod A.dom)) (q9 A.cod A.dom) =
        E.comp (E.comp (E.pbSnd A.id (E.pbFst A.cod A.dom)) (E.pbSnd A.cod A.dom))
          (E.pbLift (E.id A.mor) (E.comp A.dom A.id)
            (by rw [E.id_comp, E.comp_assoc, A.id_cod, E.comp_id])) := by
      apply E.pb_ext
      · simp only [q9, E.comp_assoc, E.pbLift_fst, E.comp_id]
      · simp only [q9, E.comp_assoc, E.pbLift_snd]
        calc
          E.comp (E.pbSnd A.id (E.pbFst A.cod A.dom)) (E.pbFst A.cod A.dom)
            = E.comp (E.pbFst A.id (E.pbFst A.cod A.dom)) A.id := (E.pbComm A.id (E.pbFst A.cod A.dom)).symm
          _ = E.comp (E.pbFst A.id (E.pbFst A.cod A.dom)) (E.comp (E.comp A.id A.cod) A.id) := by
                rw [A.id_cod, E.id_comp]
          _ = E.comp (E.comp (E.pbFst A.id (E.pbFst A.cod A.dom)) A.id) (E.comp A.cod A.id) := by
                simp only [E.comp_assoc]
          _ = E.comp (E.comp (E.pbSnd A.id (E.pbFst A.cod A.dom)) (E.pbFst A.cod A.dom)) (E.comp A.cod A.id) := by
                rw [E.pbComm A.id (E.pbFst A.cod A.dom)]
          _ = E.comp (E.pbSnd A.id (E.pbFst A.cod A.dom)) (E.comp (E.comp (E.pbFst A.cod A.dom) A.cod) A.id) := by
                simp only [E.comp_assoc]
          _ = E.comp (E.pbSnd A.id (E.pbFst A.cod A.dom)) (E.comp (E.comp (E.pbSnd A.cod A.dom) A.dom) A.id) := by
                rw [E.pbComm A.cod A.dom]
          _ = E.comp (E.pbSnd A.id (E.pbFst A.cod A.dom)) (E.comp (E.pbSnd A.cod A.dom) (E.comp A.dom A.id)) := by
                simp only [E.comp_assoc]
    rw [← E.comp_assoc, h1, E.comp_assoc, A.comp_id, E.comp_id]
  have hFγ : (F.map γL).toCopshHom.hom = (F.map γR).toCopshHom.hom :=
    congrArg (fun m => (F.map m).toCopshHom.hom) hγ
  have hFL : (F.map γL).toCopshHom.hom =
      E.comp
        (E.comp (F.reindexIso A.id (indexedReindex A.cod Y)).hom.toCopshHom.hom
          (indexedReindexMap A.id (F.reindexIso A.cod Y).hom).toCopshHom.hom)
        (E.comp (E.pbSnd A.id _) (E.comp (q25 F).toCopshHom.hom (E.pbSnd A.dom FY.idx))) := by
    calc
      (F.map γL).toCopshHom.hom
        = E.comp (F.map (IndexedCopshHom.comp (indexedReindexMap A.id (q18 A)) (q5 A.id A.dom Y))).toCopshHom.hom
            (E.comp (F.map (q24 A.id_dom Y)).toCopshHom.hom (F.map (q73 Y)).toCopshHom.hom) := by
            have h1 := congrArg (fun m => m.toCopshHom.hom) (F.map_comp
              (IndexedCopshHom.comp (indexedReindexMap A.id (q18 A)) (q5 A.id A.dom Y))
              (IndexedCopshHom.comp (q24 A.id_dom Y) (q73 Y)))
            have h2 := congrArg (fun m => m.toCopshHom.hom) (F.map_comp (q24 A.id_dom Y) (q73 Y))
            exact h1.trans (congrArg (E.comp _) h2)
      _ = E.comp (F.map (IndexedCopshHom.comp (indexedReindexMap A.id (q18 A)) (q5 A.id A.dom Y))).toCopshHom.hom
            (E.comp (E.comp (F.map (q24 A.id_dom Y)).toCopshHom.hom (F.reindexIso (E.id A.obj) Y).hom.toCopshHom.hom)
              (E.pbSnd (E.id A.obj) FY.idx)) := by
            have hid : (F.map (q73 Y)).toCopshHom.hom =
                E.comp (F.reindexIso (E.id A.obj) Y).hom.toCopshHom.hom (E.pbSnd (E.id A.obj) FY.idx) :=
              (F.reindexIso_id Y).symm
            rw [hid, ← E.comp_assoc]; simp only [E.comp_assoc]
      _ = E.comp (F.map (IndexedCopshHom.comp (indexedReindexMap A.id (q18 A)) (q5 A.id A.dom Y))).toCopshHom.hom
            (E.comp (F.reindexIso (E.comp A.id A.dom) Y).hom.toCopshHom.hom
              (E.pbSnd (E.comp A.id A.dom) FY.idx)) := by
            rw [q75 F A.id_dom Y]
      _ = E.comp
            (E.comp (F.map (IndexedCopshHom.comp (indexedReindexMap A.id (q18 A)) (q5 A.id A.dom Y))).toCopshHom.hom
              (F.reindexIso (E.comp A.id A.dom) Y).hom.toCopshHom.hom)
            (E.pbSnd (E.comp A.id A.dom) FY.idx) := (E.comp_assoc _ _ _).symm
      _ = _ := (q82 F A.id).symm
  have hFR : (F.map γR).toCopshHom.hom =
      E.comp
        (E.comp (F.reindexIso A.id (indexedReindex A.cod Y)).hom.toCopshHom.hom
          (indexedReindexMap A.id (F.reindexIso A.cod Y).hom).toCopshHom.hom)
        (E.comp (E.pbSnd A.id (indexedReindex A.cod FY).idx) (E.pbSnd A.cod FY.idx)) := by
    have hcompC : E.comp (E.comp (F.map (q5 A.id A.cod Y)).toCopshHom.hom
        (F.reindexIso (E.comp A.id A.cod) Y).hom.toCopshHom.hom) (E.pbSnd (E.comp A.id A.cod) FY.idx) =
        E.comp
          (E.comp (F.reindexIso A.id (indexedReindex A.cod Y)).hom.toCopshHom.hom
            (indexedReindexMap A.id (F.reindexIso A.cod Y).hom).toCopshHom.hom)
          (E.comp (E.pbSnd A.id (indexedReindex A.cod FY).idx) (E.pbSnd A.cod FY.idx)) :=
      F.reindexIso_comp A.id A.cod Y
    calc
      (F.map γR).toCopshHom.hom
        = E.comp (F.map (q5 A.id A.cod Y)).toCopshHom.hom
            (E.comp (F.map (q24 A.id_cod Y)).toCopshHom.hom (F.map (q73 Y)).toCopshHom.hom) := by
            have h1 := congrArg (fun m => m.toCopshHom.hom) (F.map_comp
              (q5 A.id A.cod Y)
              (IndexedCopshHom.comp (q24 A.id_cod Y) (q73 Y)))
            have h2 := congrArg (fun m => m.toCopshHom.hom) (F.map_comp (q24 A.id_cod Y) (q73 Y))
            exact h1.trans (congrArg (E.comp _) h2)
      _ = E.comp (F.map (q5 A.id A.cod Y)).toCopshHom.hom
            (E.comp (E.comp (F.map (q24 A.id_cod Y)).toCopshHom.hom (F.reindexIso (E.id A.obj) Y).hom.toCopshHom.hom)
              (E.pbSnd (E.id A.obj) FY.idx)) := by
            have hid : (F.map (q73 Y)).toCopshHom.hom =
                E.comp (F.reindexIso (E.id A.obj) Y).hom.toCopshHom.hom (E.pbSnd (E.id A.obj) FY.idx) :=
              (F.reindexIso_id Y).symm
            rw [hid, ← E.comp_assoc]; simp only [E.comp_assoc]
      _ = E.comp (F.map (q5 A.id A.cod Y)).toCopshHom.hom
            (E.comp (F.reindexIso (E.comp A.id A.cod) Y).hom.toCopshHom.hom
              (E.pbSnd (E.comp A.id A.cod) FY.idx)) := by
            rw [q75 F A.id_cod Y]
      _ = E.comp (E.comp (F.map (q5 A.id A.cod Y)).toCopshHom.hom
            (F.reindexIso (E.comp A.id A.cod) Y).hom.toCopshHom.hom)
            (E.pbSnd (E.comp A.id A.cod) FY.idx) := (E.comp_assoc _ _ _).symm
      _ = _ := hcompC
  have hcancel : E.comp (E.pbSnd A.id (indexedReindex A.cod FY).idx)
      (E.comp (q25 F).toCopshHom.hom (E.pbSnd A.dom FY.idx)) =
      E.comp (E.pbSnd A.id (indexedReindex A.cod FY).idx) (E.pbSnd A.cod FY.idx) :=
    q111 F A.id A.cod Y (by rw [← hFL, hFγ, hFR])
  let σ : E.Hom FY.copsh.val (E.pb A.id (indexedReindex A.cod FY).idx) :=
    E.pbLift FY.idx
      (E.pbLift (E.comp FY.idx A.id) (E.id FY.copsh.val)
        (by rw [E.comp_assoc, A.id_cod, E.comp_id, E.id_comp]))
      (by simp only [indexedReindex, E.pbLift_fst])
  have hσ : E.comp σ (E.pbSnd A.id (indexedReindex A.cod FY).idx) =
      E.comp (E.pbLift (E.id FY.copsh.val) (E.comp FY.idx A.id)
        (by rw [E.id_comp, E.comp_assoc, A.id_cod, E.comp_id])) (q9 FY.idx A.cod) := by
    apply E.pb_ext
    · simp only [σ, q9, E.comp_assoc, E.pbLift_fst, E.pbLift_snd]
    · simp only [σ, q9, E.comp_assoc, E.pbLift_snd, E.pbLift_fst]
  calc
    E.comp (E.pbLift (E.id FY.copsh.val) (E.comp FY.idx A.id) _) (q39 F)
      = E.comp (E.comp (E.pbLift (E.id FY.copsh.val) (E.comp FY.idx A.id) _) (q9 FY.idx A.cod))
          (E.comp (q25 F).toCopshHom.hom (E.pbSnd A.dom FY.idx)) := by
          simp only [FY, q39, E.comp_assoc]
    _ = E.comp (E.comp σ (E.pbSnd A.id (indexedReindex A.cod FY).idx))
          (E.comp (q25 F).toCopshHom.hom (E.pbSnd A.dom FY.idx)) := by rw [← hσ]
    _ = E.comp σ (E.comp (E.pbSnd A.id (indexedReindex A.cod FY).idx)
          (E.comp (q25 F).toCopshHom.hom (E.pbSnd A.dom FY.idx))) := E.comp_assoc _ _ _
    _ = E.comp σ (E.comp (E.pbSnd A.id (indexedReindex A.cod FY).idx) (E.pbSnd A.cod FY.idx)) := by rw [hcancel]
    _ = E.comp (E.comp σ (E.pbSnd A.id (indexedReindex A.cod FY).idx)) (E.pbSnd A.cod FY.idx) := (E.comp_assoc _ _ _).symm
    _ = E.id FY.copsh.val := by simp only [σ, E.pbLift_snd]

private lemma q162 {E : BaseCat.{u}} {A B : InternalCat E}
    (F : IndexedCoCont E A B) :
    let FY := F.obj A.obj (genericYoneda E A)
    E.comp
      (E.pbLift
        (E.comp (E.pbFst (E.comp (E.pbSnd FY.idx A.cod) A.dom) A.cod) (q39 F))
        (E.pbSnd (E.comp (E.pbSnd FY.idx A.cod) A.dom) A.cod)
        (by rw [E.comp_assoc, q116, E.pbComm]))
      (q39 F) =
    E.comp
      (E.pbLift
        (E.comp (E.pbFst (E.comp (E.pbSnd FY.idx A.cod) A.dom) A.cod) (E.pbFst FY.idx A.cod))
        (E.comp
          (E.pbLift
            (E.comp (E.pbFst (E.comp (E.pbSnd FY.idx A.cod) A.dom) A.cod) (E.pbSnd FY.idx A.cod))
            (E.pbSnd (E.comp (E.pbSnd FY.idx A.cod) A.dom) A.cod)
            (by rw [E.comp_assoc, E.pbComm]))
          A.comp)
        (by rw [E.comp_assoc, E.comp_assoc, A.comp_cod, ← E.comp_assoc (E.pbLift _ _ _), E.pbLift_fst, E.comp_assoc, E.pbComm]))
      (q39 F) := by
  intro FY
  let Y := genericYoneda E A
  let π₁ := E.pbFst A.dom A.cod
  let π₂ := E.pbSnd A.dom A.cod
  let c := A.comp
  let p1_a : IndexedCopshHom (indexedReindex π₁ (indexedReindex A.cod Y)) (indexedReindex π₂ (indexedReindex A.cod Y)) :=
    IndexedCopshHom.comp
      (IndexedCopshHom.comp (indexedReindexMap π₁ (q18 A)) (q5 π₁ A.dom Y))
      (IndexedCopshHom.comp (q24 (E.pbComm A.dom A.cod) Y) (q35 π₂ A.cod Y))
  let p1_b : IndexedCopshHom (indexedReindex π₂ (indexedReindex A.cod Y)) (indexedReindex (E.comp c A.dom) Y) :=
    IndexedCopshHom.comp
      (IndexedCopshHom.comp (indexedReindexMap π₂ (q18 A)) (q5 π₂ A.dom Y))
      (q24 A.comp_dom.symm Y)
  let path1 := IndexedCopshHom.comp p1_a p1_b
  let p2_a : IndexedCopshHom (indexedReindex π₁ (indexedReindex A.cod Y)) (indexedReindex c (indexedReindex A.cod Y)) :=
    IndexedCopshHom.comp (q5 π₁ A.cod Y)
      (IndexedCopshHom.comp (q24 A.comp_cod.symm Y) (q35 c A.cod Y))
  let p2_b : IndexedCopshHom (indexedReindex c (indexedReindex A.cod Y)) (indexedReindex (E.comp c A.dom) Y) :=
    IndexedCopshHom.comp (indexedReindexMap c (q18 A)) (q5 c A.dom Y)
  let path2 := IndexedCopshHom.comp p2_a p2_b
  have hpath : path1 = path2 := by
    apply q14
    apply E.pb_ext
    · exact path1.idx_comm.trans path2.idx_comm.symm
    · have hp1a_snd : E.comp p1_a.toCopshHom.hom (E.comp (E.pbSnd π₂ (indexedReindex A.cod Y).idx) (E.pbSnd A.cod Y.idx)) =
          E.comp (E.pbSnd π₁ (indexedReindex A.cod Y).idx) (E.comp (q9 A.cod Y.idx) A.comp) := by
        have hstep : E.comp p1_a.toCopshHom.hom (E.comp (E.pbSnd π₂ (indexedReindex A.cod Y).idx) (E.pbSnd A.cod Y.idx)) =
            E.comp (E.pbSnd π₁ (indexedReindex A.cod Y).idx)
              (E.comp (q18 A).toCopshHom.hom (E.pbSnd A.dom Y.idx)) := by
          calc
            E.comp p1_a.toCopshHom.hom (E.comp (E.pbSnd π₂ (indexedReindex A.cod Y).idx) (E.pbSnd A.cod Y.idx))
              = E.comp (IndexedCopshHom.comp (indexedReindexMap π₁ (q18 A)) (q5 π₁ A.dom Y)).toCopshHom.hom
                  (E.comp (q24 (E.pbComm A.dom A.cod) Y).toCopshHom.hom
                    (E.comp (q35 π₂ A.cod Y).toCopshHom.hom
                      (E.comp (E.pbSnd π₂ (indexedReindex A.cod Y).idx) (E.pbSnd A.cod Y.idx)))) := by
                  simp only [p1_a, IndexedCopshHom.comp, E.comp_assoc]
            _ = E.comp (IndexedCopshHom.comp (indexedReindexMap π₁ (q18 A)) (q5 π₁ A.dom Y)).toCopshHom.hom
                  (E.comp (q24 (E.pbComm A.dom A.cod) Y).toCopshHom.hom (E.pbSnd (E.comp π₂ A.cod) Y.idx)) := by
                  congr 2; rw [← E.comp_assoc]; simp only [q35, E.pbLift_snd]
            _ = E.comp (IndexedCopshHom.comp (indexedReindexMap π₁ (q18 A)) (q5 π₁ A.dom Y)).toCopshHom.hom
                  (E.pbSnd (E.comp π₁ A.dom) Y.idx) := by
                  congr 1; rw [q59, E.pbLift_snd]
            _ = E.comp (indexedReindexMap π₁ (q18 A)).toCopshHom.hom
                  (E.comp (E.pbSnd π₁ (indexedReindex A.dom Y).idx) (E.pbSnd A.dom Y.idx)) := by
                  simp only [IndexedCopshHom.comp, q5, E.comp_assoc, E.pbLift_snd]
            _ = E.comp (E.pbSnd π₁ (indexedReindex A.cod Y).idx)
                  (E.comp (q18 A).toCopshHom.hom (E.pbSnd A.dom Y.idx)) := by
                  rw [← E.comp_assoc]; dsimp only [indexedReindexMap, Y]; rw [E.pbLift_snd, E.comp_assoc]
        rw [hstep]
        exact congrArg (E.comp (E.pbSnd π₁ (indexedReindex A.cod Y).idx)) (q84 A)
      have hp1_snd : E.comp path1.toCopshHom.hom (E.pbSnd (E.comp c A.dom) Y.idx) =
          E.comp p1_a.toCopshHom.hom (E.comp (E.pbSnd π₂ (indexedReindex A.cod Y).idx) (E.comp (q9 A.cod Y.idx) A.comp)) := by
        have hstep : E.comp path1.toCopshHom.hom (E.pbSnd (E.comp c A.dom) Y.idx) =
            E.comp p1_a.toCopshHom.hom
              (E.comp (E.pbSnd π₂ (indexedReindex A.cod Y).idx)
                (E.comp (q18 A).toCopshHom.hom (E.pbSnd A.dom Y.idx))) := by
          calc
            E.comp path1.toCopshHom.hom (E.pbSnd (E.comp c A.dom) Y.idx)
              = E.comp p1_a.toCopshHom.hom
                  (E.comp (IndexedCopshHom.comp (indexedReindexMap π₂ (q18 A)) (q5 π₂ A.dom Y)).toCopshHom.hom
                    (E.comp (q24 A.comp_dom.symm Y).toCopshHom.hom (E.pbSnd (E.comp c A.dom) Y.idx))) := by
                  simp only [path1, p1_b, IndexedCopshHom.comp, E.comp_assoc]
            _ = E.comp p1_a.toCopshHom.hom
                  (E.comp (IndexedCopshHom.comp (indexedReindexMap π₂ (q18 A)) (q5 π₂ A.dom Y)).toCopshHom.hom
                    (E.pbSnd (E.comp π₂ A.dom) Y.idx)) := by
                  congr 2; rw [q59, E.pbLift_snd]
            _ = E.comp p1_a.toCopshHom.hom
                  (E.comp (indexedReindexMap π₂ (q18 A)).toCopshHom.hom
                    (E.comp (E.pbSnd π₂ (indexedReindex A.dom Y).idx) (E.pbSnd A.dom Y.idx))) := by
                  simp only [IndexedCopshHom.comp, q5, E.comp_assoc, E.pbLift_snd]
            _ = E.comp p1_a.toCopshHom.hom
                  (E.comp (E.pbSnd π₂ (indexedReindex A.cod Y).idx)
                    (E.comp (q18 A).toCopshHom.hom (E.pbSnd A.dom Y.idx))) := by
                  congr 1; rw [← E.comp_assoc]; dsimp only [indexedReindexMap, Y]; rw [E.pbLift_snd, E.comp_assoc]
        rw [hstep]
        exact congrArg (fun m => E.comp p1_a.toCopshHom.hom (E.comp (E.pbSnd π₂ (indexedReindex A.cod Y).idx) m)) (q84 A)
      have hp2_snd : E.comp path2.toCopshHom.hom (E.pbSnd (E.comp c A.dom) Y.idx) =
          E.comp p2_a.toCopshHom.hom (E.comp (E.pbSnd c (indexedReindex A.cod Y).idx) (E.comp (q9 A.cod Y.idx) A.comp)) := by
        have hstep : E.comp path2.toCopshHom.hom (E.pbSnd (E.comp c A.dom) Y.idx) =
            E.comp p2_a.toCopshHom.hom
              (E.comp (E.pbSnd c (indexedReindex A.cod Y).idx)
                (E.comp (q18 A).toCopshHom.hom (E.pbSnd A.dom Y.idx))) := by
          calc
            E.comp path2.toCopshHom.hom (E.pbSnd (E.comp c A.dom) Y.idx)
              = E.comp p2_a.toCopshHom.hom
                  (E.comp (indexedReindexMap c (q18 A)).toCopshHom.hom
                    (E.comp (q5 c A.dom Y).toCopshHom.hom (E.pbSnd (E.comp c A.dom) Y.idx))) := by
                  simp only [path2, p2_b, IndexedCopshHom.comp, E.comp_assoc]
            _ = E.comp p2_a.toCopshHom.hom
                  (E.comp (indexedReindexMap c (q18 A)).toCopshHom.hom
                    (E.comp (E.pbSnd c (indexedReindex A.dom Y).idx) (E.pbSnd A.dom Y.idx))) := by
                  simp only [q5, E.pbLift_snd]
            _ = E.comp p2_a.toCopshHom.hom
                  (E.comp (E.pbSnd c (indexedReindex A.cod Y).idx)
                    (E.comp (q18 A).toCopshHom.hom (E.pbSnd A.dom Y.idx))) := by
                  congr 1; rw [← E.comp_assoc]; dsimp only [indexedReindexMap, Y]; rw [E.pbLift_snd, E.comp_assoc]
        rw [hstep]
        exact congrArg (fun m => E.comp p2_a.toCopshHom.hom (E.comp (E.pbSnd c (indexedReindex A.cod Y).idx) m)) (q84 A)
      rw [hp1_snd, hp2_snd]
      let toA3 : E.Hom (indexedReindex π₁ (indexedReindex A.cod Y)).copsh.val
          (E.pb A.dom (E.comp (E.pbFst A.dom A.cod) A.cod)) :=
        E.pbLift
          (E.comp (E.pbSnd π₁ (indexedReindex A.cod Y).idx) (E.pbSnd A.cod Y.idx))
          (E.pbFst π₁ (indexedReindex A.cod Y).idx)
          (by
            dsimp only [Y, genericYoneda, indexedReindex]
            rw [E.comp_assoc, ← E.pbComm A.cod A.dom, ← E.comp_assoc,
              ← E.pbComm π₁ (E.pbFst A.cod A.dom), E.comp_assoc])
      let midL : E.Hom (E.pb A.dom (E.comp (E.pbFst A.dom A.cod) A.cod)) (E.pb A.dom A.cod) :=
        E.pbLift
          (E.comp (E.pbLift (E.pbFst A.dom _) (E.comp (E.pbSnd A.dom _) π₁)
            (by rw [E.comp_assoc, ← E.pbComm])) A.comp)
          (E.comp (E.pbSnd A.dom _) π₂)
          (by rw [E.comp_assoc, A.comp_dom, ← E.comp_assoc, E.pbLift_snd, E.comp_assoc, E.pbComm, E.comp_assoc])
      let midR : E.Hom (E.pb A.dom (E.comp (E.pbFst A.dom A.cod) A.cod)) (E.pb A.dom A.cod) :=
        E.pbLift (E.pbFst A.dom _) (E.comp (E.pbSnd A.dom _) A.comp)
          (by rw [E.comp_assoc, A.comp_cod, ← E.pbComm])
      have h1 : E.comp (E.comp p1_a.toCopshHom.hom (E.pbSnd π₂ (indexedReindex A.cod Y).idx)) (q9 A.cod A.dom) =
          E.comp toA3 midL := by
        apply E.pb_ext
        · have hstep : E.comp (E.comp (E.comp p1_a.toCopshHom.hom (E.pbSnd π₂ (indexedReindex A.cod Y).idx)) (q9 A.cod A.dom)) (E.pbFst A.dom A.cod) =
              E.comp (E.pbSnd π₁ (indexedReindex A.cod Y).idx) (E.comp (q9 A.cod A.dom) A.comp) := by
            calc
              E.comp (E.comp (E.comp p1_a.toCopshHom.hom (E.pbSnd π₂ (indexedReindex A.cod Y).idx)) (q9 A.cod A.dom)) (E.pbFst A.dom A.cod)
                = E.comp p1_a.toCopshHom.hom (E.comp (E.pbSnd π₂ (indexedReindex A.cod Y).idx) (E.pbSnd A.cod A.dom)) := by
                    dsimp only [Y, genericYoneda]; rw [E.comp_assoc, E.comp_assoc, q27]
              _ = E.comp (E.pbSnd π₁ (indexedReindex A.cod Y).idx) (E.comp (q9 A.cod A.dom) A.comp) := hp1a_snd
          rw [hstep]
          calc
            E.comp (E.pbSnd π₁ (indexedReindex A.cod Y).idx) (E.comp (q9 A.cod A.dom) A.comp)
              = E.comp (E.comp (E.pbSnd π₁ (indexedReindex A.cod Y).idx) (q9 A.cod A.dom)) A.comp := (E.comp_assoc _ _ _).symm
            _ = E.comp (E.comp toA3 (E.pbLift (E.pbFst A.dom _) (E.comp (E.pbSnd A.dom _) π₁) (by rw [E.comp_assoc, ← E.pbComm]))) A.comp := by
                  congr 1
                  apply E.pb_ext
                  · simp only [toA3, q9, Y, genericYoneda, E.comp_assoc, E.pbLift_fst]
                  · simp only [toA3, q9, Y, genericYoneda, E.comp_assoc, E.pbLift_snd]
                    rw [← E.comp_assoc, E.pbLift_snd]
                    exact (E.pbComm _ _).symm
            _ = E.comp toA3 (E.comp midL (E.pbFst A.dom A.cod)) := by simp only [midL, E.comp_assoc, E.pbLift_fst]
            _ = E.comp (E.comp toA3 midL) (E.pbFst A.dom A.cod) := (E.comp_assoc _ _ _).symm
        · calc
            E.comp (E.comp (E.comp p1_a.toCopshHom.hom (E.pbSnd π₂ (indexedReindex A.cod Y).idx)) (q9 A.cod A.dom)) (E.pbSnd A.dom A.cod)
              = E.comp p1_a.toCopshHom.hom (E.comp (E.pbSnd π₂ (indexedReindex A.cod Y).idx) (E.pbFst A.cod A.dom)) := by
                  dsimp only [Y, genericYoneda]; rw [E.comp_assoc, E.comp_assoc, q31]
            _ = E.comp p1_a.toCopshHom.hom (E.comp (E.pbFst π₂ (indexedReindex A.cod Y).idx) π₂) := by
                  congr 1; exact (E.pbComm π₂ (indexedReindex A.cod Y).idx).symm
            _ = E.comp (E.comp p1_a.toCopshHom.hom (E.pbFst π₂ (indexedReindex A.cod Y).idx)) π₂ := (E.comp_assoc _ _ _).symm
            _ = E.comp (E.pbFst π₁ (indexedReindex A.cod Y).idx) π₂ := by rw [p1_a.idx_comm]
            _ = E.comp (E.comp toA3 (E.pbSnd A.dom _)) π₂ := by simp only [toA3, E.pbLift_snd]
            _ = E.comp toA3 (E.comp (E.pbSnd A.dom _) π₂) := E.comp_assoc _ _ _
            _ = E.comp toA3 (E.comp midL (E.pbSnd A.dom A.cod)) := by simp only [midL, E.pbLift_snd]
            _ = E.comp (E.comp toA3 midL) (E.pbSnd A.dom A.cod) := (E.comp_assoc _ _ _).symm
      have h2 : E.comp (E.comp p2_a.toCopshHom.hom (E.pbSnd c (indexedReindex A.cod Y).idx)) (q9 A.cod A.dom) =
          E.comp toA3 midR := by
        apply E.pb_ext
        · have hstep : E.comp (E.comp (E.comp p2_a.toCopshHom.hom (E.pbSnd c (indexedReindex A.cod Y).idx)) (q9 A.cod A.dom)) (E.pbFst A.dom A.cod) =
              E.comp (E.pbSnd π₁ (indexedReindex A.cod Y).idx) (E.pbSnd A.cod A.dom) := by
            have hs1 : E.comp (E.comp (E.comp p2_a.toCopshHom.hom (E.pbSnd c (indexedReindex A.cod Y).idx)) (q9 A.cod A.dom)) (E.pbFst A.dom A.cod) =
                E.comp p2_a.toCopshHom.hom (E.comp (E.pbSnd c (indexedReindex A.cod Y).idx) (E.pbSnd A.cod Y.idx)) := by
              dsimp only [Y, genericYoneda]; rw [E.comp_assoc, E.comp_assoc, q27]
            rw [hs1]
            calc
              E.comp p2_a.toCopshHom.hom (E.comp (E.pbSnd c (indexedReindex A.cod Y).idx) (E.pbSnd A.cod Y.idx))
                = E.comp (q5 π₁ A.cod Y).toCopshHom.hom
                    (E.comp (q24 A.comp_cod.symm Y).toCopshHom.hom
                      (E.comp (q35 c A.cod Y).toCopshHom.hom
                        (E.comp (E.pbSnd c (indexedReindex A.cod Y).idx) (E.pbSnd A.cod Y.idx)))) := by
                    simp only [p2_a, IndexedCopshHom.comp, E.comp_assoc]
              _ = E.comp (q5 π₁ A.cod Y).toCopshHom.hom
                    (E.comp (q24 A.comp_cod.symm Y).toCopshHom.hom (E.pbSnd (E.comp c A.cod) Y.idx)) := by
                    congr 2; rw [← E.comp_assoc]; simp only [q35, E.pbLift_snd]
              _ = E.comp (q5 π₁ A.cod Y).toCopshHom.hom (E.pbSnd (E.comp π₁ A.cod) Y.idx) := by
                    congr 1; rw [q59, E.pbLift_snd]
              _ = E.comp (E.pbSnd π₁ (indexedReindex A.cod Y).idx) (E.pbSnd A.cod Y.idx) := by
                    simp only [q5, E.pbLift_snd]
          rw [hstep]
          calc
            E.comp (E.pbSnd π₁ (indexedReindex A.cod Y).idx) (E.pbSnd A.cod A.dom)
              = E.comp toA3 (E.pbFst A.dom _) := by simp only [toA3, Y, genericYoneda, E.pbLift_fst]
            _ = E.comp (E.comp toA3 midR) (E.pbFst A.dom A.cod) := by simp only [midR, E.comp_assoc, E.pbLift_fst]
        · calc
            E.comp (E.comp (E.comp p2_a.toCopshHom.hom (E.pbSnd c (indexedReindex A.cod Y).idx)) (q9 A.cod A.dom)) (E.pbSnd A.dom A.cod)
              = E.comp p2_a.toCopshHom.hom (E.comp (E.pbSnd c (indexedReindex A.cod Y).idx) (E.pbFst A.cod A.dom)) := by
                  dsimp only [Y, genericYoneda]; rw [E.comp_assoc, E.comp_assoc, q31]
            _ = E.comp p2_a.toCopshHom.hom (E.comp (E.pbFst c (indexedReindex A.cod Y).idx) c) := by
                  congr 1; exact (E.pbComm c (indexedReindex A.cod Y).idx).symm
            _ = E.comp (E.comp p2_a.toCopshHom.hom (E.pbFst c (indexedReindex A.cod Y).idx)) c := (E.comp_assoc _ _ _).symm
            _ = E.comp (E.pbFst π₁ (indexedReindex A.cod Y).idx) c := by rw [p2_a.idx_comm]
            _ = E.comp (E.comp toA3 (E.pbSnd A.dom _)) A.comp := by simp only [toA3, c, E.pbLift_snd]
            _ = E.comp (E.comp toA3 midR) (E.pbSnd A.dom A.cod) := by simp only [midR, E.comp_assoc, E.pbLift_snd]
      calc
        E.comp p1_a.toCopshHom.hom (E.comp (E.pbSnd π₂ (indexedReindex A.cod Y).idx) (E.comp (q9 A.cod Y.idx) A.comp))
          = E.comp (E.comp (E.comp p1_a.toCopshHom.hom (E.pbSnd π₂ (indexedReindex A.cod Y).idx)) (q9 A.cod A.dom)) A.comp := by
              simp only [Y, genericYoneda, E.comp_assoc]
        _ = E.comp (E.comp toA3 midL) A.comp := by rw [h1]
        _ = E.comp toA3 (E.comp midL A.comp) := E.comp_assoc _ _ _
        _ = E.comp toA3 (E.comp midR A.comp) := by rw [A.comp_assoc]
        _ = E.comp (E.comp toA3 midR) A.comp := (E.comp_assoc _ _ _).symm
        _ = E.comp (E.comp (E.comp p2_a.toCopshHom.hom (E.pbSnd c (indexedReindex A.cod Y).idx)) (q9 A.cod A.dom)) A.comp := by rw [← h2]
        _ = E.comp p2_a.toCopshHom.hom (E.comp (E.pbSnd c (indexedReindex A.cod Y).idx) (E.comp (q9 A.cod Y.idx) A.comp)) := by
              simp only [Y, genericYoneda, E.comp_assoc]
  have hCompInv_proj : ∀ {I J : E.Obj} (u : E.Hom I J) (v : E.Hom J A.obj),
      E.comp (F.map (q35 u v Y)).toCopshHom.hom
        (E.comp (E.comp (F.reindexIso u (indexedReindex v Y)).hom.toCopshHom.hom
          (indexedReindexMap u (F.reindexIso v Y).hom).toCopshHom.hom)
          (E.comp (E.pbSnd u (indexedReindex v FY).idx) (E.pbSnd v FY.idx))) =
      E.comp (F.reindexIso (E.comp u v) Y).hom.toCopshHom.hom (E.pbSnd (E.comp u v) FY.idx) := by
    intro I J u v
    have hcomp : E.comp (E.comp (F.map (q5 u v Y)).toCopshHom.hom
        (F.reindexIso (E.comp u v) Y).hom.toCopshHom.hom) (E.pbSnd (E.comp u v) FY.idx) =
        E.comp (E.comp (F.reindexIso u (indexedReindex v Y)).hom.toCopshHom.hom
          (indexedReindexMap u (F.reindexIso v Y).hom).toCopshHom.hom)
          (E.comp (E.pbSnd u (indexedReindex v FY).idx) (E.pbSnd v FY.idx)) :=
      F.reindexIso_comp u v Y
    rw [← hcomp, ← E.comp_assoc, ← E.comp_assoc]
    have hinv : E.comp (F.map (q35 u v Y)).toCopshHom.hom
        (F.map (q5 u v Y)).toCopshHom.hom = E.id _ := by
      have hmc : E.comp (F.map (q35 u v Y)).toCopshHom.hom
          (F.map (q5 u v Y)).toCopshHom.hom =
          (F.map (IndexedCopshHom.comp (q35 u v Y) (q5 u v Y))).toCopshHom.hom :=
        (congrArg (fun m => m.toCopshHom.hom) (F.map_comp (q35 u v Y) (q5 u v Y))).symm
      rw [hmc, q138, F.map_id]
      rfl
    rw [hinv, E.id_comp]
  let iso1 := E.comp (F.reindexIso π₁ (indexedReindex A.cod Y)).hom.toCopshHom.hom
    (indexedReindexMap π₁ (F.reindexIso A.cod Y).hom).toCopshHom.hom
  let liftTheta1 : E.Hom (indexedReindex π₁ (indexedReindex A.cod FY)).copsh.val
      (indexedReindex π₂ (indexedReindex A.cod FY)).copsh.val :=
    E.pbLift (E.pbFst π₁ _)
      (E.pbLift (E.comp (E.pbFst π₁ _) π₂)
        (E.comp (E.pbSnd π₁ _) (E.comp (q25 F).toCopshHom.hom (E.pbSnd A.dom FY.idx)))
        (by
          dsimp only [FY, indexedReindex]
          rw [E.comp_assoc, E.comp_assoc, E.comp_assoc (q25 F).toCopshHom.hom,
            ← E.pbComm A.dom (F.obj A.obj (genericYoneda E A)).idx,
            ← E.comp_assoc (q25 F).toCopshHom.hom, (q25 F).idx_comm,
            ← E.comp_assoc]
          dsimp only [indexedReindex]
          rw [← E.comp_assoc (E.pbSnd π₁ _),
            ← E.pbComm π₁ (E.pbFst A.cod (F.obj A.obj (genericYoneda E A)).idx),
            E.comp_assoc, E.comp_assoc]
          congr 1
          exact (E.pbComm A.dom A.cod).symm))
      (by simp only [indexedReindex, E.pbLift_fst])
  have hp1a_iso : E.comp (F.map p1_a).toCopshHom.hom
      (E.comp (F.reindexIso π₂ (indexedReindex A.cod Y)).hom.toCopshHom.hom
        (indexedReindexMap π₂ (F.reindexIso A.cod Y).hom).toCopshHom.hom) =
      E.comp iso1 liftTheta1 := by
    apply E.pb_ext
    · have h1 := (F.map p1_a).idx_comm
      have h2 := (F.reindexIso π₂ (indexedReindex A.cod Y)).hom.idx_comm
      have h3 := (indexedReindexMap π₂ (F.reindexIso A.cod Y).hom).idx_comm
      have h4 := (F.reindexIso π₁ (indexedReindex A.cod Y)).hom.idx_comm
      have h5 := (indexedReindexMap π₁ (F.reindexIso A.cod Y).hom).idx_comm
      calc
        E.comp (E.comp (F.map p1_a).toCopshHom.hom
            (E.comp (F.reindexIso π₂ (indexedReindex A.cod Y)).hom.toCopshHom.hom
              (indexedReindexMap π₂ (F.reindexIso A.cod Y).hom).toCopshHom.hom))
            (E.pbFst π₂ _)
          = E.comp (F.map p1_a).toCopshHom.hom
              (E.comp (F.reindexIso π₂ (indexedReindex A.cod Y)).hom.toCopshHom.hom
                (E.comp (indexedReindexMap π₂ (F.reindexIso A.cod Y).hom).toCopshHom.hom (E.pbFst π₂ _))) := by
              simp only [E.comp_assoc]
        _ = (F.obj _ (indexedReindex π₁ (indexedReindex A.cod Y))).idx := by rw [h3, h2, h1]
        _ = E.comp iso1 (E.pbFst π₁ _) := by simp only [iso1, E.comp_assoc, h5, h4]
        _ = E.comp (E.comp iso1 liftTheta1) (E.pbFst π₂ _) := by
              simp only [liftTheta1, E.comp_assoc, E.pbLift_fst]; rfl
    · apply E.pb_ext
      · calc
          E.comp (E.comp (E.comp (F.map p1_a).toCopshHom.hom
              (E.comp (F.reindexIso π₂ (indexedReindex A.cod Y)).hom.toCopshHom.hom
                (indexedReindexMap π₂ (F.reindexIso A.cod Y).hom).toCopshHom.hom))
              (E.pbSnd π₂ _)) (E.pbFst A.cod FY.idx)
            = E.comp (E.comp (F.map p1_a).toCopshHom.hom
                (E.comp (F.reindexIso π₂ (indexedReindex A.cod Y)).hom.toCopshHom.hom
                  (indexedReindexMap π₂ (F.reindexIso A.cod Y).hom).toCopshHom.hom))
                (E.comp (E.pbSnd π₂ _) (E.pbFst A.cod FY.idx)) := E.comp_assoc _ _ _
          _ = E.comp (E.comp (F.map p1_a).toCopshHom.hom
                (E.comp (F.reindexIso π₂ (indexedReindex A.cod Y)).hom.toCopshHom.hom
                  (indexedReindexMap π₂ (F.reindexIso A.cod Y).hom).toCopshHom.hom))
                (E.comp (E.pbFst π₂ _) π₂) := by rw [← E.pbComm π₂ _]
          _ = E.comp (E.comp (E.comp (F.map p1_a).toCopshHom.hom
                (E.comp (F.reindexIso π₂ (indexedReindex A.cod Y)).hom.toCopshHom.hom
                  (indexedReindexMap π₂ (F.reindexIso A.cod Y).hom).toCopshHom.hom))
                (E.pbFst π₂ _)) π₂ := (E.comp_assoc _ _ _).symm
          _ = E.comp (E.comp iso1 (E.pbFst π₁ _)) π₂ := by
                congr 1
                have h1 := (F.map p1_a).idx_comm
                have h2 := (F.reindexIso π₂ (indexedReindex A.cod Y)).hom.idx_comm
                have h3 := (indexedReindexMap π₂ (F.reindexIso A.cod Y).hom).idx_comm
                have h4 := (F.reindexIso π₁ (indexedReindex A.cod Y)).hom.idx_comm
                have h5 := (indexedReindexMap π₁ (F.reindexIso A.cod Y).hom).idx_comm
                simp only [iso1, E.comp_assoc, h3, h2, h1, h5, h4]
          _ = E.comp iso1 (E.comp (E.pbFst π₁ _) π₂) := E.comp_assoc _ _ _
          _ = E.comp (E.comp (E.comp iso1 liftTheta1) (E.pbSnd π₂ _)) (E.pbFst A.cod FY.idx) := by
                simp only [liftTheta1, E.comp_assoc, E.pbLift_snd, E.pbLift_fst]; rfl
      · calc
          E.comp (E.comp (E.comp (F.map p1_a).toCopshHom.hom
              (E.comp (F.reindexIso π₂ (indexedReindex A.cod Y)).hom.toCopshHom.hom
                (indexedReindexMap π₂ (F.reindexIso A.cod Y).hom).toCopshHom.hom))
              (E.pbSnd π₂ _)) (E.pbSnd A.cod FY.idx)
            = E.comp (F.map p1_a).toCopshHom.hom
                (E.comp (E.comp (F.reindexIso π₂ (indexedReindex A.cod Y)).hom.toCopshHom.hom
                  (indexedReindexMap π₂ (F.reindexIso A.cod Y).hom).toCopshHom.hom)
                  (E.comp (E.pbSnd π₂ _) (E.pbSnd A.cod FY.idx))) := by simp only [E.comp_assoc]
          _ = E.comp (F.map (IndexedCopshHom.comp (indexedReindexMap π₁ (q18 A)) (q5 π₁ A.dom Y))).toCopshHom.hom
                (E.comp (F.map (q24 (E.pbComm A.dom A.cod) Y)).toCopshHom.hom
                  (E.comp (F.map (q35 π₂ A.cod Y)).toCopshHom.hom
                    (E.comp (E.comp (F.reindexIso π₂ (indexedReindex A.cod Y)).hom.toCopshHom.hom
                      (indexedReindexMap π₂ (F.reindexIso A.cod Y).hom).toCopshHom.hom)
                      (E.comp (E.pbSnd π₂ _) (E.pbSnd A.cod FY.idx))))) := by
                dsimp only [p1_a]
                rw [F.map_comp (IndexedCopshHom.comp (indexedReindexMap π₁ (q18 A)) (q5 π₁ A.dom Y))
                  (IndexedCopshHom.comp (q24 (E.pbComm A.dom A.cod) Y) (q35 π₂ A.cod Y))]
                rw [F.map_comp (q24 (E.pbComm A.dom A.cod) Y) (q35 π₂ A.cod Y)]
                simp only [IndexedCopshHom.comp, E.comp_assoc]
          _ = E.comp (F.map (IndexedCopshHom.comp (indexedReindexMap π₁ (q18 A)) (q5 π₁ A.dom Y))).toCopshHom.hom
                (E.comp (E.comp (F.map (q24 (E.pbComm A.dom A.cod) Y)).toCopshHom.hom
                  (F.reindexIso (E.comp π₂ A.cod) Y).hom.toCopshHom.hom) (E.pbSnd (E.comp π₂ A.cod) FY.idx)) := by
                rw [hCompInv_proj π₂ A.cod, E.comp_assoc]
          _ = E.comp (E.comp (F.map (IndexedCopshHom.comp (indexedReindexMap π₁ (q18 A)) (q5 π₁ A.dom Y))).toCopshHom.hom
                (F.reindexIso (E.comp π₁ A.dom) Y).hom.toCopshHom.hom) (E.pbSnd (E.comp π₁ A.dom) FY.idx) := by
                rw [q75 F (E.pbComm A.dom A.cod) Y, E.comp_assoc]
          _ = E.comp iso1 (E.comp (E.pbSnd π₁ _) (E.comp (q25 F).toCopshHom.hom (E.pbSnd A.dom FY.idx))) :=
                (q82 F π₁).symm
          _ = E.comp (E.comp (E.comp iso1 liftTheta1) (E.pbSnd π₂ _)) (E.pbSnd A.cod FY.idx) := by
                simp only [liftTheta1, E.comp_assoc, E.pbLift_snd]; rfl
  let liftC : E.Hom (indexedReindex π₁ (indexedReindex A.cod FY)).copsh.val
      (indexedReindex c (indexedReindex A.cod FY)).copsh.val :=
    E.pbLift (E.pbFst π₁ _)
      (E.pbLift (E.comp (E.pbFst π₁ _) c)
        (E.comp (E.pbSnd π₁ _) (E.pbSnd A.cod FY.idx))
        (by
          dsimp only [FY, indexedReindex]
          rw [E.comp_assoc, E.comp_assoc, ← E.pbComm A.cod (F.obj A.obj (genericYoneda E A)).idx,
            ← E.comp_assoc (E.pbSnd π₁ _),
            ← E.pbComm π₁ (E.pbFst A.cod (F.obj A.obj (genericYoneda E A)).idx),
            E.comp_assoc, A.comp_cod]))
      (by simp only [indexedReindex, E.pbLift_fst])
  have hp2a_iso : E.comp (F.map p2_a).toCopshHom.hom
      (E.comp (F.reindexIso c (indexedReindex A.cod Y)).hom.toCopshHom.hom
        (indexedReindexMap c (F.reindexIso A.cod Y).hom).toCopshHom.hom) =
      E.comp iso1 liftC := by
    apply E.pb_ext
    · have h1 := (F.map p2_a).idx_comm
      have h2 := (F.reindexIso c (indexedReindex A.cod Y)).hom.idx_comm
      have h3 := (indexedReindexMap c (F.reindexIso A.cod Y).hom).idx_comm
      have h4 := (F.reindexIso π₁ (indexedReindex A.cod Y)).hom.idx_comm
      have h5 := (indexedReindexMap π₁ (F.reindexIso A.cod Y).hom).idx_comm
      calc
        E.comp (E.comp (F.map p2_a).toCopshHom.hom
            (E.comp (F.reindexIso c (indexedReindex A.cod Y)).hom.toCopshHom.hom
              (indexedReindexMap c (F.reindexIso A.cod Y).hom).toCopshHom.hom))
            (E.pbFst c _)
          = E.comp (F.map p2_a).toCopshHom.hom
              (E.comp (F.reindexIso c (indexedReindex A.cod Y)).hom.toCopshHom.hom
                (E.comp (indexedReindexMap c (F.reindexIso A.cod Y).hom).toCopshHom.hom (E.pbFst c _))) := by
              simp only [E.comp_assoc]
        _ = (F.obj _ (indexedReindex π₁ (indexedReindex A.cod Y))).idx := by rw [h3, h2, h1]
        _ = E.comp iso1 (E.pbFst π₁ _) := by simp only [iso1, E.comp_assoc, h5, h4]
        _ = E.comp (E.comp iso1 liftC) (E.pbFst c _) := by
              simp only [liftC, E.comp_assoc, E.pbLift_fst]; rfl
    · apply E.pb_ext
      · calc
          E.comp (E.comp (E.comp (F.map p2_a).toCopshHom.hom
              (E.comp (F.reindexIso c (indexedReindex A.cod Y)).hom.toCopshHom.hom
                (indexedReindexMap c (F.reindexIso A.cod Y).hom).toCopshHom.hom))
              (E.pbSnd c _)) (E.pbFst A.cod FY.idx)
            = E.comp (E.comp (F.map p2_a).toCopshHom.hom
                (E.comp (F.reindexIso c (indexedReindex A.cod Y)).hom.toCopshHom.hom
                  (indexedReindexMap c (F.reindexIso A.cod Y).hom).toCopshHom.hom))
                (E.comp (E.pbFst c _) c) := by rw [E.comp_assoc, ← E.pbComm c _]
          _ = E.comp (E.comp (E.comp (F.map p2_a).toCopshHom.hom
                (E.comp (F.reindexIso c (indexedReindex A.cod Y)).hom.toCopshHom.hom
                  (indexedReindexMap c (F.reindexIso A.cod Y).hom).toCopshHom.hom))
                (E.pbFst c _)) c := (E.comp_assoc _ _ _).symm
          _ = E.comp (E.comp iso1 (E.pbFst π₁ _)) c := by
                congr 1
                have h1 := (F.map p2_a).idx_comm
                have h2 := (F.reindexIso c (indexedReindex A.cod Y)).hom.idx_comm
                have h3 := (indexedReindexMap c (F.reindexIso A.cod Y).hom).idx_comm
                have h4 := (F.reindexIso π₁ (indexedReindex A.cod Y)).hom.idx_comm
                have h5 := (indexedReindexMap π₁ (F.reindexIso A.cod Y).hom).idx_comm
                simp only [iso1, E.comp_assoc, h3, h2, h1, h5, h4]
          _ = E.comp (E.comp (E.comp iso1 liftC) (E.pbSnd c _)) (E.pbFst A.cod FY.idx) := by
                simp only [liftC, E.comp_assoc, E.pbLift_snd, E.pbLift_fst]; rfl
      · have hcompC : E.comp (E.comp (F.map (q5 π₁ A.cod Y)).toCopshHom.hom
            (F.reindexIso (E.comp π₁ A.cod) Y).hom.toCopshHom.hom) (E.pbSnd (E.comp π₁ A.cod) FY.idx) =
            E.comp iso1 (E.comp (E.pbSnd π₁ _) (E.pbSnd A.cod FY.idx)) :=
          F.reindexIso_comp π₁ A.cod Y
        calc
          E.comp (E.comp (E.comp (F.map p2_a).toCopshHom.hom
              (E.comp (F.reindexIso c (indexedReindex A.cod Y)).hom.toCopshHom.hom
                (indexedReindexMap c (F.reindexIso A.cod Y).hom).toCopshHom.hom))
              (E.pbSnd c _)) (E.pbSnd A.cod FY.idx)
            = E.comp (F.map (q5 π₁ A.cod Y)).toCopshHom.hom
                (E.comp (F.map (q24 A.comp_cod.symm Y)).toCopshHom.hom
                  (E.comp (F.map (q35 c A.cod Y)).toCopshHom.hom
                    (E.comp (E.comp (F.reindexIso c (indexedReindex A.cod Y)).hom.toCopshHom.hom
                      (indexedReindexMap c (F.reindexIso A.cod Y).hom).toCopshHom.hom)
                      (E.comp (E.pbSnd c _) (E.pbSnd A.cod FY.idx))))) := by
                dsimp only [p2_a]; rw [F.map_comp, F.map_comp]; simp only [IndexedCopshHom.comp, E.comp_assoc]
          _ = E.comp (F.map (q5 π₁ A.cod Y)).toCopshHom.hom
                (E.comp (E.comp (F.map (q24 A.comp_cod.symm Y)).toCopshHom.hom
                  (F.reindexIso (E.comp c A.cod) Y).hom.toCopshHom.hom) (E.pbSnd (E.comp c A.cod) FY.idx)) := by
                rw [hCompInv_proj c A.cod, E.comp_assoc]
          _ = E.comp (E.comp (F.map (q5 π₁ A.cod Y)).toCopshHom.hom
                (F.reindexIso (E.comp π₁ A.cod) Y).hom.toCopshHom.hom) (E.pbSnd (E.comp π₁ A.cod) FY.idx) := by
                rw [q75 F A.comp_cod.symm Y, E.comp_assoc]
          _ = E.comp iso1 (E.comp (E.pbSnd π₁ _) (E.pbSnd A.cod FY.idx)) := hcompC
          _ = E.comp (E.comp (E.comp iso1 liftC) (E.pbSnd c _)) (E.pbSnd A.cod FY.idx) := by
                simp only [liftC, E.comp_assoc, E.pbLift_snd]; rfl
  have hF1 : E.comp (E.comp (F.map path1).toCopshHom.hom (F.reindexIso (E.comp c A.dom) Y).hom.toCopshHom.hom)
      (E.pbSnd (E.comp c A.dom) FY.idx) =
      E.comp iso1 (E.comp liftTheta1 (E.comp (E.pbSnd π₂ _)
        (E.comp (q25 F).toCopshHom.hom (E.pbSnd A.dom FY.idx)))) := by
    calc
      E.comp (E.comp (F.map path1).toCopshHom.hom (F.reindexIso (E.comp c A.dom) Y).hom.toCopshHom.hom)
          (E.pbSnd (E.comp c A.dom) FY.idx)
        = E.comp (F.map p1_a).toCopshHom.hom
            (E.comp (F.map (IndexedCopshHom.comp (indexedReindexMap π₂ (q18 A)) (q5 π₂ A.dom Y))).toCopshHom.hom
              (E.comp (E.comp (F.map (q24 A.comp_dom.symm Y)).toCopshHom.hom
                (F.reindexIso (E.comp c A.dom) Y).hom.toCopshHom.hom) (E.pbSnd (E.comp c A.dom) FY.idx))) := by
            dsimp only [path1, p1_b]
            rw [F.map_comp p1_a
              (IndexedCopshHom.comp
                (IndexedCopshHom.comp (indexedReindexMap π₂ (q18 A)) (q5 π₂ A.dom Y))
                (q24 A.comp_dom.symm Y))]
            rw [F.map_comp (IndexedCopshHom.comp (indexedReindexMap π₂ (q18 A)) (q5 π₂ A.dom Y))
              (q24 A.comp_dom.symm Y)]
            simp only [IndexedCopshHom.comp, E.comp_assoc]
      _ = E.comp (F.map p1_a).toCopshHom.hom
            (E.comp (E.comp (F.map (IndexedCopshHom.comp (indexedReindexMap π₂ (q18 A)) (q5 π₂ A.dom Y))).toCopshHom.hom
              (F.reindexIso (E.comp π₂ A.dom) Y).hom.toCopshHom.hom) (E.pbSnd (E.comp π₂ A.dom) FY.idx)) := by
            rw [q75 F A.comp_dom.symm Y, E.comp_assoc]
      _ = E.comp (E.comp (F.map p1_a).toCopshHom.hom
            (E.comp (F.reindexIso π₂ (indexedReindex A.cod Y)).hom.toCopshHom.hom
              (indexedReindexMap π₂ (F.reindexIso A.cod Y).hom).toCopshHom.hom))
            (E.comp (E.pbSnd π₂ _) (E.comp (q25 F).toCopshHom.hom (E.pbSnd A.dom FY.idx))) := by
            rw [← q82 F π₂, ← E.comp_assoc]
      _ = E.comp iso1 (E.comp liftTheta1 (E.comp (E.pbSnd π₂ _)
            (E.comp (q25 F).toCopshHom.hom (E.pbSnd A.dom FY.idx)))) := by
            rw [hp1a_iso, E.comp_assoc]
  have hF2 : E.comp (E.comp (F.map path2).toCopshHom.hom (F.reindexIso (E.comp c A.dom) Y).hom.toCopshHom.hom)
      (E.pbSnd (E.comp c A.dom) FY.idx) =
      E.comp iso1 (E.comp liftC (E.comp (E.pbSnd c _)
        (E.comp (q25 F).toCopshHom.hom (E.pbSnd A.dom FY.idx)))) := by
    calc
      E.comp (E.comp (F.map path2).toCopshHom.hom (F.reindexIso (E.comp c A.dom) Y).hom.toCopshHom.hom)
          (E.pbSnd (E.comp c A.dom) FY.idx)
        = E.comp (F.map p2_a).toCopshHom.hom
            (E.comp (E.comp (F.map p2_b).toCopshHom.hom (F.reindexIso (E.comp c A.dom) Y).hom.toCopshHom.hom)
              (E.pbSnd (E.comp c A.dom) FY.idx)) := by
            dsimp only [path2]; rw [F.map_comp]; simp only [IndexedCopshHom.comp, E.comp_assoc]
      _ = E.comp (E.comp (F.map p2_a).toCopshHom.hom
            (E.comp (F.reindexIso c (indexedReindex A.cod Y)).hom.toCopshHom.hom
              (indexedReindexMap c (F.reindexIso A.cod Y).hom).toCopshHom.hom))
            (E.comp (E.pbSnd c _) (E.comp (q25 F).toCopshHom.hom (E.pbSnd A.dom FY.idx))) := by
            dsimp only [p2_b]; rw [← q82 F c, ← E.comp_assoc]
      _ = E.comp iso1 (E.comp liftC (E.comp (E.pbSnd c _)
            (E.comp (q25 F).toCopshHom.hom (E.pbSnd A.dom FY.idx)))) := by
            rw [hp2a_iso, E.comp_assoc]
  have hcancel : E.comp liftTheta1 (E.comp (E.pbSnd π₂ _)
      (E.comp (q25 F).toCopshHom.hom (E.pbSnd A.dom FY.idx))) =
      E.comp liftC (E.comp (E.pbSnd c _)
        (E.comp (q25 F).toCopshHom.hom (E.pbSnd A.dom FY.idx))) :=
    q111 F π₁ A.cod Y (by rw [← hF1, hpath, hF2])
  let τ : E.Hom (E.pb (E.comp (E.pbSnd FY.idx A.cod) A.dom) A.cod)
      (indexedReindex π₁ (indexedReindex A.cod FY)).copsh.val :=
    E.pbLift
      (E.pbLift
        (E.comp (E.pbFst (E.comp (E.pbSnd FY.idx A.cod) A.dom) A.cod) (E.pbSnd FY.idx A.cod))
        (E.pbSnd (E.comp (E.pbSnd FY.idx A.cod) A.dom) A.cod)
        (by rw [E.comp_assoc, E.pbComm]))
      (E.pbLift
        (E.comp (E.pbFst (E.comp (E.pbSnd FY.idx A.cod) A.dom) A.cod) (E.pbSnd FY.idx A.cod))
        (E.comp (E.pbFst (E.comp (E.pbSnd FY.idx A.cod) A.dom) A.cod) (E.pbFst FY.idx A.cod))
        (by rw [E.comp_assoc, E.comp_assoc, E.pbComm]))
      (by simp only [indexedReindex, π₁, E.pbLift_fst])
  let lhsLift : E.Hom (E.pb (E.comp (E.pbSnd FY.idx A.cod) A.dom) A.cod) (E.pb FY.idx A.cod) :=
    E.pbLift
      (E.comp (E.pbFst (E.comp (E.pbSnd FY.idx A.cod) A.dom) A.cod) (q39 F))
      (E.pbSnd (E.comp (E.pbSnd FY.idx A.cod) A.dom) A.cod)
      (by rw [E.comp_assoc, q116, E.pbComm])
  let rhsLift : E.Hom (E.pb (E.comp (E.pbSnd FY.idx A.cod) A.dom) A.cod) (E.pb FY.idx A.cod) :=
    E.pbLift
      (E.comp (E.pbFst (E.comp (E.pbSnd FY.idx A.cod) A.dom) A.cod) (E.pbFst FY.idx A.cod))
      (E.comp
        (E.pbLift
          (E.comp (E.pbFst (E.comp (E.pbSnd FY.idx A.cod) A.dom) A.cod) (E.pbSnd FY.idx A.cod))
          (E.pbSnd (E.comp (E.pbSnd FY.idx A.cod) A.dom) A.cod)
          (by rw [E.comp_assoc, E.pbComm]))
        A.comp)
      (by rw [E.comp_assoc, E.comp_assoc, A.comp_cod, ← E.comp_assoc (E.pbLift _ _ _), E.pbLift_fst, E.comp_assoc, E.pbComm])
  have hτL : E.comp (E.comp τ liftTheta1) (E.pbSnd π₂ _) = E.comp lhsLift (q9 FY.idx A.cod) := by
    apply E.pb_ext
    · calc
        E.comp (E.comp (E.comp τ liftTheta1) (E.pbSnd π₂ _)) (E.pbFst A.cod FY.idx)
          = E.comp τ (E.comp (E.pbFst π₁ _) π₂) := by
              simp only [liftTheta1, E.comp_assoc, E.pbLift_snd, E.pbLift_fst]
        _ = E.comp (E.pbSnd (E.comp (E.pbSnd FY.idx A.cod) A.dom) A.cod) (E.id A.mor) := by
              rw [← E.comp_assoc]; dsimp only [τ, π₂]; rw [E.pbLift_fst, E.pbLift_snd, E.comp_id]
        _ = E.comp (E.comp lhsLift (q9 FY.idx A.cod)) (E.pbFst A.cod FY.idx) := by
              simp only [lhsLift, q9, E.comp_assoc, E.pbLift_fst, E.pbLift_snd, E.comp_id]
    · calc
        E.comp (E.comp (E.comp τ liftTheta1) (E.pbSnd π₂ _)) (E.pbSnd A.cod FY.idx)
          = E.comp τ (E.comp (E.pbSnd π₁ _) (E.comp (q25 F).toCopshHom.hom (E.pbSnd A.dom FY.idx))) := by
              simp only [liftTheta1, E.comp_assoc, E.pbLift_snd]
        _ = E.comp (E.comp (E.pbFst (E.comp (E.pbSnd FY.idx A.cod) A.dom) A.cod) (q9 FY.idx A.cod))
              (E.comp (q25 F).toCopshHom.hom (E.pbSnd A.dom FY.idx)) := by
              rw [← E.comp_assoc]
              congr 1
              apply E.pb_ext
              · simp only [τ, q9, E.comp_assoc, E.pbLift_snd, E.pbLift_fst]
              · simp only [τ, q9, E.comp_assoc, E.pbLift_snd]
        _ = E.comp (E.comp lhsLift (q9 FY.idx A.cod)) (E.pbSnd A.cod FY.idx) := by
              simp only [lhsLift, q9, q39, FY, E.comp_assoc, E.pbLift_snd, E.pbLift_fst]
  have hτR : E.comp (E.comp τ liftC) (E.pbSnd c _) = E.comp rhsLift (q9 FY.idx A.cod) := by
    apply E.pb_ext
    · calc
        E.comp (E.comp (E.comp τ liftC) (E.pbSnd c _)) (E.pbFst A.cod FY.idx)
          = E.comp τ (E.comp (E.pbFst π₁ _) c) := by
              simp only [liftC, E.comp_assoc, E.pbLift_snd, E.pbLift_fst]
        _ = E.comp (E.comp rhsLift (q9 FY.idx A.cod)) (E.pbFst A.cod FY.idx) := by
              rw [← E.comp_assoc]; simp only [τ, rhsLift, q9, c, E.comp_assoc, E.pbLift_fst, E.pbLift_snd]
    · calc
        E.comp (E.comp (E.comp τ liftC) (E.pbSnd c _)) (E.pbSnd A.cod FY.idx)
          = E.comp τ (E.comp (E.pbSnd π₁ _) (E.pbSnd A.cod FY.idx)) := by
              simp only [liftC, E.comp_assoc, E.pbLift_snd]
        _ = E.comp (E.comp rhsLift (q9 FY.idx A.cod)) (E.pbSnd A.cod FY.idx) := by
              rw [← E.comp_assoc]; simp only [τ, rhsLift, q9, E.comp_assoc, E.pbLift_snd, E.pbLift_fst]
  show E.comp lhsLift (q39 F) = E.comp rhsLift (q39 F)
  calc
    E.comp lhsLift (q39 F)
      = E.comp (E.comp lhsLift (q9 FY.idx A.cod))
          (E.comp (q25 F).toCopshHom.hom (E.pbSnd A.dom FY.idx)) := by
          dsimp only [q39, FY]; exact (E.comp_assoc _ _ _).symm
    _ = E.comp (E.comp (E.comp τ liftTheta1) (E.pbSnd π₂ _))
          (E.comp (q25 F).toCopshHom.hom (E.pbSnd A.dom FY.idx)) := by rw [← hτL]
    _ = E.comp τ (E.comp liftTheta1 (E.comp (E.pbSnd π₂ _)
          (E.comp (q25 F).toCopshHom.hom (E.pbSnd A.dom FY.idx)))) := by simp only [E.comp_assoc]
    _ = E.comp τ (E.comp liftC (E.comp (E.pbSnd c _)
          (E.comp (q25 F).toCopshHom.hom (E.pbSnd A.dom FY.idx)))) := by rw [hcancel]
    _ = E.comp (E.comp (E.comp τ liftC) (E.pbSnd c _))
          (E.comp (q25 F).toCopshHom.hom (E.pbSnd A.dom FY.idx)) := by simp only [E.comp_assoc]
    _ = E.comp (E.comp rhsLift (q9 FY.idx A.cod))
          (E.comp (q25 F).toCopshHom.hom (E.pbSnd A.dom FY.idx)) := by rw [hτR]
    _ = E.comp rhsLift (q39 F) := by
          dsimp only [q39, FY]; exact E.comp_assoc _ _ _

private abbrev q11 {E : BaseCat.{u}} {A B : InternalCat E}
    (F : IndexedCoCont E A B) : InternalProf E A B where
  val := (F.obj A.obj (genericYoneda E A)).copsh.val
  s := (F.obj A.obj (genericYoneda E A)).idx
  t := (F.obj A.obj (genericYoneda E A)).copsh.proj
  lact := (F.obj A.obj (genericYoneda E A)).copsh.act
  lact_t := (F.obj A.obj (genericYoneda E A)).copsh.act_proj
  lact_s := (F.obj A.obj (genericYoneda E A)).idx_act
  lact_id := (F.obj A.obj (genericYoneda E A)).copsh.act_id
  lact_comp := (F.obj A.obj (genericYoneda E A)).copsh.act_comp
  ract := q39 F
  ract_s := q116 F
  ract_t := q135 F
  ract_id := q170 F
  ract_comp := q162 F
  lr_comm := q153 F

private noncomputable def q51 {E : BaseCat.{u}} {A B : InternalCat E}
    (P : InternalProf E A B) :
    InternalProfIso (q11 (q21 P)) P :=
  let Y := genericYoneda E A
  let s₀ : E.Hom P.val (q22 P Y.copsh) :=
    E.pbLift (E.id P.val) (E.comp P.s A.id)
      (by dsimp only [Y, genericYoneda]; rw [E.id_comp, E.comp_assoc, A.id_cod, E.comp_id])
  let s₁ : E.Hom (q22 P Y.copsh) (q32 P Y.copsh) :=
    E.pbLift (E.id (E.pb P.s A.cod))
      (E.comp (E.pbSnd P.s A.cod) (E.comp A.dom A.id))
      (by dsimp only [Y, genericYoneda]; rw [E.id_comp, E.comp_assoc, E.comp_assoc, A.id_cod, E.comp_id])
  let homM : E.Hom (q44 P Y.copsh) P.val :=
    E.coeqDesc P.ract P.ract_comp
  let invM : E.Hom P.val (q44 P Y.copsh) :=
    E.comp s₀ (q1 P Y.copsh)
  have hpi_hom : E.comp (q1 P Y.copsh) homM = P.ract :=
    E.coeqPi_desc P.ract P.ract_comp
  have hhom_inv : E.comp homM invM = E.id (q44 P Y.copsh) := by
    apply E.coeq_ext
    have h1 : E.comp (q1 P Y.copsh) (E.comp homM invM) =
        E.comp (E.comp P.ract s₀) (q1 P Y.copsh) :=
      (E.comp_assoc _ _ _).symm.trans <|
      (congrArg (fun m => E.comp m invM) hpi_hom).trans <|
      (E.comp_assoc _ _ _).symm
    have hd0_eq : E.comp P.ract s₀ = E.comp s₁ (q7 P Y.copsh) := by
      apply E.pb_ext
      · exact
          (E.comp_assoc _ _ _).trans <|
          (congrArg (E.comp P.ract) (E.pbLift_fst _ _ _)).trans <|
          (E.comp_id _).trans <|
          (E.id_comp _).symm.trans <|
          (congrArg (fun m => E.comp m P.ract) (E.pbLift_fst _ _ _).symm).trans <|
          (E.comp_assoc _ _ _).trans <|
          (congrArg (E.comp s₁) (E.pbLift_fst _ _ _).symm).trans <|
          (E.comp_assoc _ _ _).symm
      · exact
          (E.comp_assoc _ _ _).trans <|
          (congrArg (E.comp P.ract) (E.pbLift_snd _ _ _)).trans <|
          (E.comp_assoc _ _ _).symm.trans <|
          (congrArg (fun m => E.comp m A.id) P.ract_s).trans <|
          (E.comp_assoc _ _ _).trans <|
          (E.pbLift_snd _ _ _).symm.trans <|
          (congrArg (E.comp s₁) (E.pbLift_snd _ _ _).symm).trans <|
          (E.comp_assoc _ _ _).symm
    have hd1_eq : E.comp s₁ (q8 P Y.copsh) = E.id (q22 P Y.copsh) := by
      apply E.pb_ext
      · exact
          (E.comp_assoc _ _ _).trans <|
          (congrArg (E.comp s₁) (E.pbLift_fst _ _ _)).trans <|
          (E.comp_assoc _ _ _).symm.trans <|
          (congrArg (fun m => E.comp m (E.pbFst P.s A.cod)) (E.pbLift_fst _ _ _)).trans <|
          (E.id_comp _).trans (E.id_comp _).symm
      · have hm : E.comp s₁ (E.pbLift (E.comp (E.pbFst (E.comp (E.pbSnd P.s A.cod) A.dom) Y.copsh.proj) (E.pbSnd P.s A.cod))
            (E.pbSnd (E.comp (E.pbSnd P.s A.cod) A.dom) Y.copsh.proj)
            ((E.comp_assoc _ _ _).trans (E.pbComm _ _))) =
            E.comp (E.pbSnd P.s A.cod)
              (E.pbLift (E.id A.mor) (E.comp A.dom A.id)
                ((E.id_comp _).trans <| (E.comp_id _).symm.trans <|
                  (congrArg (E.comp A.dom) A.id_cod.symm).trans (E.comp_assoc _ _ _).symm)) := by
          apply E.pb_ext
          · exact
              (E.comp_assoc _ _ _).trans <|
              (congrArg (E.comp s₁) (E.pbLift_fst _ _ _)).trans <|
              (E.comp_assoc _ _ _).symm.trans <|
              (congrArg (fun m => E.comp m (E.pbSnd P.s A.cod)) (E.pbLift_fst _ _ _)).trans <|
              (E.id_comp _).trans <|
              (E.comp_id _).symm.trans <|
              (congrArg (E.comp (E.pbSnd P.s A.cod)) (E.pbLift_fst _ _ _).symm).trans <|
              (E.comp_assoc _ _ _).symm
          · exact
              (E.comp_assoc _ _ _).trans <|
              (congrArg (E.comp s₁) (E.pbLift_snd _ _ _)).trans <|
              (E.pbLift_snd _ _ _).trans <|
              (congrArg (E.comp (E.pbSnd P.s A.cod)) (E.pbLift_snd _ _ _).symm).trans <|
              (E.comp_assoc _ _ _).symm
        exact
          (E.comp_assoc _ _ _).trans <|
          (congrArg (E.comp s₁) (E.pbLift_snd _ _ _)).trans <|
          (E.comp_assoc _ _ _).symm.trans <|
          (congrArg (fun m => E.comp m A.comp) hm).trans <|
          (E.comp_assoc _ _ _).trans <|
          (congrArg (E.comp (E.pbSnd P.s A.cod)) A.comp_id).trans <|
          (E.comp_id _).trans (E.id_comp _).symm
    exact
      h1.trans <|
      (congrArg (fun m => E.comp m (q1 P Y.copsh)) hd0_eq).trans <|
      (E.comp_assoc _ _ _).trans <|
      (congrArg (E.comp s₁) (E.coeqComm _ _)).trans <|
      (E.comp_assoc _ _ _).symm.trans <|
      (congrArg (fun m => E.comp m (q1 P Y.copsh)) hd1_eq).trans <|
      (E.id_comp _).trans (E.comp_id _).symm
  have hinv_hom : E.comp invM homM = E.id P.val := by
    calc
      E.comp invM homM
        = E.comp s₀ (E.comp (q1 P Y.copsh) homM) := E.comp_assoc _ _ _
      _ = E.comp s₀ P.ract := by rw [hpi_hom]
      _ = E.id P.val := P.ract_id
  have hs : E.comp homM P.s = (q11 (q21 P)).s := by
    apply E.coeq_ext
    show E.comp (q1 P Y.copsh) (E.comp homM P.s) =
      E.comp (q1 P Y.copsh) (q4 P Y)
    rw [← E.comp_assoc, hpi_hom, q36]
    exact P.ract_s
  have ht : E.comp homM P.t = (q11 (q21 P)).t := by
    apply E.coeq_ext
    show E.comp (q1 P Y.copsh) (E.comp homM P.t) =
      E.comp (q1 P Y.copsh) (q2 P Y.copsh)
    rw [← E.comp_assoc, hpi_hom, q20]
    exact P.ract_t
  have hlact : E.comp (q11 (q21 P)).lact homM =
      E.comp (E.pbLift (E.pbFst B.dom (q11 (q21 P)).t)
        (E.comp (E.pbSnd B.dom (q11 (q21 P)).t) homM)
        (by rw [E.comp_assoc, ht, E.pbComm])) P.lact := by
    have hpb := q58 (q57 E (q7 P Y.copsh) (q8 P Y.copsh))
      (q2 P Y.copsh) B.dom
    apply q60 hpb
    let πu := E.pbLift (E.pbFst B.dom (E.comp (q1 P Y.copsh) (q2 P Y.copsh)))
      (E.comp (E.pbSnd B.dom (E.comp (q1 P Y.copsh) (q2 P Y.copsh)))
        (q1 P Y.copsh))
      (by rw [E.pbComm, E.comp_assoc])
    let toB : E.Hom (E.pb B.dom (E.comp (q1 P Y.copsh) (q2 P Y.copsh)))
        (E.pb (E.comp (E.pbSnd B.dom P.t) P.s) A.cod) :=
      E.pbLift
        (E.pbLift
          (E.pbFst B.dom (E.comp (q1 P Y.copsh) (q2 P Y.copsh)))
          (E.comp (E.pbSnd B.dom (E.comp (q1 P Y.copsh) (q2 P Y.copsh))) (E.pbFst P.s A.cod))
          (by
            have hp : E.comp (E.pbFst P.s A.cod) P.t = E.comp (q1 P Y.copsh) (q2 P Y.copsh) :=
              (q20 P Y.copsh).symm
            exact (E.pbComm _ _).trans <| (congrArg (E.comp _) hp.symm).trans (E.comp_assoc _ _ _).symm))
        (E.comp (E.pbSnd B.dom (E.comp (q1 P Y.copsh) (q2 P Y.copsh))) (E.pbSnd P.s A.cod))
        ((E.comp_assoc _ _ _).symm.trans <|
          (congrArg (fun m => E.comp m P.s) (E.pbLift_snd _ _ _)).trans <|
          (E.comp_assoc _ _ _).trans <|
          (congrArg (E.comp _) (E.pbComm _ _)).trans (E.comp_assoc _ _ _).symm)
    let lL : E.Hom (E.pb (E.comp (E.pbSnd B.dom P.t) P.s) A.cod) (E.pb P.s A.cod) :=
      E.pbLift (E.comp (E.pbFst _ A.cod) P.lact) (E.pbSnd _ A.cod)
        (by rw [E.comp_assoc, P.lact_s, E.pbComm])
    let lR : E.Hom (E.pb (E.comp (E.pbSnd B.dom P.t) P.s) A.cod) (E.pb B.dom P.t) :=
      E.pbLift (E.comp (E.pbFst _ A.cod) (E.pbFst B.dom P.t))
        (E.comp (E.pbLift (E.comp (E.pbFst _ A.cod) (E.pbSnd B.dom P.t)) (E.pbSnd _ A.cod)
          (by rw [E.comp_assoc, E.pbComm])) P.ract)
        (by rw [E.comp_assoc, E.comp_assoc, P.ract_t, ← E.comp_assoc (E.pbLift _ _ _), E.pbLift_fst, E.comp_assoc, E.pbComm])
    let mL : E.Hom (E.pb B.dom (q2 P Y.copsh)) (E.pb B.dom P.t) :=
      E.pbLift (E.pbFst B.dom (q2 P Y.copsh))
        (E.comp (E.pbSnd B.dom (q2 P Y.copsh)) homM)
        (by rw [E.comp_assoc, ht, E.pbComm])
    have hL : E.comp (q3 P Y.copsh) P.ract = E.comp toB (E.comp lL P.ract) := by
      rw [← E.comp_assoc]
      congr 1
      apply E.pb_ext
      · exact
          (q40 P Y.copsh).trans <|
          (congrArg (fun m => E.comp m P.lact) (E.pbLift_fst _ _ _).symm).trans <|
          (E.comp_assoc _ _ _).trans <|
          (congrArg (E.comp toB) (E.pbLift_fst _ _ _).symm).trans <|
          (E.comp_assoc _ _ _).symm
      · exact
          (q42 P Y.copsh).trans <|
          (E.pbLift_snd _ _ _).symm.trans <|
          (congrArg (E.comp toB) (E.pbLift_snd _ _ _).symm).trans <|
          (E.comp_assoc _ _ _).symm
    have hR : E.comp πu mL = E.comp toB lR := by
      apply E.pb_ext
      · exact
          (E.comp_assoc _ _ _).trans <|
          (congrArg (E.comp πu) (E.pbLift_fst _ _ _)).trans <|
          (E.pbLift_fst _ _ _).trans <|
          (E.pbLift_fst _ _ _).symm.trans <|
          (congrArg (fun m => E.comp m (E.pbFst B.dom P.t)) (E.pbLift_fst _ _ _).symm).trans <|
          (E.comp_assoc _ _ _).trans <|
          (congrArg (E.comp toB) (E.pbLift_fst _ _ _).symm).trans <|
          (E.comp_assoc _ _ _).symm
      · rw [E.comp_assoc, E.comp_assoc]
        dsimp only [mL, lR]; rw [E.pbLift_snd, E.pbLift_snd, ← E.comp_assoc, ← E.comp_assoc]
        dsimp only [πu]; rw [E.pbLift_snd, E.comp_assoc, hpi_hom]
        congr 1
        apply E.pb_ext
        · exact
            (E.pbLift_snd _ _ _).symm.trans <|
            (congrArg (fun m => E.comp m (E.pbSnd B.dom P.t)) (E.pbLift_fst _ _ _).symm).trans <|
            (E.comp_assoc _ _ _).trans <|
            (congrArg (E.comp toB) (E.pbLift_fst _ _ _).symm).trans <|
            (E.comp_assoc _ _ _).symm
        · exact
            (E.pbLift_snd _ _ _).symm.trans <|
            (congrArg (E.comp toB) (E.pbLift_snd _ _ _).symm).trans <|
            (E.comp_assoc _ _ _).symm
    show E.comp πu (E.comp (q16 P Y.copsh) homM) = E.comp πu (E.comp mL P.lact)
    calc
      E.comp πu (E.comp (q16 P Y.copsh) homM)
        = E.comp (E.comp πu (q16 P Y.copsh)) homM := (E.comp_assoc _ _ _).symm
      _ = E.comp (E.comp (q3 P Y.copsh) (q1 P Y.copsh)) homM := by rw [q47]
      _ = E.comp (q3 P Y.copsh) (E.comp (q1 P Y.copsh) homM) := E.comp_assoc _ _ _
      _ = E.comp (q3 P Y.copsh) P.ract := by rw [hpi_hom]
      _ = E.comp toB (E.comp lL P.ract) := hL
      _ = E.comp toB (E.comp lR P.lact) := by rw [P.lr_comm]
      _ = E.comp (E.comp toB lR) P.lact := (E.comp_assoc _ _ _).symm
      _ = E.comp (E.comp πu mL) P.lact := by rw [← hR]
      _ = E.comp πu (E.comp mL P.lact) := E.comp_assoc _ _ _
  have hract : E.comp (q11 (q21 P)).ract homM =
      E.comp (E.pbLift (E.comp (E.pbFst (q11 (q21 P)).s A.cod) homM)
        (E.pbSnd (q11 (q21 P)).s A.cod)
        (by rw [E.comp_assoc, hs, E.pbComm])) P.ract := by
    have hpb := q161 (q57 E (q7 P Y.copsh) (q8 P Y.copsh))
      (q4 P Y) A.cod
    apply q60 hpb
    let πl := E.pbLift (E.comp (E.pbFst (E.comp (q1 P Y.copsh) (q4 P Y)) A.cod)
        (q1 P Y.copsh))
      (E.pbSnd (E.comp (q1 P Y.copsh) (q4 P Y)) A.cod)
      (by rw [E.comp_assoc, E.pbComm])
    let toPA : E.Hom (E.pb (E.comp (q1 P Y.copsh) (q4 P Y)) A.cod)
        (q22 P (indexedReindex A.cod Y).copsh) :=
      E.pbLift
        (E.comp (E.pbFst _ A.cod) (E.pbFst P.s Y.copsh.proj))
        (E.pbLift (E.pbSnd _ A.cod) (E.comp (E.pbFst _ A.cod) (E.pbSnd P.s Y.copsh.proj))
          (by
            have hi : E.comp (E.pbSnd P.s Y.copsh.proj) Y.idx = E.comp (q1 P Y.copsh) (q4 P Y) :=
              (q36 P Y).symm
            rw [E.comp_assoc, hi, E.pbComm]))
        (by
          show E.comp (E.comp (E.pbFst _ A.cod) (E.pbFst P.s Y.copsh.proj)) P.s =
            E.comp (E.pbLift _ _ _) (E.comp (E.pbSnd A.cod Y.idx) Y.copsh.proj)
          rw [← E.comp_assoc, E.pbLift_snd, E.comp_assoc, E.comp_assoc, E.pbComm])
    let projDom : E.Hom (q22 P (indexedReindex A.dom Y).copsh) (q22 P Y.copsh) :=
      E.pbLift (E.pbFst P.s _) (E.comp (E.pbSnd P.s _) (E.pbSnd A.dom Y.idx))
        (by rw [E.comp_assoc, E.pbComm])
    have hsw : E.comp πl (q9 (q4 P Y) A.cod) =
        E.comp toPA (E.comp (q1 P (indexedReindex A.cod Y).copsh)
          (q10 P A.cod Y)) := by
      rw [q30]
      apply E.pb_ext
      · rw [E.comp_assoc, q27, E.comp_assoc]
        dsimp only [q12]; rw [E.pbLift_fst, ← E.comp_assoc]
        dsimp only [πl, toPA]; rw [E.pbLift_snd, E.pbLift_snd, E.pbLift_fst]
      · rw [E.comp_assoc, q31, E.comp_assoc]
        dsimp only [q12]; rw [E.pbLift_snd, ← E.comp_assoc]
        dsimp only [πl]; rw [E.pbLift_fst]
        congr 1
        apply E.pb_ext
        · rw [E.comp_assoc, E.pbLift_fst]
          dsimp only [toPA]; rw [E.pbLift_fst]
        · rw [E.comp_assoc, E.pbLift_snd, ← E.comp_assoc]
          dsimp only [toPA]; rw [E.pbLift_snd, E.pbLift_snd]
    have htheta : E.comp (q10 P A.cod Y) (q25 (q21 P)).toCopshHom.hom =
        E.comp (q17 P (q18 A).toCopshHom) (q10 P A.dom Y) := by
      dsimp only [q25, IndexedCopshHom.comp, q21, q50, q49]
      rw [← E.comp_assoc, q85, E.id_comp]
    have hL : E.comp πl (E.comp (q39 (q21 P)) homM) =
        E.comp toPA (E.comp (q6 P (q18 A).toCopshHom) (E.comp projDom P.ract)) := by
      calc
        E.comp πl (E.comp (q39 (q21 P)) homM)
          = E.comp (E.comp πl (q9 (q4 P Y) A.cod))
              (E.comp (q25 (q21 P)).toCopshHom.hom (E.comp (E.pbSnd A.dom (q4 P Y)) homM)) := by
              dsimp only [q39, q21, Y]; simp only [E.comp_assoc]
        _ = E.comp (E.comp toPA (q1 P (indexedReindex A.cod Y).copsh))
              (E.comp (E.comp (q10 P A.cod Y) (q25 (q21 P)).toCopshHom.hom)
                (E.comp (E.pbSnd A.dom (q4 P Y)) homM)) := by
              rw [hsw]; simp only [E.comp_assoc]
        _ = E.comp toPA (E.comp (E.comp (q1 P (indexedReindex A.cod Y).copsh)
              (q17 P (q18 A).toCopshHom))
              (E.comp (q10 P A.dom Y) (E.comp (E.pbSnd A.dom (q4 P Y)) homM))) := by
              rw [htheta]; simp only [E.comp_assoc]
        _ = E.comp toPA (E.comp (q6 P (q18 A).toCopshHom)
              (E.comp (E.comp (q1 P (indexedReindex A.dom Y).copsh) (q10 P A.dom Y))
                (E.comp (E.pbSnd A.dom (q4 P Y)) homM))) := by
              rw [q34, E.comp_assoc, E.comp_assoc]
        _ = E.comp toPA (E.comp (q6 P (q18 A).toCopshHom)
              (E.comp (E.comp (q12 P A.dom Y) (E.pbSnd A.dom (q4 P Y))) homM)) := by
              rw [q30]; simp only [E.comp_assoc]
        _ = E.comp toPA (E.comp (q6 P (q18 A).toCopshHom)
              (E.comp projDom (E.comp (q1 P Y.copsh) homM))) := by
              congr 2
              rw [← E.comp_assoc]
              congr 1
              dsimp only [q12, projDom]; rw [E.pbLift_snd]
        _ = E.comp toPA (E.comp (q6 P (q18 A).toCopshHom) (E.comp projDom P.ract)) := by
              rw [hpi_hom]
    have hL2 : E.comp (E.comp toPA (q6 P (q18 A).toCopshHom)) projDom =
        E.pbLift
          (E.comp (E.pbFst _ A.cod) (E.pbFst P.s Y.copsh.proj))
          (E.comp
            (E.pbLift
              (E.comp (E.pbFst (E.comp (q1 P Y.copsh) (q4 P Y)) A.cod) (E.pbSnd P.s Y.copsh.proj))
              (E.pbSnd (E.comp (q1 P Y.copsh) (q4 P Y)) A.cod)
              (by
                have hi : E.comp (E.pbSnd P.s Y.copsh.proj) A.dom = E.comp (q1 P Y.copsh) (q4 P Y) :=
                  (q36 P Y).symm
                exact (E.comp_assoc _ _ _).trans <| (congrArg (E.comp _) hi).trans (E.pbComm _ _)))
            A.comp)
          ((E.comp_assoc _ _ _).trans <|
            (congrArg (E.comp _) (E.pbComm _ _)).trans <|
            (E.comp_assoc _ _ _).symm.trans <|
            (congrArg (fun m => E.comp m A.cod) (E.pbLift_fst _ _ _).symm).trans <|
            (E.comp_assoc _ _ _).trans <|
            (congrArg (E.comp _) A.comp_cod.symm).trans (E.comp_assoc _ _ _).symm) := by
      apply E.pb_ext
      · exact
          (E.comp_assoc _ _ _).trans <|
          (congrArg (E.comp _) (E.pbLift_fst _ _ _)).trans <|
          (E.comp_assoc _ _ _).trans <|
          (congrArg (E.comp toPA) (E.pbLift_fst _ _ _)).trans <|
          (E.pbLift_fst _ _ _).trans (E.pbLift_fst _ _ _).symm
      · have hsw2 : E.comp (E.comp toPA (E.pbSnd P.s (indexedReindex A.cod Y).copsh.proj)) (q9 A.cod Y.idx) =
            E.pbLift
              (E.comp (E.pbFst (E.comp (q1 P Y.copsh) (q4 P Y)) A.cod) (E.pbSnd P.s Y.copsh.proj))
              (E.pbSnd (E.comp (q1 P Y.copsh) (q4 P Y)) A.cod)
              (by
                have hi : E.comp (E.pbSnd P.s Y.copsh.proj) A.dom = E.comp (q1 P Y.copsh) (q4 P Y) :=
                  (q36 P Y).symm
                exact (E.comp_assoc _ _ _).trans <| (congrArg (E.comp _) hi).trans (E.pbComm _ _)) := by
          apply E.pb_ext
          · exact
              (E.comp_assoc _ _ _).trans <|
              (congrArg (E.comp _) (q27 _ _)).trans <|
              (congrArg (fun m => E.comp m _) (E.pbLift_snd _ _ _)).trans <|
              (E.pbLift_snd _ _ _).trans (E.pbLift_fst _ _ _).symm
          · exact
              (E.comp_assoc _ _ _).trans <|
              (congrArg (E.comp _) (q31 _ _)).trans <|
              (congrArg (fun m => E.comp m _) (E.pbLift_snd _ _ _)).trans <|
              (E.pbLift_fst _ _ _).trans (E.pbLift_snd _ _ _).symm
        exact
          (E.comp_assoc _ _ _).trans <|
          (congrArg (E.comp _) (E.pbLift_snd _ _ _)).trans <|
          (E.comp_assoc _ _ _).symm.trans <|
          (congrArg (fun m => E.comp m _) (E.comp_assoc _ _ _)).trans <|
          (congrArg (fun m => E.comp m _) (congrArg (E.comp toPA) (E.pbLift_snd _ _ _))).trans <|
          (congrArg (fun m => E.comp m _) (E.comp_assoc _ _ _).symm).trans <|
          (E.comp_assoc _ _ _).trans <|
          (congrArg (E.comp _) (q84 A)).trans <|
          (E.comp_assoc _ _ _).symm.trans <|
          (congrArg (fun m => E.comp m A.comp) hsw2).trans (E.pbLift_snd _ _ _).symm
    let toPAF : E.Hom (E.pb (E.comp (q1 P Y.copsh) (q4 P Y)) A.cod)
        (q32 P Y.copsh) :=
      E.pbLift (E.pbFst _ A.cod) (E.pbSnd _ A.cod)
        (by
          show E.comp (E.pbFst _ A.cod) (E.comp (E.pbSnd P.s A.cod) A.dom) = E.comp (E.pbSnd _ A.cod) A.cod
          have hi : E.comp (E.pbSnd P.s A.cod) A.dom = E.comp (q1 P Y.copsh) (q4 P Y) := by
            have h0 := (q36 P Y).symm
            dsimp only [Y, genericYoneda] at h0
            exact h0
          rw [hi]; exact E.pbComm _ _)
    let mR : E.Hom (E.pb (q4 P Y) A.cod) (E.pb P.s A.cod) :=
      E.pbLift (E.comp (E.pbFst (q4 P Y) A.cod) homM)
        (E.pbSnd (q4 P Y) A.cod) (by rw [E.comp_assoc, hs, E.pbComm])
    have hR : E.comp πl mR = E.comp toPAF (q7 P Y.copsh) := by
      apply E.pb_ext
      · exact
          (E.comp_assoc _ _ _).trans <|
          (congrArg (E.comp πl) (E.pbLift_fst _ _ _)).trans <|
          (E.comp_assoc _ _ _).symm.trans <|
          (congrArg (fun m => E.comp m homM) (E.pbLift_fst _ _ _)).trans <|
          (E.comp_assoc _ _ _).trans <|
          (congrArg (E.comp _) hpi_hom).trans <|
          (congrArg (fun m => E.comp m P.ract) (E.pbLift_fst _ _ _).symm).trans <|
          (E.comp_assoc _ _ _).trans <|
          (congrArg (E.comp toPAF) (E.pbLift_fst _ _ _).symm).trans <|
          (E.comp_assoc _ _ _).symm
      · exact
          (E.comp_assoc _ _ _).trans <|
          (congrArg (E.comp πl) (E.pbLift_snd _ _ _)).trans <|
          (E.pbLift_snd _ _ _).trans <|
          (E.pbLift_snd _ _ _).symm.trans <|
          (congrArg (E.comp toPAF) (E.pbLift_snd _ _ _).symm).trans <|
          (E.comp_assoc _ _ _).symm
    have hL3 : E.comp (E.comp toPA (q6 P (q18 A).toCopshHom)) projDom =
        E.comp toPAF (q8 P Y.copsh) := by
      rw [hL2]
      apply E.pb_ext
      · exact
          (E.pbLift_fst _ _ _).trans <|
          (congrArg (fun m => E.comp m (E.pbFst P.s Y.copsh.proj)) (E.pbLift_fst _ _ _).symm).trans <|
          (E.comp_assoc _ _ _).trans <|
          (congrArg (E.comp toPAF) (E.pbLift_fst _ _ _).symm).trans <|
          (E.comp_assoc _ _ _).symm
      · have hinner : E.pbLift
            (E.comp (E.pbFst (E.comp (q1 P Y.copsh) (q4 P Y)) A.cod) (E.pbSnd P.s Y.copsh.proj))
            (E.pbSnd (E.comp (q1 P Y.copsh) (q4 P Y)) A.cod)
            (by
              have hi : E.comp (E.pbSnd P.s Y.copsh.proj) A.dom = E.comp (q1 P Y.copsh) (q4 P Y) :=
                (q36 P Y).symm
              exact (E.comp_assoc _ _ _).trans <| (congrArg (E.comp _) hi).trans (E.pbComm _ _)) =
            E.comp toPAF
              (E.pbLift (E.comp (E.pbFst (E.comp (E.pbSnd P.s A.cod) A.dom) Y.copsh.proj) (E.pbSnd P.s Y.copsh.proj))
                (E.pbSnd (E.comp (E.pbSnd P.s A.cod) A.dom) Y.copsh.proj)
                ((E.comp_assoc _ _ _).trans (E.pbComm _ _))) := by
          apply E.pb_ext
          · exact
              (E.pbLift_fst _ _ _).trans <|
              (congrArg (fun m => E.comp m (E.pbSnd P.s Y.copsh.proj)) (E.pbLift_fst _ _ _).symm).trans <|
              (E.comp_assoc _ _ _).trans <|
              (congrArg (E.comp toPAF) (E.pbLift_fst _ _ _).symm).trans <|
              (E.comp_assoc _ _ _).symm
          · exact
              (E.pbLift_snd _ _ _).trans <|
              (E.pbLift_snd _ _ _).symm.trans <|
              (congrArg (E.comp toPAF) (E.pbLift_snd _ _ _).symm).trans <|
              (E.comp_assoc _ _ _).symm
        exact
          (E.pbLift_snd _ _ _).trans <|
          (congrArg (fun m => E.comp m A.comp) hinner).trans <|
          (E.comp_assoc _ _ _).trans <|
          (congrArg (E.comp toPAF) (E.pbLift_snd _ _ _).symm).trans <|
          (E.comp_assoc _ _ _).symm
    have hd01 : E.comp (q8 P Y.copsh) P.ract = E.comp (q7 P Y.copsh) P.ract :=
      P.ract_comp.symm
    show E.comp πl (E.comp (q39 (q21 P)) homM) = E.comp πl (E.comp mR P.ract)
    calc
      E.comp πl (E.comp (q39 (q21 P)) homM)
        = E.comp (E.comp (E.comp toPA (q6 P (q18 A).toCopshHom)) projDom) P.ract := by
            rw [hL, ← E.comp_assoc]; exact (E.comp_assoc _ _ _).symm
      _ = E.comp (E.comp toPAF (q8 P Y.copsh)) P.ract := congrArg (fun m => E.comp m P.ract) hL3
      _ = E.comp toPAF (E.comp (q8 P Y.copsh) P.ract) := E.comp_assoc _ _ _
      _ = E.comp toPAF (E.comp (q7 P Y.copsh) P.ract) := congrArg (E.comp toPAF) hd01
      _ = E.comp (E.comp toPAF (q7 P Y.copsh)) P.ract := (E.comp_assoc _ _ _).symm
      _ = E.comp (E.comp πl mR) P.ract := congrArg (fun m => E.comp m P.ract) hR.symm
      _ = E.comp πl (E.comp mR P.ract) := E.comp_assoc _ _ _
  { hom :=
      { hom := homM
        s_comm := hs
        t_comm := ht
        lact_comm := hlact
        ract_comm := hract }
    inv :=
      { hom := invM
        s_comm := by
          calc
            E.comp invM (q11 (q21 P)).s
              = E.comp invM (E.comp homM P.s) := by rw [← hs]
            _ = E.comp (E.comp invM homM) P.s := (E.comp_assoc _ _ _).symm
            _ = P.s := by rw [hinv_hom, E.id_comp]
        t_comm := by
          calc
            E.comp invM (q11 (q21 P)).t
              = E.comp invM (E.comp homM P.t) := by rw [← ht]
            _ = E.comp (E.comp invM homM) P.t := (E.comp_assoc _ _ _).symm
            _ = P.t := by rw [hinv_hom, E.id_comp]
        lact_comm := by
          let l1 : E.Hom (E.pb B.dom P.t) (E.pb B.dom (q11 (q21 P)).t) :=
            E.pbLift (E.pbFst B.dom P.t) (E.comp (E.pbSnd B.dom P.t) invM)
              (by rw [E.comp_assoc, ← ht, ← E.comp_assoc invM homM P.t, hinv_hom, E.id_comp, E.pbComm])
          let l2 : E.Hom (E.pb B.dom (q11 (q21 P)).t) (E.pb B.dom P.t) :=
            E.pbLift (E.pbFst B.dom (q11 (q21 P)).t)
              (E.comp (E.pbSnd B.dom (q11 (q21 P)).t) homM)
              (by rw [E.comp_assoc, ht, E.pbComm])
          have hlift : E.comp l1 l2 = E.id (E.pb B.dom P.t) := by
            apply E.pb_ext
            · simp only [l1, l2, E.comp_assoc, E.pbLift_fst, E.id_comp]
            · simp only [l1, l2, E.comp_assoc, E.pbLift_snd, E.id_comp]
              rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbSnd _ _), E.pbLift_snd, E.comp_assoc, hinv_hom, E.comp_id]
          show E.comp P.lact invM = E.comp l1 (q11 (q21 P)).lact
          calc
            E.comp P.lact invM
              = E.comp (E.comp (E.id _) P.lact) invM := by rw [E.id_comp]
            _ = E.comp (E.comp (E.comp l1 l2) P.lact) invM := by rw [← hlift]
            _ = E.comp l1 (E.comp (E.comp l2 P.lact) invM) := by simp only [E.comp_assoc]
            _ = E.comp l1 (E.comp (E.comp (q11 (q21 P)).lact homM) invM) := by rw [← hlact]
            _ = E.comp l1 (E.comp (q11 (q21 P)).lact (E.comp homM invM)) := by simp only [E.comp_assoc]
            _ = E.comp l1 (q11 (q21 P)).lact := by rw [hhom_inv, E.comp_id]
        ract_comm := by
          let r1 : E.Hom (E.pb P.s A.cod) (E.pb (q11 (q21 P)).s A.cod) :=
            E.pbLift (E.comp (E.pbFst P.s A.cod) invM) (E.pbSnd P.s A.cod)
              (by rw [E.comp_assoc, ← hs, ← E.comp_assoc invM homM P.s, hinv_hom, E.id_comp, E.pbComm])
          let r2 : E.Hom (E.pb (q11 (q21 P)).s A.cod) (E.pb P.s A.cod) :=
            E.pbLift (E.comp (E.pbFst (q11 (q21 P)).s A.cod) homM)
              (E.pbSnd (q11 (q21 P)).s A.cod)
              (by rw [E.comp_assoc, hs, E.pbComm])
          have hlift : E.comp r1 r2 = E.id (E.pb P.s A.cod) := by
            apply E.pb_ext
            · simp only [r1, r2, E.comp_assoc, E.pbLift_fst, E.id_comp]
              rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbFst _ _), E.pbLift_fst, E.comp_assoc, hinv_hom, E.comp_id]
            · simp only [r1, r2, E.comp_assoc, E.pbLift_snd, E.id_comp]
          show E.comp P.ract invM = E.comp r1 (q11 (q21 P)).ract
          calc
            E.comp P.ract invM
              = E.comp (E.comp (E.id _) P.ract) invM := by rw [E.id_comp]
            _ = E.comp (E.comp (E.comp r1 r2) P.ract) invM := by rw [← hlift]
            _ = E.comp r1 (E.comp (E.comp r2 P.ract) invM) := by simp only [E.comp_assoc]
            _ = E.comp r1 (E.comp (E.comp (q11 (q21 P)).ract homM) invM) := by rw [← hract]
            _ = E.comp r1 (E.comp (q11 (q21 P)).ract (E.comp homM invM)) := by simp only [E.comp_assoc]
            _ = E.comp r1 (q11 (q21 P)).ract := by rw [hhom_inv, E.comp_id] }
    hom_inv_id := hhom_inv
    inv_hom_id := hinv_hom }

private def q19 {E : BaseCat.{u}} {A : InternalCat E} {I J : E.Obj}
    (u : E.Hom I J) (F : IndexedCopsh E A I) :
    IndexedCopshHom F (indexedReindex u (indexedSigma u F)) where
  toCopshHom :=
    { hom := E.pbLift F.idx (E.id F.copsh.val) (E.id_comp _).symm
      proj_comm := by
        show E.comp (E.pbLift F.idx (E.id F.copsh.val) _)
            (E.comp (E.pbSnd u (E.comp F.idx u)) F.copsh.proj) = F.copsh.proj
        rw [← E.comp_assoc, E.pbLift_snd, E.id_comp]
      act_comm := by
        apply E.pb_ext
        · simp only [indexedReindex, E.comp_assoc, E.pbLift_fst]
          rw [← E.comp_assoc, E.pbLift_snd, E.comp_assoc, E.pbLift_fst, F.idx_act]
        · simp only [indexedReindex, E.comp_assoc, E.pbLift_snd, E.comp_id]
          rw [← E.comp_assoc]
          have hid :
              E.comp
                (E.pbLift (E.pbFst A.dom F.copsh.proj)
                  (E.comp (E.pbSnd A.dom F.copsh.proj)
                    (E.pbLift F.idx (E.id F.copsh.val) (E.id_comp _).symm))
                  (by rw [E.comp_assoc, ← E.comp_assoc (E.pbLift _ _ _), E.pbLift_snd, E.id_comp, E.pbComm]))
                (E.pbLift (E.pbFst A.dom (E.comp (E.pbSnd u (E.comp F.idx u)) F.copsh.proj))
                  (E.comp (E.pbSnd A.dom (E.comp (E.pbSnd u (E.comp F.idx u)) F.copsh.proj))
                    (E.pbSnd u (E.comp F.idx u)))
                  (by rw [E.comp_assoc, E.pbComm])) = E.id (E.pb A.dom F.copsh.proj) := by
            apply E.pb_ext
            · rw [E.comp_assoc, E.pbLift_fst, E.pbLift_fst, E.id_comp]
            · exact
                (E.comp_assoc _ _ _).trans <|
                (congrArg (E.comp _) (E.pbLift_snd _ _ _)).trans <|
                (E.comp_assoc _ _ _).symm.trans <|
                (congrArg (fun m => E.comp m _) (E.pbLift_snd _ _ _)).trans <|
                (E.comp_assoc _ _ _).trans <|
                (congrArg (E.comp _) (E.pbLift_snd _ _ _)).trans <|
                (E.comp_id _).trans (E.id_comp _).symm
          rw [hid, E.id_comp] }
  idx_comm := E.pbLift_fst _ _ _

private lemma q71 {E : BaseCat.{u}} {A B : InternalCat E}
    (F : IndexedCoCont E A B) {I J : E.Obj} (u : E.Hom I J)
    {H : IndexedCopsh E A I} {T : IndexedCopsh E A J}
    (φ : IndexedCopshHom (indexedSigma u H) T) :
    E.comp (F.sigmaIso u H).inv.toCopshHom.hom (F.map φ).toCopshHom.hom =
    E.comp
      (F.map (IndexedCopshHom.comp (q19 u H) (indexedReindexMap u φ))).toCopshHom.hom
      (E.comp (F.reindexIso u T).hom.toCopshHom.hom (E.pbSnd u (F.obj J T).idx)) := by
  have hunit : (F.sigmaIso u H).inv.toCopshHom.hom =
      E.comp (E.comp (F.map (q19 u H)).toCopshHom.hom
        (F.reindexIso u (indexedSigma u H)).hom.toCopshHom.hom)
        (E.pbSnd u (F.obj J (indexedSigma u H)).idx) :=
    (F.sigmaIso_unit u H).symm
  have hnat : E.comp (F.map (indexedReindexMap u φ)).toCopshHom.hom (F.reindexIso u T).hom.toCopshHom.hom =
      E.comp (F.reindexIso u (indexedSigma u H)).hom.toCopshHom.hom
        (indexedReindexMap u (F.map φ)).toCopshHom.hom :=
    congrArg (fun m => m.toCopshHom.hom) (F.reindexIso_nat u φ)
  calc
    E.comp (F.sigmaIso u H).inv.toCopshHom.hom (F.map φ).toCopshHom.hom
      = E.comp (F.map (q19 u H)).toCopshHom.hom
          (E.comp (F.reindexIso u (indexedSigma u H)).hom.toCopshHom.hom
            (E.comp (E.pbSnd u (F.obj J (indexedSigma u H)).idx) (F.map φ).toCopshHom.hom)) := by
          rw [hunit]; simp only [E.comp_assoc]
    _ = E.comp (F.map (q19 u H)).toCopshHom.hom
          (E.comp (E.comp (F.reindexIso u (indexedSigma u H)).hom.toCopshHom.hom
            (indexedReindexMap u (F.map φ)).toCopshHom.hom) (E.pbSnd u (F.obj J T).idx)) := by
          congr 1; rw [E.comp_assoc]; congr 1
          dsimp only [indexedReindexMap]; exact (E.pbLift_snd _ _ _).symm
    _ = E.comp (E.comp (F.map (q19 u H)).toCopshHom.hom
          (F.map (indexedReindexMap u φ)).toCopshHom.hom)
          (E.comp (F.reindexIso u T).hom.toCopshHom.hom (E.pbSnd u (F.obj J T).idx)) := by
          rw [← hnat]; simp only [E.comp_assoc]
    _ = E.comp (F.map (IndexedCopshHom.comp (q19 u H) (indexedReindexMap u φ))).toCopshHom.hom
          (E.comp (F.reindexIso u T).hom.toCopshHom.hom (E.pbSnd u (F.obj J T).idx)) := by
          rw [F.map_comp]; rfl

private def q43 {E : BaseCat.{u}} {A : InternalCat E} {I J K : E.Obj}
    (u : E.Hom I J) (v : E.Hom J K) (H : IndexedCopsh E A I) :
    IndexedCopshHom (indexedSigma (E.comp u v) H) (indexedSigma v (indexedSigma u H)) where
  toCopshHom := (IndexedCopshHom.id H).toCopshHom
  idx_comm := by
    show E.comp (E.id H.copsh.val) (E.comp (E.comp H.idx u) v) = E.comp H.idx (E.comp u v)
    rw [E.id_comp, E.comp_assoc]

private lemma q70 {E : BaseCat.{u}} {A B : InternalCat E}
    (F : IndexedCoCont E A B) {I J K : E.Obj} (u : E.Hom I J) (v : E.Hom J K)
    (H : IndexedCopsh E A I) :
    E.comp (F.sigmaIso u H).inv.toCopshHom.hom (F.sigmaIso v (indexedSigma u H)).inv.toCopshHom.hom =
    E.comp (F.sigmaIso (E.comp u v) H).inv.toCopshHom.hom (F.map (q43 u v H)).toCopshHom.hom := by
  let S1 := indexedSigma u H
  let S2 := indexedSigma v S1
  have hL : E.comp (F.sigmaIso u H).inv.toCopshHom.hom (F.sigmaIso v S1).inv.toCopshHom.hom =
      E.comp
        (F.map (IndexedCopshHom.comp
          (IndexedCopshHom.comp (q19 u H) (indexedReindexMap u (q19 v S1)))
          (q5 u v S2))).toCopshHom.hom
        (E.comp (F.reindexIso (E.comp u v) S2).hom.toCopshHom.hom (E.pbSnd (E.comp u v) (F.obj K S2).idx)) := by
    have hv : (F.sigmaIso v S1).inv.toCopshHom.hom =
        E.comp (E.comp (F.map (q19 v S1)).toCopshHom.hom (F.reindexIso v S2).hom.toCopshHom.hom)
          (E.pbSnd v (F.obj K S2).idx) := (F.sigmaIso_unit v S1).symm
    have hnat : E.comp (F.map (indexedReindexMap u (q19 v S1))).toCopshHom.hom
        (F.reindexIso u (indexedReindex v S2)).hom.toCopshHom.hom =
        E.comp (F.reindexIso u S1).hom.toCopshHom.hom
          (indexedReindexMap u (F.map (q19 v S1))).toCopshHom.hom :=
      congrArg (fun m => m.toCopshHom.hom) (F.reindexIso_nat u (q19 v S1))
    have hcomp : E.comp (E.comp (F.map (q5 u v S2)).toCopshHom.hom
        (F.reindexIso (E.comp u v) S2).hom.toCopshHom.hom) (E.pbSnd (E.comp u v) (F.obj K S2).idx) =
        E.comp (E.comp (F.reindexIso u (indexedReindex v S2)).hom.toCopshHom.hom
          (indexedReindexMap u (F.reindexIso v S2).hom).toCopshHom.hom)
          (E.comp (E.pbSnd u (indexedReindex v (F.obj K S2)).idx) (E.pbSnd v (F.obj K S2).idx)) :=
      F.reindexIso_comp u v S2
    calc
      E.comp (F.sigmaIso u H).inv.toCopshHom.hom (F.sigmaIso v S1).inv.toCopshHom.hom
        = E.comp (E.comp (F.sigmaIso u H).inv.toCopshHom.hom (F.map (q19 v S1)).toCopshHom.hom)
            (E.comp (F.reindexIso v S2).hom.toCopshHom.hom (E.pbSnd v (F.obj K S2).idx)) := by
            rw [hv]; simp only [E.comp_assoc]
      _ = E.comp (F.map (IndexedCopshHom.comp (q19 u H) (indexedReindexMap u (q19 v S1)))).toCopshHom.hom
            (E.comp (F.reindexIso u (indexedReindex v S2)).hom.toCopshHom.hom
              (E.comp (E.pbSnd u (F.obj J (indexedReindex v S2)).idx)
                (E.comp (F.reindexIso v S2).hom.toCopshHom.hom (E.pbSnd v (F.obj K S2).idx)))) := by
            rw [q71 F u (q19 v S1)]; simp only [E.comp_assoc]; rfl
      _ = E.comp (F.map (IndexedCopshHom.comp (q19 u H) (indexedReindexMap u (q19 v S1)))).toCopshHom.hom
            (E.comp (E.comp (F.reindexIso u (indexedReindex v S2)).hom.toCopshHom.hom
              (indexedReindexMap u (F.reindexIso v S2).hom).toCopshHom.hom)
              (E.comp (E.pbSnd u (indexedReindex v (F.obj K S2)).idx) (E.pbSnd v (F.obj K S2).idx))) := by
            congr 1; rw [E.comp_assoc]; congr 1
            rw [← E.comp_assoc (E.pbSnd u _), ← E.comp_assoc (indexedReindexMap u _).toCopshHom.hom]
            congr 1; dsimp only [indexedReindexMap]; exact (E.pbLift_snd _ _ _).symm
      _ = E.comp (F.map (IndexedCopshHom.comp (q19 u H) (indexedReindexMap u (q19 v S1)))).toCopshHom.hom
            (E.comp (E.comp (F.map (q5 u v S2)).toCopshHom.hom
              (F.reindexIso (E.comp u v) S2).hom.toCopshHom.hom) (E.pbSnd (E.comp u v) (F.obj K S2).idx)) := by
            rw [← hcomp]
      _ = E.comp
            (F.map (IndexedCopshHom.comp
              (IndexedCopshHom.comp (q19 u H) (indexedReindexMap u (q19 v S1)))
              (q5 u v S2))).toCopshHom.hom
            (E.comp (F.reindexIso (E.comp u v) S2).hom.toCopshHom.hom (E.pbSnd (E.comp u v) (F.obj K S2).idx)) := by
            rw [F.map_comp (IndexedCopshHom.comp (q19 u H) (indexedReindexMap u (q19 v S1)))
              (q5 u v S2)]
            dsimp only [IndexedCopshHom.comp]; simp only [E.comp_assoc]
  have hR : E.comp (F.sigmaIso (E.comp u v) H).inv.toCopshHom.hom (F.map (q43 u v H)).toCopshHom.hom =
      E.comp (F.map (IndexedCopshHom.comp (q19 (E.comp u v) H)
        (indexedReindexMap (E.comp u v) (q43 u v H)))).toCopshHom.hom
        (E.comp (F.reindexIso (E.comp u v) S2).hom.toCopshHom.hom (E.pbSnd (E.comp u v) (F.obj K S2).idx)) :=
    q71 F (E.comp u v) (q43 u v H)
  have hmor : IndexedCopshHom.comp
      (IndexedCopshHom.comp (q19 u H) (indexedReindexMap u (q19 v S1)))
      (q5 u v S2) =
      IndexedCopshHom.comp (q19 (E.comp u v) H)
        (indexedReindexMap (E.comp u v) (q43 u v H)) := by
    apply q14
    apply E.pb_ext
    · have h1 : E.comp (IndexedCopshHom.comp
          (IndexedCopshHom.comp (q19 u H) (indexedReindexMap u (q19 v S1)))
          (q5 u v S2)).toCopshHom.hom (E.pbFst (E.comp u v) S2.idx) = H.idx :=
        (E.comp_assoc _ _ _).trans <|
        (congrArg (E.comp _) (E.pbLift_fst _ _ _)).trans <|
        (E.comp_assoc _ _ _).trans <|
        (congrArg (E.comp _) (E.pbLift_fst _ _ _)).trans <|
        E.pbLift_fst _ _ _
      have h2 : E.comp (IndexedCopshHom.comp (q19 (E.comp u v) H)
          (indexedReindexMap (E.comp u v) (q43 u v H))).toCopshHom.hom
          (E.pbFst (E.comp u v) S2.idx) = H.idx :=
        (E.comp_assoc _ _ _).trans <|
        (congrArg (E.comp _) (E.pbLift_fst _ _ _)).trans <|
        E.pbLift_fst _ _ _
      exact h1.trans h2.symm
    · have h1 : E.comp (IndexedCopshHom.comp
          (IndexedCopshHom.comp (q19 u H) (indexedReindexMap u (q19 v S1)))
          (q5 u v S2)).toCopshHom.hom (E.pbSnd (E.comp u v) S2.idx) = E.id H.copsh.val :=
        (E.comp_assoc _ _ _).trans <|
        (congrArg (E.comp _) (E.pbLift_snd _ _ _)).trans <|
        (E.comp_assoc _ _ _).symm.trans <|
        (congrArg (fun m => E.comp m _) (E.comp_assoc _ _ _)).trans <|
        (congrArg (fun m => E.comp m _) (congrArg (E.comp _) (E.pbLift_snd _ _ _))).trans <|
        (congrArg (fun m => E.comp m _) (E.comp_assoc _ _ _).symm).trans <|
        (congrArg (fun m => E.comp m _) (congrArg (fun m => E.comp m _) (E.pbLift_snd _ _ _))).trans <|
        (congrArg (fun m => E.comp m _) (E.id_comp _)).trans <|
        E.pbLift_snd _ _ _
      have h2 : E.comp (IndexedCopshHom.comp (q19 (E.comp u v) H)
          (indexedReindexMap (E.comp u v) (q43 u v H))).toCopshHom.hom
          (E.pbSnd (E.comp u v) S2.idx) = E.id H.copsh.val :=
        (E.comp_assoc _ _ _).trans <|
        (congrArg (E.comp _) (E.pbLift_snd _ _ _)).trans <|
        (E.comp_assoc _ _ _).symm.trans <|
        (congrArg (fun m => E.comp m _) (E.pbLift_snd _ _ _)).trans <|
        E.id_comp _
      exact h1.trans h2.symm
  rw [hL, hR, hmor]

private abbrev bar0 {E : BaseCat.{u}} {A : InternalCat E} {I : E.Obj}
    (G : IndexedCopsh E A I) : IndexedCopsh E A I :=
  indexedSigma G.idx (indexedReindex G.copsh.proj (genericYoneda E A))

private abbrev bar1 {E : BaseCat.{u}} {A : InternalCat E} {I : E.Obj}
    (G : IndexedCopsh E A I) : IndexedCopsh E A I :=
  indexedSigma (E.comp (E.pbSnd A.dom G.copsh.proj) G.idx)
    (indexedReindex (E.comp (E.pbFst A.dom G.copsh.proj) A.cod) (genericYoneda E A))

private def q26 {E : BaseCat.{u}} {A : InternalCat E} {I : E.Obj}
    (G : IndexedCopsh E A I) : IndexedCopshHom (bar0 G) G where
  toCopshHom :=
    { hom := E.comp (q9 G.copsh.proj (genericYoneda E A).idx) G.copsh.act
      proj_comm :=
        (E.comp_assoc _ _ _).trans <|
        (congrArg (E.comp _) G.copsh.act_proj).trans <|
        (E.comp_assoc _ _ _).symm.trans <|
        (congrArg (fun m => E.comp m A.cod) (q27 _ _))
      act_comm := by
        let Y := genericYoneda E A
        let toG2 : E.Hom (E.pb A.dom (bar0 G).copsh.proj)
            (E.pb A.dom (E.comp (E.pbFst A.dom G.copsh.proj) A.cod)) :=
          E.pbLift (E.pbFst A.dom (bar0 G).copsh.proj)
            (E.comp (E.pbSnd A.dom (bar0 G).copsh.proj) (q9 G.copsh.proj Y.idx))
            ((E.pbComm _ _).trans <|
              (congrArg (E.comp _)
                ((congrArg (fun m => E.comp m A.cod) (q27 _ _).symm).trans (E.comp_assoc _ _ _))).trans <|
              (E.comp_assoc _ _ _).symm)
        have hL : E.comp (bar0 G).copsh.act (E.comp (q9 G.copsh.proj Y.idx) G.copsh.act) =
            E.comp (E.comp toG2
              (E.pbLift
                (E.comp (E.pbLift (E.pbFst A.dom _) (E.comp (E.pbSnd A.dom _) (E.pbFst A.dom G.copsh.proj))
                  (by rw [E.comp_assoc, ← E.pbComm])) A.comp)
                (E.comp (E.pbSnd A.dom _) (E.pbSnd A.dom G.copsh.proj))
                (by rw [E.comp_assoc, A.comp_dom, ← E.comp_assoc, E.pbLift_snd, E.comp_assoc, E.pbComm, E.comp_assoc])))
              G.copsh.act := by
          refine (E.comp_assoc _ _ _).symm.trans (congrArg (fun m => E.comp m G.copsh.act) ?_)
          apply E.pb_ext
          · exact
              (E.comp_assoc _ _ _).trans <|
              (congrArg (E.comp _) (q27 _ _)).trans <|
              (E.pbLift_snd _ _ _).trans <|
              (congrArg (fun m => E.comp m A.comp) (by
                apply E.pb_ext
                · exact
                    (E.pbLift_fst _ _ _).trans <|
                    (E.pbLift_fst _ _ _).symm.trans <|
                    (congrArg (E.comp toG2) (E.pbLift_fst _ _ _).symm).trans <|
                    (E.comp_assoc _ _ _).symm
                · exact
                    (E.pbLift_snd _ _ _).trans <|
                    (congrArg (E.comp _) (q27 _ _).symm).trans <|
                    (E.comp_assoc _ _ _).symm.trans <|
                    (congrArg (fun m => E.comp m _) (E.pbLift_snd _ _ _).symm).trans <|
                    (E.comp_assoc _ _ _).trans <|
                    (congrArg (E.comp toG2) (E.pbLift_snd _ _ _).symm).trans <|
                    (E.comp_assoc _ _ _).symm)).trans <|
              (E.comp_assoc _ _ _).trans <|
              (congrArg (E.comp toG2) (E.pbLift_fst _ _ _).symm).trans <|
              (E.comp_assoc _ _ _).symm
          · exact
              (E.comp_assoc _ _ _).trans <|
              (congrArg (E.comp _) (q31 _ _)).trans <|
              (E.pbLift_fst _ _ _).trans <|
              (congrArg (E.comp _) (q31 _ _).symm).trans <|
              (E.comp_assoc _ _ _).symm.trans <|
              (congrArg (fun m => E.comp m _) (E.pbLift_snd _ _ _).symm).trans <|
              (E.comp_assoc _ _ _).trans <|
              (congrArg (E.comp toG2) (E.pbLift_snd _ _ _).symm).trans <|
              (E.comp_assoc _ _ _).symm
        have hR : E.comp
            (E.pbLift (E.pbFst A.dom (bar0 G).copsh.proj)
              (E.comp (E.pbSnd A.dom (bar0 G).copsh.proj) (E.comp (q9 G.copsh.proj Y.idx) G.copsh.act))
              ((E.pbComm _ _).trans <|
                (congrArg (E.comp _)
                  ((congrArg (fun m => E.comp m A.cod) (q27 _ _).symm).trans <|
                    (E.comp_assoc _ _ _).trans <|
                    (congrArg (E.comp _) G.copsh.act_proj.symm).trans <|
                    (E.comp_assoc _ _ _).symm)).trans <|
                (E.comp_assoc _ _ _).symm))
            G.copsh.act =
            E.comp (E.comp toG2
              (E.pbLift (E.pbFst A.dom _) (E.comp (E.pbSnd A.dom _) G.copsh.act)
                (by rw [E.comp_assoc, G.copsh.act_proj, ← E.pbComm])))
              G.copsh.act := by
          congr 1
          apply E.pb_ext
          · exact
              (E.pbLift_fst _ _ _).trans <|
              (E.pbLift_fst _ _ _).symm.trans <|
              (congrArg (E.comp toG2) (E.pbLift_fst _ _ _).symm).trans <|
              (E.comp_assoc _ _ _).symm
          · exact
              (E.pbLift_snd _ _ _).trans <|
              (E.comp_assoc _ _ _).symm.trans <|
              (congrArg (fun m => E.comp m G.copsh.act) (E.pbLift_snd _ _ _).symm).trans <|
              (E.comp_assoc _ _ _).trans <|
              (congrArg (E.comp toG2) (E.pbLift_snd _ _ _).symm).trans <|
              (E.comp_assoc _ _ _).symm
        exact hL.trans <| (E.comp_assoc _ _ _).trans <|
          (congrArg (E.comp toG2) G.copsh.act_comp.symm).trans <|
          (E.comp_assoc _ _ _).symm.trans hR.symm }
  idx_comm :=
    (E.comp_assoc _ _ _).trans <|
    (congrArg (E.comp _) G.idx_act).trans <|
    (E.comp_assoc _ _ _).symm.trans <|
    (congrArg (fun m => E.comp m G.idx) (q31 _ _))

private def q88 {E : BaseCat.{u}} {A : InternalCat E} {I : E.Obj}
    (G : IndexedCopsh E A I) : IndexedCopshHom (bar1 G) (bar0 G) :=
  let Y := genericYoneda E A
  let p1 := E.comp (E.pbFst A.dom G.copsh.proj) A.cod
  { toCopshHom :=
      { hom := E.pbLift (E.comp (E.pbFst p1 Y.idx) G.copsh.act) (E.pbSnd p1 Y.idx)
          (by rw [E.comp_assoc, G.copsh.act_proj, E.pbComm])
        proj_comm := by
          show E.comp (E.pbLift _ _ _) (E.comp (E.pbSnd G.copsh.proj Y.idx) Y.copsh.proj) =
            E.comp (E.pbSnd p1 Y.idx) Y.copsh.proj
          rw [← E.comp_assoc, E.pbLift_snd]
        act_comm := by
          apply E.pb_ext
          · exact
              (E.comp_assoc _ _ _).trans <|
              (congrArg (E.comp _) (E.pbLift_fst _ _ _)).trans <|
              (E.comp_assoc _ _ _).symm.trans <|
              (congrArg (fun m => E.comp m G.copsh.act) (E.pbLift_fst _ _ _)).trans <|
              (E.comp_assoc _ _ _).trans <|
              (congrArg (E.comp _) (E.pbLift_fst _ _ _).symm).trans <|
              (E.comp_assoc _ _ _).symm.trans <|
              (congrArg (fun m => E.comp m (E.pbFst G.copsh.proj Y.idx)) (E.pbLift_snd _ _ _).symm).trans <|
              (E.comp_assoc _ _ _).trans <|
              (congrArg (E.comp _) (E.pbLift_fst _ _ _).symm).trans <|
              (E.comp_assoc _ _ _).symm
          · exact
              (E.comp_assoc _ _ _).trans <|
              (congrArg (E.comp _) (E.pbLift_snd _ _ _)).trans <|
              (E.pbLift_snd _ _ _).trans <|
              (congrArg (fun m => E.comp m Y.copsh.act) (by
                apply E.pb_ext
                · exact
                    (E.pbLift_fst _ _ _).trans <|
                    (E.pbLift_fst _ _ _).symm.trans <|
                    (congrArg (E.comp _) (E.pbLift_fst _ _ _).symm).trans <|
                    (E.comp_assoc _ _ _).symm
                · exact
                    (E.pbLift_snd _ _ _).trans <|
                    (congrArg (E.comp _) (E.pbLift_snd _ _ _).symm).trans <|
                    (E.comp_assoc _ _ _).symm.trans <|
                    (congrArg (fun m => E.comp m _) (E.pbLift_snd _ _ _).symm).trans <|
                    (E.comp_assoc _ _ _).trans <|
                    (congrArg (E.comp _) (E.pbLift_snd _ _ _).symm).trans <|
                    (E.comp_assoc _ _ _).symm)).trans <|
              (E.comp_assoc _ _ _).trans <|
              (congrArg (E.comp _) (E.pbLift_snd _ _ _).symm).trans <|
              (E.comp_assoc _ _ _).symm }
    idx_comm := by
      show E.comp (E.pbLift _ _ _) (E.comp (E.pbFst G.copsh.proj Y.idx) G.idx) =
        E.comp (E.pbFst p1 Y.idx) (E.comp (E.pbSnd A.dom G.copsh.proj) G.idx)
      rw [← E.comp_assoc, E.pbLift_fst, E.comp_assoc, G.idx_act] }

private def q86 {E : BaseCat.{u}} {A : InternalCat E} {I : E.Obj}
    (G : IndexedCopsh E A I) : IndexedCopshHom (bar1 G) (bar0 G) :=
  let Y := genericYoneda E A
  let p1 := E.comp (E.pbFst A.dom G.copsh.proj) A.cod
  let compPair : E.Hom (E.pb p1 Y.idx) (E.pb A.dom A.cod) :=
    E.pbLift (E.pbSnd p1 Y.idx) (E.comp (E.pbFst p1 Y.idx) (E.pbFst A.dom G.copsh.proj))
      ((E.pbComm p1 Y.idx).symm.trans (E.comp_assoc _ _ _).symm)
  let hom0 : E.Hom (E.pb p1 Y.idx) (E.pb G.copsh.proj Y.idx) :=
    E.pbLift (E.comp (E.pbFst p1 Y.idx) (E.pbSnd A.dom G.copsh.proj)) (E.comp compPair A.comp)
      ((E.comp_assoc _ _ _).trans <|
        (congrArg (E.comp _) (E.pbComm A.dom G.copsh.proj).symm).trans <|
        (E.comp_assoc _ _ _).symm.trans <|
        (congrArg (fun m => E.comp m A.dom) (E.pbLift_snd _ _ _).symm).trans <|
        (E.comp_assoc _ _ _).trans <|
        (congrArg (E.comp compPair) A.comp_dom.symm).trans <|
        (E.comp_assoc _ _ _).symm)
  { toCopshHom :=
      { hom := hom0
        proj_comm := by
          show E.comp (E.pbLift _ _ _) (E.comp (E.pbSnd G.copsh.proj Y.idx) Y.copsh.proj) =
            E.comp (E.pbSnd p1 Y.idx) Y.copsh.proj
          exact
            (E.comp_assoc _ _ _).symm.trans <|
            (congrArg (fun m => E.comp m Y.copsh.proj) (E.pbLift_snd _ _ _)).trans <|
            (E.comp_assoc _ _ _).trans <|
            (congrArg (E.comp compPair) A.comp_cod).trans <|
            (E.comp_assoc _ _ _).symm.trans <|
            (congrArg (fun m => E.comp m A.cod) (E.pbLift_fst _ _ _))
        act_comm := by
          apply E.pb_ext
          · exact
              (E.comp_assoc _ _ _).trans <|
              (congrArg (E.comp _) (E.pbLift_fst _ _ _)).trans <|
              (E.comp_assoc _ _ _).symm.trans <|
              (congrArg (fun m => E.comp m (E.pbSnd A.dom G.copsh.proj)) (E.pbLift_fst _ _ _)).trans <|
              (E.comp_assoc _ _ _).trans <|
              (congrArg (E.comp _) (E.pbLift_fst _ _ _).symm).trans <|
              (E.comp_assoc _ _ _).symm.trans <|
              (congrArg (fun m => E.comp m (E.pbFst G.copsh.proj Y.idx)) (E.pbLift_snd _ _ _).symm).trans <|
              (E.comp_assoc _ _ _).trans <|
              (congrArg (E.comp _) (E.pbLift_fst _ _ _).symm).trans <|
              (E.comp_assoc _ _ _).symm
          · let toA3 : E.Hom (E.pb A.dom (bar1 G).copsh.proj)
                (E.pb A.dom (E.comp (E.pbFst A.dom A.cod) A.cod)) :=
              E.pbLift (E.pbFst A.dom (bar1 G).copsh.proj)
                (E.comp (E.pbSnd A.dom (bar1 G).copsh.proj) compPair)
                (by
                  exact
                    (E.pbComm _ _).trans <|
                    (congrArg (E.comp _)
                      ((congrArg (fun m => E.comp m A.cod) (E.pbLift_fst _ _ _).symm).trans
                        (E.comp_assoc _ _ _))).trans <|
                    (E.comp_assoc _ _ _).symm)
            have hL : E.comp (E.comp (bar1 G).copsh.act hom0) (E.pbSnd G.copsh.proj Y.idx) =
                E.comp (E.comp toA3
                  (E.pbLift
                    (E.comp (E.pbLift (E.pbFst A.dom _) (E.comp (E.pbSnd A.dom _) (E.pbFst A.dom A.cod))
                      (by rw [E.comp_assoc, ← E.pbComm])) A.comp)
                    (E.comp (E.pbSnd A.dom _) (E.pbSnd A.dom A.cod))
                    (by rw [E.comp_assoc, A.comp_dom, ← E.comp_assoc, E.pbLift_snd, E.comp_assoc, E.pbComm, E.comp_assoc])))
                  A.comp := by
              exact
                (E.comp_assoc _ _ _).trans <|
                (congrArg (E.comp _) (E.pbLift_snd _ _ _)).trans <|
                (E.comp_assoc _ _ _).symm.trans <|
                (congrArg (fun m => E.comp m A.comp) (by
                  apply E.pb_ext
                  · exact
                      (E.comp_assoc _ _ _).trans <|
                      (congrArg (E.comp _) (E.pbLift_fst _ _ _)).trans <|
                      (E.pbLift_snd _ _ _).trans <|
                      (congrArg (fun m => E.comp m A.comp) (by
                        apply E.pb_ext
                        · exact
                            (E.pbLift_fst _ _ _).trans <|
                            (E.pbLift_fst _ _ _).symm.trans <|
                            (congrArg (E.comp toA3) (E.pbLift_fst _ _ _).symm).trans <|
                            (E.comp_assoc _ _ _).symm
                        · exact
                            (E.pbLift_snd _ _ _).trans <|
                            (congrArg (E.comp _) (E.pbLift_fst _ _ _).symm).trans <|
                            (E.comp_assoc _ _ _).symm.trans <|
                            (congrArg (fun m => E.comp m _) (E.pbLift_snd _ _ _).symm).trans <|
                            (E.comp_assoc _ _ _).trans <|
                            (congrArg (E.comp toA3) (E.pbLift_snd _ _ _).symm).trans <|
                            (E.comp_assoc _ _ _).symm)).trans <|
                      (E.comp_assoc _ _ _).trans <|
                      (congrArg (E.comp toA3) (E.pbLift_fst _ _ _).symm).trans <|
                      (E.comp_assoc _ _ _).symm
                  · exact
                      (E.comp_assoc _ _ _).trans <|
                      (congrArg (E.comp _) (E.pbLift_snd _ _ _)).trans <|
                      (E.comp_assoc _ _ _).symm.trans <|
                      (congrArg (fun m => E.comp m _) (E.pbLift_fst _ _ _)).trans <|
                      (E.comp_assoc _ _ _).trans <|
                      (congrArg (E.comp _) (E.pbLift_snd _ _ _).symm).trans <|
                      (E.comp_assoc _ _ _).symm.trans <|
                      (congrArg (fun m => E.comp m _) (E.pbLift_snd _ _ _).symm).trans <|
                      (E.comp_assoc _ _ _).trans <|
                      (congrArg (E.comp toA3) (E.pbLift_snd _ _ _).symm).trans <|
                      (E.comp_assoc _ _ _).symm))
            have hR : E.comp (E.comp (E.pbLift (E.pbFst A.dom (bar1 G).copsh.proj)
                (E.comp (E.pbSnd A.dom (bar1 G).copsh.proj) hom0)
                (by
                  exact
                    (E.pbComm _ _).trans <|
                    (congrArg (E.comp _)
                      ((congrArg (fun m => E.comp m A.cod) (E.pbLift_fst _ _ _).symm).trans <|
                        (E.comp_assoc _ _ _).trans <|
                        (congrArg (E.comp compPair) A.comp_cod.symm).trans <|
                        (E.comp_assoc _ _ _).symm.trans <|
                        (congrArg (fun m => E.comp m Y.copsh.proj) (E.pbLift_snd _ _ _).symm).trans <|
                        (E.comp_assoc _ _ _))).trans <|
                    (E.comp_assoc _ _ _).symm)) (bar0 G).copsh.act) (E.pbSnd G.copsh.proj Y.idx) =
                E.comp (E.comp toA3
                  (E.pbLift (E.pbFst A.dom _) (E.comp (E.pbSnd A.dom _) A.comp)
                    (by rw [E.comp_assoc, A.comp_cod, ← E.pbComm])))
                  A.comp := by
              exact
                (E.comp_assoc _ _ _).trans <|
                (congrArg (E.comp _) (E.pbLift_snd _ _ _)).trans <|
                (E.comp_assoc _ _ _).symm.trans <|
                (congrArg (fun m => E.comp m A.comp) (by
                  apply E.pb_ext
                  · exact
                      (E.comp_assoc _ _ _).trans <|
                      (congrArg (E.comp _) (E.pbLift_fst _ _ _)).trans <|
                      (E.pbLift_fst _ _ _).trans <|
                      (E.pbLift_fst _ _ _).symm.trans <|
                      (congrArg (E.comp toA3) (E.pbLift_fst _ _ _).symm).trans <|
                      (E.comp_assoc _ _ _).symm
                  · exact
                      (E.comp_assoc _ _ _).trans <|
                      (congrArg (E.comp _) (E.pbLift_snd _ _ _)).trans <|
                      (E.comp_assoc _ _ _).symm.trans <|
                      (congrArg (fun m => E.comp m _) (E.pbLift_snd _ _ _)).trans <|
                      (E.comp_assoc _ _ _).trans <|
                      (congrArg (E.comp _) (E.pbLift_snd _ _ _)).trans <|
                      (E.comp_assoc _ _ _).symm.trans <|
                      (congrArg (fun m => E.comp m A.comp) (E.pbLift_snd _ _ _).symm).trans <|
                      (E.comp_assoc _ _ _).trans <|
                      (congrArg (E.comp toA3) (E.pbLift_snd _ _ _).symm).trans <|
                      (E.comp_assoc _ _ _).symm))
            exact hL.trans <| (E.comp_assoc _ _ _).trans <|
              (congrArg (E.comp toA3) A.comp_assoc.symm).trans <|
              (E.comp_assoc _ _ _).symm.trans hR.symm }
    idx_comm := by
      show E.comp (E.pbLift _ _ _) (E.comp (E.pbFst G.copsh.proj Y.idx) G.idx) =
        E.comp (E.pbFst p1 Y.idx) (E.comp (E.pbSnd A.dom G.copsh.proj) G.idx)
      rw [← E.comp_assoc, E.pbLift_fst, E.comp_assoc] }

private lemma q154 {E : BaseCat.{u}} {A : InternalCat E} {I : E.Obj}
    (G : IndexedCopsh E A I) :
    IsIndexedCoequalizer (q88 G) (q86 G) (q26 G) := by
  let Y := genericYoneda E A
  let p1 := E.comp (E.pbFst A.dom G.copsh.proj) A.cod
  have hcomm : IndexedCopshHom.comp (q88 G) (q26 G) =
      IndexedCopshHom.comp (q86 G) (q26 G) := by
    apply q14
    let toG2 : E.Hom (E.pb p1 Y.idx) (E.pb A.dom (E.comp (E.pbFst A.dom G.copsh.proj) A.cod)) :=
      q9 p1 Y.idx
    have hL : E.comp (q88 G).toCopshHom.hom (q26 G).toCopshHom.hom =
        E.comp (E.comp toG2
          (E.pbLift (E.pbFst A.dom _) (E.comp (E.pbSnd A.dom _) G.copsh.act)
            (by rw [E.comp_assoc, G.copsh.act_proj, ← E.pbComm])))
          G.copsh.act := by
      refine (E.comp_assoc _ _ _).symm.trans (congrArg (fun m => E.comp m G.copsh.act) ?_)
      apply E.pb_ext
      · exact
          (E.comp_assoc _ _ _).trans <|
          (congrArg (E.comp _) (q27 _ _)).trans <|
          (E.pbLift_snd _ _ _).trans <|
          (q27 _ _).symm.trans <|
          (congrArg (E.comp toG2) (E.pbLift_fst _ _ _).symm).trans <|
          (E.comp_assoc _ _ _).symm
      · exact
          (E.comp_assoc _ _ _).trans <|
          (congrArg (E.comp _) (q31 _ _)).trans <|
          (E.pbLift_fst _ _ _).trans <|
          (congrArg (fun m => E.comp m G.copsh.act) (q31 _ _).symm).trans <|
          (E.comp_assoc _ _ _).trans <|
          (congrArg (E.comp toG2) (E.pbLift_snd _ _ _).symm).trans <|
          (E.comp_assoc _ _ _).symm
    have hR : E.comp (q86 G).toCopshHom.hom (q26 G).toCopshHom.hom =
        E.comp (E.comp toG2
          (E.pbLift
            (E.comp (E.pbLift (E.pbFst A.dom _) (E.comp (E.pbSnd A.dom _) (E.pbFst A.dom G.copsh.proj))
              (by rw [E.comp_assoc, ← E.pbComm])) A.comp)
            (E.comp (E.pbSnd A.dom _) (E.pbSnd A.dom G.copsh.proj))
            (by rw [E.comp_assoc, A.comp_dom, ← E.comp_assoc, E.pbLift_snd, E.comp_assoc, E.pbComm, E.comp_assoc])))
          G.copsh.act := by
      refine (E.comp_assoc _ _ _).symm.trans (congrArg (fun m => E.comp m G.copsh.act) ?_)
      apply E.pb_ext
      · exact
          (E.comp_assoc _ _ _).trans <|
          (congrArg (E.comp _) (q27 _ _)).trans <|
          (E.pbLift_snd _ _ _).trans <|
          (congrArg (fun m => E.comp m A.comp) (by
            apply E.pb_ext
            · exact
                (E.pbLift_fst _ _ _).trans <|
                (q27 _ _).symm.trans <|
                (congrArg (E.comp toG2) (E.pbLift_fst _ _ _).symm).trans <|
                (E.comp_assoc _ _ _).symm
            · exact
                (E.pbLift_snd _ _ _).trans <|
                (congrArg (fun m => E.comp m _) (q31 _ _).symm).trans <|
                (E.comp_assoc _ _ _).trans <|
                (congrArg (E.comp toG2) (E.pbLift_snd _ _ _).symm).trans <|
                (E.comp_assoc _ _ _).symm)).trans <|
          (E.comp_assoc _ _ _).trans <|
          (congrArg (E.comp toG2) (E.pbLift_fst _ _ _).symm).trans <|
          (E.comp_assoc _ _ _).symm
      · exact
          (E.comp_assoc _ _ _).trans <|
          (congrArg (E.comp _) (q31 _ _)).trans <|
          (E.pbLift_fst _ _ _).trans <|
          (congrArg (fun m => E.comp m _) (q31 _ _).symm).trans <|
          (E.comp_assoc _ _ _).trans <|
          (congrArg (E.comp toG2) (E.pbLift_snd _ _ _).symm).trans <|
          (E.comp_assoc _ _ _).symm
    exact hL.trans <| (E.comp_assoc _ _ _).trans <|
      (congrArg (E.comp toG2) G.copsh.act_comp).trans <|
      (E.comp_assoc _ _ _).symm.trans hR.symm
  let s : E.Hom G.copsh.val (bar0 G).copsh.val :=
    E.pbLift (E.id G.copsh.val) (E.comp G.copsh.proj A.id)
      ((E.id_comp _).trans <| (E.comp_id _).symm.trans <|
        (congrArg (E.comp G.copsh.proj) A.id_dom.symm).trans (E.comp_assoc _ _ _).symm)
  let t : E.Hom (bar0 G).copsh.val (bar1 G).copsh.val :=
    E.pbLift (q9 G.copsh.proj Y.idx) (E.comp (E.pbSnd G.copsh.proj Y.idx) (E.comp A.cod A.id))
      ((E.comp_assoc _ _ _).symm.trans <|
        (congrArg (fun m => E.comp m A.cod) (q27 _ _)).trans <|
        (E.comp_id _).symm.trans <|
        (congrArg (E.comp _) A.id_dom.symm).trans <|
        (E.comp_assoc _ _ _).symm.trans <|
        (congrArg (fun m => E.comp m Y.idx) (E.comp_assoc _ _ _)))
  have hsq : E.comp s (q26 G).toCopshHom.hom = E.id G.copsh.val := by
    have hsw : E.comp s (q9 G.copsh.proj Y.idx) =
        E.pbLift (E.comp G.copsh.proj A.id) (E.id G.copsh.val)
          ((E.comp_assoc _ _ _).trans <| (congrArg (E.comp _) A.id_dom).trans <|
            (E.comp_id _).trans (E.id_comp _).symm) := by
      apply E.pb_ext
      · exact (E.comp_assoc _ _ _).trans <| (congrArg (E.comp s) (q27 _ _)).trans <|
          (E.pbLift_snd _ _ _).trans (E.pbLift_fst _ _ _).symm
      · exact (E.comp_assoc _ _ _).trans <| (congrArg (E.comp s) (q31 _ _)).trans <|
          (E.pbLift_fst _ _ _).trans (E.pbLift_snd _ _ _).symm
    exact (E.comp_assoc _ _ _).symm.trans <|
      (congrArg (fun m => E.comp m G.copsh.act) hsw).trans G.copsh.act_id
  have htg : E.comp t (q86 G).toCopshHom.hom = E.id (bar0 G).copsh.val := by
    apply E.pb_ext
    · exact
        (E.comp_assoc _ _ _).trans <|
        (congrArg (E.comp t) (E.pbLift_fst _ _ _)).trans <|
        (E.comp_assoc _ _ _).symm.trans <|
        (congrArg (fun m => E.comp m (E.pbSnd A.dom G.copsh.proj)) (E.pbLift_fst _ _ _)).trans <|
        (q31 _ _).trans (E.id_comp _).symm
    · have hpair : E.comp t
          (E.pbLift (E.pbSnd p1 Y.idx) (E.comp (E.pbFst p1 Y.idx) (E.pbFst A.dom G.copsh.proj))
            ((E.pbComm p1 Y.idx).symm.trans (E.comp_assoc _ _ _).symm)) =
          E.comp (E.pbSnd G.copsh.proj Y.idx)
            (E.pbLift (E.comp A.cod A.id) (E.id A.mor)
              ((E.comp_assoc _ _ _).trans <| (congrArg (E.comp _) A.id_dom).trans <|
                (E.comp_id _).trans (E.id_comp _).symm)) := by
        apply E.pb_ext
        · exact
            (E.comp_assoc _ _ _).trans <|
            (congrArg (E.comp t) (E.pbLift_fst _ _ _)).trans <|
            (E.pbLift_snd _ _ _).trans <|
            (congrArg (E.comp _) (E.pbLift_fst _ _ _).symm).trans <|
            (E.comp_assoc _ _ _).symm
        · exact
            (E.comp_assoc _ _ _).trans <|
            (congrArg (E.comp t) (E.pbLift_snd _ _ _)).trans <|
            (E.comp_assoc _ _ _).symm.trans <|
            (congrArg (fun m => E.comp m (E.pbFst A.dom G.copsh.proj)) (E.pbLift_fst _ _ _)).trans <|
            (q27 _ _).trans <|
            (E.comp_id _).symm.trans <|
            (congrArg (E.comp _) (E.pbLift_snd _ _ _).symm).trans <|
            (E.comp_assoc _ _ _).symm
      exact
        (E.comp_assoc _ _ _).trans <|
        (congrArg (E.comp t) (E.pbLift_snd _ _ _)).trans <|
        (E.comp_assoc _ _ _).symm.trans <|
        (congrArg (fun m => E.comp m A.comp) hpair).trans <|
        (E.comp_assoc _ _ _).trans <|
        (congrArg (E.comp _) A.id_comp).trans <|
        (E.comp_id _).trans (E.id_comp _).symm
  have htf : E.comp t (q88 G).toCopshHom.hom = E.comp (q26 G).toCopshHom.hom s := by
    apply E.pb_ext
    · exact
        (E.comp_assoc _ _ _).trans <|
        (congrArg (E.comp t) (E.pbLift_fst _ _ _)).trans <|
        (E.comp_assoc _ _ _).symm.trans <|
        (congrArg (fun m => E.comp m G.copsh.act) (E.pbLift_fst _ _ _)).trans <|
        (E.comp_id _).symm.trans <|
        (congrArg (E.comp _) (E.pbLift_fst _ _ _).symm).trans <|
        (E.comp_assoc _ _ _).symm
    · exact
        (E.comp_assoc _ _ _).trans <|
        (congrArg (E.comp t) (E.pbLift_snd _ _ _)).trans <|
        (E.pbLift_snd _ _ _).trans <|
        (E.comp_assoc _ _ _).symm.trans <|
        (congrArg (fun m => E.comp m A.id)
          ((congrArg (fun m => E.comp m A.cod) (q27 _ _).symm).trans <|
            (E.comp_assoc _ _ _).trans <|
            (congrArg (E.comp _) G.copsh.act_proj.symm).trans <|
            (E.comp_assoc _ _ _).symm)).trans <|
        (E.comp_assoc _ _ _).trans <|
        (congrArg (E.comp _) (E.pbLift_snd _ _ _).symm).trans <|
        (E.comp_assoc _ _ _).symm
  exact q72 (q88 G) (q86 G) (q26 G) hcomm
    (q165 (congrArg (fun m => m.toCopshHom.hom) hcomm) s t hsq htg htf)

private def q104 {E : BaseCat.{u}} {A : InternalCat E} {I J : E.Obj}
    {u v : E.Hom I J} (h : u = v) (H : IndexedCopsh E A I) :
    IndexedCopshHom (indexedSigma u H) (indexedSigma v H) :=
  h ▸ IndexedCopshHom.id (indexedSigma u H)

private lemma q133 {E : BaseCat.{u}} {A : InternalCat E} {I J : E.Obj}
    {u v : E.Hom I J} (h : u = v) (H : IndexedCopsh E A I) :
    (q104 h H).toCopshHom.hom = E.id H.copsh.val := by
  cases h; rfl

private lemma q125 {E : BaseCat.{u}} {A B : InternalCat E}
    (F : IndexedCoCont E A B) {I J : E.Obj} {u v : E.Hom I J} (h : u = v)
    (H : IndexedCopsh E A I) :
    E.comp (F.sigmaIso u H).inv.toCopshHom.hom (F.map (q104 h H)).toCopshHom.hom =
    (F.sigmaIso v H).inv.toCopshHom.hom := by
  cases h
  have hid : (F.map (q104 rfl H)).toCopshHom.hom = E.id _ :=
    congrArg (fun m => m.toCopshHom.hom) (F.map_id (indexedSigma u H))
  rw [hid, E.comp_id]

private def q61 {E : BaseCat.{u}} {A B : InternalCat E}
    (F : IndexedCoCont E A B) {I : E.Obj} (G : IndexedCopsh E A I) :
    E.Hom (q22 (q11 F) G.copsh) (F.obj I (bar0 G)).copsh.val :=
  E.comp (q9 (q11 F).s G.copsh.proj)
    (E.comp (F.reindexIso G.copsh.proj (genericYoneda E A)).inv.toCopshHom.hom
      (F.sigmaIso G.idx (indexedReindex G.copsh.proj (genericYoneda E A))).inv.toCopshHom.hom)

private def q76 {E : BaseCat.{u}} {A B : InternalCat E}
    (F : IndexedCoCont E A B) {I : E.Obj} (G : IndexedCopsh E A I) :
    E.Hom (F.obj I (bar0 G)).copsh.val (q22 (q11 F) G.copsh) :=
  E.comp (F.sigmaIso G.idx (indexedReindex G.copsh.proj (genericYoneda E A))).hom.toCopshHom.hom
    (E.comp (F.reindexIso G.copsh.proj (genericYoneda E A)).hom.toCopshHom.hom
      (q9 G.copsh.proj (q11 F).s))

private lemma q92 {E : BaseCat.{u}} {A B : InternalCat E}
    (F : IndexedCoCont E A B) {I : E.Obj} (G : IndexedCopsh E A I) :
    E.comp (q61 F G) (q76 F G) = E.id (q22 (q11 F) G.copsh) := by
  let Y := genericYoneda E A
  have hs := (F.sigmaIso G.idx (indexedReindex G.copsh.proj Y)).inv_hom_id
  have hr := (F.reindexIso G.copsh.proj Y).inv_hom_id
  have hsw : E.comp (q9 (q11 F).s G.copsh.proj)
      (q9 G.copsh.proj (q11 F).s) = E.id _ := by
    apply E.pb_ext
    · rw [E.comp_assoc, q27, q31, E.id_comp]
    · rw [E.comp_assoc, q31, q27, E.id_comp]
  dsimp only [q61, q76]
  rw [E.comp_assoc, E.comp_assoc, ← E.comp_assoc (F.sigmaIso _ _).inv.toCopshHom.hom,
    hs, E.id_comp, ← E.comp_assoc (F.reindexIso _ _).inv.toCopshHom.hom, hr, E.id_comp, hsw]

private lemma q149 {E : BaseCat.{u}} {A B : InternalCat E}
    (F : IndexedCoCont E A B) {I : E.Obj} (G : IndexedCopsh E A I) :
    E.comp (q76 F G) (q61 F G) = E.id (F.obj I (bar0 G)).copsh.val := by
  let Y := genericYoneda E A
  have hs := (F.sigmaIso G.idx (indexedReindex G.copsh.proj Y)).hom_inv_id
  have hr := (F.reindexIso G.copsh.proj Y).hom_inv_id
  have hsw : E.comp (q9 G.copsh.proj (q11 F).s)
      (q9 (q11 F).s G.copsh.proj) = E.id _ := by
    apply E.pb_ext
    · rw [E.comp_assoc, q27, q31, E.id_comp]
    · rw [E.comp_assoc, q31, q27, E.id_comp]
  dsimp only [q61, q76]
  rw [E.comp_assoc, E.comp_assoc, ← E.comp_assoc (q9 _ _), hsw, E.id_comp,
    ← E.comp_assoc (F.reindexIso _ _).hom.toCopshHom.hom, hr, E.id_comp, hs]

private noncomputable def q79 {E : BaseCat.{u}} {A B : InternalCat E}
    (F : IndexedCoCont E A B) {I : E.Obj} (G : IndexedCopsh E A I) :
    IndexedCopshHom (F.obj I (bar0 G)) (q23 (q11 F) I G) :=
  let P := q11 F
  let Y := genericYoneda E A
  let FY := F.obj A.obj Y
  let baseHom : IndexedCopshHom (indexedSigma G.idx (indexedReindex G.copsh.proj FY))
      (q23 P I G) :=
    { toCopshHom :=
        { hom := E.comp (q9 G.copsh.proj P.s) (q1 P G.copsh)
          proj_comm := by
            show E.comp (E.comp (q9 G.copsh.proj P.s) (q1 P G.copsh))
                (q2 P G.copsh) = E.comp (E.pbSnd G.copsh.proj P.s) P.t
            rw [E.comp_assoc, q20, ← E.comp_assoc, q27]
          act_comm := by
            show E.comp (indexedReindex G.copsh.proj FY).copsh.act
                (E.comp (q9 G.copsh.proj P.s) (q1 P G.copsh)) =
              E.comp (E.pbLift (E.pbFst B.dom _)
                (E.comp (E.pbSnd B.dom _) (E.comp (q9 G.copsh.proj P.s) (q1 P G.copsh))) _)
                (q16 P G.copsh)
            let liftSw : E.Hom (E.pb B.dom (E.comp (E.pbSnd G.copsh.proj P.s) P.t))
                (E.pb B.dom (E.comp (q1 P G.copsh) (q2 P G.copsh))) :=
              E.pbLift (E.pbFst B.dom _) (E.comp (E.pbSnd B.dom _) (q9 G.copsh.proj P.s))
                (by rw [E.comp_assoc, q20, ← E.comp_assoc (q9 _ _), q27, E.pbComm])
            have h1 : E.comp (indexedReindex G.copsh.proj FY).copsh.act (q9 G.copsh.proj P.s) =
                E.comp liftSw (q3 P G.copsh) := by
              apply E.pb_ext
              · rw [E.comp_assoc, q27, E.comp_assoc, q40]
                dsimp only [indexedReindex, q11]
                rw [E.pbLift_snd, ← E.comp_assoc]
                congr 1
                apply E.pb_ext
                · exact (E.pbLift_fst _ _ _).trans <|
                    ((E.comp_assoc _ _ _).trans <|
                    (congrArg (E.comp liftSw) (E.pbLift_fst _ _ _)).trans <|
                    E.pbLift_fst _ _ _).symm
                · exact (E.pbLift_snd _ _ _).trans <|
                    ((E.comp_assoc _ _ _).trans <|
                    (congrArg (E.comp liftSw) (E.pbLift_snd _ _ _)).trans <|
                    (E.comp_assoc _ _ _).symm.trans <|
                    (congrArg (fun m => E.comp m (E.pbFst P.s G.copsh.proj)) (E.pbLift_snd _ _ _)).trans <|
                    (E.comp_assoc _ _ _).trans <|
                    (congrArg (E.comp _) (q27 _ _))).symm
              · rw [E.comp_assoc, q31, E.comp_assoc, q42]
                dsimp only [indexedReindex]
                rw [E.pbLift_fst, ← E.comp_assoc, E.pbLift_snd, E.comp_assoc, q31]
            have h2 : E.pbLift (E.pbFst B.dom _)
                (E.comp (E.pbSnd B.dom _) (E.comp (q9 G.copsh.proj P.s) (q1 P G.copsh)))
                (by rw [E.comp_assoc, E.comp_assoc, q20, ← E.comp_assoc (q9 _ _), q27, E.pbComm]) =
                E.comp liftSw (E.pbLift (E.pbFst B.dom (E.comp (q1 P G.copsh) (q2 P G.copsh)))
                  (E.comp (E.pbSnd B.dom (E.comp (q1 P G.copsh) (q2 P G.copsh))) (q1 P G.copsh))
                  (by rw [E.pbComm, E.comp_assoc])) := by
              apply E.pb_ext
              · simp only [liftSw, E.comp_assoc, E.pbLift_fst]
              · simp only [liftSw, E.comp_assoc, E.pbLift_snd]
                rw [← E.comp_assoc (E.pbLift _ _ _), E.pbLift_snd, E.comp_assoc]
            rw [← E.comp_assoc, h1, E.comp_assoc, ← q47, ← E.comp_assoc, ← h2] }
      idx_comm := by
        show E.comp (E.comp (q9 G.copsh.proj P.s) (q1 P G.copsh)) (q4 P G) =
          E.comp (E.pbFst G.copsh.proj P.s) G.idx
        rw [E.comp_assoc, q36, ← E.comp_assoc, q31] }
  IndexedCopshHom.comp (F.sigmaIso G.idx (indexedReindex G.copsh.proj Y)).hom
    (IndexedCopshHom.comp (indexedSigmaMap G.idx (F.reindexIso G.copsh.proj Y).hom) baseHom)

private lemma q89 {E : BaseCat.{u}} {A B : InternalCat E}
    (F : IndexedCoCont E A B) {I : E.Obj} (G : IndexedCopsh E A I) :
    (q79 F G).toCopshHom.hom = E.comp (q76 F G) (q1 (q11 F) G.copsh) := by
  dsimp only [q79, IndexedCopshHom.comp, indexedSigmaMap, q76]
  simp only [E.comp_assoc]

private def q83 {E : BaseCat.{u}} {A B : InternalCat E}
    (P : InternalProf E A B) (G : InternalCopsh E A) :
    E.Hom (q32 P G) (E.pb (E.comp (E.pbFst A.dom G.proj) A.cod) P.s) :=
  let pafFst := E.pbFst (E.comp (E.pbSnd P.s A.cod) A.dom) G.proj
  let pafSnd := E.pbSnd (E.comp (E.pbSnd P.s A.cod) A.dom) G.proj
  E.pbLift
    (E.pbLift (E.comp pafFst (E.pbSnd P.s A.cod)) pafSnd (by rw [E.comp_assoc, E.pbComm]))
    (E.comp pafFst (E.pbFst P.s A.cod))
    (by rw [← E.comp_assoc, E.pbLift_fst, E.comp_assoc, E.comp_assoc, ← E.pbComm P.s A.cod])

private def q100 {E : BaseCat.{u}} {A B : InternalCat E}
    (P : InternalProf E A B) (G : InternalCopsh E A) :
    E.Hom (E.pb (E.comp (E.pbFst A.dom G.proj) A.cod) P.s) (q32 P G) :=
  let p1 := E.comp (E.pbFst A.dom G.proj) A.cod
  E.pbLift
    (E.pbLift (E.pbSnd p1 P.s) (E.comp (E.pbFst p1 P.s) (E.pbFst A.dom G.proj))
      (by rw [E.comp_assoc, ← E.pbComm p1 P.s]))
    (E.comp (E.pbFst p1 P.s) (E.pbSnd A.dom G.proj))
    (by rw [← E.comp_assoc, E.pbLift_snd, E.comp_assoc, E.pbComm A.dom G.proj, E.comp_assoc])

private def q101 {E : BaseCat.{u}} {A B : InternalCat E}
    (F : IndexedCoCont E A B) {I : E.Obj} (G : IndexedCopsh E A I) :
    E.Hom (q32 (q11 F) G.copsh) (F.obj I (bar1 G)).copsh.val :=
  let p1 := E.comp (E.pbFst A.dom G.copsh.proj) A.cod
  let u1 := E.comp (E.pbSnd A.dom G.copsh.proj) G.idx
  E.comp (q83 (q11 F) G.copsh)
    (E.comp (F.reindexIso p1 (genericYoneda E A)).inv.toCopshHom.hom
      (F.sigmaIso u1 (indexedReindex p1 (genericYoneda E A))).inv.toCopshHom.hom)

private def q117 {E : BaseCat.{u}} {A B : InternalCat E}
    (F : IndexedCoCont E A B) {I : E.Obj} (G : IndexedCopsh E A I) :
    E.Hom (F.obj I (bar1 G)).copsh.val (q32 (q11 F) G.copsh) :=
  let p1 := E.comp (E.pbFst A.dom G.copsh.proj) A.cod
  let u1 := E.comp (E.pbSnd A.dom G.copsh.proj) G.idx
  E.comp (F.sigmaIso u1 (indexedReindex p1 (genericYoneda E A))).hom.toCopshHom.hom
    (E.comp (F.reindexIso p1 (genericYoneda E A)).hom.toCopshHom.hom
      (q100 (q11 F) G.copsh))

private lemma q164 {E : BaseCat.{u}} {A B : InternalCat E}
    (F : IndexedCoCont E A B) {I : E.Obj} (G : IndexedCopsh E A I) :
    E.comp (q101 F G) (F.map (q88 G)).toCopshHom.hom =
    E.comp (q8 (q11 F) G.copsh) (q61 F G) := by
  let P := q11 F
  let Y := genericYoneda E A
  let FY := F.obj A.obj Y
  let p1 := E.comp (E.pbFst A.dom G.copsh.proj) A.cod
  let u1 := E.comp (E.pbSnd A.dom G.copsh.proj) G.idx
  let step0 : IndexedCopshHom (indexedSigma G.copsh.act (indexedReindex p1 Y))
      (indexedReindex G.copsh.proj Y) :=
    { toCopshHom := (q88 G).toCopshHom
      idx_comm := E.pbLift_fst _ _ _ }
  have hfac : q88 G =
      IndexedCopshHom.comp (q104 G.idx_act.symm (indexedReindex p1 Y))
        (IndexedCopshHom.comp (q43 G.copsh.act G.idx (indexedReindex p1 Y))
          (indexedSigmaMap G.idx step0)) := by
    apply q14
    dsimp only [IndexedCopshHom.comp, q43, indexedSigmaMap, step0, IndexedCopshHom.id]
    rw [q133, E.id_comp, E.id_comp]
  have hstep_main :
      E.comp (E.comp (F.sigmaIso G.copsh.act (indexedReindex p1 Y)).inv.toCopshHom.hom
        (F.map step0).toCopshHom.hom)
        (F.reindexIso G.copsh.proj Y).hom.toCopshHom.hom =
      E.comp (F.reindexIso p1 Y).hom.toCopshHom.hom
        (E.pbLift (E.comp (E.pbFst p1 FY.idx) G.copsh.act) (E.pbSnd p1 FY.idx)
          (by rw [E.comp_assoc, G.copsh.act_proj, E.pbComm])) := by
    apply E.pb_ext
    · have h1 := (F.reindexIso G.copsh.proj Y).hom.idx_comm
      have h2 := (F.map step0).idx_comm
      have h3 := (F.sigmaIso G.copsh.act (indexedReindex p1 Y)).inv.idx_comm
      have h4 := (F.reindexIso p1 Y).hom.idx_comm
      exact
        (E.comp_assoc _ _ _).trans <|
        (congrArg (E.comp _) h1).trans <|
        (E.comp_assoc _ _ _).trans <|
        (congrArg (E.comp _) h2).trans <|
        h3.trans <|
        (congrArg (fun m => E.comp m G.copsh.act) h4.symm).trans <|
        (E.comp_assoc _ _ _).trans <|
        (congrArg (E.comp _) (E.pbLift_fst _ _ _).symm).trans <|
        (E.comp_assoc _ _ _).symm
    · have hunit := q71 F G.copsh.act step0
      have hcomp : E.comp (E.comp (F.map (q5 G.copsh.act G.copsh.proj Y)).toCopshHom.hom
          (F.reindexIso (E.comp G.copsh.act G.copsh.proj) Y).hom.toCopshHom.hom)
          (E.pbSnd (E.comp G.copsh.act G.copsh.proj) FY.idx) =
          E.comp (E.comp (F.reindexIso G.copsh.act (indexedReindex G.copsh.proj Y)).hom.toCopshHom.hom
            (indexedReindexMap G.copsh.act (F.reindexIso G.copsh.proj Y).hom).toCopshHom.hom)
            (E.comp (E.pbSnd G.copsh.act (indexedReindex G.copsh.proj FY).idx)
              (E.pbSnd G.copsh.proj FY.idx)) :=
        F.reindexIso_comp G.copsh.act G.copsh.proj Y
      have hmor :
          IndexedCopshHom.comp
            (IndexedCopshHom.comp (q19 G.copsh.act (indexedReindex p1 Y))
              (indexedReindexMap G.copsh.act step0))
            (q5 G.copsh.act G.copsh.proj Y) =
          q24 G.copsh.act_proj.symm Y := by
        apply q14
        rw [q59]
        apply E.pb_ext
        · exact
            (E.comp_assoc _ _ _).trans <|
            (congrArg (E.comp _) (E.pbLift_fst _ _ _)).trans <|
            (E.comp_assoc _ _ _).trans <|
            (congrArg (E.comp _) (E.pbLift_fst _ _ _)).trans <|
            (E.pbLift_fst _ _ _).trans (E.pbLift_fst _ _ _).symm
        · exact
            (E.comp_assoc _ _ _).trans <|
            (congrArg (E.comp _) (E.pbLift_snd _ _ _)).trans <|
            (E.comp_assoc _ _ _).symm.trans <|
            (congrArg (fun m => E.comp m _) (E.comp_assoc _ _ _)).trans <|
            (congrArg (fun m => E.comp m _) (congrArg (E.comp _) (E.pbLift_snd _ _ _))).trans <|
            (congrArg (fun m => E.comp m _) (E.comp_assoc _ _ _).symm).trans <|
            (congrArg (fun m => E.comp m _) (congrArg (fun m => E.comp m _) (E.pbLift_snd _ _ _))).trans <|
            (congrArg (fun m => E.comp m _) (E.id_comp _)).trans <|
            (E.pbLift_snd _ _ _).trans (E.pbLift_snd _ _ _).symm
      calc
        E.comp (E.comp (E.comp (F.sigmaIso G.copsh.act (indexedReindex p1 Y)).inv.toCopshHom.hom
            (F.map step0).toCopshHom.hom) (F.reindexIso G.copsh.proj Y).hom.toCopshHom.hom)
            (E.pbSnd G.copsh.proj FY.idx)
          = E.comp (F.map (IndexedCopshHom.comp (q19 G.copsh.act (indexedReindex p1 Y))
              (indexedReindexMap G.copsh.act step0))).toCopshHom.hom
              (E.comp (F.reindexIso G.copsh.act (indexedReindex G.copsh.proj Y)).hom.toCopshHom.hom
                (E.comp (E.pbSnd G.copsh.act (F.obj G.copsh.val (indexedReindex G.copsh.proj Y)).idx)
                  (E.comp (F.reindexIso G.copsh.proj Y).hom.toCopshHom.hom (E.pbSnd G.copsh.proj FY.idx)))) := by
              rw [hunit]; simp only [E.comp_assoc]
        _ = E.comp (F.map (IndexedCopshHom.comp (q19 G.copsh.act (indexedReindex p1 Y))
              (indexedReindexMap G.copsh.act step0))).toCopshHom.hom
              (E.comp (E.comp (F.reindexIso G.copsh.act (indexedReindex G.copsh.proj Y)).hom.toCopshHom.hom
                (indexedReindexMap G.copsh.act (F.reindexIso G.copsh.proj Y).hom).toCopshHom.hom)
                (E.comp (E.pbSnd G.copsh.act (indexedReindex G.copsh.proj FY).idx)
                  (E.pbSnd G.copsh.proj FY.idx))) := by
              congr 1; rw [E.comp_assoc]; congr 1
              rw [← E.comp_assoc (E.pbSnd G.copsh.act _), ← E.comp_assoc (indexedReindexMap G.copsh.act _).toCopshHom.hom]
              congr 1; dsimp only [indexedReindexMap]; exact (E.pbLift_snd _ _ _).symm
        _ = E.comp (F.map (IndexedCopshHom.comp (q19 G.copsh.act (indexedReindex p1 Y))
              (indexedReindexMap G.copsh.act step0))).toCopshHom.hom
              (E.comp (E.comp (F.map (q5 G.copsh.act G.copsh.proj Y)).toCopshHom.hom
                (F.reindexIso (E.comp G.copsh.act G.copsh.proj) Y).hom.toCopshHom.hom)
                (E.pbSnd (E.comp G.copsh.act G.copsh.proj) FY.idx)) := by
              rw [← hcomp]
        _ = E.comp (E.comp (F.map (q24 G.copsh.act_proj.symm Y)).toCopshHom.hom
              (F.reindexIso (E.comp G.copsh.act G.copsh.proj) Y).hom.toCopshHom.hom)
              (E.pbSnd (E.comp G.copsh.act G.copsh.proj) FY.idx) := by
              rw [← hmor, F.map_comp
                (IndexedCopshHom.comp (q19 G.copsh.act (indexedReindex p1 Y))
                  (indexedReindexMap G.copsh.act step0))
                (q5 G.copsh.act G.copsh.proj Y)]
              dsimp only [IndexedCopshHom.comp]; simp only [E.comp_assoc]
        _ = E.comp (F.reindexIso p1 Y).hom.toCopshHom.hom (E.pbSnd p1 FY.idx) :=
              q75 F G.copsh.act_proj.symm Y
        _ = E.comp (E.comp (F.reindexIso p1 Y).hom.toCopshHom.hom
              (E.pbLift (E.comp (E.pbFst p1 FY.idx) G.copsh.act) (E.pbSnd p1 FY.idx) _))
              (E.pbSnd G.copsh.proj FY.idx) := by
              rw [E.comp_assoc, E.pbLift_snd]
  have hmid : E.comp (q83 P G.copsh)
      (E.pbLift (E.comp (E.pbFst p1 FY.idx) G.copsh.act) (E.pbSnd p1 FY.idx)
        (by rw [E.comp_assoc, G.copsh.act_proj, E.pbComm])) =
      E.comp (q8 P G.copsh) (q9 P.s G.copsh.proj) := by
    apply E.pb_ext
    · rw [E.comp_assoc, E.pbLift_fst, E.comp_assoc, q27, q54, ← E.comp_assoc]
      congr 1
      dsimp only [q83]
      apply E.pb_ext
      · exact congrArg (fun m => E.comp m (E.pbFst A.dom G.copsh.proj)) (E.pbLift_fst _ _ _)
      · exact congrArg (fun m => E.comp m (E.pbSnd A.dom G.copsh.proj)) (E.pbLift_fst _ _ _)
    · rw [E.comp_assoc, E.pbLift_snd, E.comp_assoc, q31, q65]
      exact E.pbLift_snd _ _ _
  have hsnat : E.comp (F.sigmaIso G.idx (indexedSigma G.copsh.act (indexedReindex p1 Y))).inv.toCopshHom.hom
      (F.map (indexedSigmaMap G.idx step0)).toCopshHom.hom =
      E.comp (F.map step0).toCopshHom.hom
        (F.sigmaIso G.idx (indexedReindex G.copsh.proj Y)).inv.toCopshHom.hom := by
    have h := congrArg (fun m => m.toCopshHom.hom) (F.sigmaIso_nat G.idx step0)
    dsimp only [IndexedCopshHom.comp] at h
    have hi1 := (F.sigmaIso G.idx (indexedSigma G.copsh.act (indexedReindex p1 Y))).inv_hom_id
    have hi2 := (F.sigmaIso G.idx (indexedReindex G.copsh.proj Y)).hom_inv_id
    calc
      E.comp (F.sigmaIso G.idx _).inv.toCopshHom.hom (F.map (indexedSigmaMap G.idx step0)).toCopshHom.hom
        = E.comp (F.sigmaIso G.idx _).inv.toCopshHom.hom
            (E.comp (F.map (indexedSigmaMap G.idx step0)).toCopshHom.hom
              (E.comp (F.sigmaIso G.idx _).hom.toCopshHom.hom (F.sigmaIso G.idx _).inv.toCopshHom.hom)) := by
            rw [hi2, E.comp_id]
      _ = E.comp (F.sigmaIso G.idx _).inv.toCopshHom.hom
            (E.comp (E.comp (F.sigmaIso G.idx _).hom.toCopshHom.hom (F.map step0).toCopshHom.hom)
              (F.sigmaIso G.idx _).inv.toCopshHom.hom) := by
            rw [← E.comp_assoc (F.map (indexedSigmaMap G.idx step0)).toCopshHom.hom, h]; rfl
      _ = E.comp (F.map step0).toCopshHom.hom (F.sigmaIso G.idx _).inv.toCopshHom.hom := by
            rw [← E.comp_assoc, ← E.comp_assoc, hi1, E.id_comp]
  have hsig : E.comp (F.sigmaIso u1 (indexedReindex p1 Y)).inv.toCopshHom.hom (F.map (q88 G)).toCopshHom.hom =
      E.comp (F.sigmaIso G.copsh.act (indexedReindex p1 Y)).inv.toCopshHom.hom
        (E.comp (F.map step0).toCopshHom.hom (F.sigmaIso G.idx (indexedReindex G.copsh.proj Y)).inv.toCopshHom.hom) := by
    rw [hfac, F.map_comp, F.map_comp]
    dsimp only [IndexedCopshHom.comp]
    rw [← E.comp_assoc, q125 F G.idx_act.symm (indexedReindex p1 Y),
      ← E.comp_assoc, ← q70 F G.copsh.act G.idx (indexedReindex p1 Y),
      E.comp_assoc, hsnat]
  have hre_cancel :
      E.comp (F.reindexIso p1 Y).inv.toCopshHom.hom
        (E.comp (F.sigmaIso G.copsh.act (indexedReindex p1 Y)).inv.toCopshHom.hom (F.map step0).toCopshHom.hom) =
      E.comp (E.pbLift (E.comp (E.pbFst p1 FY.idx) G.copsh.act) (E.pbSnd p1 FY.idx)
        (by rw [E.comp_assoc, G.copsh.act_proj, E.pbComm]))
        (F.reindexIso G.copsh.proj Y).inv.toCopshHom.hom := by
    have hr1 := (F.reindexIso p1 Y).inv_hom_id
    have hr2 := (F.reindexIso G.copsh.proj Y).hom_inv_id
    calc
      E.comp (F.reindexIso p1 Y).inv.toCopshHom.hom
          (E.comp (F.sigmaIso G.copsh.act (indexedReindex p1 Y)).inv.toCopshHom.hom (F.map step0).toCopshHom.hom)
        = E.comp (F.reindexIso p1 Y).inv.toCopshHom.hom
            (E.comp (E.comp (F.sigmaIso G.copsh.act (indexedReindex p1 Y)).inv.toCopshHom.hom (F.map step0).toCopshHom.hom)
              (E.comp (F.reindexIso G.copsh.proj Y).hom.toCopshHom.hom (F.reindexIso G.copsh.proj Y).inv.toCopshHom.hom)) := by
            rw [hr2, E.comp_id]
      _ = E.comp (F.reindexIso p1 Y).inv.toCopshHom.hom
            (E.comp (E.comp (F.reindexIso p1 Y).hom.toCopshHom.hom
              (E.pbLift (E.comp (E.pbFst p1 FY.idx) G.copsh.act) (E.pbSnd p1 FY.idx) _))
              (F.reindexIso G.copsh.proj Y).inv.toCopshHom.hom) := by
            rw [← E.comp_assoc (E.comp (F.sigmaIso _ _).inv.toCopshHom.hom _), hstep_main]
      _ = E.comp (E.pbLift (E.comp (E.pbFst p1 FY.idx) G.copsh.act) (E.pbSnd p1 FY.idx) _)
            (F.reindexIso G.copsh.proj Y).inv.toCopshHom.hom := by
            rw [← E.comp_assoc, ← E.comp_assoc, hr1, E.id_comp]
  dsimp only [q101, q61]
  rw [E.comp_assoc, E.comp_assoc, hsig, ← E.comp_assoc (F.sigmaIso G.copsh.act _).inv.toCopshHom.hom,
    ← E.comp_assoc (F.reindexIso p1 Y).inv.toCopshHom.hom, hre_cancel,
    ← E.comp_assoc, ← E.comp_assoc, hmid, E.comp_assoc, E.comp_assoc]

private lemma q163 {E : BaseCat.{u}} {A B : InternalCat E}
    (F : IndexedCoCont E A B) {I : E.Obj} (G : IndexedCopsh E A I) :
    E.comp (q101 F G) (F.map (q86 G)).toCopshHom.hom =
    E.comp (q7 (q11 F) G.copsh) (q61 F G) := by
  let P := q11 F
  let Y := genericYoneda E A
  let FY := F.obj A.obj Y
  let f1 := E.pbFst A.dom G.copsh.proj
  let v1 := E.pbSnd A.dom G.copsh.proj
  let p1 := E.comp f1 A.cod
  let u1 := E.comp v1 G.idx
  let step1 : IndexedCopshHom (indexedSigma v1 (indexedReindex p1 Y))
      (indexedReindex G.copsh.proj Y) :=
    { toCopshHom := (q86 G).toCopshHom
      idx_comm := E.pbLift_fst _ _ _ }
  have hfac : q86 G =
      IndexedCopshHom.comp (q43 v1 G.idx (indexedReindex p1 Y))
        (indexedSigmaMap G.idx step1) := by
    apply q14
    dsimp only [IndexedCopshHom.comp, q43, indexedSigmaMap, step1, IndexedCopshHom.id]
    rw [E.id_comp]
  let actMap : E.Hom (E.pb p1 FY.idx) (E.pb G.copsh.proj FY.idx) :=
    E.pbLift (E.comp (E.pbFst p1 FY.idx) v1)
      (E.comp (E.pbLift (E.pbSnd p1 FY.idx) (E.comp (E.pbFst p1 FY.idx) f1)
        (by rw [E.comp_assoc, ← E.pbComm p1 FY.idx])) (q39 F))
      (by
        dsimp only [v1, f1, FY, Y]
        rw [E.comp_assoc (E.pbLift _ _ _), q116, ← E.comp_assoc, E.pbLift_snd, E.comp_assoc,
          ← E.pbComm A.dom G.copsh.proj, ← E.comp_assoc])
  have hstep_main :
      E.comp (E.comp (F.sigmaIso v1 (indexedReindex p1 Y)).inv.toCopshHom.hom
        (F.map step1).toCopshHom.hom)
        (F.reindexIso G.copsh.proj Y).hom.toCopshHom.hom =
      E.comp (F.reindexIso p1 Y).hom.toCopshHom.hom actMap := by
    apply E.pb_ext
    · have h1 := (F.reindexIso G.copsh.proj Y).hom.idx_comm
      have h2 := (F.map step1).idx_comm
      have h3 := (F.sigmaIso v1 (indexedReindex p1 Y)).inv.idx_comm
      have h4 := (F.reindexIso p1 Y).hom.idx_comm
      dsimp only [indexedReindex, indexedSigma, actMap] at h1 h2 h3 h4 ⊢
      calc
        E.comp (E.comp (E.comp (F.sigmaIso v1 (indexedReindex p1 Y)).inv.toCopshHom.hom
            (F.map step1).toCopshHom.hom) (F.reindexIso G.copsh.proj Y).hom.toCopshHom.hom)
            (E.pbFst G.copsh.proj FY.idx)
          = E.comp (E.comp (F.sigmaIso v1 (indexedReindex p1 Y)).inv.toCopshHom.hom
              (F.map step1).toCopshHom.hom) (F.obj G.copsh.val (indexedReindex G.copsh.proj Y)).idx := by
              rw [E.comp_assoc, h1]
        _ = E.comp (F.sigmaIso v1 (indexedReindex p1 Y)).inv.toCopshHom.hom
              (E.comp (F.map step1).toCopshHom.hom (F.obj G.copsh.val (indexedReindex G.copsh.proj Y)).idx) :=
              E.comp_assoc _ _ _
        _ = E.comp (F.sigmaIso v1 (indexedReindex p1 Y)).inv.toCopshHom.hom
              (F.obj G.copsh.val (indexedSigma v1 (indexedReindex p1 Y))).idx := by
              rw [h2]
        _ = E.comp (F.obj (E.pb A.dom G.copsh.proj) (indexedReindex p1 Y)).idx v1 := h3
        _ = E.comp (E.comp (F.reindexIso p1 Y).hom.toCopshHom.hom (E.pbFst p1 FY.idx)) v1 := by
              rw [h4]
        _ = E.comp (F.reindexIso p1 Y).hom.toCopshHom.hom (E.comp (E.pbFst p1 FY.idx) v1) :=
              E.comp_assoc _ _ _
        _ = E.comp (E.comp (F.reindexIso p1 Y).hom.toCopshHom.hom actMap) (E.pbFst G.copsh.proj FY.idx) := by
              rw [E.comp_assoc, E.pbLift_fst]
    · have hunit := q71 F v1 step1
      have hcompV : E.comp (E.comp (F.map (q5 v1 G.copsh.proj Y)).toCopshHom.hom
          (F.reindexIso (E.comp v1 G.copsh.proj) Y).hom.toCopshHom.hom)
          (E.pbSnd (E.comp v1 G.copsh.proj) FY.idx) =
          E.comp (E.comp (F.reindexIso v1 (indexedReindex G.copsh.proj Y)).hom.toCopshHom.hom
            (indexedReindexMap v1 (F.reindexIso G.copsh.proj Y).hom).toCopshHom.hom)
            (E.comp (E.pbSnd v1 (indexedReindex G.copsh.proj FY).idx) (E.pbSnd G.copsh.proj FY.idx)) :=
        F.reindexIso_comp v1 G.copsh.proj Y
      have hcompC : E.comp (E.comp (F.map (q5 f1 A.cod Y)).toCopshHom.hom
          (F.reindexIso (E.comp f1 A.cod) Y).hom.toCopshHom.hom)
          (E.pbSnd (E.comp f1 A.cod) FY.idx) =
          E.comp (E.comp (F.reindexIso f1 (indexedReindex A.cod Y)).hom.toCopshHom.hom
            (indexedReindexMap f1 (F.reindexIso A.cod Y).hom).toCopshHom.hom)
            (E.comp (E.pbSnd f1 (indexedReindex A.cod FY).idx) (E.pbSnd A.cod FY.idx)) :=
        F.reindexIso_comp f1 A.cod Y
      have htheta := q82 F f1
      have hpb : E.comp v1 G.copsh.proj = E.comp f1 A.dom := (E.pbComm A.dom G.copsh.proj).symm
      have hmor :
          IndexedCopshHom.comp (q5 f1 A.cod Y)
            (IndexedCopshHom.comp
              (IndexedCopshHom.comp (q19 v1 (indexedReindex p1 Y))
                (indexedReindexMap v1 step1))
              (IndexedCopshHom.comp (q5 v1 G.copsh.proj Y)
                (q24 hpb Y))) =
          IndexedCopshHom.comp (indexedReindexMap f1 (q18 A))
            (q5 f1 A.dom Y) := by
        apply q14
        apply E.pb_ext
        · have hL : E.comp (IndexedCopshHom.comp (q5 f1 A.cod Y)
              (IndexedCopshHom.comp
                (IndexedCopshHom.comp (q19 v1 (indexedReindex p1 Y))
                  (indexedReindexMap v1 step1))
                (IndexedCopshHom.comp (q5 v1 G.copsh.proj Y)
                  (q24 hpb Y)))).toCopshHom.hom (E.pbFst (E.comp f1 A.dom) Y.idx) =
              E.pbFst f1 (indexedReindex A.cod Y).idx := by
            dsimp only [IndexedCopshHom.comp, q5, q19, indexedReindexMap]
            rw [E.comp_assoc, E.comp_assoc, E.comp_assoc, E.comp_assoc,
              q59, E.pbLift_fst, E.pbLift_fst, E.pbLift_fst, E.pbLift_fst, E.pbLift_fst]
          have hR : E.comp (IndexedCopshHom.comp (indexedReindexMap f1 (q18 A))
              (q5 f1 A.dom Y)).toCopshHom.hom (E.pbFst (E.comp f1 A.dom) Y.idx) =
              E.pbFst f1 (indexedReindex A.cod Y).idx := by
            dsimp only [IndexedCopshHom.comp, indexedReindexMap, q5]
            rw [E.comp_assoc, E.pbLift_fst, E.pbLift_fst]
          exact hL.trans hR.symm
        · have hpair_eq : E.comp (E.comp (E.pbSnd f1 (indexedReindex A.cod Y).idx) (E.pbSnd A.cod Y.idx)) A.dom =
              E.comp (E.comp (E.pbFst f1 (indexedReindex A.cod Y).idx) f1) A.cod :=
            (E.comp_assoc _ _ _).trans <|
            (congrArg (E.comp _) (E.pbComm A.cod Y.idx).symm).trans <|
            (E.comp_assoc _ _ _).symm.trans <|
            (congrArg (fun m => E.comp m A.cod) (E.pbComm f1 (indexedReindex A.cod Y).idx).symm)
          have hL : E.comp (IndexedCopshHom.comp (q5 f1 A.cod Y)
              (IndexedCopshHom.comp
                (IndexedCopshHom.comp (q19 v1 (indexedReindex p1 Y))
                  (indexedReindexMap v1 step1))
                (IndexedCopshHom.comp (q5 v1 G.copsh.proj Y)
                  (q24 hpb Y)))).toCopshHom.hom (E.pbSnd (E.comp f1 A.dom) Y.idx) =
              E.comp (E.pbLift (E.comp (E.pbSnd f1 (indexedReindex A.cod Y).idx) (E.pbSnd A.cod Y.idx))
                (E.comp (E.pbFst f1 (indexedReindex A.cod Y).idx) f1) hpair_eq) A.comp := by
            dsimp only [IndexedCopshHom.comp]
            rw [E.comp_assoc, E.comp_assoc, E.comp_assoc, E.comp_assoc, q59, E.pbLift_snd]
            dsimp only [q5, indexedReindexMap, q19, step1, q86]
            exact
              (congrArg (E.comp _)
                ((congrArg (E.comp _)
                  ((congrArg (E.comp _) (E.pbLift_snd _ _ _)).trans <|
                    (E.comp_assoc _ _ _).symm.trans <|
                    (congrArg (fun m => E.comp m _) (E.pbLift_snd _ _ _)).trans <|
                    (E.comp_assoc _ _ _).trans <|
                    (congrArg (E.comp _) (E.pbLift_snd _ _ _)))).trans <|
                  (E.comp_assoc _ _ _).symm.trans <|
                  (congrArg (fun m => E.comp m _) (E.pbLift_snd _ _ _)).trans <|
                  (E.id_comp _))).trans <|
              (E.comp_assoc _ _ _).symm.trans <|
              (congrArg (fun m => E.comp m A.comp) (by
                apply E.pb_ext
                · exact (E.comp_assoc _ _ _).trans <| (congrArg (E.comp _) (E.pbLift_fst _ _ _)).trans <|
                    (E.pbLift_snd _ _ _).trans (E.pbLift_fst _ _ _).symm
                · exact (E.comp_assoc _ _ _).trans <| (congrArg (E.comp _) (E.pbLift_snd _ _ _)).trans <|
                    (E.comp_assoc _ _ _).symm.trans <|
                    (congrArg (fun m => E.comp m f1) (E.pbLift_fst _ _ _)).trans (E.pbLift_snd _ _ _).symm))
          have hR : E.comp (IndexedCopshHom.comp (indexedReindexMap f1 (q18 A))
              (q5 f1 A.dom Y)).toCopshHom.hom (E.pbSnd (E.comp f1 A.dom) Y.idx) =
              E.comp (E.pbLift (E.comp (E.pbSnd f1 (indexedReindex A.cod Y).idx) (E.pbSnd A.cod Y.idx))
                (E.comp (E.pbFst f1 (indexedReindex A.cod Y).idx) f1) hpair_eq) A.comp := by
            dsimp only [IndexedCopshHom.comp, indexedReindexMap, q5]
            exact
              (E.comp_assoc _ _ _).trans <|
              (congrArg (E.comp _) (E.pbLift_snd _ _ _)).trans <|
              (E.comp_assoc _ _ _).symm.trans <|
              (congrArg (fun m => E.comp m _) (E.pbLift_snd _ _ _)).trans <|
              (E.comp_assoc _ _ _).trans <|
              (congrArg (E.comp _) (q84 A)).trans <|
              (E.comp_assoc _ _ _).symm.trans <|
              (congrArg (fun m => E.comp m A.comp) (by
                apply E.pb_ext
                · exact (E.comp_assoc _ _ _).trans <| (congrArg (E.comp _) (E.pbLift_fst _ _ _)).trans <|
                    (E.pbLift_fst _ _ _).symm
                · exact (E.comp_assoc _ _ _).trans <| (congrArg (E.comp _) (E.pbLift_snd _ _ _)).trans <|
                    (E.pbComm f1 _).symm.trans (E.pbLift_snd _ _ _).symm))
          exact hL.trans hR.symm
      have hrc_cancel :
          E.comp (F.map (q5 f1 A.cod Y)).toCopshHom.hom
            (E.comp (E.comp (E.comp (F.sigmaIso v1 (indexedReindex p1 Y)).inv.toCopshHom.hom
              (F.map step1).toCopshHom.hom) (F.reindexIso G.copsh.proj Y).hom.toCopshHom.hom)
              (E.pbSnd G.copsh.proj FY.idx)) =
          E.comp (F.map (q5 f1 A.cod Y)).toCopshHom.hom
            (E.comp (E.comp (F.reindexIso p1 Y).hom.toCopshHom.hom actMap)
              (E.pbSnd G.copsh.proj FY.idx)) := by
        have hLHS :
            E.comp (F.map (q5 f1 A.cod Y)).toCopshHom.hom
              (E.comp (E.comp (E.comp (F.sigmaIso v1 (indexedReindex p1 Y)).inv.toCopshHom.hom
                (F.map step1).toCopshHom.hom) (F.reindexIso G.copsh.proj Y).hom.toCopshHom.hom)
                (E.pbSnd G.copsh.proj FY.idx)) =
            E.comp
              (E.comp (F.map (IndexedCopshHom.comp (indexedReindexMap f1 (q18 A))
                (q5 f1 A.dom Y))).toCopshHom.hom
                (F.reindexIso (E.comp f1 A.dom) Y).hom.toCopshHom.hom)
              (E.pbSnd (E.comp f1 A.dom) FY.idx) := by
          calc
            E.comp (F.map (q5 f1 A.cod Y)).toCopshHom.hom
                (E.comp (E.comp (E.comp (F.sigmaIso v1 (indexedReindex p1 Y)).inv.toCopshHom.hom
                  (F.map step1).toCopshHom.hom) (F.reindexIso G.copsh.proj Y).hom.toCopshHom.hom)
                  (E.pbSnd G.copsh.proj FY.idx))
              = E.comp (F.map (q5 f1 A.cod Y)).toCopshHom.hom
                  (E.comp (F.map (IndexedCopshHom.comp (q19 v1 (indexedReindex p1 Y))
                    (indexedReindexMap v1 step1))).toCopshHom.hom
                    (E.comp (F.reindexIso v1 (indexedReindex G.copsh.proj Y)).hom.toCopshHom.hom
                      (E.comp (E.pbSnd v1 (F.obj G.copsh.val (indexedReindex G.copsh.proj Y)).idx)
                        (E.comp (F.reindexIso G.copsh.proj Y).hom.toCopshHom.hom (E.pbSnd G.copsh.proj FY.idx))))) := by
                  rw [hunit]; simp only [E.comp_assoc]
            _ = E.comp (F.map (q5 f1 A.cod Y)).toCopshHom.hom
                  (E.comp (F.map (IndexedCopshHom.comp (q19 v1 (indexedReindex p1 Y))
                    (indexedReindexMap v1 step1))).toCopshHom.hom
                    (E.comp (E.comp (F.reindexIso v1 (indexedReindex G.copsh.proj Y)).hom.toCopshHom.hom
                      (indexedReindexMap v1 (F.reindexIso G.copsh.proj Y).hom).toCopshHom.hom)
                      (E.comp (E.pbSnd v1 (indexedReindex G.copsh.proj FY).idx)
                        (E.pbSnd G.copsh.proj FY.idx)))) := by
                  congr 2; rw [E.comp_assoc]; congr 1
                  rw [← E.comp_assoc (E.pbSnd v1 _), ← E.comp_assoc (indexedReindexMap v1 _).toCopshHom.hom]
                  congr 1; dsimp only [indexedReindexMap]; exact (E.pbLift_snd _ _ _).symm
            _ = E.comp (F.map (q5 f1 A.cod Y)).toCopshHom.hom
                  (E.comp (F.map (IndexedCopshHom.comp (q19 v1 (indexedReindex p1 Y))
                    (indexedReindexMap v1 step1))).toCopshHom.hom
                    (E.comp (E.comp (F.map (q5 v1 G.copsh.proj Y)).toCopshHom.hom
                      (F.reindexIso (E.comp v1 G.copsh.proj) Y).hom.toCopshHom.hom)
                      (E.pbSnd (E.comp v1 G.copsh.proj) FY.idx))) := by
                  rw [← hcompV]
            _ = E.comp (F.map (q5 f1 A.cod Y)).toCopshHom.hom
                  (E.comp (F.map (IndexedCopshHom.comp (q19 v1 (indexedReindex p1 Y))
                    (indexedReindexMap v1 step1))).toCopshHom.hom
                    (E.comp (F.map (q5 v1 G.copsh.proj Y)).toCopshHom.hom
                      (E.comp (E.comp (F.map (q24 hpb Y)).toCopshHom.hom
                        (F.reindexIso (E.comp f1 A.dom) Y).hom.toCopshHom.hom)
                        (E.pbSnd (E.comp f1 A.dom) FY.idx)))) := by
                  rw [q75 F hpb Y]; simp only [E.comp_assoc]; rfl
            _ = E.comp
                  (E.comp (F.map (IndexedCopshHom.comp (indexedReindexMap f1 (q18 A))
                    (q5 f1 A.dom Y))).toCopshHom.hom
                    (F.reindexIso (E.comp f1 A.dom) Y).hom.toCopshHom.hom)
                  (E.pbSnd (E.comp f1 A.dom) FY.idx) := by
                  rw [← hmor, F.map_comp (q5 f1 A.cod Y),
                    F.map_comp (IndexedCopshHom.comp (q19 v1 (indexedReindex p1 Y)) (indexedReindexMap v1 step1)),
                    F.map_comp (q5 v1 G.copsh.proj Y)]
                  dsimp only [IndexedCopshHom.comp]; simp only [E.comp_assoc]
        have hRHS :
            E.comp (F.map (q5 f1 A.cod Y)).toCopshHom.hom
              (E.comp (E.comp (F.reindexIso p1 Y).hom.toCopshHom.hom actMap)
                (E.pbSnd G.copsh.proj FY.idx)) =
            E.comp
              (E.comp (F.reindexIso f1 (indexedReindex A.cod Y)).hom.toCopshHom.hom
                (indexedReindexMap f1 (F.reindexIso A.cod Y).hom).toCopshHom.hom)
              (E.comp (E.pbSnd f1 _) (E.comp (q25 F).toCopshHom.hom (E.pbSnd A.dom FY.idx))) := by
          have hlift : E.comp (E.comp (F.map (q5 f1 A.cod Y)).toCopshHom.hom
              (F.reindexIso p1 Y).hom.toCopshHom.hom)
              (E.pbLift (E.pbSnd p1 FY.idx) (E.comp (E.pbFst p1 FY.idx) f1)
                (by rw [E.comp_assoc, ← E.pbComm p1 FY.idx])) =
              E.comp (E.comp (F.reindexIso f1 (indexedReindex A.cod Y)).hom.toCopshHom.hom
                (indexedReindexMap f1 (F.reindexIso A.cod Y).hom).toCopshHom.hom)
                (E.comp (E.pbSnd f1 (indexedReindex A.cod FY).idx) (q9 A.cod FY.idx)) := by
            apply E.pb_ext
            · rw [E.comp_assoc, E.pbLift_fst, hcompC,
                E.comp_assoc (E.comp (F.reindexIso f1 (indexedReindex A.cod Y)).hom.toCopshHom.hom _),
                E.comp_assoc (E.pbSnd f1 (indexedReindex A.cod FY).idx), q27]
            · have hidx1 := (F.reindexIso p1 Y).hom.idx_comm
              have hidx2 := (F.map (q5 f1 A.cod Y)).idx_comm
              have hidx3 := (F.reindexIso f1 (indexedReindex A.cod Y)).hom.idx_comm
              have hidx4 := (indexedReindexMap f1 (F.reindexIso A.cod Y).hom).idx_comm
              dsimp only [indexedReindex] at hidx1 hidx2 hidx3 hidx4
              calc
                E.comp (E.comp (E.comp (F.map (q5 f1 A.cod Y)).toCopshHom.hom
                    (F.reindexIso p1 Y).hom.toCopshHom.hom)
                    (E.pbLift (E.pbSnd p1 FY.idx) (E.comp (E.pbFst p1 FY.idx) f1)
                      (by rw [E.comp_assoc, ← E.pbComm p1 FY.idx]))) (E.pbSnd FY.idx A.cod)
                  = E.comp (E.comp (F.map (q5 f1 A.cod Y)).toCopshHom.hom
                      (F.reindexIso p1 Y).hom.toCopshHom.hom) (E.comp (E.pbFst p1 FY.idx) f1) := by
                      rw [E.comp_assoc, E.pbLift_snd]
                _ = E.comp (E.comp (E.comp (F.map (q5 f1 A.cod Y)).toCopshHom.hom
                      (F.reindexIso p1 Y).hom.toCopshHom.hom) (E.pbFst p1 FY.idx)) f1 := (E.comp_assoc _ _ _).symm
                _ = E.comp (F.obj (E.pb A.dom G.copsh.proj) (indexedReindex f1 (indexedReindex A.cod Y))).idx f1 := by
                      rw [E.comp_assoc (F.map _).toCopshHom.hom, hidx1, hidx2]
                _ = E.comp (E.comp (E.comp (F.reindexIso f1 (indexedReindex A.cod Y)).hom.toCopshHom.hom
                      (indexedReindexMap f1 (F.reindexIso A.cod Y).hom).toCopshHom.hom)
                      (E.pbFst f1 (indexedReindex A.cod FY).idx)) f1 := by
                      rw [E.comp_assoc (F.reindexIso f1 _).hom.toCopshHom.hom, hidx4, hidx3]
                _ = E.comp (E.comp (F.reindexIso f1 (indexedReindex A.cod Y)).hom.toCopshHom.hom
                      (indexedReindexMap f1 (F.reindexIso A.cod Y).hom).toCopshHom.hom)
                      (E.comp (E.pbSnd f1 (indexedReindex A.cod FY).idx) (E.pbFst A.cod FY.idx)) := by
                      rw [E.comp_assoc, E.pbComm f1 (indexedReindex A.cod FY).idx]
                _ = E.comp (E.comp (E.comp (F.reindexIso f1 (indexedReindex A.cod Y)).hom.toCopshHom.hom
                      (indexedReindexMap f1 (F.reindexIso A.cod Y).hom).toCopshHom.hom)
                      (E.comp (E.pbSnd f1 (indexedReindex A.cod FY).idx) (q9 A.cod FY.idx))) (E.pbSnd FY.idx A.cod) := by
                      rw [E.comp_assoc (E.comp (F.reindexIso f1 (indexedReindex A.cod Y)).hom.toCopshHom.hom _),
                        E.comp_assoc (E.pbSnd f1 (indexedReindex A.cod FY).idx), q31]
          have hsw2 : E.comp (q9 A.cod FY.idx) (q9 FY.idx A.cod) = E.id _ := by
            apply E.pb_ext
            · rw [E.comp_assoc, q27, q31, E.id_comp]
            · rw [E.comp_assoc, q31, q27, E.id_comp]
          calc
            E.comp (F.map (q5 f1 A.cod Y)).toCopshHom.hom
                (E.comp (E.comp (F.reindexIso p1 Y).hom.toCopshHom.hom actMap) (E.pbSnd G.copsh.proj FY.idx))
              = E.comp (E.comp (F.map (q5 f1 A.cod Y)).toCopshHom.hom
                  (F.reindexIso p1 Y).hom.toCopshHom.hom)
                  (E.comp (E.pbLift (E.pbSnd p1 FY.idx) (E.comp (E.pbFst p1 FY.idx) f1)
                    (by rw [E.comp_assoc, ← E.pbComm p1 FY.idx])) (q39 F)) := by
                  dsimp only [actMap]
                  rw [E.comp_assoc (F.reindexIso p1 Y).hom.toCopshHom.hom, E.pbLift_snd, ← E.comp_assoc]
            _ = E.comp (E.comp (F.reindexIso f1 (indexedReindex A.cod Y)).hom.toCopshHom.hom
                  (indexedReindexMap f1 (F.reindexIso A.cod Y).hom).toCopshHom.hom)
                  (E.comp (E.pbSnd f1 (indexedReindex A.cod FY).idx)
                    (E.comp (q9 A.cod FY.idx) (q39 F))) := by
                  rw [← E.comp_assoc, hlift]; simp only [E.comp_assoc]
            _ = E.comp (E.comp (F.reindexIso f1 (indexedReindex A.cod Y)).hom.toCopshHom.hom
                  (indexedReindexMap f1 (F.reindexIso A.cod Y).hom).toCopshHom.hom)
                  (E.comp (E.pbSnd f1 _) (E.comp (q25 F).toCopshHom.hom (E.pbSnd A.dom FY.idx))) := by
                  dsimp only [q39]
                  rw [← E.comp_assoc (q9 A.cod FY.idx), hsw2, E.id_comp]
        exact hLHS.trans (htheta.symm.trans hRHS.symm)
      have hrc_inv : E.comp (F.map (q35 f1 A.cod Y)).toCopshHom.hom
          (F.map (q5 f1 A.cod Y)).toCopshHom.hom = E.id _ := by
        have hcomp_id : IndexedCopshHom.comp (q35 f1 A.cod Y) (q5 f1 A.cod Y) =
            IndexedCopshHom.id (indexedReindex p1 Y) := by
          apply q14
          dsimp only [IndexedCopshHom.comp, q35, q5, IndexedCopshHom.id]
          apply E.pb_ext
          · exact (E.comp_assoc _ _ _).trans <| (congrArg (E.comp _) (E.pbLift_fst _ _ _)).trans <|
              (E.pbLift_fst _ _ _).trans (E.id_comp _).symm
          · exact (E.comp_assoc _ _ _).trans <| (congrArg (E.comp _) (E.pbLift_snd _ _ _)).trans <|
              (E.comp_assoc _ _ _).symm.trans <|
              (congrArg (fun m => E.comp m (E.pbSnd A.cod Y.idx)) (E.pbLift_snd _ _ _)).trans <|
              (E.pbLift_snd _ _ _).trans (E.id_comp _).symm
        have h := congrArg (fun m => m.toCopshHom.hom)
          ((F.map_comp (q35 f1 A.cod Y) (q5 f1 A.cod Y)).symm.trans
            ((congrArg F.map hcomp_id).trans (F.map_id _)))
        exact h
      calc
        E.comp (E.comp (E.comp (F.sigmaIso v1 (indexedReindex p1 Y)).inv.toCopshHom.hom
            (F.map step1).toCopshHom.hom) (F.reindexIso G.copsh.proj Y).hom.toCopshHom.hom)
            (E.pbSnd G.copsh.proj FY.idx)
          = E.comp (F.map (q35 f1 A.cod Y)).toCopshHom.hom
              (E.comp (F.map (q5 f1 A.cod Y)).toCopshHom.hom
                (E.comp (E.comp (E.comp (F.sigmaIso v1 (indexedReindex p1 Y)).inv.toCopshHom.hom
                  (F.map step1).toCopshHom.hom) (F.reindexIso G.copsh.proj Y).hom.toCopshHom.hom)
                  (E.pbSnd G.copsh.proj FY.idx))) := by
              rw [← E.comp_assoc, hrc_inv, E.id_comp]
        _ = E.comp (F.map (q35 f1 A.cod Y)).toCopshHom.hom
              (E.comp (F.map (q5 f1 A.cod Y)).toCopshHom.hom
                (E.comp (E.comp (F.reindexIso p1 Y).hom.toCopshHom.hom actMap)
                  (E.pbSnd G.copsh.proj FY.idx))) := by
              rw [hrc_cancel]
        _ = E.comp (E.comp (F.reindexIso p1 Y).hom.toCopshHom.hom actMap)
              (E.pbSnd G.copsh.proj FY.idx) := by
              rw [← E.comp_assoc, hrc_inv, E.id_comp]
  have hmid : E.comp (q83 P G.copsh) actMap =
      E.comp (q7 P G.copsh) (q9 P.s G.copsh.proj) := by
    dsimp only [actMap, q83]
    apply E.pb_ext
    · exact (E.comp_assoc _ _ _).trans <| (congrArg (E.comp _) (E.pbLift_fst _ _ _)).trans <|
        (E.comp_assoc _ _ _).symm.trans <|
        (congrArg (fun m => E.comp m v1) (E.pbLift_fst _ _ _)).trans <|
        (E.pbLift_snd _ _ _).trans <|
        (q55 P G.copsh).symm.trans <|
        (congrArg (E.comp (q7 P G.copsh)) (q27 _ _).symm).trans <|
        (E.comp_assoc _ _ _).symm
    · refine ((E.comp_assoc _ _ _).trans <| (congrArg (E.comp _) (E.pbLift_snd _ _ _)).trans <|
        (E.comp_assoc _ _ _).symm).trans <|
        ((congrArg (fun m => E.comp m (q39 F)) ?_).trans <|
        (q63 P G.copsh).symm.trans <|
        (congrArg (E.comp (q7 P G.copsh)) (q31 _ _).symm).trans <|
        (E.comp_assoc _ _ _).symm)
      apply E.pb_ext
      · exact (E.comp_assoc _ _ _).trans <| (congrArg (E.comp _) (E.pbLift_fst _ _ _)).trans <|
          E.pbLift_snd _ _ _
      · exact (E.comp_assoc _ _ _).trans <| (congrArg (E.comp _) (E.pbLift_snd _ _ _)).trans <|
          (E.comp_assoc _ _ _).symm.trans <|
          (congrArg (fun m => E.comp m f1) (E.pbLift_fst _ _ _)).trans <|
          E.pbLift_fst _ _ _
  have hsnat : E.comp (F.sigmaIso G.idx (indexedSigma v1 (indexedReindex p1 Y))).inv.toCopshHom.hom
      (F.map (indexedSigmaMap G.idx step1)).toCopshHom.hom =
      E.comp (F.map step1).toCopshHom.hom
        (F.sigmaIso G.idx (indexedReindex G.copsh.proj Y)).inv.toCopshHom.hom := by
    have h := congrArg (fun m => m.toCopshHom.hom) (F.sigmaIso_nat G.idx step1)
    dsimp only [IndexedCopshHom.comp] at h
    have hi1 := (F.sigmaIso G.idx (indexedSigma v1 (indexedReindex p1 Y))).inv_hom_id
    have hi2 := (F.sigmaIso G.idx (indexedReindex G.copsh.proj Y)).hom_inv_id
    calc
      E.comp (F.sigmaIso G.idx _).inv.toCopshHom.hom (F.map (indexedSigmaMap G.idx step1)).toCopshHom.hom
        = E.comp (F.sigmaIso G.idx _).inv.toCopshHom.hom
            (E.comp (F.map (indexedSigmaMap G.idx step1)).toCopshHom.hom
              (E.comp (F.sigmaIso G.idx _).hom.toCopshHom.hom (F.sigmaIso G.idx _).inv.toCopshHom.hom)) := by
            rw [hi2, E.comp_id]
      _ = E.comp (F.sigmaIso G.idx _).inv.toCopshHom.hom
            (E.comp (E.comp (F.sigmaIso G.idx _).hom.toCopshHom.hom (F.map step1).toCopshHom.hom)
              (F.sigmaIso G.idx _).inv.toCopshHom.hom) := by
            rw [← E.comp_assoc (F.map (indexedSigmaMap G.idx step1)).toCopshHom.hom, h]; rfl
      _ = E.comp (F.map step1).toCopshHom.hom (F.sigmaIso G.idx _).inv.toCopshHom.hom := by
            rw [← E.comp_assoc, ← E.comp_assoc, hi1, E.id_comp]
  have hsig : E.comp (F.sigmaIso u1 (indexedReindex p1 Y)).inv.toCopshHom.hom (F.map (q86 G)).toCopshHom.hom =
      E.comp (F.sigmaIso v1 (indexedReindex p1 Y)).inv.toCopshHom.hom
        (E.comp (F.map step1).toCopshHom.hom (F.sigmaIso G.idx (indexedReindex G.copsh.proj Y)).inv.toCopshHom.hom) := by
    rw [hfac, F.map_comp]
    dsimp only [IndexedCopshHom.comp]
    rw [← E.comp_assoc, ← q70 F v1 G.idx (indexedReindex p1 Y),
      E.comp_assoc, hsnat]
  have hre_cancel :
      E.comp (F.reindexIso p1 Y).inv.toCopshHom.hom
        (E.comp (F.sigmaIso v1 (indexedReindex p1 Y)).inv.toCopshHom.hom (F.map step1).toCopshHom.hom) =
      E.comp actMap (F.reindexIso G.copsh.proj Y).inv.toCopshHom.hom := by
    have hr1 := (F.reindexIso p1 Y).inv_hom_id
    have hr2 := (F.reindexIso G.copsh.proj Y).hom_inv_id
    calc
      E.comp (F.reindexIso p1 Y).inv.toCopshHom.hom
          (E.comp (F.sigmaIso v1 (indexedReindex p1 Y)).inv.toCopshHom.hom (F.map step1).toCopshHom.hom)
        = E.comp (F.reindexIso p1 Y).inv.toCopshHom.hom
            (E.comp (E.comp (F.sigmaIso v1 (indexedReindex p1 Y)).inv.toCopshHom.hom (F.map step1).toCopshHom.hom)
              (E.comp (F.reindexIso G.copsh.proj Y).hom.toCopshHom.hom (F.reindexIso G.copsh.proj Y).inv.toCopshHom.hom)) := by
            rw [hr2, E.comp_id]
      _ = E.comp (F.reindexIso p1 Y).inv.toCopshHom.hom
            (E.comp (E.comp (F.reindexIso p1 Y).hom.toCopshHom.hom actMap)
              (F.reindexIso G.copsh.proj Y).inv.toCopshHom.hom) := by
            rw [← E.comp_assoc (E.comp (F.sigmaIso _ _).inv.toCopshHom.hom _), hstep_main]
      _ = E.comp actMap (F.reindexIso G.copsh.proj Y).inv.toCopshHom.hom := by
            rw [← E.comp_assoc, ← E.comp_assoc, hr1, E.id_comp]
  dsimp only [q101, q61]
  rw [E.comp_assoc, E.comp_assoc, hsig, ← E.comp_assoc (F.sigmaIso v1 _).inv.toCopshHom.hom,
    ← E.comp_assoc (F.reindexIso p1 Y).inv.toCopshHom.hom, hre_cancel,
    ← E.comp_assoc, ← E.comp_assoc, hmid, E.comp_assoc, E.comp_assoc]

private noncomputable def q45 {E : BaseCat.{u}} {A B : InternalCat E}
    (F : IndexedCoCont E A B) {I : E.Obj} (G : IndexedCopsh E A I) :
    IndexedCopshIso (q23 (q11 F) I G) (F.obj I G) := by
  let P := q11 F
  have hcoeqF := F.preservesCoeq (q88 G) (q86 G) (q26 G) (q154 G)
  have hbar_comm : E.comp (F.map (q88 G)).toCopshHom.hom (F.map (q26 G)).toCopshHom.hom =
      E.comp (F.map (q86 G)).toCopshHom.hom (F.map (q26 G)).toCopshHom.hom :=
    congrArg (fun m => m.toCopshHom.hom) hcoeqF.1
  have hdesc_eq :
      E.comp (q7 P G.copsh) (E.comp (q61 F G) (F.map (q26 G)).toCopshHom.hom) =
      E.comp (q8 P G.copsh) (E.comp (q61 F G) (F.map (q26 G)).toCopshHom.hom) := by
    rw [← E.comp_assoc, ← q163 F G, E.comp_assoc, ← hbar_comm,
      ← E.comp_assoc, q164 F G, E.comp_assoc]
  let α0 : E.Hom (q44 P G.copsh) (F.obj I G).copsh.val :=
    E.coeqDesc (E.comp (q61 F G) (F.map (q26 G)).toCopshHom.hom) hdesc_eq
  have hα0_pi : E.comp (q1 P G.copsh) α0 =
      E.comp (q61 F G) (F.map (q26 G)).toCopshHom.hom :=
    E.coeqPi_desc _ hdesc_eq
  have hpi0_eq : IndexedCopshHom.comp (F.map (q88 G)) (q79 F G) =
      IndexedCopshHom.comp (F.map (q86 G)) (q79 F G) := by
    apply q14
    have hpi0_hom := q89 F G
    have h1 : E.comp (q101 F G) (E.comp (F.map (q88 G)).toCopshHom.hom (q79 F G).toCopshHom.hom) =
        E.comp (q101 F G) (E.comp (F.map (q86 G)).toCopshHom.hom (q79 F G).toCopshHom.hom) := by
      calc
        E.comp (q101 F G) (E.comp (F.map (q88 G)).toCopshHom.hom (q79 F G).toCopshHom.hom)
          = E.comp (E.comp (q101 F G) (F.map (q88 G)).toCopshHom.hom) (q79 F G).toCopshHom.hom := (E.comp_assoc _ _ _).symm
        _ = E.comp (E.comp (q8 P G.copsh) (q61 F G)) (E.comp (q76 F G) (q1 P G.copsh)) := by
              rw [q164 F G, hpi0_hom]
        _ = E.comp (q8 P G.copsh) (q1 P G.copsh) := by
              rw [E.comp_assoc, ← E.comp_assoc (q61 F G), q92 F G, E.id_comp]
        _ = E.comp (q7 P G.copsh) (q1 P G.copsh) :=
              (E.coeqComm (q7 P G.copsh) (q8 P G.copsh)).symm
        _ = E.comp (E.comp (q7 P G.copsh) (q61 F G)) (E.comp (q76 F G) (q1 P G.copsh)) := by
              rw [E.comp_assoc, ← E.comp_assoc (q61 F G), q92 F G, E.id_comp]
        _ = E.comp (E.comp (q101 F G) (F.map (q86 G)).toCopshHom.hom) (q79 F G).toCopshHom.hom := by
              dsimp only [P]; rw [← q163 F G, ← hpi0_hom]
        _ = E.comp (q101 F G) (E.comp (F.map (q86 G)).toCopshHom.hom (q79 F G).toCopshHom.hom) :=
              E.comp_assoc _ _ _
    have h2 := congrArg (E.comp (q117 F G)) h1
    have hinv : E.comp (q117 F G) (q101 F G) = E.id _ := by
      let p1 := E.comp (E.pbFst A.dom G.copsh.proj) A.cod
      let u1 := E.comp (E.pbSnd A.dom G.copsh.proj) G.idx
      let Y := genericYoneda E A
      have hs := (F.sigmaIso u1 (indexedReindex p1 Y)).hom_inv_id
      have hr := (F.reindexIso p1 Y).hom_inv_id
      have hpf : E.comp (q100 P G.copsh) (q83 P G.copsh) = E.id _ := by
        apply E.pb_ext
        · dsimp only [q100, q83]
          apply E.pb_ext
          · exact (congrArg (fun m => E.comp m (E.pbFst A.dom G.copsh.proj))
                ((E.comp_assoc _ _ _).trans (congrArg (E.comp _) (E.pbLift_fst _ _ _)))).trans <|
              (E.comp_assoc _ _ _).trans <| (congrArg (E.comp _) (E.pbLift_fst _ _ _)).trans <|
              (E.comp_assoc _ _ _).symm.trans <|
              (congrArg (fun m => E.comp m (E.pbSnd P.s A.cod)) (E.pbLift_fst _ _ _)).trans <|
              (E.pbLift_snd _ _ _).trans <|
              (congrArg (fun m => E.comp m (E.pbFst A.dom G.copsh.proj)) (E.id_comp _).symm)
          · exact (congrArg (fun m => E.comp m (E.pbSnd A.dom G.copsh.proj))
                ((E.comp_assoc _ _ _).trans (congrArg (E.comp _) (E.pbLift_fst _ _ _)))).trans <|
              (E.comp_assoc _ _ _).trans <| (congrArg (E.comp _) (E.pbLift_snd _ _ _)).trans <|
              (E.pbLift_snd _ _ _).trans <|
              (congrArg (fun m => E.comp m (E.pbSnd A.dom G.copsh.proj)) (E.id_comp _).symm)
        · dsimp only [q100, q83]
          exact (E.comp_assoc _ _ _).trans <| (congrArg (E.comp _) (E.pbLift_snd _ _ _)).trans <|
            (E.comp_assoc _ _ _).symm.trans <|
            (congrArg (fun m => E.comp m (E.pbFst P.s A.cod)) (E.pbLift_fst _ _ _)).trans <|
            (E.pbLift_fst _ _ _).trans (E.id_comp _).symm
      dsimp only [q117, q101]
      rw [E.comp_assoc, E.comp_assoc, ← E.comp_assoc (q100 P G.copsh), hpf, E.id_comp,
        ← E.comp_assoc (F.reindexIso p1 Y).hom.toCopshHom.hom, hr, E.id_comp, hs]
    rw [← E.comp_assoc (q117 F G), ← E.comp_assoc (q117 F G), hinv, E.id_comp, E.id_comp] at h2
    exact h2
  let β_ex := hcoeqF.2 (q23 P I G) (q79 F G) hpi0_eq
  let β : IndexedCopshHom (F.obj I G) (q23 P I G) := Classical.choose β_ex
  have hβ_spec : IndexedCopshHom.comp (F.map (q26 G)) β = q79 F G :=
    (Classical.choose_spec β_ex).1
  have hαβ : E.comp α0 β.toCopshHom.hom = E.id (q44 P G.copsh) := by
    apply E.coeq_ext
    rw [E.comp_id, ← E.comp_assoc, hα0_pi, E.comp_assoc]
    have hβh := congrArg (fun m => m.toCopshHom.hom) hβ_spec
    dsimp only [IndexedCopshHom.comp] at hβh
    rw [hβh, q89, ← E.comp_assoc, q92 F G, E.id_comp]
  have hβα_eps : E.comp (F.map (q26 G)).toCopshHom.hom (E.comp β.toCopshHom.hom α0) =
      (F.map (q26 G)).toCopshHom.hom := by
    have hβh := congrArg (fun m => m.toCopshHom.hom) hβ_spec
    dsimp only [IndexedCopshHom.comp] at hβh
    rw [← E.comp_assoc, hβh, q89, E.comp_assoc, hα0_pi, ← E.comp_assoc, q149 F G, E.id_comp]
  let α : IndexedCopshHom (q23 P I G) (F.obj I G) :=
    { toCopshHom :=
        { hom := α0
          proj_comm := by
            apply E.coeq_ext
            rw [← E.comp_assoc, hα0_pi, E.comp_assoc, (F.map (q26 G)).toCopshHom.proj_comm]
            have h1 := (q79 F G).toCopshHom.proj_comm
            rw [q89, E.comp_assoc] at h1
            have h2 := congrArg (E.comp (q61 F G)) h1
            rw [← E.comp_assoc, q92 F G, E.id_comp] at h2
            exact h2.symm
          act_comm := by
            have hpb := q58 (q57 E (q7 P G.copsh) (q8 P G.copsh))
              (q2 P G.copsh) B.dom
            let liftPi : E.Hom (E.pb B.dom (E.comp (q1 P G.copsh) (q2 P G.copsh)))
                (E.pb B.dom (q2 P G.copsh)) :=
              E.pbLift (E.pbFst B.dom _) (E.comp (E.pbSnd B.dom _) (q1 P G.copsh))
                (by rw [E.pbComm, E.comp_assoc])
            have h2 := (F.map (q26 G)).toCopshHom.act_comm
            let liftE0 : E.Hom (E.pb B.dom (E.comp (q1 P G.copsh) (q2 P G.copsh)))
                (E.pb B.dom (F.obj I (bar0 G)).copsh.proj) :=
              E.pbLift (E.pbFst B.dom _) (E.comp (E.pbSnd B.dom _) (q61 F G))
                (by
                  have hp : E.comp (q61 F G) (F.obj I (bar0 G)).copsh.proj =
                      E.comp (q1 P G.copsh) (q2 P G.copsh) := by
                    have h := (q79 F G).toCopshHom.proj_comm
                    rw [q89, E.comp_assoc] at h
                    have hh := congrArg (E.comp (q61 F G)) h
                    rw [← E.comp_assoc, q92 F G, E.id_comp] at hh
                    exact hh.symm
                  rw [E.comp_assoc, hp, E.pbComm])
            have hE0_act : E.comp (q3 P G.copsh) (q61 F G) =
                E.comp liftE0 (F.obj I (bar0 G)).copsh.act := by
              let liftE0Inv : E.Hom (E.pb B.dom (F.obj I (bar0 G)).copsh.proj)
                  (E.pb B.dom (E.comp (q1 P G.copsh) (q2 P G.copsh))) :=
                E.pbLift (E.pbFst B.dom _) (E.comp (E.pbSnd B.dom _) (q76 F G))
                  (by
                    have hp : E.comp (q76 F G) (E.comp (q1 P G.copsh) (q2 P G.copsh)) =
                        (F.obj I (bar0 G)).copsh.proj := by
                      have h := (q79 F G).toCopshHom.proj_comm
                      rw [q89, E.comp_assoc] at h
                      exact h
                    rw [E.comp_assoc, hp, E.pbComm])
              have hinv_act : E.comp (F.obj I (bar0 G)).copsh.act (q76 F G) =
                  E.comp liftE0Inv (q3 P G.copsh) := by
                let Y := genericYoneda E A
                let FY := F.obj A.obj Y
                let g1 := (F.sigmaIso G.idx (indexedReindex G.copsh.proj Y)).hom
                let g2 := (F.reindexIso G.copsh.proj Y).hom
                let g12 := IndexedCopshHom.comp g1 (indexedSigmaMap G.idx g2)
                have hg12_act := g12.toCopshHom.act_comm
                have hsw_act : E.comp (indexedReindex G.copsh.proj FY).copsh.act (q9 G.copsh.proj P.s) =
                    E.comp (E.pbLift (E.pbFst B.dom _) (E.comp (E.pbSnd B.dom _) (q9 G.copsh.proj P.s))
                      (by rw [E.comp_assoc, q20, ← E.comp_assoc (q9 _ _), q27, E.pbComm]))
                      (q3 P G.copsh) := by
                  apply E.pb_ext
                  · refine ((E.comp_assoc _ _ _).trans <| (congrArg (E.comp _) (q27 _ _)).trans <|
                      (E.pbLift_snd _ _ _)).trans <|
                      ((congrArg (fun m => E.comp m FY.copsh.act) ?_).trans <|
                      (E.comp_assoc _ _ _).trans <|
                      (congrArg (E.comp _) (q40 P G.copsh).symm).trans <|
                      (E.comp_assoc _ _ _).symm)
                    apply E.pb_ext
                    · exact (E.pbLift_fst _ _ _).trans <|
                        ((E.comp_assoc _ _ _).trans <|
                        (congrArg (E.comp _) (E.pbLift_fst _ _ _)).trans <|
                        E.pbLift_fst _ _ _).symm
                    · exact (E.pbLift_snd _ _ _).trans <|
                        ((E.comp_assoc _ _ _).trans <|
                        (congrArg (E.comp _) (E.pbLift_snd _ _ _)).trans <|
                        (E.comp_assoc _ _ _).symm.trans <|
                        (congrArg (fun m => E.comp m (E.pbFst P.s G.copsh.proj)) (E.pbLift_snd _ _ _)).trans <|
                        (E.comp_assoc _ _ _).trans <|
                        (congrArg (E.comp _) (q27 _ _))).symm
                  · rw [E.comp_assoc, q31, E.comp_assoc, q42]
                    dsimp only [indexedReindex]
                    rw [E.pbLift_fst, ← E.comp_assoc, E.pbLift_snd, E.comp_assoc, q31]
                have hcomb : E.comp (E.pbLift (E.pbFst B.dom (F.obj I (bar0 G)).copsh.proj)
                    (E.comp (E.pbSnd B.dom (F.obj I (bar0 G)).copsh.proj) g12.toCopshHom.hom)
                    (by rw [E.comp_assoc, g12.toCopshHom.proj_comm, E.pbComm]))
                    (E.pbLift (E.pbFst B.dom _) (E.comp (E.pbSnd B.dom _) (q9 G.copsh.proj P.s))
                      (by rw [E.comp_assoc, q20, ← E.comp_assoc (q9 _ _), q27, E.pbComm])) = liftE0Inv := by
                  apply E.pb_ext
                  · simp only [liftE0Inv, E.comp_assoc, E.pbLift_fst]
                  · dsimp only [liftE0Inv, q76, g12, g1, g2, IndexedCopshHom.comp, indexedSigmaMap]
                    exact (E.comp_assoc _ _ _).trans <|
                      (congrArg (E.comp _) (E.pbLift_snd _ _ _)).trans <|
                      (E.comp_assoc _ _ _).symm.trans <|
                      (congrArg (fun m => E.comp m (q9 G.copsh.proj P.s)) (E.pbLift_snd _ _ _)).trans <|
                      (E.comp_assoc _ _ _).trans <|
                      (congrArg (E.comp _) (E.comp_assoc _ _ _)).trans <|
                      (E.pbLift_snd _ _ _).symm
                calc
                  E.comp (F.obj I (bar0 G)).copsh.act (q76 F G)
                    = E.comp (E.comp (F.obj I (bar0 G)).copsh.act g12.toCopshHom.hom) (q9 G.copsh.proj P.s) := by
                        dsimp only [q76, g12, g1, g2, IndexedCopshHom.comp, indexedSigmaMap]
                        simp only [E.comp_assoc]; rfl
                  _ = E.comp (E.pbLift _ _ _)
                        (E.comp (indexedReindex G.copsh.proj FY).copsh.act (q9 G.copsh.proj P.s)) := by
                        rw [hg12_act, E.comp_assoc]
                  _ = E.comp liftE0Inv (q3 P G.copsh) := by
                        rw [hsw_act, ← E.comp_assoc, hcomb]
              have hll : E.comp liftE0 liftE0Inv = E.id _ := by
                apply E.pb_ext
                · simp only [liftE0, liftE0Inv, E.comp_assoc, E.pbLift_fst, E.id_comp]
                · simp only [liftE0, liftE0Inv, E.comp_assoc, E.pbLift_snd, E.id_comp]
                  rw [← E.comp_assoc (E.pbLift _ _ _), E.pbLift_snd, E.comp_assoc, q92 F G, E.comp_id]
              have h5 := congrArg (fun m => E.comp liftE0 (E.comp m (q61 F G))) hinv_act
              rw [E.comp_assoc liftE0Inv, ← E.comp_assoc liftE0 liftE0Inv, hll, E.id_comp,
                E.comp_assoc (F.obj I (bar0 G)).copsh.act, q149 F G, E.comp_id] at h5
              exact h5.symm
            have hcomp_lift : E.comp liftPi
                (E.pbLift (E.pbFst B.dom (q2 P G.copsh))
                  (E.comp (E.pbSnd B.dom (q2 P G.copsh)) α0)
                  (by
                    have hp : E.comp α0 (F.obj I G).copsh.proj = q2 P G.copsh := by
                      apply E.coeq_ext
                      rw [← E.comp_assoc, hα0_pi, E.comp_assoc, (F.map (q26 G)).toCopshHom.proj_comm]
                      have h := (q79 F G).toCopshHom.proj_comm
                      rw [q89, E.comp_assoc] at h
                      have hh := congrArg (E.comp (q61 F G)) h
                      rw [← E.comp_assoc, q92 F G, E.id_comp] at hh
                      exact hh.symm
                    rw [E.comp_assoc, hp, E.pbComm])) =
                E.comp liftE0
                  (E.pbLift (E.pbFst B.dom (F.obj I (bar0 G)).copsh.proj)
                    (E.comp (E.pbSnd B.dom (F.obj I (bar0 G)).copsh.proj) (F.map (q26 G)).toCopshHom.hom)
                    (by rw [E.comp_assoc, (F.map (q26 G)).toCopshHom.proj_comm, E.pbComm])) := by
              apply E.pb_ext
              · simp only [liftPi, liftE0, E.comp_assoc, E.pbLift_fst]
              · simp only [liftPi, liftE0, E.comp_assoc, E.pbLift_snd]
                rw [← E.comp_assoc (E.pbLift _ _ _), E.pbLift_snd,
                  ← E.comp_assoc (E.pbLift _ _ _), E.pbLift_snd,
                  E.comp_assoc, E.comp_assoc, hα0_pi]
            apply q60 hpb
            calc
              E.comp liftPi (E.comp (q16 P G.copsh) α0)
                = E.comp (E.comp liftPi (q16 P G.copsh)) α0 := (E.comp_assoc _ _ _).symm
              _ = E.comp (E.comp (q3 P G.copsh) (q1 P G.copsh)) α0 := by
                    rw [q47]
              _ = E.comp (q3 P G.copsh) (E.comp (q61 F G) (F.map (q26 G)).toCopshHom.hom) := by
                    rw [E.comp_assoc, hα0_pi]
              _ = E.comp liftE0 (E.comp (F.obj I (bar0 G)).copsh.act (F.map (q26 G)).toCopshHom.hom) := by
                    rw [← E.comp_assoc, hE0_act, E.comp_assoc]
              _ = E.comp liftE0 (E.comp (E.pbLift _ _ _) (F.obj I G).copsh.act) := by rw [h2]
              _ = E.comp liftPi (E.comp (E.pbLift _ _ _) (F.obj I G).copsh.act) := by
                    rw [← E.comp_assoc, ← hcomp_lift, E.comp_assoc] }
      idx_comm := by
        apply E.coeq_ext
        rw [← E.comp_assoc, hα0_pi, E.comp_assoc, (F.map (q26 G)).idx_comm]
        have h1 := (q79 F G).idx_comm
        rw [q89, E.comp_assoc] at h1
        have h2 := congrArg (E.comp (q61 F G)) h1
        rw [← E.comp_assoc, q92 F G, E.id_comp] at h2
        exact h2.symm }
  have hβα : E.comp β.toCopshHom.hom α.toCopshHom.hom = E.id (F.obj I G).copsh.val := by
    have hcomp_eq : IndexedCopshHom.comp (F.map (q26 G)) (IndexedCopshHom.comp β α) =
        F.map (q26 G) := by
      apply q14
      exact hβα_eps
    have hid_eq : IndexedCopshHom.comp (F.map (q26 G)) (IndexedCopshHom.id (F.obj I G)) =
        F.map (q26 G) := by
      apply q14; exact E.comp_id _
    have huniq := (hcoeqF.2 (F.obj I G) (F.map (q26 G)) hcoeqF.1).choose_spec.2
    have h1 := huniq (IndexedCopshHom.comp β α) hcomp_eq
    have h2 := huniq (IndexedCopshHom.id (F.obj I G)) hid_eq
    exact congrArg (fun m => m.toCopshHom.hom) (h1.trans h2.symm)
  exact
    { hom := α
      inv := β
      hom_inv_id := hαβ
      inv_hom_id := hβα }

private lemma q66 {E : BaseCat.{u}} {A B : InternalCat E}
    (F : IndexedCoCont E A B) {I : E.Obj} (G : IndexedCopsh E A I) :
    E.comp (q1 (q11 F) G.copsh) (q45 F G).hom.toCopshHom.hom =
    E.comp (q61 F G) (F.map (q26 G)).toCopshHom.hom :=
  E.coeqPi_desc _ _

private def q64 {E : BaseCat.{u}} {A : InternalCat E} {X₁ X₂ : E.Obj}
    (g : E.Hom X₁ X₂) {p₁ : E.Hom X₁ A.obj} {p₂ : E.Hom X₂ A.obj}
    (hp : E.comp g p₂ = p₁) :
    IndexedCopshHom (indexedSigma g (indexedReindex p₁ (genericYoneda E A)))
      (indexedReindex p₂ (genericYoneda E A)) :=
  let Y := genericYoneda E A
  { toCopshHom :=
      { hom := E.pbLift (E.comp (E.pbFst p₁ Y.idx) g) (E.pbSnd p₁ Y.idx)
          (by rw [E.comp_assoc, hp, E.pbComm])
        proj_comm := by
          show E.comp (E.pbLift _ _ _) (E.comp (E.pbSnd p₂ Y.idx) Y.copsh.proj) =
            E.comp (E.pbSnd p₁ Y.idx) Y.copsh.proj
          rw [← E.comp_assoc, E.pbLift_snd]
        act_comm := by
          apply E.pb_ext
          · exact (E.comp_assoc _ _ _).trans <| (congrArg (E.comp _) (E.pbLift_fst _ _ _)).trans <|
              (E.comp_assoc _ _ _).symm.trans <|
              (congrArg (fun m => E.comp m g) (E.pbLift_fst _ _ _)).trans <|
              (E.comp_assoc _ _ _).trans <|
              (congrArg (E.comp _) (E.pbLift_fst _ _ _).symm).trans <|
              (E.comp_assoc _ _ _).symm.trans <|
              (congrArg (fun m => E.comp m (E.pbFst p₂ Y.idx)) (E.pbLift_snd _ _ _).symm).trans <|
              (E.comp_assoc _ _ _).trans <|
              (congrArg (E.comp _) (E.pbLift_fst _ _ _).symm).trans <|
              (E.comp_assoc _ _ _).symm
          · exact (E.comp_assoc _ _ _).trans <| (congrArg (E.comp _) (E.pbLift_snd _ _ _)).trans <|
              (E.pbLift_snd _ _ _).trans <|
              (congrArg (fun m => E.comp m Y.copsh.act) (by
                apply E.pb_ext
                · exact (E.pbLift_fst _ _ _).trans <| (E.pbLift_fst _ _ _).symm.trans <|
                    (congrArg (E.comp _) (E.pbLift_fst _ _ _).symm).trans (E.comp_assoc _ _ _).symm
                · exact (E.pbLift_snd _ _ _).trans <| (congrArg (E.comp _) (E.pbLift_snd _ _ _).symm).trans <|
                    (E.comp_assoc _ _ _).symm.trans <|
                    (congrArg (fun m => E.comp m _) (E.pbLift_snd _ _ _).symm).trans <|
                    (E.comp_assoc _ _ _).trans <|
                    (congrArg (E.comp _) (E.pbLift_snd _ _ _).symm).trans (E.comp_assoc _ _ _).symm)).trans <|
              (E.comp_assoc _ _ _).trans <|
              (congrArg (E.comp _) (E.pbLift_snd _ _ _).symm).trans (E.comp_assoc _ _ _).symm }
    idx_comm := E.pbLift_fst _ _ _ }

private lemma q107 {E : BaseCat.{u}} {A B : InternalCat E}
    (F : IndexedCoCont E A B) {X₁ X₂ : E.Obj}
    (g : E.Hom X₁ X₂) {p₁ : E.Hom X₁ A.obj} {p₂ : E.Hom X₂ A.obj}
    (hp : E.comp g p₂ = p₁) :
    E.comp (E.comp (F.sigmaIso g (indexedReindex p₁ (genericYoneda E A))).inv.toCopshHom.hom
      (F.map (q64 g hp)).toCopshHom.hom)
      (F.reindexIso p₂ (genericYoneda E A)).hom.toCopshHom.hom =
    E.comp (F.reindexIso p₁ (genericYoneda E A)).hom.toCopshHom.hom
      (E.pbLift (E.comp (E.pbFst p₁ (F.obj A.obj (genericYoneda E A)).idx) g)
        (E.pbSnd p₁ (F.obj A.obj (genericYoneda E A)).idx)
        (by rw [E.comp_assoc, hp, E.pbComm])) := by
  let Y := genericYoneda E A
  let FY := F.obj A.obj Y
  apply E.pb_ext
  · have h1 := (F.reindexIso p₂ Y).hom.idx_comm
    have h2 := (F.map (q64 g hp)).idx_comm
    have h3 := (F.sigmaIso g (indexedReindex p₁ Y)).inv.idx_comm
    have h4 := (F.reindexIso p₁ Y).hom.idx_comm
    exact (E.comp_assoc _ _ _).trans <| (congrArg (E.comp _) h1).trans <|
      (E.comp_assoc _ _ _).trans <| (congrArg (E.comp _) h2).trans <|
      h3.trans <| (congrArg (fun m => E.comp m g) h4.symm).trans <|
      (E.comp_assoc _ _ _).trans <| (congrArg (E.comp _) (E.pbLift_fst _ _ _).symm).trans <|
      (E.comp_assoc _ _ _).symm
  · have hunit := q71 F g (q64 g hp)
    have hcomp : E.comp (E.comp (F.map (q5 g p₂ Y)).toCopshHom.hom
        (F.reindexIso (E.comp g p₂) Y).hom.toCopshHom.hom) (E.pbSnd (E.comp g p₂) FY.idx) =
        E.comp (E.comp (F.reindexIso g (indexedReindex p₂ Y)).hom.toCopshHom.hom
          (indexedReindexMap g (F.reindexIso p₂ Y).hom).toCopshHom.hom)
          (E.comp (E.pbSnd g (indexedReindex p₂ FY).idx) (E.pbSnd p₂ FY.idx)) :=
      F.reindexIso_comp g p₂ Y
    have hmor :
        IndexedCopshHom.comp
          (IndexedCopshHom.comp (q19 g (indexedReindex p₁ Y))
            (indexedReindexMap g (q64 g hp)))
          (q5 g p₂ Y) =
        q24 hp.symm Y := by
      apply q14
      rw [q59]
      apply E.pb_ext
      · exact (E.comp_assoc _ _ _).trans <| (congrArg (E.comp _) (E.pbLift_fst _ _ _)).trans <|
          (E.comp_assoc _ _ _).trans <| (congrArg (E.comp _) (E.pbLift_fst _ _ _)).trans <|
          (E.pbLift_fst _ _ _).trans (E.pbLift_fst _ _ _).symm
      · exact (E.comp_assoc _ _ _).trans <| (congrArg (E.comp _) (E.pbLift_snd _ _ _)).trans <|
          (E.comp_assoc _ _ _).symm.trans <|
          (congrArg (fun m => E.comp m _) (E.comp_assoc _ _ _)).trans <|
          (congrArg (fun m => E.comp m _) (congrArg (E.comp _) (E.pbLift_snd _ _ _))).trans <|
          (congrArg (fun m => E.comp m _) (E.comp_assoc _ _ _).symm).trans <|
          (congrArg (fun m => E.comp m _) (congrArg (fun m => E.comp m _) (E.pbLift_snd _ _ _))).trans <|
          (congrArg (fun m => E.comp m _) (E.id_comp _)).trans <|
          (E.pbLift_snd _ _ _).trans (E.pbLift_snd _ _ _).symm
    calc
      E.comp (E.comp (E.comp (F.sigmaIso g (indexedReindex p₁ Y)).inv.toCopshHom.hom
          (F.map (q64 g hp)).toCopshHom.hom) (F.reindexIso p₂ Y).hom.toCopshHom.hom)
          (E.pbSnd p₂ FY.idx)
        = E.comp (F.map (IndexedCopshHom.comp (q19 g (indexedReindex p₁ Y))
            (indexedReindexMap g (q64 g hp)))).toCopshHom.hom
            (E.comp (F.reindexIso g (indexedReindex p₂ Y)).hom.toCopshHom.hom
              (E.comp (E.pbSnd g (F.obj X₂ (indexedReindex p₂ Y)).idx)
                (E.comp (F.reindexIso p₂ Y).hom.toCopshHom.hom (E.pbSnd p₂ FY.idx)))) := by
            rw [hunit]; simp only [E.comp_assoc]; rfl
      _ = E.comp (F.map (IndexedCopshHom.comp (q19 g (indexedReindex p₁ Y))
            (indexedReindexMap g (q64 g hp)))).toCopshHom.hom
            (E.comp (E.comp (F.reindexIso g (indexedReindex p₂ Y)).hom.toCopshHom.hom
              (indexedReindexMap g (F.reindexIso p₂ Y).hom).toCopshHom.hom)
              (E.comp (E.pbSnd g (indexedReindex p₂ FY).idx) (E.pbSnd p₂ FY.idx))) := by
            congr 1; rw [E.comp_assoc]; congr 1
            rw [← E.comp_assoc (E.pbSnd g _), ← E.comp_assoc (indexedReindexMap g _).toCopshHom.hom]
            congr 1; dsimp only [indexedReindexMap]; exact (E.pbLift_snd _ _ _).symm
      _ = E.comp (F.map (IndexedCopshHom.comp (q19 g (indexedReindex p₁ Y))
            (indexedReindexMap g (q64 g hp)))).toCopshHom.hom
            (E.comp (E.comp (F.map (q5 g p₂ Y)).toCopshHom.hom
              (F.reindexIso (E.comp g p₂) Y).hom.toCopshHom.hom) (E.pbSnd (E.comp g p₂) FY.idx)) := by
            rw [← hcomp]
      _ = E.comp (E.comp (F.map (q24 hp.symm Y)).toCopshHom.hom
            (F.reindexIso (E.comp g p₂) Y).hom.toCopshHom.hom) (E.pbSnd (E.comp g p₂) FY.idx) := by
            rw [← hmor, F.map_comp
              (IndexedCopshHom.comp (q19 g (indexedReindex p₁ Y))
                (indexedReindexMap g (q64 g hp)))
              (q5 g p₂ Y)]
            dsimp only [IndexedCopshHom.comp]; simp only [E.comp_assoc]
      _ = E.comp (F.reindexIso p₁ Y).hom.toCopshHom.hom (E.pbSnd p₁ FY.idx) :=
            q75 F hp.symm Y
      _ = E.comp (E.comp (F.reindexIso p₁ Y).hom.toCopshHom.hom (E.pbLift _ _ _)) (E.pbSnd p₂ FY.idx) := by
            rw [E.comp_assoc, E.pbLift_snd]

private noncomputable def q152 {E : BaseCat.{u}} {A B : InternalCat E}
    (F : IndexedCoCont E A B) :
    IndexedNatIso (q21 (q11 F)) F := by
  let P := q11 F
  let Y := genericYoneda E A
  let FY := F.obj A.obj Y
  let α := fun (I : E.Obj) (G : IndexedCopsh E A I) => (q45 F G).hom
  let β := fun (I : E.Obj) (G : IndexedCopsh E A I) => (q45 F G).inv
  have hαβ : ∀ (I : E.Obj) (G : IndexedCopsh E A I),
      IndexedCopshHom.comp (α I G) (β I G) = IndexedCopshHom.id ((q21 P).obj I G) := by
    intro I G; apply q14; exact (q45 F G).hom_inv_id
  have hβα : ∀ (I : E.Obj) (G : IndexedCopsh E A I),
      IndexedCopshHom.comp (β I G) (α I G) = IndexedCopshHom.id (F.obj I G) := by
    intro I G; apply q14; exact (q45 F G).inv_hom_id
  have hnat_hom : ∀ {I : E.Obj} {G H : IndexedCopsh E A I} (φ : IndexedCopshHom G H),
      IndexedCopshHom.comp ((q21 P).map φ) (α I H) =
      IndexedCopshHom.comp (α I G) (F.map φ) := by
    intro I G H φ
    apply q14
    apply E.coeq_ext
    dsimp only [IndexedCopshHom.comp, q21, q49, α, P]
    have hpiH := q66 F H
    have hpiG := q66 F G
    have hmapPi := q34 (q11 F) φ.toCopshHom
    dsimp only [q1] at hpiH hpiG hmapPi
    rw [← E.comp_assoc, hmapPi, E.comp_assoc, hpiH, ← E.comp_assoc (E.coeqPi _ _), hpiG, E.comp_assoc]
    let step := q64 φ.toCopshHom.hom φ.toCopshHom.proj_comm
    let bar0Map : IndexedCopshHom (bar0 G) (bar0 H) :=
      IndexedCopshHom.comp (q104 φ.idx_comm.symm (indexedReindex G.copsh.proj Y))
        (IndexedCopshHom.comp (q43 φ.toCopshHom.hom H.idx (indexedReindex G.copsh.proj Y))
          (indexedSigmaMap H.idx step))
    have hbar0_eps : IndexedCopshHom.comp bar0Map (q26 H) = IndexedCopshHom.comp (q26 G) φ := by
      apply q14
      have hmap : bar0Map.toCopshHom.hom = step.toCopshHom.hom := by
        dsimp only [bar0Map, IndexedCopshHom.comp, q43, indexedSigmaMap, IndexedCopshHom.id]
        rw [q133, E.id_comp, E.id_comp]
      have hsw : E.comp step.toCopshHom.hom (q9 H.copsh.proj Y.idx) =
          E.comp (q9 G.copsh.proj Y.idx)
            (E.pbLift (E.pbFst A.dom G.copsh.proj) (E.comp (E.pbSnd A.dom G.copsh.proj) φ.toCopshHom.hom)
              (by dsimp only [Y, genericYoneda]; rw [E.comp_assoc, φ.toCopshHom.proj_comm, E.pbComm])) := by
        apply E.pb_ext
        · exact (E.comp_assoc _ _ _).trans <| (congrArg (E.comp _) (q27 _ _)).trans <|
            (E.pbLift_snd _ _ _).trans <| (q27 _ _).symm.trans <|
            (congrArg (E.comp _) (E.pbLift_fst _ _ _).symm).trans (E.comp_assoc _ _ _).symm
        · exact (E.comp_assoc _ _ _).trans <| (congrArg (E.comp _) (q31 _ _)).trans <|
            (E.pbLift_fst _ _ _).trans <|
            (congrArg (fun m => E.comp m φ.toCopshHom.hom) (q31 _ _).symm).trans <|
            (E.comp_assoc _ _ _).trans <|
            (congrArg (E.comp _) (E.pbLift_snd _ _ _).symm).trans (E.comp_assoc _ _ _).symm
      exact (congrArg (fun m => E.comp m (q26 H).toCopshHom.hom) hmap).trans <|
        (E.comp_assoc _ _ _).symm.trans <|
        (congrArg (fun m => E.comp m H.copsh.act) hsw).trans <|
        (E.comp_assoc _ _ _).trans <|
        (congrArg (E.comp (q9 G.copsh.proj Y.idx)) φ.toCopshHom.act_comm.symm).trans <|
        (E.comp_assoc _ _ _).symm
    have hsnat : E.comp (F.sigmaIso H.idx (indexedSigma φ.toCopshHom.hom (indexedReindex G.copsh.proj Y))).inv.toCopshHom.hom
        (F.map (indexedSigmaMap H.idx step)).toCopshHom.hom =
        E.comp (F.map step).toCopshHom.hom (F.sigmaIso H.idx (indexedReindex H.copsh.proj Y)).inv.toCopshHom.hom := by
      have h := congrArg (fun m => m.toCopshHom.hom) (F.sigmaIso_nat H.idx step)
      dsimp only [IndexedCopshHom.comp] at h
      have hi1 := (F.sigmaIso H.idx (indexedSigma φ.toCopshHom.hom (indexedReindex G.copsh.proj Y))).inv_hom_id
      have hi2 := (F.sigmaIso H.idx (indexedReindex H.copsh.proj Y)).hom_inv_id
      calc
        E.comp (F.sigmaIso H.idx _).inv.toCopshHom.hom (F.map (indexedSigmaMap H.idx step)).toCopshHom.hom
          = E.comp (F.sigmaIso H.idx _).inv.toCopshHom.hom
              (E.comp (F.map (indexedSigmaMap H.idx step)).toCopshHom.hom
                (E.comp (F.sigmaIso H.idx _).hom.toCopshHom.hom (F.sigmaIso H.idx _).inv.toCopshHom.hom)) := by
              rw [hi2, E.comp_id]
        _ = E.comp (F.sigmaIso H.idx _).inv.toCopshHom.hom
              (E.comp (E.comp (F.sigmaIso H.idx _).hom.toCopshHom.hom (F.map step).toCopshHom.hom)
                (F.sigmaIso H.idx _).inv.toCopshHom.hom) := by
              rw [← E.comp_assoc (F.map (indexedSigmaMap H.idx step)).toCopshHom.hom, h]; rfl
        _ = E.comp (F.map step).toCopshHom.hom (F.sigmaIso H.idx _).inv.toCopshHom.hom := by
              rw [← E.comp_assoc, ← E.comp_assoc, hi1, E.id_comp]
    have hbarE0 : E.comp (q6 P φ.toCopshHom) (q61 F H) =
        E.comp (q61 F G) (F.map bar0Map).toCopshHom.hom := by
      have hre := q107 F φ.toCopshHom.hom φ.toCopshHom.proj_comm
      have hr1 := (F.reindexIso G.copsh.proj Y).inv_hom_id
      have hr2 := (F.reindexIso H.copsh.proj Y).hom_inv_id
      have hre_c : E.comp (F.reindexIso G.copsh.proj Y).inv.toCopshHom.hom
          (E.comp (F.sigmaIso φ.toCopshHom.hom (indexedReindex G.copsh.proj Y)).inv.toCopshHom.hom
            (F.map step).toCopshHom.hom) =
          E.comp (E.pbLift (E.comp (E.pbFst G.copsh.proj FY.idx) φ.toCopshHom.hom)
            (E.pbSnd G.copsh.proj FY.idx) (by rw [E.comp_assoc, φ.toCopshHom.proj_comm, E.pbComm]))
            (F.reindexIso H.copsh.proj Y).inv.toCopshHom.hom := by
        calc
          E.comp (F.reindexIso G.copsh.proj Y).inv.toCopshHom.hom
              (E.comp (F.sigmaIso φ.toCopshHom.hom (indexedReindex G.copsh.proj Y)).inv.toCopshHom.hom
                (F.map step).toCopshHom.hom)
            = E.comp (F.reindexIso G.copsh.proj Y).inv.toCopshHom.hom
                (E.comp (E.comp (F.sigmaIso φ.toCopshHom.hom (indexedReindex G.copsh.proj Y)).inv.toCopshHom.hom
                  (F.map step).toCopshHom.hom)
                  (E.comp (F.reindexIso H.copsh.proj Y).hom.toCopshHom.hom
                    (F.reindexIso H.copsh.proj Y).inv.toCopshHom.hom)) := by rw [hr2, E.comp_id]
          _ = E.comp (F.reindexIso G.copsh.proj Y).inv.toCopshHom.hom
                (E.comp (E.comp (F.reindexIso G.copsh.proj Y).hom.toCopshHom.hom (E.pbLift _ _ _))
                  (F.reindexIso H.copsh.proj Y).inv.toCopshHom.hom) := by
                rw [← E.comp_assoc (E.comp (F.sigmaIso _ _).inv.toCopshHom.hom _), hre]
          _ = E.comp (E.pbLift _ _ _) (F.reindexIso H.copsh.proj Y).inv.toCopshHom.hom := by
                rw [← E.comp_assoc, ← E.comp_assoc, hr1, E.id_comp]
      have hsw_pf : E.comp (q6 P φ.toCopshHom) (q9 P.s H.copsh.proj) =
          E.comp (q9 P.s G.copsh.proj)
            (E.pbLift (E.comp (E.pbFst G.copsh.proj FY.idx) φ.toCopshHom.hom)
              (E.pbSnd G.copsh.proj FY.idx) (by rw [E.comp_assoc, φ.toCopshHom.proj_comm, E.pbComm])) := by
        apply E.pb_ext
        · exact (E.comp_assoc _ _ _).trans <| (congrArg (E.comp _) (q27 _ _)).trans <|
            (E.pbLift_snd _ _ _).trans <|
            (congrArg (fun m => E.comp m φ.toCopshHom.hom) (q27 _ _).symm).trans <|
            (E.comp_assoc _ _ _).trans <|
            (congrArg (E.comp _) (E.pbLift_fst _ _ _).symm).trans (E.comp_assoc _ _ _).symm
        · exact (E.comp_assoc _ _ _).trans <| (congrArg (E.comp _) (q31 _ _)).trans <|
            (E.pbLift_fst _ _ _).trans <| (q31 _ _).symm.trans <|
            (congrArg (E.comp _) (E.pbLift_snd _ _ _).symm).trans (E.comp_assoc _ _ _).symm
      dsimp only [q61, bar0Map]
      rw [F.map_comp, F.map_comp]
      dsimp only [IndexedCopshHom.comp]
      rw [E.comp_assoc (q9 P.s G.copsh.proj), E.comp_assoc (F.reindexIso G.copsh.proj Y).inv.toCopshHom.hom,
        ← E.comp_assoc (F.sigmaIso G.idx _).inv.toCopshHom.hom,
        q125 F φ.idx_comm.symm (indexedReindex G.copsh.proj Y),
        ← E.comp_assoc (F.sigmaIso (E.comp φ.toCopshHom.hom H.idx) _).inv.toCopshHom.hom,
        ← q70 F φ.toCopshHom.hom H.idx (indexedReindex G.copsh.proj Y),
        E.comp_assoc (F.sigmaIso φ.toCopshHom.hom _).inv.toCopshHom.hom, hsnat,
        ← E.comp_assoc (F.sigmaIso φ.toCopshHom.hom _).inv.toCopshHom.hom,
        ← E.comp_assoc (F.reindexIso G.copsh.proj Y).inv.toCopshHom.hom, hre_c,
        ← E.comp_assoc (q9 P.s G.copsh.proj), ← E.comp_assoc (q9 P.s G.copsh.proj), ← hsw_pf]
      simp only [E.comp_assoc]; rfl
    calc
      E.comp (q6 P φ.toCopshHom) (E.comp (q61 F H) (F.map (q26 H)).toCopshHom.hom)
        = E.comp (q61 F G) (E.comp (F.map bar0Map).toCopshHom.hom (F.map (q26 H)).toCopshHom.hom) := by
            rw [← E.comp_assoc, hbarE0, E.comp_assoc]
      _ = E.comp (q61 F G) (E.comp (F.map (q26 G)).toCopshHom.hom (F.map φ).toCopshHom.hom) := by
            have hc := congrArg (fun m => m.toCopshHom.hom)
              ((F.map_comp bar0Map (q26 H)).symm.trans
                ((congrArg F.map hbar0_eps).trans (F.map_comp (q26 G) φ)))
            exact congrArg (E.comp (q61 F G)) hc
  have hre_hom : ∀ {I J : E.Obj} (u : E.Hom I J) (G : IndexedCopsh E A J),
      IndexedCopshHom.comp (α I (indexedReindex u G)) (F.reindexIso u G).hom =
      IndexedCopshHom.comp ((q21 P).reindexIso u G).hom (indexedReindexMap u (α J G)) := by
    intro I J u G
    apply q14
    apply E.pb_ext
    · have h1 := (IndexedCopshHom.comp (α I (indexedReindex u G)) (F.reindexIso u G).hom).idx_comm
      have h2 := (IndexedCopshHom.comp ((q21 P).reindexIso u G).hom (indexedReindexMap u (α J G))).idx_comm
      exact h1.trans h2.symm
    · apply E.coeq_ext
      dsimp only [IndexedCopshHom.comp, q21, α, indexedReindexMap, P]
      have hpi1 := q66 F (indexedReindex u G)
      have hrePi := q30 (q11 F) u G
      dsimp only [q1] at hpi1 hrePi
      rw [← E.comp_assoc, ← E.comp_assoc, hpi1,
        E.comp_assoc (q10 (q11 F) u G), E.pbLift_snd,
        ← E.comp_assoc (E.coeqPi _ _), hrePi,
        q12, ← E.comp_assoc, E.pbLift_snd, E.comp_assoc (E.pbLift _ _ _), q66 F G]
      let uG := indexedReindex u G
      let step : IndexedCopshHom (indexedSigma (E.pbSnd u G.idx) (indexedReindex uG.copsh.proj Y))
          (indexedReindex G.copsh.proj Y) :=
        q64 (E.pbSnd u G.idx) (rfl : E.comp (E.pbSnd u G.idx) G.copsh.proj = uG.copsh.proj)
      have hpb_bar : E.comp (F.sigmaIso uG.idx (indexedReindex uG.copsh.proj Y)).inv.toCopshHom.hom
          (E.comp (F.map (q26 uG)).toCopshHom.hom
            (E.comp (F.reindexIso u G).hom.toCopshHom.hom (E.pbSnd u (F.obj J G).idx))) =
          E.comp (F.sigmaIso (E.pbSnd u G.idx) (indexedReindex uG.copsh.proj Y)).inv.toCopshHom.hom
            (E.comp (F.map step).toCopshHom.hom
              (E.comp (F.sigmaIso G.idx (indexedReindex G.copsh.proj Y)).inv.toCopshHom.hom
                (F.map (q26 G)).toCopshHom.hom)) := by
        let trans1 : IndexedCopshHom (indexedReindex uG.copsh.proj Y) (indexedReindex uG.idx uG) :=
          IndexedCopshHom.comp (q19 uG.idx (indexedReindex uG.copsh.proj Y))
            (indexedReindexMap uG.idx (q26 uG))
        let trans2 : IndexedCopshHom (indexedReindex uG.copsh.proj Y) (indexedReindex (E.comp (E.pbSnd u G.idx) G.idx) G) :=
          IndexedCopshHom.comp (q19 (E.comp (E.pbSnd u G.idx) G.idx) (indexedReindex uG.copsh.proj Y))
            (indexedReindexMap (E.comp (E.pbSnd u G.idx) G.idx)
              (IndexedCopshHom.comp (q43 (E.pbSnd u G.idx) G.idx (indexedReindex uG.copsh.proj Y))
                (IndexedCopshHom.comp (indexedSigmaMap G.idx step) (q26 G))))
        have hcompU : E.comp (E.comp (F.map (q5 uG.idx u G)).toCopshHom.hom
            (F.reindexIso (E.comp uG.idx u) G).hom.toCopshHom.hom) (E.pbSnd (E.comp uG.idx u) (F.obj J G).idx) =
            E.comp (E.comp (F.reindexIso uG.idx (indexedReindex u G)).hom.toCopshHom.hom
              (indexedReindexMap uG.idx (F.reindexIso u G).hom).toCopshHom.hom)
              (E.comp (E.pbSnd uG.idx (indexedReindex u (F.obj J G)).idx) (E.pbSnd u (F.obj J G).idx)) :=
          F.reindexIso_comp uG.idx u G
        have hLHS : E.comp (F.sigmaIso uG.idx (indexedReindex uG.copsh.proj Y)).inv.toCopshHom.hom
            (E.comp (F.map (q26 uG)).toCopshHom.hom
              (E.comp (F.reindexIso u G).hom.toCopshHom.hom (E.pbSnd u (F.obj J G).idx))) =
            E.comp (F.map (IndexedCopshHom.comp trans1 (q5 uG.idx u G))).toCopshHom.hom
              (E.comp (F.reindexIso (E.comp uG.idx u) G).hom.toCopshHom.hom
                (E.pbSnd (E.comp uG.idx u) (F.obj J G).idx)) := by
          calc
            E.comp (F.sigmaIso uG.idx (indexedReindex uG.copsh.proj Y)).inv.toCopshHom.hom
                (E.comp (F.map (q26 uG)).toCopshHom.hom
                  (E.comp (F.reindexIso u G).hom.toCopshHom.hom (E.pbSnd u (F.obj J G).idx)))
              = E.comp (F.map trans1).toCopshHom.hom
                  (E.comp (F.reindexIso uG.idx uG).hom.toCopshHom.hom
                    (E.comp (E.pbSnd uG.idx (F.obj I uG).idx)
                      (E.comp (F.reindexIso u G).hom.toCopshHom.hom (E.pbSnd u (F.obj J G).idx)))) := by
                  rw [← E.comp_assoc, q71 F uG.idx (q26 uG)]; simp only [E.comp_assoc]; rfl
            _ = E.comp (F.map trans1).toCopshHom.hom
                  (E.comp (E.comp (F.reindexIso uG.idx uG).hom.toCopshHom.hom
                    (indexedReindexMap uG.idx (F.reindexIso u G).hom).toCopshHom.hom)
                    (E.comp (E.pbSnd uG.idx (indexedReindex u (F.obj J G)).idx) (E.pbSnd u (F.obj J G).idx))) := by
                  congr 1; rw [E.comp_assoc]; congr 1
                  rw [← E.comp_assoc (E.pbSnd uG.idx _), ← E.comp_assoc (indexedReindexMap uG.idx _).toCopshHom.hom]
                  congr 1; dsimp only [indexedReindexMap]; exact (E.pbLift_snd _ _ _).symm
            _ = E.comp (F.map (IndexedCopshHom.comp trans1 (q5 uG.idx u G))).toCopshHom.hom
                  (E.comp (F.reindexIso (E.comp uG.idx u) G).hom.toCopshHom.hom
                    (E.pbSnd (E.comp uG.idx u) (F.obj J G).idx)) := by
                  rw [← hcompU, F.map_comp trans1 (q5 uG.idx u G)]
                  dsimp only [IndexedCopshHom.comp]; simp only [E.comp_assoc]
        have hsnat : E.comp (F.sigmaIso G.idx (indexedSigma (E.pbSnd u G.idx) (indexedReindex uG.copsh.proj Y))).inv.toCopshHom.hom
            (F.map (indexedSigmaMap G.idx step)).toCopshHom.hom =
            E.comp (F.map step).toCopshHom.hom (F.sigmaIso G.idx (indexedReindex G.copsh.proj Y)).inv.toCopshHom.hom := by
          have h := congrArg (fun m => m.toCopshHom.hom) (F.sigmaIso_nat G.idx step)
          dsimp only [IndexedCopshHom.comp] at h
          have hi1 := (F.sigmaIso G.idx (indexedSigma (E.pbSnd u G.idx) (indexedReindex uG.copsh.proj Y))).inv_hom_id
          have hi2 := (F.sigmaIso G.idx (indexedReindex G.copsh.proj Y)).hom_inv_id
          calc
            E.comp (F.sigmaIso G.idx _).inv.toCopshHom.hom (F.map (indexedSigmaMap G.idx step)).toCopshHom.hom
              = E.comp (F.sigmaIso G.idx _).inv.toCopshHom.hom
                  (E.comp (F.map (indexedSigmaMap G.idx step)).toCopshHom.hom
                    (E.comp (F.sigmaIso G.idx _).hom.toCopshHom.hom (F.sigmaIso G.idx _).inv.toCopshHom.hom)) := by
                  rw [hi2, E.comp_id]
            _ = E.comp (F.sigmaIso G.idx _).inv.toCopshHom.hom
                  (E.comp (E.comp (F.sigmaIso G.idx _).hom.toCopshHom.hom (F.map step).toCopshHom.hom)
                    (F.sigmaIso G.idx _).inv.toCopshHom.hom) := by
                  rw [← E.comp_assoc (F.map (indexedSigmaMap G.idx step)).toCopshHom.hom, h]; rfl
            _ = E.comp (F.map step).toCopshHom.hom (F.sigmaIso G.idx _).inv.toCopshHom.hom := by
                  rw [← E.comp_assoc, ← E.comp_assoc, hi1, E.id_comp]
        have hRHS : E.comp (F.sigmaIso (E.pbSnd u G.idx) (indexedReindex uG.copsh.proj Y)).inv.toCopshHom.hom
            (E.comp (F.map step).toCopshHom.hom
              (E.comp (F.sigmaIso G.idx (indexedReindex G.copsh.proj Y)).inv.toCopshHom.hom
                (F.map (q26 G)).toCopshHom.hom)) =
            E.comp (F.map trans2).toCopshHom.hom
              (E.comp (F.reindexIso (E.comp (E.pbSnd u G.idx) G.idx) G).hom.toCopshHom.hom
                (E.pbSnd (E.comp (E.pbSnd u G.idx) G.idx) (F.obj J G).idx)) := by
          have hfc1 : E.comp (F.map (q43 (E.pbSnd u G.idx) G.idx (indexedReindex uG.copsh.proj Y))).toCopshHom.hom
              (E.comp (F.map (indexedSigmaMap G.idx step)).toCopshHom.hom (F.map (q26 G)).toCopshHom.hom) =
              (F.map (IndexedCopshHom.comp (q43 (E.pbSnd u G.idx) G.idx (indexedReindex uG.copsh.proj Y))
                (IndexedCopshHom.comp (indexedSigmaMap G.idx step) (q26 G)))).toCopshHom.hom := by
            have h1 := congrArg (fun m => m.toCopshHom.hom) (F.map_comp (indexedSigmaMap G.idx step) (q26 G))
            have h2 := congrArg (fun m => m.toCopshHom.hom)
              (F.map_comp (q43 (E.pbSnd u G.idx) G.idx (indexedReindex uG.copsh.proj Y))
                (IndexedCopshHom.comp (indexedSigmaMap G.idx step) (q26 G)))
            exact (congrArg (E.comp _) h1.symm).trans h2.symm
          rw [← E.comp_assoc (F.map step).toCopshHom.hom, ← hsnat,
            ← E.comp_assoc (F.sigmaIso (E.pbSnd u G.idx) _).inv.toCopshHom.hom,
            ← E.comp_assoc (F.sigmaIso (E.pbSnd u G.idx) _).inv.toCopshHom.hom,
            q70 F (E.pbSnd u G.idx) G.idx (indexedReindex uG.copsh.proj Y),
            E.comp_assoc, E.comp_assoc, hfc1,
            q71 F (E.comp (E.pbSnd u G.idx) G.idx)]
        have hmor : IndexedCopshHom.comp (IndexedCopshHom.comp trans1 (q5 uG.idx u G))
            (q24 (E.pbComm u G.idx) G) = trans2 := by
          apply q14
          apply E.pb_ext
          · dsimp only [IndexedCopshHom.comp, trans1, trans2, q19, indexedReindexMap, q5]
            rw [E.comp_assoc, E.comp_assoc, E.comp_assoc, q59, E.pbLift_fst, E.pbLift_fst,
              E.pbLift_fst, E.pbLift_fst, E.comp_assoc, E.pbLift_fst, E.pbLift_fst]
          · dsimp only [IndexedCopshHom.comp, trans1, trans2, q19, indexedReindexMap, q5,
              q43, indexedSigmaMap, IndexedCopshHom.id, q26, step, q64]
            have hpb_snd_comp : ∀ {W X Y₀ Z T : E.Obj} {f : E.Hom X Z} {g : E.Hom Y₀ Z}
                (h₁ : E.Hom W X) (h₂ : E.Hom W Y₀) (w : E.comp h₁ f = E.comp h₂ g) (k : E.Hom Y₀ T),
                E.comp (E.pbLift h₁ h₂ w) (E.comp (E.pbSnd f g) k) = E.comp h₂ k :=
              fun h₁ h₂ w k => (E.comp_assoc _ _ _).symm.trans (congrArg (fun m => E.comp m k) (E.pbLift_snd h₁ h₂ w))
            dsimp only [uG, indexedReindex]
            simp only [E.comp_assoc, q59, E.pbLift_snd, hpb_snd_comp, E.id_comp]
            refine (E.comp_assoc _ _ _).trans <|
              (congrArg (E.comp (q9 _ _)) (E.pbLift_snd _ _ _)).trans <|
              (E.comp_assoc _ _ _).symm.trans <|
              (congrArg (fun m => E.comp m G.copsh.act) ?_).trans (E.comp_assoc _ _ _)
            apply E.pb_ext
            · exact (E.comp_assoc _ _ _).trans <| (congrArg (E.comp _) (E.pbLift_fst _ _ _)).trans <|
                (q27 _ _).trans <| (E.pbLift_snd _ _ _).symm.trans <|
                (congrArg (E.comp _) (q27 _ _).symm).trans (E.comp_assoc _ _ _).symm
            · exact (E.comp_assoc _ _ _).trans <| (congrArg (E.comp _) (E.pbLift_snd _ _ _)).trans <|
                (E.comp_assoc _ _ _).symm.trans <|
                (congrArg (fun m => E.comp m (E.pbSnd u G.idx)) (q31 _ _)).trans <|
                (E.pbLift_fst _ _ _).symm.trans <|
                (congrArg (E.comp _) (q31 _ _).symm).trans (E.comp_assoc _ _ _).symm
        rw [hLHS, hRHS, ← hmor, F.map_comp (IndexedCopshHom.comp trans1 (q5 uG.idx u G))
          (q24 (E.pbComm u G.idx) G)]
        dsimp only [IndexedCopshHom.comp]
        rw [E.comp_assoc, ← E.comp_assoc (F.map (q24 (E.pbComm u G.idx) G)).toCopshHom.hom,
          q75 F (E.pbComm u G.idx) G]
      have hre := q107 F (E.pbSnd u G.idx) (rfl : E.comp (E.pbSnd u G.idx) G.copsh.proj = uG.copsh.proj)
      have hr1 := (F.reindexIso uG.copsh.proj Y).inv_hom_id
      have hr2 := (F.reindexIso G.copsh.proj Y).hom_inv_id
      have hre_c : E.comp (F.reindexIso uG.copsh.proj Y).inv.toCopshHom.hom
          (E.comp (F.sigmaIso (E.pbSnd u G.idx) (indexedReindex uG.copsh.proj Y)).inv.toCopshHom.hom
            (F.map step).toCopshHom.hom) =
          E.comp (E.pbLift (E.comp (E.pbFst uG.copsh.proj FY.idx) (E.pbSnd u G.idx))
            (E.pbSnd uG.copsh.proj FY.idx) (by rw [E.comp_assoc, E.pbComm]))
            (F.reindexIso G.copsh.proj Y).inv.toCopshHom.hom := by
        calc
          E.comp (F.reindexIso uG.copsh.proj Y).inv.toCopshHom.hom
              (E.comp (F.sigmaIso (E.pbSnd u G.idx) (indexedReindex uG.copsh.proj Y)).inv.toCopshHom.hom
                (F.map step).toCopshHom.hom)
            = E.comp (F.reindexIso uG.copsh.proj Y).inv.toCopshHom.hom
                (E.comp (E.comp (F.sigmaIso (E.pbSnd u G.idx) (indexedReindex uG.copsh.proj Y)).inv.toCopshHom.hom
                  (F.map step).toCopshHom.hom)
                  (E.comp (F.reindexIso G.copsh.proj Y).hom.toCopshHom.hom
                    (F.reindexIso G.copsh.proj Y).inv.toCopshHom.hom)) := by rw [hr2, E.comp_id]
          _ = E.comp (F.reindexIso uG.copsh.proj Y).inv.toCopshHom.hom
                (E.comp (E.comp (F.reindexIso uG.copsh.proj Y).hom.toCopshHom.hom (E.pbLift _ _ _))
                  (F.reindexIso G.copsh.proj Y).inv.toCopshHom.hom) := by
                rw [← E.comp_assoc (E.comp (F.sigmaIso _ _).inv.toCopshHom.hom _), hre]
          _ = E.comp (E.pbLift _ _ _) (F.reindexIso G.copsh.proj Y).inv.toCopshHom.hom := by
                rw [← E.comp_assoc, ← E.comp_assoc, hr1, E.id_comp]
      have hsw_re : E.comp (E.pbLift (E.pbFst P.s uG.copsh.proj) (E.comp (E.pbSnd P.s uG.copsh.proj) (E.pbSnd u G.idx))
          (by rw [E.comp_assoc, E.pbComm])) (q9 P.s G.copsh.proj) =
          E.comp (q9 P.s uG.copsh.proj)
            (E.pbLift (E.comp (E.pbFst uG.copsh.proj FY.idx) (E.pbSnd u G.idx))
              (E.pbSnd uG.copsh.proj FY.idx) (by rw [E.comp_assoc, E.pbComm])) := by
        apply E.pb_ext
        · exact (E.comp_assoc _ _ _).trans <| (congrArg (E.comp _) (q27 _ _)).trans <|
            (E.pbLift_snd _ _ _).trans <|
            (congrArg (fun m => E.comp m (E.pbSnd u G.idx)) (q27 _ _).symm).trans <|
            (E.comp_assoc _ _ _).trans <|
            (congrArg (E.comp _) (E.pbLift_fst _ _ _).symm).trans (E.comp_assoc _ _ _).symm
        · exact (E.comp_assoc _ _ _).trans <| (congrArg (E.comp _) (q31 _ _)).trans <|
            (E.pbLift_fst _ _ _).trans <| (q31 _ _).symm.trans <|
            (congrArg (E.comp _) (E.pbLift_snd _ _ _).symm).trans (E.comp_assoc _ _ _).symm
      dsimp only [q61]
      rw [E.comp_assoc (E.comp (E.comp (q9 _ _) _) _)]
      calc
        E.comp (E.comp (E.comp (q9 (F.obj A.obj (genericYoneda E A)).idx uG.copsh.proj)
            (E.comp (F.reindexIso uG.copsh.proj (genericYoneda E A)).inv.toCopshHom.hom
              (F.sigmaIso uG.idx (indexedReindex uG.copsh.proj (genericYoneda E A))).inv.toCopshHom.hom))
            (F.map (q26 uG)).toCopshHom.hom)
            (E.comp (F.reindexIso u G).hom.toCopshHom.hom (E.pbSnd u (F.obj J G).idx))
          = E.comp (q9 P.s uG.copsh.proj)
              (E.comp (F.reindexIso uG.copsh.proj Y).inv.toCopshHom.hom
                (E.comp (F.sigmaIso uG.idx (indexedReindex uG.copsh.proj Y)).inv.toCopshHom.hom
                  (E.comp (F.map (q26 uG)).toCopshHom.hom
                    (E.comp (F.reindexIso u G).hom.toCopshHom.hom (E.pbSnd u (F.obj J G).idx))))) := by
              simp only [E.comp_assoc]; rfl
        _ = E.comp (q9 P.s uG.copsh.proj)
              (E.comp (E.comp (F.reindexIso uG.copsh.proj Y).inv.toCopshHom.hom
                (E.comp (F.sigmaIso (E.pbSnd u G.idx) (indexedReindex uG.copsh.proj Y)).inv.toCopshHom.hom
                  (F.map step).toCopshHom.hom))
                (E.comp (F.sigmaIso G.idx (indexedReindex G.copsh.proj Y)).inv.toCopshHom.hom
                  (F.map (q26 G)).toCopshHom.hom)) := by
              rw [hpb_bar]; simp only [E.comp_assoc]
        _ = E.comp (E.comp (q9 P.s uG.copsh.proj)
              (E.pbLift (E.comp (E.pbFst uG.copsh.proj FY.idx) (E.pbSnd u G.idx))
                (E.pbSnd uG.copsh.proj FY.idx) (by rw [E.comp_assoc, E.pbComm])))
              (E.comp (F.reindexIso G.copsh.proj Y).inv.toCopshHom.hom
                (E.comp (F.sigmaIso G.idx (indexedReindex G.copsh.proj Y)).inv.toCopshHom.hom
                  (F.map (q26 G)).toCopshHom.hom)) := by
              rw [hre_c]; simp only [E.comp_assoc]
        _ = E.comp (E.pbLift (E.pbFst (q11 F).s (indexedReindex u G).copsh.proj)
              (E.comp (E.pbSnd (q11 F).s (indexedReindex u G).copsh.proj) (E.pbSnd u G.idx))
              (by rw [E.comp_assoc, E.pbComm]))
              (E.comp (E.comp (q9 (F.obj A.obj (genericYoneda E A)).idx G.copsh.proj)
                (E.comp (F.reindexIso G.copsh.proj (genericYoneda E A)).inv.toCopshHom.hom
                  (F.sigmaIso G.idx (indexedReindex G.copsh.proj (genericYoneda E A))).inv.toCopshHom.hom))
                (F.map (q26 G)).toCopshHom.hom) := by
              rw [← hsw_re]; simp only [E.comp_assoc]; rfl
  have hsig_hom : ∀ {I J : E.Obj} (u : E.Hom I J) (G : IndexedCopsh E A I),
      IndexedCopshHom.comp (α J (indexedSigma u G)) (F.sigmaIso u G).hom =
      IndexedCopshHom.comp ((q21 P).sigmaIso u G).hom (indexedSigmaMap u (α I G)) := by
    intro I J u G
    apply q14
    have hinv := (F.sigmaIso u G).hom_inv_id
    have hinv2 := (F.sigmaIso u G).inv_hom_id
    have hgoal : E.comp (α I G).toCopshHom.hom (F.sigmaIso u G).inv.toCopshHom.hom =
        (α J (indexedSigma u G)).toCopshHom.hom := by
      apply E.coeq_ext
      dsimp only [α]
      rw [← E.comp_assoc, q66 F G, q66 F (indexedSigma u G), E.comp_assoc]
      have hsnat : E.comp (F.map (q26 G)).toCopshHom.hom (F.sigmaIso u G).inv.toCopshHom.hom =
          E.comp (F.sigmaIso u (bar0 G)).inv.toCopshHom.hom (F.map (indexedSigmaMap u (q26 G))).toCopshHom.hom := by
        have h := congrArg (fun m => m.toCopshHom.hom) (F.sigmaIso_nat u (q26 G))
        dsimp only [IndexedCopshHom.comp, indexedSigmaMap] at h
        have hi1 := (F.sigmaIso u (bar0 G)).inv_hom_id
        calc
          E.comp (F.map (q26 G)).toCopshHom.hom (F.sigmaIso u G).inv.toCopshHom.hom
            = E.comp (E.comp (F.sigmaIso u (bar0 G)).inv.toCopshHom.hom (F.sigmaIso u (bar0 G)).hom.toCopshHom.hom)
                (E.comp (F.map (q26 G)).toCopshHom.hom (F.sigmaIso u G).inv.toCopshHom.hom) := by
                rw [hi1, E.id_comp]
          _ = E.comp (F.sigmaIso u (bar0 G)).inv.toCopshHom.hom
                (E.comp (E.comp (F.map (indexedSigmaMap u (q26 G))).toCopshHom.hom
                  (F.sigmaIso u G).hom.toCopshHom.hom) (F.sigmaIso u G).inv.toCopshHom.hom) := by
                rw [E.comp_assoc, ← E.comp_assoc (F.sigmaIso u (bar0 G)).hom.toCopshHom.hom, ← h]
                rfl
          _ = E.comp (F.sigmaIso u (bar0 G)).inv.toCopshHom.hom
                (F.map (indexedSigmaMap u (q26 G))).toCopshHom.hom := by
                rw [E.comp_assoc (F.map (indexedSigmaMap u (q26 G))).toCopshHom.hom, hinv, E.comp_id]
      have hbar_sig : IndexedCopshHom.comp (q43 G.idx u (indexedReindex G.copsh.proj Y))
          (indexedSigmaMap u (q26 G)) = q26 (indexedSigma u G) := by
        apply q14
        dsimp only [IndexedCopshHom.comp, q43, indexedSigmaMap, IndexedCopshHom.id]
        exact E.id_comp _
      have hfc : E.comp (F.map (q43 G.idx u (indexedReindex G.copsh.proj Y))).toCopshHom.hom
          (F.map (indexedSigmaMap u (q26 G))).toCopshHom.hom =
          (F.map (q26 (indexedSigma u G))).toCopshHom.hom :=
        congrArg (fun m => m.toCopshHom.hom)
          ((F.map_comp (q43 G.idx u (indexedReindex G.copsh.proj Y)) (indexedSigmaMap u (q26 G))).symm.trans
            (congrArg F.map hbar_sig))
      dsimp only [q61]
      rw [hsnat, E.comp_assoc, E.comp_assoc, ← E.comp_assoc (F.sigmaIso G.idx _).inv.toCopshHom.hom,
        q70 F G.idx u (indexedReindex G.copsh.proj Y),
        E.comp_assoc, hfc]
      simp only [E.comp_assoc]; rfl
    dsimp only [IndexedCopshHom.comp, q21, q114, indexedSigmaMap, IndexedCopshHom.id]
    rw [E.id_comp, ← hgoal, E.comp_assoc, hinv2, E.comp_id]
  exact
    { hom :=
        { app := α
          naturality := hnat_hom
          reindex_compat := hre_hom
          sigma_compat := hsig_hom }
      inv :=
        { app := β
          naturality := by
            intro I G H φ
            have h := congrArg (fun m => IndexedCopshHom.comp (β I G) (IndexedCopshHom.comp m (β I H))) (hnat_hom φ)
            apply q14
            have hc := congrArg (fun m => m.toCopshHom.hom) h
            dsimp only [IndexedCopshHom.comp, α, β] at hc
            have h1 := (q45 F G).inv_hom_id
            have h2 := (q45 F H).hom_inv_id
            rw [E.comp_assoc ((q21 P).map φ).toCopshHom.hom, h2, E.comp_id,
              E.comp_assoc (q45 F G).hom.toCopshHom.hom,
              ← E.comp_assoc (q45 F G).inv.toCopshHom.hom (q45 F G).hom.toCopshHom.hom,
              h1, E.id_comp] at hc
            exact hc.symm
          reindex_compat := by
            intro I J u G
            have h := congrArg (fun m => m.toCopshHom.hom) (hre_hom u G)
            dsimp only [IndexedCopshHom.comp] at h
            have h1 := (q45 F (indexedReindex u G)).inv_hom_id
            have h2 := congrArg (fun m => m.toCopshHom.hom)
              (by
                apply q14
                dsimp only [IndexedCopshHom.comp, indexedReindexMap, IndexedCopshHom.id, α, β]
                apply E.pb_ext
                · exact (E.comp_assoc _ _ _).trans <| (congrArg (E.comp _) (E.pbLift_fst _ _ _)).trans <|
                    (E.pbLift_fst _ _ _).trans (E.id_comp _).symm
                · exact (E.comp_assoc _ _ _).trans <| (congrArg (E.comp _) (E.pbLift_snd _ _ _)).trans <|
                    (E.comp_assoc _ _ _).symm.trans <|
                    (congrArg (fun m => E.comp m _) (E.pbLift_snd _ _ _)).trans <|
                    (E.comp_assoc _ _ _).trans <|
                    (congrArg (E.comp _) (q45 F G).hom_inv_id).trans <|
                    (E.comp_id _).trans (E.id_comp _).symm :
                IndexedCopshHom.comp (indexedReindexMap u (α J G)) (indexedReindexMap u (β J G)) =
                IndexedCopshHom.id (indexedReindex u ((q21 P).obj J G)))
            dsimp only [IndexedCopshHom.comp, IndexedCopshHom.id] at h2
            apply q14
            dsimp only [IndexedCopshHom.comp]
            calc
              E.comp (β I (indexedReindex u G)).toCopshHom.hom ((q21 P).reindexIso u G).hom.toCopshHom.hom
                = E.comp (β I (indexedReindex u G)).toCopshHom.hom
                    (E.comp ((q21 P).reindexIso u G).hom.toCopshHom.hom
                      (E.comp (indexedReindexMap u (α J G)).toCopshHom.hom (indexedReindexMap u (β J G)).toCopshHom.hom)) := by
                    rw [h2, E.comp_id]
              _ = E.comp (β I (indexedReindex u G)).toCopshHom.hom
                    (E.comp (E.comp (α I (indexedReindex u G)).toCopshHom.hom (F.reindexIso u G).hom.toCopshHom.hom)
                      (indexedReindexMap u (β J G)).toCopshHom.hom) := by
                    rw [← E.comp_assoc ((q21 P).reindexIso u G).hom.toCopshHom.hom, ← h]
              _ = E.comp (F.reindexIso u G).hom.toCopshHom.hom (indexedReindexMap u (β J G)).toCopshHom.hom := by
                    rw [← E.comp_assoc, ← E.comp_assoc, h1, E.id_comp]
          sigma_compat := by
            intro I J u G
            have h := congrArg (fun m => m.toCopshHom.hom) (hsig_hom u G)
            dsimp only [IndexedCopshHom.comp, indexedSigmaMap] at h
            have h1 := (q45 F (indexedSigma u G)).inv_hom_id
            have h2 := (q45 F G).hom_inv_id
            apply q14
            dsimp only [IndexedCopshHom.comp, indexedSigmaMap]
            calc
              E.comp (β J (indexedSigma u G)).toCopshHom.hom ((q21 P).sigmaIso u G).hom.toCopshHom.hom
                = E.comp (β J (indexedSigma u G)).toCopshHom.hom
                    (E.comp ((q21 P).sigmaIso u G).hom.toCopshHom.hom
                      (E.comp (α I G).toCopshHom.hom (β I G).toCopshHom.hom)) := by
                    rw [h2, E.comp_id]
              _ = E.comp (β J (indexedSigma u G)).toCopshHom.hom
                    (E.comp (E.comp (α J (indexedSigma u G)).toCopshHom.hom (F.sigmaIso u G).hom.toCopshHom.hom)
                      (β I G).toCopshHom.hom) := by
                    rw [← E.comp_assoc ((q21 P).sigmaIso u G).hom.toCopshHom.hom, ← h]
              _ = E.comp (F.sigmaIso u G).hom.toCopshHom.hom (β I G).toCopshHom.hom := by
                    rw [← E.comp_assoc, ← E.comp_assoc, h1, E.id_comp] }
      hom_inv_id := hαβ
      inv_hom_id := hβα }

private def q106 {E : BaseCat.{u}} {A B : InternalCat E}
    {F₁ F₂ : IndexedCoCont E A B} (η : IndexedNatTrans F₁ F₂) :
    InternalProfHom (q11 F₁) (q11 F₂) :=
  let Y := genericYoneda E A
  let FY₁ := F₁.obj A.obj Y
  let FY₂ := F₂.obj A.obj Y
  { hom := (η.app A.obj Y).toCopshHom.hom
    s_comm := (η.app A.obj Y).idx_comm
    t_comm := (η.app A.obj Y).toCopshHom.proj_comm
    lact_comm := (η.app A.obj Y).toCopshHom.act_comm
    ract_comm := by
      have hre_cod := congrArg (fun m => m.toCopshHom.hom) (η.reindex_compat A.cod Y)
      have hre_dom := congrArg (fun m => m.toCopshHom.hom) (η.reindex_compat A.dom Y)
      have hnat_yc := congrArg (fun m => m.toCopshHom.hom) (η.naturality (q18 A))
      dsimp only [IndexedCopshHom.comp] at hre_cod hre_dom hnat_yc
      have htheta : E.comp (q25 F₁).toCopshHom.hom (indexedReindexMap A.dom (η.app A.obj Y)).toCopshHom.hom =
          E.comp (indexedReindexMap A.cod (η.app A.obj Y)).toCopshHom.hom (q25 F₂).toCopshHom.hom := by
        have h2 := (F₂.reindexIso A.cod Y).hom_inv_id
        have hcod_inv : E.comp (F₁.reindexIso A.cod Y).inv.toCopshHom.hom (η.app A.mor (indexedReindex A.cod Y)).toCopshHom.hom =
            E.comp (indexedReindexMap A.cod (η.app A.obj Y)).toCopshHom.hom (F₂.reindexIso A.cod Y).inv.toCopshHom.hom := by
          calc
            E.comp (F₁.reindexIso A.cod Y).inv.toCopshHom.hom (η.app A.mor (indexedReindex A.cod Y)).toCopshHom.hom
              = E.comp (F₁.reindexIso A.cod Y).inv.toCopshHom.hom
                  (E.comp (η.app A.mor (indexedReindex A.cod Y)).toCopshHom.hom
                    (E.comp (F₂.reindexIso A.cod Y).hom.toCopshHom.hom (F₂.reindexIso A.cod Y).inv.toCopshHom.hom)) := by
                  rw [h2, E.comp_id]
            _ = E.comp (F₁.reindexIso A.cod Y).inv.toCopshHom.hom
                  (E.comp (E.comp (F₁.reindexIso A.cod Y).hom.toCopshHom.hom
                    (indexedReindexMap A.cod (η.app A.obj Y)).toCopshHom.hom)
                    (F₂.reindexIso A.cod Y).inv.toCopshHom.hom) := by
                  rw [← E.comp_assoc (η.app A.mor _).toCopshHom.hom, hre_cod]
            _ = E.comp (indexedReindexMap A.cod (η.app A.obj Y)).toCopshHom.hom (F₂.reindexIso A.cod Y).inv.toCopshHom.hom := by
                  rw [← E.comp_assoc, ← E.comp_assoc, (F₁.reindexIso A.cod Y).inv_hom_id, E.id_comp]
        dsimp only [q25, IndexedCopshHom.comp]
        rw [E.comp_assoc, E.comp_assoc, ← hre_dom, ← E.comp_assoc (F₁.map (q18 A)).toCopshHom.hom,
          hnat_yc, E.comp_assoc, ← E.comp_assoc (F₁.reindexIso A.cod Y).inv.toCopshHom.hom,
          hcod_inv, E.comp_assoc]
      have hsw : E.comp (q9 FY₁.idx A.cod) (indexedReindexMap A.cod (η.app A.obj Y)).toCopshHom.hom =
          E.comp (E.pbLift (E.comp (E.pbFst FY₁.idx A.cod) (η.app A.obj Y).toCopshHom.hom) (E.pbSnd FY₁.idx A.cod)
            (by rw [E.comp_assoc, (η.app A.obj Y).idx_comm, E.pbComm])) (q9 FY₂.idx A.cod) := by
        apply E.pb_ext
        · exact (E.comp_assoc _ _ _).trans <| (congrArg (E.comp _) (E.pbLift_fst _ _ _)).trans <|
            (q27 _ _).trans <| (E.pbLift_snd _ _ _).symm.trans <|
            (congrArg (E.comp _) (q27 _ _).symm).trans (E.comp_assoc _ _ _).symm
        · exact (E.comp_assoc _ _ _).trans <| (congrArg (E.comp _) (E.pbLift_snd _ _ _)).trans <|
            (E.comp_assoc _ _ _).symm.trans <|
            (congrArg (fun m => E.comp m (η.app A.obj Y).toCopshHom.hom) (q31 _ _)).trans <|
            (E.pbLift_fst _ _ _).symm.trans <|
            (congrArg (E.comp _) (q31 _ _).symm).trans (E.comp_assoc _ _ _).symm
      dsimp only [q11, q39]
      calc
        E.comp (E.comp (q9 FY₁.idx A.cod) (E.comp (q25 F₁).toCopshHom.hom (E.pbSnd A.dom FY₁.idx)))
            (η.app A.obj Y).toCopshHom.hom
          = E.comp (q9 FY₁.idx A.cod)
              (E.comp (q25 F₁).toCopshHom.hom
                (E.comp (indexedReindexMap A.dom (η.app A.obj Y)).toCopshHom.hom (E.pbSnd A.dom FY₂.idx))) := by
              rw [E.comp_assoc, E.comp_assoc]; congr 2; exact (E.pbLift_snd _ _ _).symm
        _ = E.comp (E.comp (q9 FY₁.idx A.cod) (indexedReindexMap A.cod (η.app A.obj Y)).toCopshHom.hom)
              (E.comp (q25 F₂).toCopshHom.hom (E.pbSnd A.dom FY₂.idx)) := by
              rw [← E.comp_assoc (q25 F₁).toCopshHom.hom, htheta, E.comp_assoc, ← E.comp_assoc]
        _ = E.comp (E.pbLift _ _ _)
              (E.comp (q9 FY₂.idx A.cod) (E.comp (q25 F₂).toCopshHom.hom (E.pbSnd A.dom FY₂.idx))) := by
              rw [hsw, E.comp_assoc] }

private def q77 {E : BaseCat.{u}} {A B : InternalCat E}
    {P Q R : InternalProf E A B} (f : InternalProfHom P Q) (g : InternalProfHom Q R) :
    InternalProfHom P R where
  hom := E.comp f.hom g.hom
  s_comm := by rw [E.comp_assoc, g.s_comm, f.s_comm]
  t_comm := by rw [E.comp_assoc, g.t_comm, f.t_comm]
  ract_comm := by
    rw [← E.comp_assoc, f.ract_comm, E.comp_assoc, g.ract_comm, ← E.comp_assoc]
    congr 1; apply E.pb_ext
    · simp only [E.comp_assoc, E.pbLift_fst]
      rw [← E.comp_assoc (E.pbLift _ _ _), E.pbLift_fst, E.comp_assoc]
    · simp only [E.comp_assoc, E.pbLift_snd]
  lact_comm := by
    rw [← E.comp_assoc, f.lact_comm, E.comp_assoc, g.lact_comm, ← E.comp_assoc]
    congr 1; apply E.pb_ext
    · simp only [E.comp_assoc, E.pbLift_fst]
    · simp only [E.comp_assoc, E.pbLift_snd]
      rw [← E.comp_assoc (E.pbLift _ _ _), E.pbLift_snd, E.comp_assoc]

private lemma q131 {E : BaseCat.{u}} {A B : InternalCat E}
    (P Q : InternalProf E A B) :
    Function.Bijective (@q62 E A B P Q) := by
  let Y := genericYoneda E A
  let invFun : IndexedNatTrans (q21 P) (q21 Q) → InternalProfHom P Q := fun η =>
    q77 (q51 P).inv
      (q77 (q106 η) (q51 Q).hom)
  have hhom_nat : ∀ (α : InternalProfHom P Q),
      E.comp (q29 α Y.copsh) (q51 Q).hom.hom =
      E.comp (q51 P).hom.hom α.hom := by
    intro α
    apply E.coeq_ext
    rw [← E.comp_assoc, q52, E.comp_assoc]
    dsimp only [Y, q51, q1]
    have hQ : E.comp (E.coeqPi (q7 Q (genericYoneda E A).copsh) (q8 Q (genericYoneda E A).copsh))
        (E.coeqDesc Q.ract Q.ract_comp) = Q.ract := E.coeqPi_desc Q.ract Q.ract_comp
    have hP : E.comp (E.coeqPi (q7 P (genericYoneda E A).copsh) (q8 P (genericYoneda E A).copsh))
        (E.coeqDesc P.ract P.ract_comp) = P.ract := E.coeqPi_desc P.ract P.ract_comp
    rw [hQ, ← E.comp_assoc, hP]
    exact α.ract_comm.symm
  refine ⟨?_, ?_⟩
  · intro α β hαβ
    have h1 : invFun (q62 α) = α := by
      apply q110
      dsimp only [invFun, q77, q106, q62]
      rw [hhom_nat α, ← E.comp_assoc, (q51 P).inv_hom_id, E.id_comp]
    have h2 : invFun (q62 β) = β := by
      apply q110
      dsimp only [invFun, q77, q106, q62]
      rw [hhom_nat β, ← E.comp_assoc, (q51 P).inv_hom_id, E.id_comp]
    rw [← h1, ← h2, hαβ]
  · intro η
    refine ⟨invFun η, ?_⟩
    apply q142
    intro I G
    let α := invFun η
    have hY : (q62 α).app A.obj Y = η.app A.obj Y := by
      apply q14
      have h1 : E.comp (q29 α Y.copsh) (q51 Q).hom.hom =
          E.comp (η.app A.obj Y).toCopshHom.hom (q51 Q).hom.hom := by
        rw [hhom_nat α]
        dsimp only [α, invFun, q77, q106]
        rw [← E.comp_assoc, ← E.comp_assoc, (q51 P).hom_inv_id, E.id_comp]
      have h2 := congrArg (fun m => E.comp m (q51 Q).inv.hom) h1
      rw [E.comp_assoc, E.comp_assoc, (q51 Q).hom_inv_id, E.comp_id, E.comp_id] at h2
      exact h2
    have hRe : ∀ {J : E.Obj} (u : E.Hom J A.obj),
        (q62 α).app J (indexedReindex u Y) = η.app J (indexedReindex u Y) := by
      intro J u
      have h1 := (q62 α).reindex_compat u Y
      have h2 := η.reindex_compat u Y
      rw [hY] at h1
      have h3 := h1.trans h2.symm
      apply q14
      have hc := congrArg (fun m => E.comp m.toCopshHom.hom ((q21 Q).reindexIso u Y).inv.toCopshHom.hom) h3
      dsimp only [IndexedCopshHom.comp] at hc
      rw [E.comp_assoc, E.comp_assoc, ((q21 Q).reindexIso u Y).hom_inv_id, E.comp_id, E.comp_id] at hc
      exact hc
    have hBar0 : (q62 α).app I (bar0 G) = η.app I (bar0 G) := by
      have h1 := (q62 α).sigma_compat G.idx (indexedReindex G.copsh.proj Y)
      have h2 := η.sigma_compat G.idx (indexedReindex G.copsh.proj Y)
      rw [hRe G.copsh.proj] at h1
      have h3 := h1.trans h2.symm
      apply q14
      have hc := congrArg (fun m => E.comp m.toCopshHom.hom ((q21 Q).sigmaIso G.idx (indexedReindex G.copsh.proj Y)).inv.toCopshHom.hom) h3
      dsimp only [IndexedCopshHom.comp] at hc
      rw [E.comp_assoc, E.comp_assoc, ((q21 Q).sigmaIso G.idx (indexedReindex G.copsh.proj Y)).hom_inv_id,
        E.comp_id, E.comp_id] at hc
      exact hc
    have hcoeqP := (q21 P).preservesCoeq (q88 G) (q86 G) (q26 G) (q154 G)
    have hnat1 := (q62 α).naturality (q26 G)
    have hnat2 := η.naturality (q26 G)
    rw [hBar0] at hnat1
    have heq_eps : IndexedCopshHom.comp ((q21 P).map (q26 G)) ((q62 α).app I G) =
        IndexedCopshHom.comp ((q21 P).map (q26 G)) (η.app I G) :=
      hnat1.trans hnat2.symm
    have hcoeq_t : IndexedCopshHom.comp ((q21 P).map (q88 G))
          (IndexedCopshHom.comp ((q21 P).map (q26 G)) (η.app I G)) =
        IndexedCopshHom.comp ((q21 P).map (q86 G))
          (IndexedCopshHom.comp ((q21 P).map (q26 G)) (η.app I G)) := by
      apply q14
      dsimp only [IndexedCopshHom.comp]
      rw [← E.comp_assoc, ← E.comp_assoc]
      exact congrArg (fun m => E.comp m.toCopshHom.hom (η.app I G).toCopshHom.hom) hcoeqP.1
    have huniq := (hcoeqP.2 ((q21 Q).obj I G)
      (IndexedCopshHom.comp ((q21 P).map (q26 G)) (η.app I G)) hcoeq_t).choose_spec.2
    exact congrArg (fun m => m.toCopshHom.hom)
      ((huniq ((q62 α).app I G) heq_eps).trans (huniq (η.app I G) rfl).symm)

private theorem q167 (E : BaseCat.{u}) (A B : InternalCat E) :
    Function.Bijective (@internalProfToOpDiag E A B) ∧
    (∃ (Φ : InternalProf E A B → IndexedCoCont E A B)
       (Φ_map : ∀ {P Q : InternalProf E A B}, InternalProfHom P Q → IndexedNatTrans (Φ P) (Φ Q))
       (Ψ : IndexedCoCont E A B → InternalProf E A B),
      (∀ P : InternalProf E A B, Nonempty (InternalProfIso (Ψ (Φ P)) P)) ∧
      (∀ F : IndexedCoCont E A B, Nonempty (IndexedNatIso (Φ (Ψ F)) F)) ∧
      (∀ P Q : InternalProf E A B, Function.Bijective (@Φ_map P Q)) ∧
      (∀ F : IndexedCoCont E A B,
        (Ψ F).val = (F.obj A.obj (genericYoneda E A)).copsh.val ∧
        HEq (Ψ F).s (F.obj A.obj (genericYoneda E A)).idx ∧
        HEq (Ψ F).t (F.obj A.obj (genericYoneda E A)).copsh.proj)) :=
  ⟨q109 E A B,
   q21, @q62 E A B, q11,
   fun P => ⟨q51 P⟩,
   fun F => ⟨q152 F⟩,
   q131,
   fun _ => ⟨rfl, HEq.rfl, HEq.rfl⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_84807.main :=
  ⟨q169, q168, q167⟩
