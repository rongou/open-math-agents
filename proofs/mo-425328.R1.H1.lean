import OMAReductions.R_mo_425328_R1

-- Step mo-425328.R1.H1 of reduction mo-425328.R1.
-- The body below is the ACCEPTED root proof proofs/mo-425328.lean vendored verbatim, except: line 1 is the
-- reduction import (the root imported OMAStatements.S_mo_425328, which the reduction imports); and its final theorem is renamed (OMA.solution -> oma_root_main_mo_425328).
-- The step is derived from the root proof in the tail after it. All credit for the proof goes
-- to its authors. Assembled by @poyih (Claude Code, claude-opus-5-5).

namespace OMA.P_mo_425328

open OMA.S_mo_425328

/-! ## Section 1: Basic Category Theory and Colimits in `SmallCat` -/

lemma CatFunctor.ext {A B : SmallCat} {F G : CatFunctor A B}
    (hobj : F.obj = G.obj)
    (hmap : ∀ {x y : A.Obj} (f : A.Hom x y), HEq (F.map f) (G.map f)) : F = G := by
  cases F with | mk Fo Fm Fmi Fmc =>
  cases G with | mk Go Gm Gmi Gmc =>
  dsimp only at hobj hmap
  subst hobj
  have hm : @Fm = @Gm := by
    funext x y f
    exact eq_of_heq (hmap f)
  subst hm
  rfl

lemma catFunctor_map_heq {A B : SmallCat} {F G : CatFunctor A B} (h : F = G)
    {x y : A.Obj} (f : A.Hom x y) : HEq (F.map f) (G.map f) := by
  subst h; exact HEq.rfl

lemma catFunctor_obj_eq {A B : SmallCat} {F G : CatFunctor A B} (h : F = G) (x : A.Obj) :
    F.obj x = G.obj x := by
  subst h; rfl

lemma catFunctor_id_comp {A B : SmallCat} (F : CatFunctor A B) :
    CatFunctor.comp (CatFunctor.id A) F = F := rfl

lemma catFunctor_comp_id {A B : SmallCat} (F : CatFunctor A B) :
    CatFunctor.comp F (CatFunctor.id B) = F := rfl

lemma catFunctor_comp_assoc {A B C D : SmallCat}
    (F : CatFunctor A B) (G : CatFunctor B C) (H : CatFunctor C D) :
    CatFunctor.comp (CatFunctor.comp F G) H = CatFunctor.comp F (CatFunctor.comp G H) := rfl

def catIsoRefl (A : SmallCat) : CatIso A A where
  toFun := CatFunctor.id A
  invFun := CatFunctor.id A
  left_inv := rfl
  right_inv := rfl

def catIsoSymm {A B : SmallCat} (e : CatIso A B) : CatIso B A where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv

def catIsoTrans {A B C : SmallCat} (e₁ : CatIso A B) (e₂ : CatIso B C) : CatIso A C where
  toFun := CatFunctor.comp e₁.toFun e₂.toFun
  invFun := CatFunctor.comp e₂.invFun e₁.invFun
  left_inv := by
    rw [catFunctor_comp_assoc, ← catFunctor_comp_assoc e₂.toFun, e₂.left_inv,
      catFunctor_id_comp, e₁.left_inv]
  right_inv := by
    rw [catFunctor_comp_assoc, ← catFunctor_comp_assoc e₁.invFun, e₁.right_inv,
      catFunctor_id_comp, e₂.right_inv]

lemma catIso_ext_toFun {A B : SmallCat} {e₁ e₂ : CatIso A B} (h : e₁.toFun = e₂.toFun) :
    e₁.invFun = e₂.invFun := by
  calc e₁.invFun
      = CatFunctor.comp e₁.invFun (CatFunctor.id A) := rfl
    _ = CatFunctor.comp e₁.invFun (CatFunctor.comp e₂.toFun e₂.invFun) := by rw [e₂.left_inv]
    _ = CatFunctor.comp (CatFunctor.comp e₁.invFun e₁.toFun) e₂.invFun := by rw [← h]; rfl
    _ = CatFunctor.comp (CatFunctor.id B) e₂.invFun := by rw [e₁.right_inv]
    _ = e₂.invFun := rfl

lemma catIso_cancel_left {A B C : SmallCat} (e : CatIso A B) {f g : CatFunctor B C}
    (h : CatFunctor.comp e.toFun f = CatFunctor.comp e.toFun g) : f = g := by
  calc f = CatFunctor.comp (CatFunctor.comp e.invFun e.toFun) f := by rw [e.right_inv]; rfl
    _ = CatFunctor.comp e.invFun (CatFunctor.comp e.toFun f) := rfl
    _ = CatFunctor.comp e.invFun (CatFunctor.comp e.toFun g) := by rw [h]
    _ = CatFunctor.comp (CatFunctor.comp e.invFun e.toFun) g := rfl
    _ = g := by rw [e.right_inv]; rfl

lemma catIso_cancel_right {A B C : SmallCat} (e : CatIso B C) {f g : CatFunctor A B}
    (h : CatFunctor.comp f e.toFun = CatFunctor.comp g e.toFun) : f = g := by
  calc f = CatFunctor.comp f (CatFunctor.comp e.toFun e.invFun) := by rw [e.left_inv]; rfl
    _ = CatFunctor.comp (CatFunctor.comp f e.toFun) e.invFun := rfl
    _ = CatFunctor.comp (CatFunctor.comp g e.toFun) e.invFun := by rw [h]
    _ = CatFunctor.comp g (CatFunctor.comp e.toFun e.invFun) := rfl
    _ = g := by rw [e.left_inv]; rfl

/-- Unique functor to `terminalCat`. -/
def toTerminal (A : SmallCat) : CatFunctor A terminalCat where
  obj _ := PUnit.unit
  map _ := PUnit.unit
  map_id _ := rfl
  map_comp _ _ := rfl

lemma toTerminal_unique {A : SmallCat} (F : CatFunctor A terminalCat) :
    F = toTerminal A := by
  apply CatFunctor.ext
  · funext x; cases F.obj x; rfl
  · intro x y f; cases F.map f; exact HEq.rfl

/-- Constant object functor `1 → A`. -/
def constObj (A : SmallCat) (a : A.Obj) : CatFunctor terminalCat A where
  obj _ := a
  map _ := A.id a
  map_id _ := rfl
  map_comp _ _ := (A.id_comp (A.id a)).symm

/-- Empty category `0`. -/
def emptyCat : SmallCat where
  Obj := PEmpty
  Hom _ _ := PEmpty
  id x := PEmpty.elim x
  comp f _ := PEmpty.elim f
  id_comp f := PEmpty.elim f
  comp_id f := PEmpty.elim f
  comp_assoc f _ _ := PEmpty.elim f

/-- Walking arrow category `2`. -/
def arrowCat : SmallCat where
  Obj := Bool
  Hom a b := PLift (a = false ∨ b = true)
  id a := ⟨by cases a <;> simp⟩
  comp {a b c} f g := ⟨by
    rcases f with ⟨hf⟩; rcases g with ⟨hg⟩
    cases a <;> cases b <;> cases c <;> simp_all⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

def arrowHom01 : arrowCat.Hom false true := ⟨Or.inl rfl⟩

/-- Functor `2 → A` picking a morphism `f : a → b`. -/
def constHom (A : SmallCat) {a b : A.Obj} (f : A.Hom a b) : CatFunctor arrowCat A where
  obj x := match x with | false => a | true => b
  map {x y} m := match x, y, m with
    | false, false, _ => A.id a
    | false, true, _ => f
    | true, true, _ => A.id b
    | true, false, ⟨h⟩ => False.elim (by cases h with | inl h => cases h | inr h => cases h)
  map_id x := by cases x <;> rfl
  map_comp {x y z} m n := by
    cases x <;> cases y <;> cases z
    · exact (A.id_comp (A.id a)).symm
    · exact (A.id_comp f).symm
    · rcases n with ⟨h⟩; cases h with | inl h => cases h | inr h => cases h
    · exact (A.comp_id f).symm
    · rcases m with ⟨h⟩; cases h with | inl h => cases h | inr h => cases h
    · rcases m with ⟨h⟩; cases h with | inl h => cases h | inr h => cases h
    · rcases n with ⟨h⟩; cases h with | inl h => cases h | inr h => cases h
    · exact (A.id_comp (A.id b)).symm

/-- Walking composable pair `3` (poset `Fin 3`). -/
def path3Cat : SmallCat where
  Obj := Fin 3
  Hom i j := PLift (i.val ≤ j.val)
  id _ := ⟨Nat.le_refl _⟩
  comp f g := ⟨Nat.le_trans f.down g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-- Coproduct of a family of small categories. -/
inductive CoprodHom {I : Type} (F : I → SmallCat) : (Σ i, (F i).Obj) → (Σ i, (F i).Obj) → Type
  | mk (i : I) {x y : (F i).Obj} (f : (F i).Hom x y) : CoprodHom F ⟨i, x⟩ ⟨i, y⟩

def coprodCat (I : Type) (F : I → SmallCat) : SmallCat where
  Obj := Σ i, (F i).Obj
  Hom := CoprodHom F
  id p := CoprodHom.mk p.1 ((F p.1).id p.2)
  comp {p q r} f g := match f, g with
    | .mk i f', .mk _ g' => .mk i ((F i).comp f' g')
  id_comp f := by cases f with | mk i f' => exact congrArg (CoprodHom.mk i) ((F i).id_comp f')
  comp_id f := by cases f with | mk i f' => exact congrArg (CoprodHom.mk i) ((F i).comp_id f')
  comp_assoc f g h := by
    cases f with | mk i f' =>
    cases g with | mk _ g' =>
    cases h with | mk _ h' =>
    exact congrArg (CoprodHom.mk i) ((F i).comp_assoc f' g' h')

def coprodIn {I : Type} (F : I → SmallCat) (i : I) : CatFunctor (F i) (coprodCat I F) where
  obj x := ⟨i, x⟩
  map f := CoprodHom.mk i f
  map_id _ := rfl
  map_comp _ _ := rfl

def coprodDesc {I : Type} {F : I → SmallCat} {C : SmallCat}
    (g : ∀ i, CatFunctor (F i) C) : CatFunctor (coprodCat I F) C where
  obj p := (g p.1).obj p.2
  map f := match f with | .mk i f' => (g i).map f'
  map_id p := (g p.1).map_id p.2
  map_comp f h := match f, h with | .mk i f', .mk _ h' => (g i).map_comp f' h'

lemma coprodIn_desc {I : Type} {F : I → SmallCat} {C : SmallCat}
    (g : ∀ i, CatFunctor (F i) C) (i : I) :
    CatFunctor.comp (coprodIn F i) (coprodDesc g) = g i := rfl

lemma coprod_uniq {I : Type} {F : I → SmallCat} {C : SmallCat}
    {H₁ H₂ : CatFunctor (coprodCat I F) C}
    (h : ∀ i, CatFunctor.comp (coprodIn F i) H₁ = CatFunctor.comp (coprodIn F i) H₂) :
    H₁ = H₂ := by
  apply CatFunctor.ext
  · funext ⟨i, x⟩
    exact catFunctor_obj_eq (h i) x
  · intro ⟨i, x⟩ ⟨j, y⟩ f
    cases f with | mk _ f' =>
    exact catFunctor_map_heq (h i) f'

/-- Coequalizer of two parallel functors `u, v : A → B`. -/
inductive CoeqObjRel {A B : SmallCat} (u v : CatFunctor A B) : B.Obj → B.Obj → Prop
  | mk (a : A.Obj) : CoeqObjRel u v (u.obj a) (v.obj a)

abbrev CoeqObj {A B : SmallCat} (u v : CatFunctor A B) : Type := Quot (CoeqObjRel u v)

inductive CoeqStep {A B : SmallCat} (u v : CatFunctor A B) :
    CoeqObj u v → CoeqObj u v → Type
  | ofB {x y : B.Obj} (f : B.Hom x y) : CoeqStep u v (Quot.mk _ x) (Quot.mk _ y)

inductive CoeqPath {A B : SmallCat} (u v : CatFunctor A B) :
    CoeqObj u v → CoeqObj u v → Type
  | nil {p : CoeqObj u v} : CoeqPath u v p p
  | cons {p q r : CoeqObj u v} : CoeqStep u v p q → CoeqPath u v q r → CoeqPath u v p r

def CoeqPath.append {A B : SmallCat} {u v : CatFunctor A B} {p q r : CoeqObj u v} :
    CoeqPath u v p q → CoeqPath u v q r → CoeqPath u v p r
  | .nil, ys => ys
  | .cons s xs, ys => .cons s (xs.append ys)

lemma CoeqPath.append_nil {A B : SmallCat} {u v : CatFunctor A B} {p q : CoeqObj u v}
    (xs : CoeqPath u v p q) : xs.append .nil = xs := by
  induction xs with
  | nil => rfl
  | cons s _ ih => exact congrArg (CoeqPath.cons s) ih

lemma CoeqPath.append_assoc {A B : SmallCat} {u v : CatFunctor A B} {p q r t : CoeqObj u v}
    (xs : CoeqPath u v p q) (ys : CoeqPath u v q r) (zs : CoeqPath u v r t) :
    (xs.append ys).append zs = xs.append (ys.append zs) := by
  induction xs with
  | nil => rfl
  | cons s _ ih => exact congrArg (CoeqPath.cons s) (ih ys)

inductive CoeqRel {A B : SmallCat} (u v : CatFunctor A B) :
    ∀ {p q : CoeqObj u v}, CoeqPath u v p q → CoeqPath u v p q → Prop
  | idB (x : B.Obj) : CoeqRel u v (.cons (.ofB (B.id x)) .nil) .nil
  | compB {x y z : B.Obj} (f : B.Hom x y) (g : B.Hom y z) :
      CoeqRel u v (.cons (.ofB f) (.cons (.ofB g) .nil)) (.cons (.ofB (B.comp f g)) .nil)
  | glue {a₁ a₂ : A.Obj} (f : A.Hom a₁ a₂) :
      CoeqRel u v
        (cast (by rw [Quot.sound (CoeqObjRel.mk a₁), Quot.sound (CoeqObjRel.mk a₂)])
          (CoeqPath.cons (CoeqStep.ofB (u.map f)) CoeqPath.nil :
            CoeqPath u v (Quot.mk _ (u.obj a₁)) (Quot.mk _ (u.obj a₂))))
        (CoeqPath.cons (CoeqStep.ofB (v.map f)) CoeqPath.nil)
  | append_left {p q r : CoeqObj u v} (xs : CoeqPath u v p q) {ys₁ ys₂ : CoeqPath u v q r} :
      CoeqRel u v ys₁ ys₂ → CoeqRel u v (xs.append ys₁) (xs.append ys₂)
  | append_right {p q r : CoeqObj u v} {xs₁ xs₂ : CoeqPath u v p q} (ys : CoeqPath u v q r) :
      CoeqRel u v xs₁ xs₂ → CoeqRel u v (xs₁.append ys) (xs₂.append ys)

def coeqCat {A B : SmallCat} (u v : CatFunctor A B) : SmallCat where
  Obj := CoeqObj u v
  Hom p q := Quot (@CoeqRel A B u v p q)
  id _ := Quot.mk _ .nil
  comp := Quot.lift₂
    (fun xs ys => Quot.mk _ (xs.append ys))
    (fun xs _ _ h => Quot.sound (CoeqRel.append_left xs h))
    (fun _ _ ys h => Quot.sound (CoeqRel.append_right ys h))
  id_comp := Quot.ind (fun _ => rfl)
  comp_id := Quot.ind (fun xs => congrArg (Quot.mk _) (CoeqPath.append_nil xs))
  comp_assoc f g h := by
    induction f using Quot.ind with | _ xs =>
    induction g using Quot.ind with | _ ys =>
    induction h using Quot.ind with | _ zs =>
    exact congrArg (Quot.mk _) (CoeqPath.append_assoc xs ys zs)

def coeqProj {A B : SmallCat} (u v : CatFunctor A B) : CatFunctor B (coeqCat u v) where
  obj x := Quot.mk _ x
  map f := Quot.mk _ (.cons (.ofB f) .nil)
  map_id x := Quot.sound (CoeqRel.idB x)
  map_comp f g := (Quot.sound (CoeqRel.compB f g)).symm

lemma coeqProj_eq {A B : SmallCat} (u v : CatFunctor A B) :
    CatFunctor.comp u (coeqProj u v) = CatFunctor.comp v (coeqProj u v) := by
  apply CatFunctor.ext
  · funext a; exact Quot.sound (CoeqObjRel.mk a)
  · intro a₁ a₂ f
    have hq := Quot.sound (CoeqRel.glue (u := u) (v := v) f)
    have h1 : Quot.mk (CoeqObjRel u v) (u.obj a₁) = Quot.mk (CoeqObjRel u v) (v.obj a₁) :=
      Quot.sound (CoeqObjRel.mk a₁)
    have h2 : Quot.mk (CoeqObjRel u v) (u.obj a₂) = Quot.mk (CoeqObjRel u v) (v.obj a₂) :=
      Quot.sound (CoeqObjRel.mk a₂)
    refine HEq.trans ?_ (heq_of_eq hq)
    have aux : ∀ {p₁ p₂ q₁ q₂ : CoeqObj u v} (hp : p₁ = p₂) (hq' : q₁ = q₂)
        (x : CoeqPath u v p₁ q₁),
        HEq (Quot.mk (@CoeqRel A B u v p₁ q₁) x)
          (Quot.mk (@CoeqRel A B u v p₂ q₂) (cast (by rw [hp, hq']) x)) := by
      intro p₁ p₂ q₁ q₂ hp hq' x; subst hp; subst hq'; exact HEq.rfl
    exact aux h1 h2 (CoeqPath.cons (CoeqStep.ofB (u.map f)) CoeqPath.nil)

abbrev coeqDescObj {A B C : SmallCat} {u v : CatFunctor A B} (g : CatFunctor B C)
    (hg : CatFunctor.comp u g = CatFunctor.comp v g) : CoeqObj u v → C.Obj :=
  Quot.lift g.obj (fun _ _ r => by
    cases r with | mk a => exact catFunctor_obj_eq hg a)

def coeqDescPath {A B C : SmallCat} {u v : CatFunctor A B} (g : CatFunctor B C)
    (hg : CatFunctor.comp u g = CatFunctor.comp v g) :
    ∀ {p q : CoeqObj u v}, CoeqPath u v p q → C.Hom (coeqDescObj g hg p) (coeqDescObj g hg q)
  | _, _, .nil => C.id _
  | _, _, .cons (.ofB f) xs => C.comp (g.map f) (coeqDescPath g hg xs)

lemma coeqDescPath_append {A B C : SmallCat} {u v : CatFunctor A B} (g : CatFunctor B C)
    (hg : CatFunctor.comp u g = CatFunctor.comp v g) {p q r : CoeqObj u v}
    (xs : CoeqPath u v p q) (ys : CoeqPath u v q r) :
    coeqDescPath g hg (xs.append ys) = C.comp (coeqDescPath g hg xs) (coeqDescPath g hg ys) := by
  induction xs with
  | nil => exact (C.id_comp _).symm
  | cons s xs ih =>
    cases s with | ofB f =>
    dsimp [CoeqPath.append, coeqDescPath]
    rw [ih ys, C.comp_assoc]

def coeqDesc {A B C : SmallCat} {u v : CatFunctor A B} (g : CatFunctor B C)
    (hg : CatFunctor.comp u g = CatFunctor.comp v g) : CatFunctor (coeqCat u v) C where
  obj := coeqDescObj g hg
  map := Quot.lift (coeqDescPath g hg) (fun _ _ r => by
    induction r with
    | idB x => dsimp [coeqDescPath]; rw [g.map_id, C.id_comp]
    | compB f₁ f₂ =>
      dsimp [coeqDescPath]; rw [g.map_comp, C.comp_id, C.comp_id]
    | glue f =>
      rename_i a₁ a₂
      have h1 : Quot.mk (CoeqObjRel u v) (u.obj a₁) = Quot.mk (CoeqObjRel u v) (v.obj a₁) :=
        Quot.sound (CoeqObjRel.mk a₁)
      have h2 : Quot.mk (CoeqObjRel u v) (u.obj a₂) = Quot.mk (CoeqObjRel u v) (v.obj a₂) :=
        Quot.sound (CoeqObjRel.mk a₂)
      have heq_f : HEq (g.map (u.map f)) (g.map (v.map f)) := catFunctor_map_heq hg f
      have aux : ∀ {p₁ p₂ q₁ q₂ : CoeqObj u v} (hp : p₁ = p₂) (hq' : q₁ = q₂)
          (x : CoeqPath u v p₁ q₁),
          HEq (coeqDescPath g hg (cast (by rw [hp, hq']) x : CoeqPath u v p₂ q₂)) (coeqDescPath g hg x) := by
        intro p₁ p₂ q₁ q₂ hp hq' x; subst hp; subst hq'; exact HEq.rfl
      apply eq_of_heq
      refine HEq.trans (aux h1 h2 _) ?_
      dsimp [coeqDescPath]
      rw [C.comp_id, C.comp_id]
      exact heq_f
    | append_left xs _ ih =>
      rw [coeqDescPath_append, coeqDescPath_append, ih]
    | append_right ys _ ih =>
      rw [coeqDescPath_append, coeqDescPath_append, ih])
  map_id _ := rfl
  map_comp f₁ f₂ := by
    induction f₁ using Quot.ind with | _ xs =>
    induction f₂ using Quot.ind with | _ ys =>
    exact coeqDescPath_append g hg xs ys

lemma coeqProj_desc {A B C : SmallCat} {u v : CatFunctor A B} (g : CatFunctor B C)
    (hg : CatFunctor.comp u g = CatFunctor.comp v g) :
    CatFunctor.comp (coeqProj u v) (coeqDesc g hg) = g := by
  apply CatFunctor.ext
  · funext x; rfl
  · intro x y f
    dsimp [CatFunctor.comp, coeqProj, coeqDesc, coeqDescPath]
    exact heq_of_eq (C.comp_id (g.map f))

lemma comp_heq {C : SmallCat} {x₁ x₂ y₁ y₂ z₁ z₂ : C.Obj}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (hz : z₁ = z₂)
    {f₁ : C.Hom x₁ y₁} {f₂ : C.Hom x₂ y₂} {g₁ : C.Hom y₁ z₁} {g₂ : C.Hom y₂ z₂}
    (hf : HEq f₁ f₂) (hg : HEq g₁ g₂) : HEq (C.comp f₁ g₁) (C.comp f₂ g₂) := by
  subst hx; subst hy; subst hz; cases eq_of_heq hf; cases eq_of_heq hg; exact HEq.rfl

lemma coeq_uniq {A B C : SmallCat} {u v : CatFunctor A B}
    {H₁ H₂ : CatFunctor (coeqCat u v) C}
    (h : CatFunctor.comp (coeqProj u v) H₁ = CatFunctor.comp (coeqProj u v) H₂) :
    H₁ = H₂ := by
  have hobj : H₁.obj = H₂.obj := by
    funext p
    induction p using Quot.ind with | _ x =>
    exact catFunctor_obj_eq h x
  apply CatFunctor.ext hobj
  intro p q m
  induction m using Quot.ind with | _ xs =>
  induction xs with
  | nil =>
    rename_i r
    have h1 : H₁.map (Quot.mk (@CoeqRel A B u v r r) CoeqPath.nil) = C.id (H₁.obj r) := H₁.map_id r
    have h2 : H₂.map (Quot.mk (@CoeqRel A B u v r r) CoeqPath.nil) = C.id (H₂.obj r) := H₂.map_id r
    rw [h1, h2]
    have hpe : H₁.obj r = H₂.obj r := congrFun hobj r
    generalize H₁.obj r = o1 at hpe ⊢
    generalize H₂.obj r = o2 at hpe ⊢
    subst hpe; exact HEq.rfl
  | cons s xs ih =>
    cases s with | ofB f =>
    rename_i r x y
    have h1 : H₁.map (Quot.mk (@CoeqRel A B u v (Quot.mk _ x) r) (CoeqPath.cons (CoeqStep.ofB f) xs)) =
        C.comp (H₁.map ((coeqProj u v).map f)) (H₁.map (Quot.mk _ xs)) :=
      H₁.map_comp ((coeqProj u v).map f) (Quot.mk _ xs)
    have h2 : H₂.map (Quot.mk (@CoeqRel A B u v (Quot.mk _ x) r) (CoeqPath.cons (CoeqStep.ofB f) xs)) =
        C.comp (H₂.map ((coeqProj u v).map f)) (H₂.map (Quot.mk _ xs)) :=
      H₂.map_comp ((coeqProj u v).map f) (Quot.mk _ xs)
    rw [h1, h2]
    have hf : HEq (H₁.map ((coeqProj u v).map f)) (H₂.map ((coeqProj u v).map f)) :=
      catFunctor_map_heq h f
    exact comp_heq (congrFun hobj _) (congrFun hobj _) (congrFun hobj _) hf ih



/-! ## Section 2: `M_cart`, `M_funny`, and Their Non-Isomorphism -/

def cartMap {A A' B B' : SmallCat} (f : CatFunctor A A') (g : CatFunctor B B') :
    CatFunctor (cartProd A B) (cartProd A' B') where
  obj p := (f.obj p.1, g.obj p.2)
  map m := (f.map m.1, g.map m.2)
  map_id p := Prod.ext (f.map_id p.1) (g.map_id p.2)
  map_comp m₁ m₂ := Prod.ext (f.map_comp m₁.1 m₂.1) (g.map_comp m₁.2 m₂.2)

def cartAssoc (A B C : SmallCat) :
    CatIso (cartProd (cartProd A B) C) (cartProd A (cartProd B C)) where
  toFun :=
    { obj := fun p => (p.1.1, (p.1.2, p.2))
      map := fun m => (m.1.1, (m.1.2, m.2))
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  invFun :=
    { obj := fun p => ((p.1, p.2.1), p.2.2)
      map := fun m => ((m.1, m.2.1), m.2.2)
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  left_inv := rfl
  right_inv := rfl

def cartLeftUnitor (A : SmallCat) : CatIso (cartProd terminalCat A) A where
  toFun :=
    { obj := fun p => p.2
      map := fun m => m.2
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  invFun :=
    { obj := fun a => (PUnit.unit, a)
      map := fun m => (PUnit.unit, m)
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  left_inv := by
    apply CatFunctor.ext
    · funext ⟨⟨⟩, a⟩; rfl
    · intro ⟨⟨⟩, a⟩ ⟨⟨⟩, b⟩ ⟨⟨⟩, f⟩; exact HEq.rfl
  right_inv := rfl

def cartRightUnitor (A : SmallCat) : CatIso (cartProd A terminalCat) A where
  toFun :=
    { obj := fun p => p.1
      map := fun m => m.1
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  invFun :=
    { obj := fun a => (a, PUnit.unit)
      map := fun m => (m, PUnit.unit)
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  left_inv := by
    apply CatFunctor.ext
    · funext ⟨a, ⟨⟩⟩; rfl
    · intro ⟨a, ⟨⟩⟩ ⟨b, ⟨⟩⟩ ⟨f, ⟨⟩⟩; exact HEq.rfl
  right_inv := rfl

/-- Natural transformations between functors `B → C`. -/
structure CatNatTrans {B C : SmallCat} (F G : CatFunctor B C) where
  app : ∀ b : B.Obj, C.Hom (F.obj b) (G.obj b)
  naturality : ∀ {b₁ b₂ : B.Obj} (g : B.Hom b₁ b₂),
    C.comp (F.map g) (app b₂) = C.comp (app b₁) (G.map g)

lemma CatNatTrans.ext {B C : SmallCat} {F G : CatFunctor B C} {α β : CatNatTrans F G}
    (h : α.app = β.app) : α = β := by
  cases α; cases β; dsimp at h; subst h; rfl

lemma catNatTrans_heq {B C : SmallCat} {F₁ F₂ G₁ G₂ : CatFunctor B C}
    (hF : F₁ = F₂) (hG : G₁ = G₂)
    (α : CatNatTrans F₁ G₁) (β : CatNatTrans F₂ G₂)
    (happ : ∀ b, HEq (α.app b) (β.app b)) : HEq α β := by
  subst hF; subst hG
  exact heq_of_eq (CatNatTrans.ext (funext fun b => eq_of_heq (happ b)))

/-- Functor category `[B, C]` (internal hom for `cartProd`). -/
def cartHom (B C : SmallCat) : SmallCat where
  Obj := CatFunctor B C
  Hom F G := CatNatTrans F G
  id F :=
    { app := fun b => C.id (F.obj b)
      naturality := fun g => by rw [C.comp_id, C.id_comp] }
  comp α β :=
    { app := fun b => C.comp (α.app b) (β.app b)
      naturality := fun g => by
        rw [← C.comp_assoc, α.naturality g, C.comp_assoc, β.naturality g, ← C.comp_assoc] }
  id_comp α := CatNatTrans.ext (funext fun b => C.id_comp (α.app b))
  comp_id α := CatNatTrans.ext (funext fun b => C.comp_id (α.app b))
  comp_assoc α β γ := CatNatTrans.ext (funext fun b => C.comp_assoc (α.app b) (β.app b) (γ.app b))

def cartRAdj (A B C : SmallCat) :
    CatFunctor (cartProd A B) C ≃ CatFunctor A (cartHom B C) where
  toFun Φ :=
    { obj := fun a =>
        { obj := fun b => Φ.obj (a, b)
          map := fun g => Φ.map (A.id a, g)
          map_id := fun b => Φ.map_id (a, b)
          map_comp := fun g₁ g₂ => by
            have h := Φ.map_comp (x := (a, _)) (y := (a, _)) (z := (a, _))
              (A.id a, g₁) (A.id a, g₂)
            dsimp [cartProd] at h; rw [A.id_comp] at h; exact h }
      map := fun {a₁ a₂} f =>
        { app := fun b => Φ.map (f, B.id b)
          naturality := fun {b₁ b₂} g => by
            have h1 := Φ.map_comp (x := (a₁, b₁)) (y := (a₁, b₂)) (z := (a₂, b₂))
              (A.id a₁, g) (f, B.id b₂)
            have h2 := Φ.map_comp (x := (a₁, b₁)) (y := (a₂, b₁)) (z := (a₂, b₂))
              (f, B.id b₁) (A.id a₂, g)
            dsimp [cartProd] at h1 h2
            rw [A.id_comp, B.comp_id] at h1
            rw [A.comp_id, B.id_comp] at h2
            rw [← h1, ← h2] }
      map_id := fun a => CatNatTrans.ext (funext fun b => Φ.map_id (a, b))
      map_comp := fun f₁ f₂ => CatNatTrans.ext (funext fun b => by
        have h := Φ.map_comp (x := (_, b)) (y := (_, b)) (z := (_, b))
          (f₁, B.id b) (f₂, B.id b)
        dsimp [cartProd] at h; rw [B.id_comp] at h; exact h) }
  invFun Ψ :=
    { obj := fun p => (Ψ.obj p.1).obj p.2
      map := fun {p q} m => C.comp ((Ψ.obj p.1).map m.2) ((Ψ.map m.1).app q.2)
      map_id := fun p => by
        dsimp [cartProd]; rw [(Ψ.obj p.1).map_id, Ψ.map_id]
        exact C.id_comp (C.id ((Ψ.obj p.1).obj p.2))
      map_comp := fun {p q r} m₁ m₂ => by
        dsimp [cartProd]; rw [(Ψ.obj p.1).map_comp, Ψ.map_comp]; dsimp [cartHom]
        rw [C.comp_assoc, ← C.comp_assoc ((Ψ.obj p.1).map m₂.2),
          (Ψ.map m₁.1).naturality m₂.2, C.comp_assoc, ← C.comp_assoc] }
  left_inv Φ := by
    apply CatFunctor.ext (by rfl)
    intro p q m; dsimp [cartProd]
    have h := Φ.map_comp (x := (p.1, p.2)) (y := (p.1, q.2)) (z := (q.1, q.2))
      (A.id p.1, m.2) (m.1, B.id q.2)
    dsimp [cartProd] at h; rw [A.id_comp, B.comp_id] at h; exact heq_of_eq h.symm
  right_inv Ψ := by
    apply CatFunctor.ext
    · funext a
      apply CatFunctor.ext (by rfl)
      intro b₁ b₂ g; dsimp; rw [Ψ.map_id]; exact heq_of_eq (C.comp_id ((Ψ.obj a).map g))
    · intro a₁ a₂ f
      have h1 : ∀ a, (let F : CatFunctor B C :=
          { obj := fun b => (Ψ.obj a).obj b
            map := fun g => C.comp ((Ψ.obj a).map g) ((Ψ.map (A.id a)).app _)
            map_id := fun b => by rw [(Ψ.obj a).map_id, Ψ.map_id]; exact C.id_comp _
            map_comp := fun g₁ g₂ => by
              rw [(Ψ.obj a).map_comp, Ψ.map_id]; dsimp [cartHom]
              rw [C.comp_id, C.comp_id, C.comp_id] }
          F = Ψ.obj a) := fun a => by
        apply CatFunctor.ext (by rfl)
        intro b₁ b₂ g; dsimp; rw [Ψ.map_id]; exact heq_of_eq (C.comp_id _)
      apply catNatTrans_heq (h1 a₁) (h1 a₂)
      intro b; dsimp; rw [(Ψ.obj a₁).map_id, C.id_comp]

def cartLAdj (A B C : SmallCat) :
    CatFunctor (cartProd A B) C ≃ CatFunctor B (cartHom A C) where
  toFun Φ :=
    { obj := fun b =>
        { obj := fun a => Φ.obj (a, b)
          map := fun f => Φ.map (f, B.id b)
          map_id := fun a => Φ.map_id (a, b)
          map_comp := fun f₁ f₂ => by
            have h := Φ.map_comp (x := (_, b)) (y := (_, b)) (z := (_, b))
              (f₁, B.id b) (f₂, B.id b)
            dsimp [cartProd] at h; rw [B.id_comp] at h; exact h }
      map := fun {b₁ b₂} g =>
        { app := fun a => Φ.map (A.id a, g)
          naturality := fun {a₁ a₂} f => by
            have h1 := Φ.map_comp (x := (a₁, b₁)) (y := (a₂, b₁)) (z := (a₂, b₂))
              (f, B.id b₁) (A.id a₂, g)
            have h2 := Φ.map_comp (x := (a₁, b₁)) (y := (a₁, b₂)) (z := (a₂, b₂))
              (A.id a₁, g) (f, B.id b₂)
            dsimp [cartProd] at h1 h2
            rw [A.comp_id, B.id_comp] at h1
            rw [A.id_comp, B.comp_id] at h2
            rw [← h1, ← h2] }
      map_id := fun b => CatNatTrans.ext (funext fun a => Φ.map_id (a, b))
      map_comp := fun g₁ g₂ => CatNatTrans.ext (funext fun a => by
        have h := Φ.map_comp (x := (a, _)) (y := (a, _)) (z := (a, _))
          (A.id a, g₁) (A.id a, g₂)
        dsimp [cartProd] at h; rw [A.id_comp] at h; exact h) }
  invFun Ψ :=
    { obj := fun p => (Ψ.obj p.2).obj p.1
      map := fun {p q} m => C.comp ((Ψ.obj p.2).map m.1) ((Ψ.map m.2).app q.1)
      map_id := fun p => by
        dsimp [cartProd]; rw [(Ψ.obj p.2).map_id, Ψ.map_id]
        exact C.id_comp (C.id ((Ψ.obj p.2).obj p.1))
      map_comp := fun {p q r} m₁ m₂ => by
        dsimp [cartProd]; rw [(Ψ.obj p.2).map_comp, Ψ.map_comp]; dsimp [cartHom]
        rw [C.comp_assoc, ← C.comp_assoc ((Ψ.obj p.2).map m₂.1),
          (Ψ.map m₁.2).naturality m₂.1, C.comp_assoc, ← C.comp_assoc] }
  left_inv Φ := by
    apply CatFunctor.ext (by rfl)
    intro p q m; dsimp [cartProd]
    have h := Φ.map_comp (x := (p.1, p.2)) (y := (q.1, p.2)) (z := (q.1, q.2))
      (m.1, B.id p.2) (A.id q.1, m.2)
    dsimp [cartProd] at h; rw [A.comp_id, B.id_comp] at h; exact heq_of_eq h.symm
  right_inv Ψ := by
    apply CatFunctor.ext
    · funext b
      apply CatFunctor.ext (by rfl)
      intro a₁ a₂ f; dsimp; rw [Ψ.map_id]; exact heq_of_eq (C.comp_id ((Ψ.obj b).map f))
    · intro b₁ b₂ g
      have h1 : ∀ b, (let F : CatFunctor A C :=
          { obj := fun a => (Ψ.obj b).obj a
            map := fun f => C.comp ((Ψ.obj b).map f) ((Ψ.map (B.id b)).app _)
            map_id := fun a => by rw [(Ψ.obj b).map_id, Ψ.map_id]; exact C.id_comp _
            map_comp := fun f₁ f₂ => by
              rw [(Ψ.obj b).map_comp, Ψ.map_id]; dsimp [cartHom]
              rw [C.comp_id, C.comp_id, C.comp_id] }
          F = Ψ.obj b) := fun b => by
        apply CatFunctor.ext (by rfl)
        intro a₁ a₂ f; dsimp; rw [Ψ.map_id]; exact heq_of_eq (C.comp_id _)
      apply catNatTrans_heq (h1 b₁) (h1 b₂)
      intro a; dsimp; rw [(Ψ.obj b₁).map_id, C.id_comp]

/-- The Cartesian monoidal biclosed structure `M_cart` on `SmallCat`. -/
def M_cart : MonoidalBiclosedCat where
  tensor := cartProd
  tensorMap := cartMap
  tensorMap_id _ _ := rfl
  tensorMap_comp _ _ _ _ := rfl
  unit := terminalCat
  assoc := cartAssoc
  assoc_nat _ _ _ := rfl
  leftUnitor := cartLeftUnitor
  leftUnitor_nat _ := rfl
  rightUnitor := cartRightUnitor
  rightUnitor_nat _ := rfl
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl
  rHom := cartHom
  rAdj := cartRAdj
  rAdj_nat f g := by
    apply CatFunctor.ext
    · funext a
      apply CatFunctor.ext (by rfl)
      intro b₁ b₂ m; dsimp [cartRAdj, cartMap, CatFunctor.comp]; rw [f.map_id]; exact HEq.rfl
    · intro a₁ a₂ m
      have h1 : ∀ a, (cartRAdj _ _ _ (CatFunctor.comp (cartMap f (CatFunctor.id _)) g)).obj a =
          (CatFunctor.comp f (cartRAdj _ _ _ g)).obj a := fun a => by
        apply CatFunctor.ext (by rfl)
        intro b₁ b₂ k; dsimp [cartRAdj, cartMap, CatFunctor.comp]; rw [f.map_id]; exact HEq.rfl
      apply catNatTrans_heq (h1 a₁) (h1 a₂)
      intro b; exact HEq.rfl
  lHom := cartHom
  lAdj := cartLAdj
  lAdj_nat f g := by
    apply CatFunctor.ext
    · funext b
      apply CatFunctor.ext (by rfl)
      intro a₁ a₂ m; dsimp [cartLAdj, cartMap, CatFunctor.comp]; rw [f.map_id]; exact HEq.rfl
    · intro b₁ b₂ m
      have h1 : ∀ b, (cartLAdj _ _ _ (CatFunctor.comp (cartMap (CatFunctor.id _) f) g)).obj b =
          (CatFunctor.comp f (cartLAdj _ _ _ g)).obj b := fun b => by
        apply CatFunctor.ext (by rfl)
        intro a₁ a₂ k; dsimp [cartLAdj, cartMap, CatFunctor.comp]; rw [f.map_id]; exact HEq.rfl
      apply catNatTrans_heq (h1 b₁) (h1 b₂)
      intro a; exact HEq.rfl

/-- Category of functors and unnatural transformations (internal hom for `funnyProd`). -/
def funnyHom (B C : SmallCat) : SmallCat where
  Obj := CatFunctor B C
  Hom F G := ∀ b : B.Obj, C.Hom (F.obj b) (G.obj b)
  id F b := C.id (F.obj b)
  comp α β b := C.comp (α b) (β b)
  id_comp α := funext fun b => C.id_comp (α b)
  comp_id α := funext fun b => C.comp_id (α b)
  comp_assoc α β γ := funext fun b => C.comp_assoc (α b) (β b) (γ b)

lemma funnyHom_heq {B C : SmallCat} {F₁ F₂ G₁ G₂ : CatFunctor B C}
    (hF : F₁ = F₂) (hG : G₁ = G₂)
    (α : ∀ b, C.Hom (F₁.obj b) (G₁.obj b)) (β : ∀ b, C.Hom (F₂.obj b) (G₂.obj b))
    (happ : ∀ b, HEq (α b) (β b)) : HEq α β := by
  subst hF; subst hG
  exact heq_of_eq (funext fun b => eq_of_heq (happ b))

def funnyLeftStep {A B : SmallCat} {a₁ a₂ : A.Obj} (f : A.Hom a₁ a₂) (b : B.Obj) :
    (funnyProd A B).Hom (a₁, b) (a₂, b) :=
  Quot.mk _ (.cons (.left f b) .nil)

def funnyRightStep {A B : SmallCat} (a : A.Obj) {b₁ b₂ : B.Obj} (g : B.Hom b₁ b₂) :
    (funnyProd A B).Hom (a, b₁) (a, b₂) :=
  Quot.mk _ (.cons (.right a g) .nil)

/-- Extensionality for functors out of `funnyProd A B`: determined on objects and left/right steps. -/
lemma funnyFunctor_ext {A B C : SmallCat} {F G : CatFunctor (funnyProd A B) C}
    (hobj : F.obj = G.obj)
    (hL : ∀ {a₁ a₂ : A.Obj} (f : A.Hom a₁ a₂) (b : B.Obj),
      HEq (F.map (funnyLeftStep f b)) (G.map (funnyLeftStep f b)))
    (hR : ∀ (a : A.Obj) {b₁ b₂ : B.Obj} (g : B.Hom b₁ b₂),
      HEq (F.map (funnyRightStep a g)) (G.map (funnyRightStep a g))) :
    F = G := by
  apply CatFunctor.ext hobj
  intro p q m
  induction m using Quot.ind with | _ xs =>
  induction xs with
  | nil =>
    rename_i r
    have h1 : F.map (Quot.mk (@FunnyRel A B r r) FunnyPath.nil) = C.id (F.obj r) := F.map_id r
    have h2 : G.map (Quot.mk (@FunnyRel A B r r) FunnyPath.nil) = C.id (G.obj r) := G.map_id r
    rw [h1, h2]
    have hpe : F.obj r = G.obj r := congrFun hobj r
    generalize F.obj r = o1 at hpe ⊢
    generalize G.obj r = o2 at hpe ⊢
    subst hpe; exact HEq.rfl
  | cons s xs ih =>
    cases s with
    | left f b =>
      rename_i r a₁ a₂
      have h1 : F.map (Quot.mk (@FunnyRel A B (a₁, b) r) (FunnyPath.cons (FunnyStep.left f b) xs)) =
          C.comp (F.map (funnyLeftStep f b)) (F.map (Quot.mk _ xs)) :=
        F.map_comp (funnyLeftStep f b) (Quot.mk _ xs)
      have h2 : G.map (Quot.mk (@FunnyRel A B (a₁, b) r) (FunnyPath.cons (FunnyStep.left f b) xs)) =
          C.comp (G.map (funnyLeftStep f b)) (G.map (Quot.mk _ xs)) :=
        G.map_comp (funnyLeftStep f b) (Quot.mk _ xs)
      rw [h1, h2]
      exact comp_heq (congrFun hobj _) (congrFun hobj _) (congrFun hobj _) (hL f b) ih
    | right a g =>
      rename_i r b₁ b₂
      have h1 : F.map (Quot.mk (@FunnyRel A B (a, b₁) r) (FunnyPath.cons (FunnyStep.right a g) xs)) =
          C.comp (F.map (funnyRightStep a g)) (F.map (Quot.mk _ xs)) :=
        F.map_comp (funnyRightStep a g) (Quot.mk _ xs)
      have h2 : G.map (Quot.mk (@FunnyRel A B (a, b₁) r) (FunnyPath.cons (FunnyStep.right a g) xs)) =
          C.comp (G.map (funnyRightStep a g)) (G.map (Quot.mk _ xs)) :=
        G.map_comp (funnyRightStep a g) (Quot.mk _ xs)
      rw [h1, h2]
      exact comp_heq (congrFun hobj _) (congrFun hobj _) (congrFun hobj _) (hR a g) ih

def funnyLiftPath {A B C : SmallCat}
    (ob : A.Obj → B.Obj → C.Obj)
    (onL : ∀ {a₁ a₂ : A.Obj}, A.Hom a₁ a₂ → (b : B.Obj) → C.Hom (ob a₁ b) (ob a₂ b))
    (onR : ∀ {b₁ b₂ : B.Obj} (a : A.Obj), B.Hom b₁ b₂ → C.Hom (ob a b₁) (ob a b₂)) :
    ∀ {p q : A.Obj × B.Obj}, FunnyPath A B p q → C.Hom (ob p.1 p.2) (ob q.1 q.2)
  | _, _, .nil => C.id _
  | _, _, .cons (.left f b) xs => C.comp (onL f b) (funnyLiftPath ob onL onR xs)
  | _, _, .cons (.right a g) xs => C.comp (onR a g) (funnyLiftPath ob onL onR xs)

lemma funnyLiftPath_append {A B C : SmallCat}
    (ob : A.Obj → B.Obj → C.Obj)
    (onL : ∀ {a₁ a₂ : A.Obj}, A.Hom a₁ a₂ → (b : B.Obj) → C.Hom (ob a₁ b) (ob a₂ b))
    (onR : ∀ {b₁ b₂ : B.Obj} (a : A.Obj), B.Hom b₁ b₂ → C.Hom (ob a b₁) (ob a b₂))
    {p q r : A.Obj × B.Obj} (xs : FunnyPath A B p q) (ys : FunnyPath A B q r) :
    funnyLiftPath ob onL onR (xs.append ys) =
      C.comp (funnyLiftPath ob onL onR xs) (funnyLiftPath ob onL onR ys) := by
  induction xs with
  | nil => exact (C.id_comp _).symm
  | cons s xs ih =>
    cases s with
    | left f b =>
      change C.comp (onL f b) (funnyLiftPath ob onL onR (xs.append ys)) =
        C.comp (C.comp (onL f b) (funnyLiftPath ob onL onR xs)) (funnyLiftPath ob onL onR ys)
      rw [ih ys, C.comp_assoc]
    | right a g =>
      change C.comp (onR a g) (funnyLiftPath ob onL onR (xs.append ys)) =
        C.comp (C.comp (onR a g) (funnyLiftPath ob onL onR xs)) (funnyLiftPath ob onL onR ys)
      rw [ih ys, C.comp_assoc]

/-- Universal property of `funnyProd A B`: build a functor out of `A □ B` from separate actions. -/
def funnyLift {A B C : SmallCat}
    (ob : A.Obj → B.Obj → C.Obj)
    (onL : ∀ {a₁ a₂ : A.Obj}, A.Hom a₁ a₂ → (b : B.Obj) → C.Hom (ob a₁ b) (ob a₂ b))
    (onR : ∀ {b₁ b₂ : B.Obj} (a : A.Obj), B.Hom b₁ b₂ → C.Hom (ob a b₁) (ob a b₂))
    (idL : ∀ a b, onL (A.id a) b = C.id (ob a b))
    (compL : ∀ {a₁ a₂ a₃} (f : A.Hom a₁ a₂) (f' : A.Hom a₂ a₃) (b : B.Obj),
      onL (A.comp f f') b = C.comp (onL f b) (onL f' b))
    (idR : ∀ a b, onR a (B.id b) = C.id (ob a b))
    (compR : ∀ {b₁ b₂ b₃} (a : A.Obj) (g : B.Hom b₁ b₂) (g' : B.Hom b₂ b₃),
      onR a (B.comp g g') = C.comp (onR a g) (onR a g')) :
    CatFunctor (funnyProd A B) C where
  obj p := ob p.1 p.2
  map := Quot.lift (funnyLiftPath ob onL onR) (fun _ _ r => by
    induction r with
    | id_left a b =>
      change C.comp (onL (A.id a) b) (C.id (ob a b)) = C.id (ob a b)
      rw [idL, C.id_comp]
    | comp_left f f' b =>
      change C.comp (onL f b) (C.comp (onL f' b) (C.id _)) = C.comp (onL (A.comp f f') b) (C.id _)
      rw [compL, C.comp_id, C.comp_id]
    | id_right a b =>
      change C.comp (onR a (B.id b)) (C.id (ob a b)) = C.id (ob a b)
      rw [idR, C.id_comp]
    | comp_right a g g' =>
      change C.comp (onR a g) (C.comp (onR a g') (C.id _)) = C.comp (onR a (B.comp g g')) (C.id _)
      rw [compR, C.comp_id, C.comp_id]
    | append_left xs _ ih => rw [funnyLiftPath_append, funnyLiftPath_append, ih]
    | append_right ys _ ih => rw [funnyLiftPath_append, funnyLiftPath_append, ih])
  map_id _ := rfl
  map_comp f₁ f₂ := by
    induction f₁ using Quot.ind with | _ xs =>
    induction f₂ using Quot.ind with | _ ys =>
    exact funnyLiftPath_append ob onL onR xs ys

lemma funnyMap_id_left {A B : SmallCat} (a : A.Obj) (b : B.Obj) :
    funnyLeftStep (A := A) (B := B) (A.id a) b = (funnyProd A B).id (a, b) :=
  Quot.sound (FunnyRel.id_left a b)

lemma funnyMap_comp_left {A B : SmallCat} {a₁ a₂ a₃ : A.Obj}
    (f : A.Hom a₁ a₂) (f' : A.Hom a₂ a₃) (b : B.Obj) :
    funnyLeftStep (A := A) (B := B) (A.comp f f') b =
      (funnyProd A B).comp (funnyLeftStep f b) (funnyLeftStep f' b) :=
  (Quot.sound (FunnyRel.comp_left f f' b)).symm

lemma funnyMap_id_right {A B : SmallCat} (a : A.Obj) (b : B.Obj) :
    funnyRightStep (A := A) (B := B) a (B.id b) = (funnyProd A B).id (a, b) :=
  Quot.sound (FunnyRel.id_right a b)

lemma funnyMap_comp_right {A B : SmallCat} (a : A.Obj) {b₁ b₂ b₃ : B.Obj}
    (g : B.Hom b₁ b₂) (g' : B.Hom b₂ b₃) :
    funnyRightStep (A := A) (B := B) a (B.comp g g') =
      (funnyProd A B).comp (funnyRightStep a g) (funnyRightStep a g') :=
  (Quot.sound (FunnyRel.comp_right a g g')).symm

def funnyMap {A A' B B' : SmallCat} (f : CatFunctor A A') (g : CatFunctor B B') :
    CatFunctor (funnyProd A B) (funnyProd A' B') :=
  funnyLift
    (fun a b => (f.obj a, g.obj b))
    (fun m b => funnyLeftStep (f.map m) (g.obj b))
    (fun a n => funnyRightStep (f.obj a) (g.map n))
    (fun a b => by rw [f.map_id]; exact funnyMap_id_left _ _)
    (fun m₁ m₂ b => by rw [f.map_comp]; exact funnyMap_comp_left _ _ _)
    (fun a b => by rw [g.map_id]; exact funnyMap_id_right _ _)
    (fun a n₁ n₂ => by rw [g.map_comp]; exact funnyMap_comp_right _ _ _)

lemma funnyMap_left {A A' B B' : SmallCat} (f : CatFunctor A A') (g : CatFunctor B B')
    {a₁ a₂ : A.Obj} (m : A.Hom a₁ a₂) (b : B.Obj) :
    (funnyMap f g).map (funnyLeftStep m b) = funnyLeftStep (f.map m) (g.obj b) := by
  exact (funnyProd A' B').comp_id (funnyLeftStep (f.map m) (g.obj b))

lemma funnyMap_right {A A' B B' : SmallCat} (f : CatFunctor A A') (g : CatFunctor B B')
    (a : A.Obj) {b₁ b₂ : B.Obj} (n : B.Hom b₁ b₂) :
    (funnyMap f g).map (funnyRightStep a n) = funnyRightStep (f.obj a) (g.map n) := by
  exact (funnyProd A' B').comp_id (funnyRightStep (f.obj a) (g.map n))

def funnyAssocToL (A B C : SmallCat) (c : C.Obj) :
    CatFunctor (funnyProd A B) (funnyProd A (funnyProd B C)) :=
  funnyLift (C := funnyProd A (funnyProd B C))
    (fun a b => (a, (b, c)))
    (fun f b => funnyLeftStep (A := A) (B := funnyProd B C) f (b, c))
    (fun a g => funnyRightStep (A := A) (B := funnyProd B C) a (funnyLeftStep g c))
    (fun a b => funnyMap_id_left (A := A) (B := funnyProd B C) a (b, c))
    (fun f₁ f₂ b => funnyMap_comp_left (A := A) (B := funnyProd B C) f₁ f₂ (b, c))
    (fun a b => by
      rw [funnyMap_id_left b c]
      exact funnyMap_id_right (A := A) (B := funnyProd B C) a (b, c))
    (fun a g₁ g₂ => by
      rw [funnyMap_comp_left g₁ g₂ c]
      exact funnyMap_comp_right (A := A) (B := funnyProd B C) a _ _)

def funnyAssocTo (A B C : SmallCat) :
    CatFunctor (funnyProd (funnyProd A B) C) (funnyProd A (funnyProd B C)) :=
  funnyLift (C := funnyProd A (funnyProd B C))
    (fun p c => (p.1, (p.2, c)))
    (fun m c => (funnyAssocToL A B C c).map m)
    (fun p h => funnyRightStep (A := A) (B := funnyProd B C) p.1 (funnyRightStep p.2 h))
    (fun p c => (funnyAssocToL A B C c).map_id p)
    (fun m₁ m₂ c => (funnyAssocToL A B C c).map_comp m₁ m₂)
    (fun p c => by
      rw [funnyMap_id_right p.2 c]
      exact funnyMap_id_right (A := A) (B := funnyProd B C) p.1 (p.2, c))
    (fun p h₁ h₂ => by
      rw [funnyMap_comp_right p.2 h₁ h₂]
      exact funnyMap_comp_right (A := A) (B := funnyProd B C) p.1 _ _)

lemma funnyAssocTo_left {A B C : SmallCat} {p₁ p₂ : (funnyProd A B).Obj}
    (m : (funnyProd A B).Hom p₁ p₂) (c : C.Obj) :
    (funnyAssocTo A B C).map (funnyLeftStep (A := funnyProd A B) (B := C) m c) =
      (funnyAssocToL A B C c).map m :=
  (funnyProd A (funnyProd B C)).comp_id ((funnyAssocToL A B C c).map m)

lemma funnyAssocTo_left1 {A B C : SmallCat} {a₁ a₂ : A.Obj}
    (f : A.Hom a₁ a₂) (b : B.Obj) (c : C.Obj) :
    (funnyAssocTo A B C).map
        (funnyLeftStep (A := funnyProd A B) (B := C) (funnyLeftStep f b) c) =
      funnyLeftStep (A := A) (B := funnyProd B C) f (b, c) := by
  erw [funnyAssocTo_left]
  exact (funnyProd A (funnyProd B C)).comp_id
    (funnyLeftStep (A := A) (B := funnyProd B C) f (b, c))

lemma funnyAssocTo_left2 {A B C : SmallCat} (a : A.Obj) {b₁ b₂ : B.Obj}
    (g : B.Hom b₁ b₂) (c : C.Obj) :
    (funnyAssocTo A B C).map
        (funnyLeftStep (A := funnyProd A B) (B := C) (funnyRightStep a g) c) =
      funnyRightStep (A := A) (B := funnyProd B C) a (funnyLeftStep g c) := by
  erw [funnyAssocTo_left]
  exact (funnyProd A (funnyProd B C)).comp_id
    (funnyRightStep (A := A) (B := funnyProd B C) a (funnyLeftStep g c))

lemma funnyAssocTo_right {A B C : SmallCat} (p : (funnyProd A B).Obj)
    {c₁ c₂ : C.Obj} (h : C.Hom c₁ c₂) :
    (funnyAssocTo A B C).map (funnyRightStep (A := funnyProd A B) (B := C) p h) =
      funnyRightStep (A := A) (B := funnyProd B C) p.1 (funnyRightStep p.2 h) :=
  (funnyProd A (funnyProd B C)).comp_id
    (funnyRightStep (A := A) (B := funnyProd B C) p.1 (funnyRightStep p.2 h))

def funnyAssocInvR (A B C : SmallCat) (a : A.Obj) :
    CatFunctor (funnyProd B C) (funnyProd (funnyProd A B) C) :=
  funnyLift (C := funnyProd (funnyProd A B) C)
    (fun b c => ((a, b), c))
    (fun g c => funnyLeftStep (A := funnyProd A B) (B := C) (funnyRightStep a g) c)
    (fun b h => funnyRightStep (A := funnyProd A B) (B := C) (a, b) h)
    (fun b c => by
      rw [funnyMap_id_right a b]
      exact funnyMap_id_left (A := funnyProd A B) (B := C) (a, b) c)
    (fun g₁ g₂ c => by
      rw [funnyMap_comp_right a g₁ g₂]
      exact funnyMap_comp_left (A := funnyProd A B) (B := C) _ _ c)
    (fun b c => funnyMap_id_right (A := funnyProd A B) (B := C) (a, b) c)
    (fun b h₁ h₂ => funnyMap_comp_right (A := funnyProd A B) (B := C) (a, b) h₁ h₂)

def funnyAssocInv (A B C : SmallCat) :
    CatFunctor (funnyProd A (funnyProd B C)) (funnyProd (funnyProd A B) C) :=
  funnyLift (C := funnyProd (funnyProd A B) C)
    (fun a q => ((a, q.1), q.2))
    (fun f q => funnyLeftStep (A := funnyProd A B) (B := C) (funnyLeftStep f q.1) q.2)
    (fun a m => (funnyAssocInvR A B C a).map m)
    (fun a q => by
      rw [funnyMap_id_left a q.1]
      exact funnyMap_id_left (A := funnyProd A B) (B := C) (a, q.1) q.2)
    (fun f₁ f₂ q => by
      rw [funnyMap_comp_left f₁ f₂ q.1]
      exact funnyMap_comp_left (A := funnyProd A B) (B := C) _ _ q.2)
    (fun a q => (funnyAssocInvR A B C a).map_id q)
    (fun a m₁ m₂ => (funnyAssocInvR A B C a).map_comp m₁ m₂)

lemma funnyAssocInv_left {A B C : SmallCat} {a₁ a₂ : A.Obj}
    (f : A.Hom a₁ a₂) (q : (funnyProd B C).Obj) :
    (funnyAssocInv A B C).map (funnyLeftStep (A := A) (B := funnyProd B C) f q) =
      funnyLeftStep (A := funnyProd A B) (B := C) (funnyLeftStep f q.1) q.2 :=
  (funnyProd (funnyProd A B) C).comp_id
    (funnyLeftStep (A := funnyProd A B) (B := C) (funnyLeftStep f q.1) q.2)

lemma funnyAssocInv_right {A B C : SmallCat} (a : A.Obj) {q₁ q₂ : (funnyProd B C).Obj}
    (m : (funnyProd B C).Hom q₁ q₂) :
    (funnyAssocInv A B C).map (funnyRightStep (A := A) (B := funnyProd B C) a m) =
      (funnyAssocInvR A B C a).map m :=
  (funnyProd (funnyProd A B) C).comp_id ((funnyAssocInvR A B C a).map m)

lemma funnyAssocInv_right1 {A B C : SmallCat} (a : A.Obj) {b₁ b₂ : B.Obj}
    (g : B.Hom b₁ b₂) (c : C.Obj) :
    (funnyAssocInv A B C).map
        (funnyRightStep (A := A) (B := funnyProd B C) a (funnyLeftStep g c)) =
      funnyLeftStep (A := funnyProd A B) (B := C) (funnyRightStep a g) c := by
  erw [funnyAssocInv_right]
  exact (funnyProd (funnyProd A B) C).comp_id
    (funnyLeftStep (A := funnyProd A B) (B := C) (funnyRightStep a g) c)

lemma funnyAssocInv_right2 {A B C : SmallCat} (a : A.Obj) (b : B.Obj)
    {c₁ c₂ : C.Obj} (h : C.Hom c₁ c₂) :
    (funnyAssocInv A B C).map
        (funnyRightStep (A := A) (B := funnyProd B C) a (funnyRightStep b h)) =
      funnyRightStep (A := funnyProd A B) (B := C) (a, b) h := by
  erw [funnyAssocInv_right]
  exact (funnyProd (funnyProd A B) C).comp_id
    (funnyRightStep (A := funnyProd A B) (B := C) (a, b) h)

/-- Helper: two functors out of `funnyProd (funnyProd A B) C` are equal if they agree on
    objects and the 3 generating step types. -/
lemma funnyFunctor3_ext {A B C D : SmallCat}
    {F G : CatFunctor (funnyProd (funnyProd A B) C) D}
    (hobj : F.obj = G.obj)
    (h1 : ∀ {a₁ a₂ : A.Obj} (f : A.Hom a₁ a₂) (b : B.Obj) (c : C.Obj),
      HEq (F.map (funnyLeftStep (funnyLeftStep f b) c))
          (G.map (funnyLeftStep (funnyLeftStep f b) c)))
    (h2 : ∀ (a : A.Obj) {b₁ b₂ : B.Obj} (g : B.Hom b₁ b₂) (c : C.Obj),
      HEq (F.map (funnyLeftStep (funnyRightStep a g) c))
          (G.map (funnyLeftStep (funnyRightStep a g) c)))
    (h3 : ∀ (a : A.Obj) (b : B.Obj) {c₁ c₂ : C.Obj} (h : C.Hom c₁ c₂),
      HEq (F.map (funnyRightStep (a, b) h)) (G.map (funnyRightStep (a, b) h))) :
    F = G := by
  apply funnyFunctor_ext hobj
  · intro p q m c
    let emb : CatFunctor (funnyProd A B) (funnyProd (funnyProd A B) C) :=
      { obj := fun r => (r, c)
        map := fun k => funnyLeftStep k c
        map_id := fun r => funnyMap_id_left r c
        map_comp := fun k₁ k₂ => funnyMap_comp_left k₁ k₂ c }
    have hE : CatFunctor.comp emb F = CatFunctor.comp emb G := by
      apply funnyFunctor_ext
      · funext r; exact congrFun hobj (r, c)
      · intro a₁ a₂ f b; exact h1 f b c
      · intro a b₁ b₂ g; exact h2 a g c
    exact catFunctor_map_heq hE m
  · intro ⟨a, b⟩ c₁ c₂ h; exact h3 a b h

lemma funnyFunctor3R_ext {A B C D : SmallCat}
    {F G : CatFunctor (funnyProd A (funnyProd B C)) D}
    (hobj : F.obj = G.obj)
    (h1 : ∀ {a₁ a₂ : A.Obj} (f : A.Hom a₁ a₂) (b : B.Obj) (c : C.Obj),
      HEq (F.map (funnyLeftStep f (b, c)))
          (G.map (funnyLeftStep f (b, c))))
    (h2 : ∀ (a : A.Obj) {b₁ b₂ : B.Obj} (g : B.Hom b₁ b₂) (c : C.Obj),
      HEq (F.map (funnyRightStep a (funnyLeftStep g c)))
          (G.map (funnyRightStep a (funnyLeftStep g c))))
    (h3 : ∀ (a : A.Obj) (b : B.Obj) {c₁ c₂ : C.Obj} (h : C.Hom c₁ c₂),
      HEq (F.map (funnyRightStep a (funnyRightStep b h)))
          (G.map (funnyRightStep a (funnyRightStep b h)))) :
    F = G := by
  apply funnyFunctor_ext hobj
  · intro a₁ a₂ f ⟨b, c⟩; exact h1 f b c
  · intro a p q m
    let emb : CatFunctor (funnyProd B C) (funnyProd A (funnyProd B C)) :=
      { obj := fun r => (a, r)
        map := fun k => funnyRightStep a k
        map_id := fun r => funnyMap_id_right a r
        map_comp := fun k₁ k₂ => funnyMap_comp_right a k₁ k₂ }
    have hE : CatFunctor.comp emb F = CatFunctor.comp emb G := by
      apply funnyFunctor_ext
      · funext r; exact congrFun hobj (a, r)
      · intro b₁ b₂ g c; exact h2 a g c
      · intro b c₁ c₂ h; exact h3 a b h
    exact catFunctor_map_heq hE m

def funnyAssoc (A B C : SmallCat) :
    CatIso (funnyProd (funnyProd A B) C) (funnyProd A (funnyProd B C)) where
  toFun := funnyAssocTo A B C
  invFun := funnyAssocInv A B C
  left_inv := by
    apply funnyFunctor3_ext
    · funext ⟨⟨a, b⟩, c⟩; rfl
    · intro a₁ a₂ f b c
      dsimp [CatFunctor.comp]; erw [funnyAssocTo_left1, funnyAssocInv_left]; exact HEq.rfl
    · intro a b₁ b₂ g c
      dsimp [CatFunctor.comp]; erw [funnyAssocTo_left2, funnyAssocInv_right1]; exact HEq.rfl
    · intro a b c₁ c₂ h
      dsimp [CatFunctor.comp]; erw [funnyAssocTo_right, funnyAssocInv_right2]; exact HEq.rfl
  right_inv := by
    apply funnyFunctor3R_ext
    · funext ⟨a, ⟨b, c⟩⟩; rfl
    · intro a₁ a₂ f b c
      dsimp [CatFunctor.comp]; erw [funnyAssocInv_left, funnyAssocTo_left1]; exact HEq.rfl
    · intro a b₁ b₂ g c
      dsimp [CatFunctor.comp]; erw [funnyAssocInv_right1, funnyAssocTo_left2]; exact HEq.rfl
    · intro a b c₁ c₂ h
      dsimp [CatFunctor.comp]; erw [funnyAssocInv_right2, funnyAssocTo_right]; exact HEq.rfl

def funnyLeftUnitorTo (A : SmallCat) : CatFunctor (funnyProd terminalCat A) A :=
  funnyLift (fun _ a => a) (fun _ a => A.id a) (fun _ f => f)
    (fun _ _ => rfl) (fun _ _ a => (A.id_comp (A.id a)).symm)
    (fun _ _ => rfl) (fun _ _ _ => rfl)

lemma funnyLeftUnitorTo_left (A : SmallCat) (a : A.Obj) :
    (funnyLeftUnitorTo A).map
        (funnyLeftStep (A := terminalCat) (B := A) (a₁ := PUnit.unit) (a₂ := PUnit.unit)
          PUnit.unit a) =
      A.id a :=
  A.comp_id (A.id a)

lemma funnyLeftUnitorTo_right (A : SmallCat) {a₁ a₂ : A.Obj} (f : A.Hom a₁ a₂) :
    (funnyLeftUnitorTo A).map (funnyRightStep (A := terminalCat) (B := A) PUnit.unit f) = f :=
  A.comp_id _

def funnyLeftUnitor (A : SmallCat) : CatIso (funnyProd terminalCat A) A where
  toFun := funnyLeftUnitorTo A
  invFun :=
    { obj := fun a => (PUnit.unit, a)
      map := fun f => funnyRightStep (A := terminalCat) (B := A) PUnit.unit f
      map_id := fun a => funnyMap_id_right (A := terminalCat) (B := A) PUnit.unit a
      map_comp := fun f g => funnyMap_comp_right (A := terminalCat) (B := A) PUnit.unit f g }
  left_inv := by
    apply funnyFunctor_ext
    · funext ⟨⟨⟩, a⟩; rfl
    · intro ⟨⟩ ⟨⟩ ⟨⟩ a
      dsimp [CatFunctor.comp]
      rw [funnyLeftUnitorTo_left]
      exact heq_of_eq ((funnyMap_id_right (A := terminalCat) PUnit.unit a).trans
        (funnyMap_id_left (A := terminalCat) PUnit.unit a).symm)
    · intro ⟨⟩ a₁ a₂ f
      dsimp [CatFunctor.comp]; erw [funnyLeftUnitorTo_right]; exact HEq.rfl
  right_inv := by
    apply CatFunctor.ext (by rfl)
    intro a₁ a₂ f
    change (funnyLeftUnitorTo A).map (funnyRightStep PUnit.unit f) ≍ f; rw [funnyLeftUnitorTo_right]; exact HEq.rfl

def funnyRightUnitorTo (A : SmallCat) : CatFunctor (funnyProd A terminalCat) A :=
  funnyLift (fun a _ => a) (fun f _ => f) (fun a _ => A.id a)
    (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ => rfl) (fun a _ _ => (A.id_comp (A.id a)).symm)

lemma funnyRightUnitorTo_left (A : SmallCat) {a₁ a₂ : A.Obj} (f : A.Hom a₁ a₂) :
    (funnyRightUnitorTo A).map (funnyLeftStep (A := A) (B := terminalCat) f PUnit.unit) = f :=
  A.comp_id _

lemma funnyRightUnitorTo_right (A : SmallCat) (a : A.Obj) :
    (funnyRightUnitorTo A).map
        (funnyRightStep (A := A) (B := terminalCat) (b₁ := PUnit.unit) (b₂ := PUnit.unit)
          a PUnit.unit) =
      A.id a :=
  A.comp_id (A.id a)

def funnyRightUnitor (A : SmallCat) : CatIso (funnyProd A terminalCat) A where
  toFun := funnyRightUnitorTo A
  invFun :=
    { obj := fun a => (a, PUnit.unit)
      map := fun f => funnyLeftStep (A := A) (B := terminalCat) f PUnit.unit
      map_id := fun a => funnyMap_id_left (A := A) (B := terminalCat) a PUnit.unit
      map_comp := fun f g => funnyMap_comp_left (A := A) (B := terminalCat) f g PUnit.unit }
  left_inv := by
    apply funnyFunctor_ext
    · funext ⟨a, ⟨⟩⟩; rfl
    · intro a₁ a₂ f ⟨⟩
      dsimp [CatFunctor.comp]; erw [funnyRightUnitorTo_left]; exact HEq.rfl
    · intro a ⟨⟩ ⟨⟩ ⟨⟩
      dsimp [CatFunctor.comp]
      rw [funnyRightUnitorTo_right]
      exact heq_of_eq ((funnyMap_id_left (B := terminalCat) a PUnit.unit).trans
        (funnyMap_id_right (B := terminalCat) a PUnit.unit).symm)
  right_inv := by
    apply CatFunctor.ext (by rfl)
    intro a₁ a₂ f
    change (funnyRightUnitorTo A).map (funnyLeftStep f PUnit.unit) ≍ f; rw [funnyRightUnitorTo_left]; exact HEq.rfl

def funnyRAdjInv {A B C : SmallCat} (Ψ : CatFunctor A (funnyHom B C)) :
    CatFunctor (funnyProd A B) C :=
  funnyLift
    (fun a b => (Ψ.obj a).obj b)
    (fun f b => Ψ.map f b)
    (fun a g => (Ψ.obj a).map g)
    (fun a b => congrFun (Ψ.map_id a) b)
    (fun f₁ f₂ b => congrFun (Ψ.map_comp f₁ f₂) b)
    (fun a b => (Ψ.obj a).map_id b)
    (fun a g₁ g₂ => (Ψ.obj a).map_comp g₁ g₂)

def funnyRAdj (A B C : SmallCat) :
    CatFunctor (funnyProd A B) C ≃ CatFunctor A (funnyHom B C) where
  toFun Φ :=
    { obj := fun a =>
        { obj := fun b => Φ.obj (a, b)
          map := fun g => Φ.map (funnyRightStep a g)
          map_id := fun b => by rw [funnyMap_id_right a b]; exact Φ.map_id (a, b)
          map_comp := fun g₁ g₂ => by rw [funnyMap_comp_right a g₁ g₂]; exact Φ.map_comp _ _ }
      map := fun f b => Φ.map (funnyLeftStep f b)
      map_id := fun a => funext fun b => by rw [funnyMap_id_left a b]; exact Φ.map_id (a, b)
      map_comp := fun f₁ f₂ => funext fun b => by
        rw [funnyMap_comp_left f₁ f₂ b]; exact Φ.map_comp _ _ }
  invFun := funnyRAdjInv
  left_inv Φ := by
    apply funnyFunctor_ext (by rfl)
    · intro a₁ a₂ f b; exact heq_of_eq (C.comp_id _)
    · intro a b₁ b₂ g; exact heq_of_eq (C.comp_id _)
  right_inv Ψ := by
    apply CatFunctor.ext
    · funext a
      apply CatFunctor.ext (by rfl)
      intro b₁ b₂ g; exact heq_of_eq (C.comp_id _)
    · intro a₁ a₂ f
      have h1 : ∀ a, (let F : CatFunctor B C :=
          { obj := fun b => (funnyRAdjInv Ψ).obj (a, b)
            map := fun g => (funnyRAdjInv Ψ).map (funnyRightStep a g)
            map_id := fun b => by rw [funnyMap_id_right a b]; exact (funnyRAdjInv Ψ).map_id (a, b)
            map_comp := fun g₁ g₂ => by
              rw [funnyMap_comp_right a g₁ g₂]; exact (funnyRAdjInv Ψ).map_comp _ _ }
          F = Ψ.obj a) := fun a => by
        apply CatFunctor.ext (by rfl)
        intro b₁ b₂ g; exact heq_of_eq (C.comp_id _)
      apply funnyHom_heq (h1 a₁) (h1 a₂)
      intro b; exact heq_of_eq (C.comp_id _)

def funnyLAdjInv {A B C : SmallCat} (Ψ : CatFunctor B (funnyHom A C)) :
    CatFunctor (funnyProd A B) C :=
  funnyLift
    (fun a b => (Ψ.obj b).obj a)
    (fun f b => (Ψ.obj b).map f)
    (fun a g => Ψ.map g a)
    (fun a b => (Ψ.obj b).map_id a)
    (fun f₁ f₂ b => (Ψ.obj b).map_comp f₁ f₂)
    (fun a b => congrFun (Ψ.map_id b) a)
    (fun a g₁ g₂ => congrFun (Ψ.map_comp g₁ g₂) a)

def funnyLAdj (A B C : SmallCat) :
    CatFunctor (funnyProd A B) C ≃ CatFunctor B (funnyHom A C) where
  toFun Φ :=
    { obj := fun b =>
        { obj := fun a => Φ.obj (a, b)
          map := fun f => Φ.map (funnyLeftStep f b)
          map_id := fun a => by rw [funnyMap_id_left a b]; exact Φ.map_id (a, b)
          map_comp := fun f₁ f₂ => by rw [funnyMap_comp_left f₁ f₂ b]; exact Φ.map_comp _ _ }
      map := fun g a => Φ.map (funnyRightStep a g)
      map_id := fun b => funext fun a => by rw [funnyMap_id_right a b]; exact Φ.map_id (a, b)
      map_comp := fun g₁ g₂ => funext fun a => by
        rw [funnyMap_comp_right a g₁ g₂]; exact Φ.map_comp _ _ }
  invFun := funnyLAdjInv
  left_inv Φ := by
    apply funnyFunctor_ext (by rfl)
    · intro a₁ a₂ f b; exact heq_of_eq (C.comp_id _)
    · intro a b₁ b₂ g; exact heq_of_eq (C.comp_id _)
  right_inv Ψ := by
    apply CatFunctor.ext
    · funext b
      apply CatFunctor.ext (by rfl)
      intro a₁ a₂ f; exact heq_of_eq (C.comp_id _)
    · intro b₁ b₂ g
      have h1 : ∀ b, (let F : CatFunctor A C :=
          { obj := fun a => (funnyLAdjInv Ψ).obj (a, b)
            map := fun f => (funnyLAdjInv Ψ).map (funnyLeftStep f b)
            map_id := fun a => by rw [funnyMap_id_left a b]; exact (funnyLAdjInv Ψ).map_id (a, b)
            map_comp := fun f₁ f₂ => by
              rw [funnyMap_comp_left f₁ f₂ b]; exact (funnyLAdjInv Ψ).map_comp _ _ }
          F = Ψ.obj b) := fun b => by
        apply CatFunctor.ext (by rfl)
        intro a₁ a₂ f; exact heq_of_eq (C.comp_id _)
      apply funnyHom_heq (h1 b₁) (h1 b₂)
      intro a; exact heq_of_eq (C.comp_id _)

/-- The funny tensor product monoidal biclosed structure `M_funny` on `SmallCat`. -/
def M_funny : MonoidalBiclosedCat where
  tensor := funnyProd
  tensorMap := funnyMap
  tensorMap_id A B := by
    apply funnyFunctor_ext (by rfl)
    · intro a₁ a₂ f b; exact heq_of_eq (funnyMap_left _ _ f b)
    · intro a b₁ b₂ g; exact heq_of_eq (funnyMap_right _ _ a g)
  tensorMap_comp f₁ f₂ g₁ g₂ := by
    apply funnyFunctor_ext (by rfl)
    · intro a₁ a₂ m b
      dsimp [CatFunctor.comp]; erw [funnyMap_left]; exact HEq.rfl
    · intro a b₁ b₂ n
      dsimp [CatFunctor.comp]; erw [funnyMap_right]; exact HEq.rfl
  unit := terminalCat
  assoc := funnyAssoc
  assoc_nat f g h := by
    apply funnyFunctor3_ext
    · funext ⟨⟨a, b⟩, c⟩; rfl
    · intro a₁ a₂ m b c
      dsimp [CatFunctor.comp, funnyAssoc]
      erw [funnyMap_left, funnyMap_left, funnyAssocTo_left1]
      exact HEq.rfl
    · intro a b₁ b₂ n c
      dsimp [CatFunctor.comp, funnyAssoc]
      erw [funnyMap_left, funnyMap_right, funnyAssocTo_left2]
      exact HEq.rfl
    · intro a b c₁ c₂ k
      dsimp [CatFunctor.comp, funnyAssoc]
      erw [funnyMap_right, funnyAssocTo_right]
      exact HEq.rfl
  leftUnitor := funnyLeftUnitor
  leftUnitor_nat f := by
    apply funnyFunctor_ext
    · funext ⟨⟨⟩, a⟩; rfl
    · intro ⟨⟩ ⟨⟩ ⟨⟩ a
      dsimp [CatFunctor.comp, funnyLeftUnitor]
      erw [funnyMap_left, funnyLeftUnitorTo_left, funnyLeftUnitorTo_left, f.map_id]
      exact HEq.rfl
    · intro ⟨⟩ a₁ a₂ m
      dsimp [CatFunctor.comp, funnyLeftUnitor]
      erw [funnyMap_right, funnyLeftUnitorTo_right, funnyLeftUnitorTo_right]
      exact HEq.rfl
  rightUnitor := funnyRightUnitor
  rightUnitor_nat f := by
    apply funnyFunctor_ext
    · funext ⟨a, ⟨⟩⟩; rfl
    · intro a₁ a₂ m ⟨⟩
      dsimp [CatFunctor.comp, funnyRightUnitor]
      erw [funnyMap_left, funnyRightUnitorTo_left, funnyRightUnitorTo_left]
      exact HEq.rfl
    · intro a ⟨⟩ ⟨⟩ ⟨⟩
      dsimp [CatFunctor.comp, funnyRightUnitor]
      erw [funnyMap_right, funnyRightUnitorTo_right, funnyRightUnitorTo_right, f.map_id]
      exact HEq.rfl
  pentagon A B C D := by
    apply funnyFunctor_ext
    · funext ⟨⟨⟨a, b⟩, c⟩, d⟩; rfl
    · intro p q m d
      let emb : CatFunctor (funnyProd (funnyProd A B) C) (funnyProd (funnyProd (funnyProd A B) C) D) :=
        { obj := fun r => (r, d)
          map := fun k => funnyLeftStep k d
          map_id := fun r => funnyMap_id_left r d
          map_comp := fun k₁ k₂ => funnyMap_comp_left k₁ k₂ d }
      have h3 : CatFunctor.comp emb
          (CatFunctor.comp (funnyMap (funnyAssoc A B C).toFun (CatFunctor.id D))
            (CatFunctor.comp (funnyAssoc A (funnyProd B C) D).toFun
              (funnyMap (CatFunctor.id A) (funnyAssoc B C D).toFun))) =
          CatFunctor.comp emb
            (CatFunctor.comp (funnyAssoc (funnyProd A B) C D).toFun
              (funnyAssoc A B (funnyProd C D)).toFun) := by
        apply funnyFunctor3_ext
        · funext ⟨⟨a, b⟩, c⟩; rfl
        · intro a₁ a₂ f b c
          dsimp [CatFunctor.comp, CatFunctor.id, emb, funnyAssoc]
          erw [funnyMap_left]
          exact HEq.rfl
        · intro a b₁ b₂ g c
          dsimp [CatFunctor.comp, CatFunctor.id, emb, funnyAssoc]
          erw [funnyMap_left, funnyAssocTo_left2, funnyMap_right, funnyAssocTo_left1]
          exact HEq.rfl
        · intro a b c₁ c₂ k'
          dsimp [CatFunctor.comp, CatFunctor.id, emb, funnyAssoc]
          erw [funnyMap_left, funnyAssocTo_right, funnyAssocTo_left2, funnyMap_right]
          exact HEq.rfl
      exact catFunctor_map_heq h3 m
    · intro ⟨⟨a, b⟩, c⟩ d₁ d₂ k
      dsimp [CatFunctor.comp, CatFunctor.id, funnyAssoc]
      erw [funnyMap_right, funnyAssocTo_right]
      exact HEq.rfl
  triangle A B := by
    apply funnyFunctor3_ext
    · funext ⟨⟨a, ⟨⟩⟩, b⟩; dsimp [CatFunctor.comp, funnyMap, funnyLift, funnyAssoc, funnyAssocTo, funnyLeftUnitor, funnyLeftUnitorTo, funnyRightUnitor, funnyRightUnitorTo]; rfl
    · intro a₁ a₂ f ⟨⟩ b
      dsimp [CatFunctor.comp, funnyAssoc, funnyLeftUnitor, funnyRightUnitor]
      erw [funnyAssocTo_left1, funnyMap_left, funnyMap_left, funnyRightUnitorTo_left]
      exact HEq.rfl
    · intro a ⟨⟩ ⟨⟩ ⟨⟩ b
      dsimp [CatFunctor.comp, funnyAssoc, funnyLeftUnitor, funnyRightUnitor]
      erw [funnyAssocTo_left2, funnyMap_right, funnyLeftUnitorTo_left,
        funnyMap_left, funnyRightUnitorTo_right]
      exact heq_of_eq ((funnyMap_id_right a b).trans (funnyMap_id_left a b).symm)
    · intro a ⟨⟩ b₁ b₂ g
      dsimp [CatFunctor.comp, funnyAssoc, funnyLeftUnitor, funnyRightUnitor]
      erw [funnyAssocTo_right, funnyMap_right, funnyLeftUnitorTo_right, funnyMap_right]
      exact HEq.rfl
  rHom := funnyHom
  rAdj := funnyRAdj
  rAdj_nat f g := by
    apply CatFunctor.ext
    · funext a
      apply CatFunctor.ext (by rfl)
      intro b₁ b₂ m
      dsimp [funnyRAdj, CatFunctor.comp]; rw [funnyMap_right]; exact HEq.rfl
    · intro a₁ a₂ m
      have h1 : ∀ a, (funnyRAdj _ _ _ (CatFunctor.comp (funnyMap f (CatFunctor.id _)) g)).obj a =
          (CatFunctor.comp f (funnyRAdj _ _ _ g)).obj a := fun a => by
        apply CatFunctor.ext (by rfl)
        intro b₁ b₂ k; dsimp [funnyRAdj, CatFunctor.comp]; rw [funnyMap_right]; exact HEq.rfl
      apply funnyHom_heq (h1 a₁) (h1 a₂)
      intro b; dsimp [funnyRAdj, CatFunctor.comp]; rw [funnyMap_left]; exact HEq.rfl
  lHom := funnyHom
  lAdj := funnyLAdj
  lAdj_nat f g := by
    apply CatFunctor.ext
    · funext b
      apply CatFunctor.ext (by rfl)
      intro a₁ a₂ m
      dsimp [funnyLAdj, CatFunctor.comp]; rw [funnyMap_left]; exact HEq.rfl
    · intro b₁ b₂ m
      have h1 : ∀ b, (funnyLAdj _ _ _ (CatFunctor.comp (funnyMap (CatFunctor.id _) f) g)).obj b =
          (CatFunctor.comp f (funnyLAdj _ _ _ g)).obj b := fun b => by
        apply CatFunctor.ext (by rfl)
        intro a₁ a₂ k; dsimp [funnyLAdj, CatFunctor.comp]; rw [funnyMap_left]; exact HEq.rfl
      apply funnyHom_heq (h1 b₁) (h1 b₂)
      intro a; dsimp [funnyLAdj, CatFunctor.comp]; rw [funnyMap_right]; exact HEq.rfl

/-- A 4-object category with two distinct morphisms `(false,false) → (true,true)`,
    separating `funnyProd 2 2` from `cartProd 2 2`. -/
inductive NonCommSqHom : (Bool × Bool) → (Bool × Bool) → Type
  | id (p : Bool × Bool) : NonCommSqHom p p
  | h0 : NonCommSqHom (false, false) (true, false)
  | h1 : NonCommSqHom (false, true) (true, true)
  | v0 : NonCommSqHom (false, false) (false, true)
  | v1 : NonCommSqHom (true, false) (true, true)
  | diag (b : Bool) : NonCommSqHom (false, false) (true, true)

def NonCommSqHom.comp {p q r : Bool × Bool} :
    NonCommSqHom p q → NonCommSqHom q r → NonCommSqHom p r
  | .id _, g => g
  | f, .id _ => f
  | .h0, .v1 => .diag false
  | .v0, .h1 => .diag true

def nonCommSqCat : SmallCat where
  Obj := Bool × Bool
  Hom := NonCommSqHom
  id := NonCommSqHom.id
  comp := NonCommSqHom.comp
  id_comp _ := rfl
  comp_id f := by cases f <;> rfl
  comp_assoc f g h := by cases f <;> cases g <;> cases h <;> rfl

def nonCommSqSep : CatFunctor (funnyProd arrowCat arrowCat) nonCommSqCat :=
  funnyLift
    (fun a b => (a, b))
    (fun {a₁ a₂} f b => match a₁, a₂, f, b with
      | false, false, _, b => NonCommSqHom.id (false, b)
      | true, true, _, b => NonCommSqHom.id (true, b)
      | false, true, _, false => NonCommSqHom.h0
      | false, true, _, true => NonCommSqHom.h1
      | true, false, ⟨h⟩, _ => False.elim (by cases h with | inl h => cases h | inr h => cases h))
    (fun {b₁ b₂} a g => match a, b₁, b₂, g with
      | a, false, false, _ => NonCommSqHom.id (a, false)
      | a, true, true, _ => NonCommSqHom.id (a, true)
      | false, false, true, _ => NonCommSqHom.v0
      | true, false, true, _ => NonCommSqHom.v1
      | _, true, false, ⟨h⟩ => False.elim (by cases h with | inl h => cases h | inr h => cases h))
    (fun a b => by cases a <;> cases b <;> rfl)
    (fun {a₁ a₂ a₃} f f' b => by
      cases a₁ <;> cases a₂ <;> cases a₃ <;> cases b
      all_goals first
        | rfl
        | (rcases f with ⟨h⟩; cases h with | inl h => cases h | inr h => cases h)
        | (rcases f' with ⟨h⟩; cases h with | inl h => cases h | inr h => cases h))
    (fun a b => by cases a <;> cases b <;> rfl)
    (fun {b₁ b₂ b₃} a g g' => by
      cases a <;> cases b₁ <;> cases b₂ <;> cases b₃
      all_goals first
        | rfl
        | (rcases g with ⟨h⟩; cases h with | inl h => cases h | inr h => cases h)
        | (rcases g' with ⟨h⟩; cases h with | inl h => cases h | inr h => cases h))

lemma funnyProd_arrow_not_comm :
    (funnyProd arrowCat arrowCat).comp
      (funnyLeftStep (B := arrowCat) arrowHom01 false)
      (funnyRightStep (A := arrowCat) true arrowHom01) ≠
    (funnyProd arrowCat arrowCat).comp
      (funnyRightStep (A := arrowCat) false arrowHom01)
      (funnyLeftStep (B := arrowCat) arrowHom01 true) := by
  intro heq
  have h := congrArg nonCommSqSep.map heq
  change NonCommSqHom.diag false = NonCommSqHom.diag true at h
  cases h

lemma not_strongMonoidalIso_cart_funny : IsEmpty (StrongMonoidalIsoId M_cart M_funny) := by
  refine ⟨fun S => ?_⟩
  let e : CatIso (cartProd arrowCat arrowCat) (funnyProd arrowCat arrowCat) :=
    S.tensorIso arrowCat arrowCat
  let m₁ := (funnyProd arrowCat arrowCat).comp
    (funnyLeftStep (B := arrowCat) arrowHom01 false)
    (funnyRightStep (A := arrowCat) true arrowHom01)
  let m₂ := (funnyProd arrowCat arrowCat).comp
    (funnyRightStep (A := arrowCat) false arrowHom01)
    (funnyLeftStep (B := arrowCat) arrowHom01 true)
  have h1 : e.invFun.map m₁ = e.invFun.map m₂ := by
    cases e.invFun.map m₁ with | mk a₁ b₁ =>
    cases e.invFun.map m₂ with | mk a₂ b₂ =>
    cases a₁; cases b₁; cases a₂; cases b₂; rfl
  have h2 : HEq (e.toFun.map (e.invFun.map m₁)) (e.toFun.map (e.invFun.map m₂)) := by
    rw [h1]
  have h3 : HEq (e.toFun.map (e.invFun.map m₁)) m₁ := catFunctor_map_heq e.right_inv m₁
  have h4 : HEq (e.toFun.map (e.invFun.map m₂)) m₂ := catFunctor_map_heq e.right_inv m₂
  exact funnyProd_arrow_not_comm (eq_of_heq (h3.symm.trans (h2.trans h4)))


/-! ## Section 3: Left-adjoint endofunctors, colimit preservation, and 2-step presentation -/

/-- An endofunctor on `SmallCat` equipped with a right adjoint. -/
structure LeftAdjointEndo where
  obj : SmallCat → SmallCat
  map : ∀ {A B : SmallCat}, CatFunctor A B → CatFunctor (obj A) (obj B)
  map_id : ∀ (A : SmallCat), map (CatFunctor.id A) = CatFunctor.id (obj A)
  map_comp : ∀ {A B C : SmallCat} (f : CatFunctor A B) (g : CatFunctor B C),
    map (CatFunctor.comp f g) = CatFunctor.comp (map f) (map g)
  rObj : SmallCat → SmallCat
  adj : ∀ (A C : SmallCat), CatFunctor (obj A) C ≃ CatFunctor A (rObj C)
  adj_nat : ∀ {A₁ A₂ C : SmallCat} (f : CatFunctor A₁ A₂) (g : CatFunctor (obj A₂) C),
    adj A₁ C (CatFunctor.comp (map f) g) = CatFunctor.comp f (adj A₂ C g)

def LeftAdjointEndo.ofRightTensor (M : MonoidalBiclosedCat) (B : SmallCat) : LeftAdjointEndo where
  obj A := M.tensor A B
  map f := M.tensorMap f (CatFunctor.id B)
  map_id A := M.tensorMap_id A B
  map_comp f g := by
    have h := M.tensorMap_comp f g (CatFunctor.id B) (CatFunctor.id B)
    rw [catFunctor_id_comp] at h
    exact h
  rObj C := M.rHom B C
  adj A C := M.rAdj A B C
  adj_nat f g := M.rAdj_nat f g

def LeftAdjointEndo.ofLeftTensor (M : MonoidalBiclosedCat) (A : SmallCat) : LeftAdjointEndo where
  obj B := M.tensor A B
  map g := M.tensorMap (CatFunctor.id A) g
  map_id B := M.tensorMap_id A B
  map_comp f g := by
    have h := M.tensorMap_comp (CatFunctor.id A) (CatFunctor.id A) f g
    rw [catFunctor_id_comp] at h
    exact h
  rObj C := M.lHom A C
  adj B C := M.lAdj A B C
  adj_nat f g := M.lAdj_nat f g

def LeftAdjointEndo.mapIso (L : LeftAdjointEndo) {A B : SmallCat} (e : CatIso A B) :
    CatIso (L.obj A) (L.obj B) where
  toFun := L.map e.toFun
  invFun := L.map e.invFun
  left_inv := by rw [← L.map_comp, e.left_inv, L.map_id]
  right_inv := by rw [← L.map_comp, e.right_inv, L.map_id]

/-- Every `LeftAdjointEndo` preserves small coproducts. -/
def LeftAdjointEndo.coprodIso (L : LeftAdjointEndo) (I : Type) (F : I → SmallCat) :
    CatIso (coprodCat I (fun i => L.obj (F i))) (L.obj (coprodCat I F)) where
  toFun := coprodDesc (fun i => L.map (coprodIn F i))
  invFun := (L.adj (coprodCat I F) (coprodCat I (fun i => L.obj (F i)))).symm
    (coprodDesc (fun i => L.adj (F i) _ (coprodIn (fun j => L.obj (F j)) i)))
  left_inv := by
    apply coprod_uniq
    intro i
    rw [← catFunctor_comp_assoc, coprodIn_desc, catFunctor_comp_id]
    apply (L.adj (F i) _).injective
    rw [L.adj_nat, Equiv.apply_symm_apply, coprodIn_desc]
  right_inv := by
    apply (L.adj (coprodCat I F) _).injective
    apply coprod_uniq
    intro i
    rw [← L.adj_nat, ← catFunctor_comp_assoc, ← L.adj_nat]
    have h1 : CatFunctor.comp (L.map (coprodIn F i))
        ((L.adj (coprodCat I F) (coprodCat I (fun j => L.obj (F j)))).symm
          (coprodDesc (fun j => L.adj (F j) _ (coprodIn (fun k => L.obj (F k)) j)))) =
        coprodIn (fun j => L.obj (F j)) i := by
      apply (L.adj (F i) _).injective
      rw [L.adj_nat, Equiv.apply_symm_apply, coprodIn_desc]
    rw [h1, coprodIn_desc, catFunctor_comp_id]

/-- Every `LeftAdjointEndo` preserves coequalizers. -/
def LeftAdjointEndo.coeqIso (L : LeftAdjointEndo) {A B : SmallCat} (u v : CatFunctor A B) :
    CatIso (coeqCat (L.map u) (L.map v)) (L.obj (coeqCat u v)) where
  toFun := coeqDesc (L.map (coeqProj u v)) (by
    rw [← L.map_comp, ← L.map_comp, coeqProj_eq])
  invFun := (L.adj (coeqCat u v) (coeqCat (L.map u) (L.map v))).symm
    (coeqDesc (L.adj B _ (coeqProj (L.map u) (L.map v))) (by
      rw [← L.adj_nat, ← L.adj_nat, coeqProj_eq]))
  left_inv := by
    apply coeq_uniq
    rw [← catFunctor_comp_assoc, coeqProj_desc, catFunctor_comp_id]
    apply (L.adj B _).injective
    rw [L.adj_nat, Equiv.apply_symm_apply, coeqProj_desc]
  right_inv := by
    apply (L.adj (coeqCat u v) _).injective
    apply coeq_uniq
    rw [← L.adj_nat, ← catFunctor_comp_assoc]
    have h1 : CatFunctor.comp (L.map (coeqProj u v))
        ((L.adj (coeqCat u v) (coeqCat (L.map u) (L.map v))).symm
          (coeqDesc (L.adj B _ (coeqProj (L.map u) (L.map v))) (by
            rw [← L.adj_nat, ← L.adj_nat, coeqProj_eq]))) =
        coeqProj (L.map u) (L.map v) := by
      apply (L.adj B _).injective
      rw [L.adj_nat, Equiv.apply_symm_apply, coeqProj_desc]
    rw [h1, coeqProj_desc, ← L.adj_nat, catFunctor_comp_id]

/-- Functoriality of `coprodCat` on componentwise isomorphisms. -/
def coprodCatIso {I : Type} {F G : I → SmallCat} (e : ∀ i, CatIso (F i) (G i)) :
    CatIso (coprodCat I F) (coprodCat I G) where
  toFun := coprodDesc (fun i => CatFunctor.comp (e i).toFun (coprodIn G i))
  invFun := coprodDesc (fun i => CatFunctor.comp (e i).invFun (coprodIn F i))
  left_inv := by
    apply coprod_uniq
    intro i
    rw [← catFunctor_comp_assoc, coprodIn_desc, catFunctor_comp_assoc, coprodIn_desc,
      ← catFunctor_comp_assoc, (e i).left_inv, catFunctor_id_comp, catFunctor_comp_id]
  right_inv := by
    apply coprod_uniq
    intro i
    rw [← catFunctor_comp_assoc, coprodIn_desc, catFunctor_comp_assoc, coprodIn_desc,
      ← catFunctor_comp_assoc, (e i).right_inv, catFunctor_id_comp, catFunctor_comp_id]

/-- Functoriality of `coeqCat` on isomorphisms intertwining parallel pairs. -/
def coeqCatIso {A₁ B₁ A₂ B₂ : SmallCat}
    {u₁ v₁ : CatFunctor A₁ B₁} {u₂ v₂ : CatFunctor A₂ B₂}
    (eA : CatIso A₁ A₂) (eB : CatIso B₁ B₂)
    (hu : CatFunctor.comp u₁ eB.toFun = CatFunctor.comp eA.toFun u₂)
    (hv : CatFunctor.comp v₁ eB.toFun = CatFunctor.comp eA.toFun v₂) :
    CatIso (coeqCat u₁ v₁) (coeqCat u₂ v₂) where
  toFun := coeqDesc (CatFunctor.comp eB.toFun (coeqProj u₂ v₂)) (by
    rw [← catFunctor_comp_assoc, ← catFunctor_comp_assoc, hu, hv,
      catFunctor_comp_assoc, catFunctor_comp_assoc, coeqProj_eq])
  invFun := coeqDesc (CatFunctor.comp eB.invFun (coeqProj u₁ v₁)) (by
    have hu' : CatFunctor.comp u₂ eB.invFun = CatFunctor.comp eA.invFun u₁ := by
      apply catIso_cancel_left eA
      rw [← catFunctor_comp_assoc, ← catFunctor_comp_assoc, eA.left_inv, catFunctor_id_comp]
      rw [← hu, catFunctor_comp_assoc, eB.left_inv, catFunctor_comp_id]
    have hv' : CatFunctor.comp v₂ eB.invFun = CatFunctor.comp eA.invFun v₁ := by
      apply catIso_cancel_left eA
      rw [← catFunctor_comp_assoc, ← catFunctor_comp_assoc, eA.left_inv, catFunctor_id_comp]
      rw [← hv, catFunctor_comp_assoc, eB.left_inv, catFunctor_comp_id]
    rw [← catFunctor_comp_assoc, ← catFunctor_comp_assoc, hu', hv',
      catFunctor_comp_assoc, catFunctor_comp_assoc, coeqProj_eq])
  left_inv := by
    apply coeq_uniq
    rw [← catFunctor_comp_assoc, coeqProj_desc, catFunctor_comp_assoc, coeqProj_desc,
      ← catFunctor_comp_assoc, eB.left_inv, catFunctor_id_comp, catFunctor_comp_id]
  right_inv := by
    apply coeq_uniq
    rw [← catFunctor_comp_assoc, coeqProj_desc, catFunctor_comp_assoc, coeqProj_desc,
      ← catFunctor_comp_assoc, eB.right_inv, catFunctor_id_comp, catFunctor_comp_id]

/-- A natural transformation between two `LeftAdjointEndo`s. -/
structure LeftAdjointNat (L₁ L₂ : LeftAdjointEndo) where
  app : ∀ (A : SmallCat), CatFunctor (L₁.obj A) (L₂.obj A)
  nat : ∀ {A B : SmallCat} (f : CatFunctor A B),
    CatFunctor.comp (L₁.map f) (app B) = CatFunctor.comp (app A) (L₂.map f)

lemma LeftAdjointNat.iso_coprod {L₁ L₂ : LeftAdjointEndo} (η : LeftAdjointNat L₁ L₂)
    (I : Type) (F : I → SmallCat)
    (hI : ∀ i, ∃ e : CatIso (L₁.obj (F i)) (L₂.obj (F i)), e.toFun = η.app (F i)) :
    ∃ e : CatIso (L₁.obj (coprodCat I F)) (L₂.obj (coprodCat I F)),
      e.toFun = η.app (coprodCat I F) := by
  let eComp : ∀ i, CatIso (L₁.obj (F i)) (L₂.obj (F i)) := fun i => Classical.choose (hI i)
  have heComp : ∀ i, (eComp i).toFun = η.app (F i) := fun i => Classical.choose_spec (hI i)
  let eC := coprodCatIso eComp
  let eFull := catIsoTrans (catIsoSymm (L₁.coprodIso I F)) (catIsoTrans eC (L₂.coprodIso I F))
  refine ⟨eFull, ?_⟩
  apply catIso_cancel_left (L₁.coprodIso I F)
  have hL : CatFunctor.comp (L₁.coprodIso I F).toFun eFull.toFun =
      CatFunctor.comp eC.toFun (L₂.coprodIso I F).toFun := by
    dsimp [eFull, catIsoTrans, catIsoSymm]
    rw [← catFunctor_comp_assoc, (L₁.coprodIso I F).left_inv, catFunctor_id_comp]
  rw [hL]
  apply coprod_uniq
  intro i
  rw [← catFunctor_comp_assoc, ← catFunctor_comp_assoc]
  dsimp [eC, coprodCatIso, LeftAdjointEndo.coprodIso]
  rw [coprodIn_desc, coprodIn_desc, catFunctor_comp_assoc, coprodIn_desc, heComp, η.nat]

lemma LeftAdjointNat.iso_coeq {L₁ L₂ : LeftAdjointEndo} (η : LeftAdjointNat L₁ L₂)
    {A B : SmallCat} (u v : CatFunctor A B)
    (hA : ∃ e : CatIso (L₁.obj A) (L₂.obj A), e.toFun = η.app A)
    (hB : ∃ e : CatIso (L₁.obj B) (L₂.obj B), e.toFun = η.app B) :
    ∃ e : CatIso (L₁.obj (coeqCat u v)) (L₂.obj (coeqCat u v)),
      e.toFun = η.app (coeqCat u v) := by
  rcases hA with ⟨eA, heA⟩
  rcases hB with ⟨eB, heB⟩
  let eC := coeqCatIso (u₁ := L₁.map u) (v₁ := L₁.map v) (u₂ := L₂.map u) (v₂ := L₂.map v) eA eB
    (by rw [heA, heB, η.nat]) (by rw [heA, heB, η.nat])
  let eFull := catIsoTrans (catIsoSymm (L₁.coeqIso u v)) (catIsoTrans eC (L₂.coeqIso u v))
  refine ⟨eFull, ?_⟩
  apply catIso_cancel_left (L₁.coeqIso u v)
  have hL : CatFunctor.comp (L₁.coeqIso u v).toFun eFull.toFun =
      CatFunctor.comp eC.toFun (L₂.coeqIso u v).toFun := by
    dsimp [eFull, catIsoTrans, catIsoSymm]
    rw [← catFunctor_comp_assoc, (L₁.coeqIso u v).left_inv, catFunctor_id_comp]
  rw [hL]
  apply coeq_uniq
  rw [← catFunctor_comp_assoc, ← catFunctor_comp_assoc]
  dsimp [eC, coeqCatIso, LeftAdjointEndo.coeqIso]
  rw [coeqProj_desc, coeqProj_desc, catFunctor_comp_assoc, coeqProj_desc, heB, η.nat]

/-! ### 2-step colimit presentation of every `A : SmallCat` from `terminalCat` and `arrowCat` -/

abbrev ArrIdx (A : SmallCat) : Type := Σ (p : A.Obj × A.Obj), A.Hom p.1 p.2

abbrev freeDomIdx (A : SmallCat) : Type := ArrIdx A ⊕ ArrIdx A
abbrev freeCodIdx (A : SmallCat) : Type := A.Obj ⊕ ArrIdx A

abbrev freeCodFam (A : SmallCat) : freeCodIdx A → SmallCat
  | Sum.inl _ => terminalCat
  | Sum.inr _ => arrowCat

def freeU (A : SmallCat) :
    CatFunctor (coprodCat (freeDomIdx A) (fun _ => terminalCat))
               (coprodCat (freeCodIdx A) (freeCodFam A)) :=
  coprodDesc fun
    | Sum.inl ⟨(a, _), _⟩ => coprodIn (freeCodFam A) (Sum.inl a)
    | Sum.inr ⟨(_, b), _⟩ => coprodIn (freeCodFam A) (Sum.inl b)

def freeV (A : SmallCat) :
    CatFunctor (coprodCat (freeDomIdx A) (fun _ => terminalCat))
               (coprodCat (freeCodIdx A) (freeCodFam A)) :=
  coprodDesc fun
    | Sum.inl e => CatFunctor.comp (constObj arrowCat false) (coprodIn (freeCodFam A) (Sum.inr e))
    | Sum.inr e => CatFunctor.comp (constObj arrowCat true) (coprodIn (freeCodFam A) (Sum.inr e))

abbrev freeCat (A : SmallCat) : SmallCat := coeqCat (freeU A) (freeV A)

def freeObj (A : SmallCat) (a : A.Obj) : (freeCat A).Obj :=
  (coeqProj (freeU A) (freeV A)).obj ⟨Sum.inl a, PUnit.unit⟩

lemma freeSrc_eq (A : SmallCat) (e : ArrIdx A) :
    (coeqProj (freeU A) (freeV A)).obj ⟨Sum.inr e, false⟩ = freeObj A e.1.1 := by
  have h := catFunctor_obj_eq (coeqProj_eq (freeU A) (freeV A)) ⟨Sum.inl e, PUnit.unit⟩
  exact h.symm

lemma freeTgt_eq (A : SmallCat) (e : ArrIdx A) :
    (coeqProj (freeU A) (freeV A)).obj ⟨Sum.inr e, true⟩ = freeObj A e.1.2 := by
  have h := catFunctor_obj_eq (coeqProj_eq (freeU A) (freeV A)) ⟨Sum.inr e, PUnit.unit⟩
  exact h.symm

lemma map_eq_rec_hom_heq {C D : SmallCat} (F : CatFunctor C D) {x₁ x₂ y₁ y₂ : C.Obj}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (f : C.Hom x₁ y₁) :
    HEq (F.map (hx ▸ hy ▸ f)) (F.map f) := by
  cases hx; cases hy; exact HEq.rfl

def freeArrow (A : SmallCat) {a b : A.Obj} (f : A.Hom a b) :
    (freeCat A).Hom (freeObj A a) (freeObj A b) :=
  let e : ArrIdx A := ⟨(a, b), f⟩
  let m : (freeCat A).Hom
      ((coeqProj (freeU A) (freeV A)).obj ⟨Sum.inr e, false⟩)
      ((coeqProj (freeU A) (freeV A)).obj ⟨Sum.inr e, true⟩) :=
    (coeqProj (freeU A) (freeV A)).map (CoprodHom.mk (F := freeCodFam A) (Sum.inr e) arrowHom01)
  (freeSrc_eq A e) ▸ (freeTgt_eq A e) ▸ m

abbrev relIdx (A : SmallCat) : Type :=
  A.Obj ⊕ (Σ (a b c : A.Obj), A.Hom a b × A.Hom b c)

def relU (A : SmallCat) :
    CatFunctor (coprodCat (relIdx A) (fun _ => arrowCat)) (freeCat A) :=
  coprodDesc fun
    | Sum.inl a => constHom (freeCat A) (freeArrow A (A.id a))
    | Sum.inr ⟨_, _, _, f, g⟩ => constHom (freeCat A) (freeArrow A (A.comp f g))

def relV (A : SmallCat) :
    CatFunctor (coprodCat (relIdx A) (fun _ => arrowCat)) (freeCat A) :=
  coprodDesc fun
    | Sum.inl a => constHom (freeCat A) ((freeCat A).id (freeObj A a))
    | Sum.inr ⟨_, _, _, f, g⟩ =>
        constHom (freeCat A) ((freeCat A).comp (freeArrow A f) (freeArrow A g))

abbrev presCat (A : SmallCat) : SmallCat := coeqCat (relU A) (relV A)

def evalFree (A : SmallCat) : CatFunctor (freeCat A) A :=
  coeqDesc
    (coprodDesc fun
      | Sum.inl a => constObj A a
      | Sum.inr ⟨(_, _), f⟩ => constHom A f)
    (by
      apply coprod_uniq
      intro i
      cases i with
      | inl e =>
        rcases e with ⟨⟨a, b⟩, f⟩
        apply CatFunctor.ext
        · funext ⟨⟩; rfl
        · intro ⟨⟩ ⟨⟩ ⟨⟩; exact HEq.rfl
      | inr e =>
        rcases e with ⟨⟨a, b⟩, f⟩
        apply CatFunctor.ext
        · funext ⟨⟩; rfl
        · intro ⟨⟩ ⟨⟩ ⟨⟩; exact HEq.rfl)

lemma evalFree_arrow (A : SmallCat) {a b : A.Obj} (f : A.Hom a b) :
    (evalFree A).map (freeArrow A f) = f := by
  have h1 : HEq ((evalFree A).map (freeArrow A f))
      ((evalFree A).map
        ((coeqProj (freeU A) (freeV A)).map
          (CoprodHom.mk (F := freeCodFam A) (Sum.inr ⟨(a, b), f⟩) arrowHom01))) :=
    map_eq_rec_hom_heq (evalFree A) (freeSrc_eq A ⟨(a, b), f⟩) (freeTgt_eq A ⟨(a, b), f⟩) _
  have h2 : (evalFree A).map
      ((coeqProj (freeU A) (freeV A)).map
        (CoprodHom.mk (F := freeCodFam A) (i := Sum.inr ⟨(a, b), f⟩) arrowHom01)) = f := by
    have hcomp := coeqProj_desc (u := freeU A) (v := freeV A)
      (coprodDesc fun
        | Sum.inl a => constObj A a
        | Sum.inr ⟨(_, _), f⟩ => constHom A f)
      (by
        apply coprod_uniq; intro i; cases i with
        | inl e => rcases e with ⟨⟨a, b⟩, f⟩; apply CatFunctor.ext (by funext ⟨⟩; rfl); intro ⟨⟩ ⟨⟩ ⟨⟩; exact HEq.rfl
        | inr e => rcases e with ⟨⟨a, b⟩, f⟩; apply CatFunctor.ext (by funext ⟨⟩; rfl); intro ⟨⟩ ⟨⟩ ⟨⟩; exact HEq.rfl)
    exact eq_of_heq (catFunctor_map_heq hcomp
      (CoprodHom.mk (F := freeCodFam A) (i := Sum.inr ⟨(a, b), f⟩) arrowHom01))
  exact eq_of_heq (h1.trans (heq_of_eq h2))

def evalPres (A : SmallCat) : CatFunctor (presCat A) A :=
  coeqDesc (evalFree A) (by
    apply coprod_uniq
    intro i
    cases i with
    | inl a =>
      apply CatFunctor.ext
      · funext b; cases b <;> rfl
      · intro b₁ b₂ m
        cases b₁ <;> cases b₂
        · exact heq_of_eq ((evalFree A).map_id (freeObj A a))
        · exact heq_of_eq ((evalFree_arrow A (A.id a)).trans ((evalFree A).map_id (freeObj A a)).symm)
        · rcases m with ⟨h⟩; cases h with | inl h => cases h | inr h => cases h
        · exact heq_of_eq ((evalFree A).map_id (freeObj A a))
    | inr x =>
      rcases x with ⟨a, b, c, f, g⟩
      apply CatFunctor.ext
      · funext s; cases s <;> rfl
      · intro s₁ s₂ m
        cases s₁ <;> cases s₂
        · exact HEq.rfl
        · change HEq ((evalFree A).map (freeArrow A (A.comp f g)))
            ((evalFree A).map ((freeCat A).comp (freeArrow A f) (freeArrow A g)))
          rw [evalFree_arrow, (evalFree A).map_comp, evalFree_arrow, evalFree_arrow]
          exact HEq.rfl
        · rcases m with ⟨h⟩; cases h with | inl h => cases h | inr h => cases h
        · exact HEq.rfl)

def inclPres (A : SmallCat) : CatFunctor A (presCat A) where
  obj a := (coeqProj (relU A) (relV A)).obj (freeObj A a)
  map f := (coeqProj (relU A) (relV A)).map (freeArrow A f)
  map_id a := by
    have h := catFunctor_map_heq (coeqProj_eq (relU A) (relV A))
      (CoprodHom.mk (F := fun _ => arrowCat) (i := Sum.inl a) arrowHom01)
    have h' : (coeqProj (relU A) (relV A)).map (freeArrow A (A.id a)) =
        (coeqProj (relU A) (relV A)).map ((freeCat A).id (freeObj A a)) := eq_of_heq h
    rw [h', (coeqProj (relU A) (relV A)).map_id]
  map_comp f g := by
    have h := catFunctor_map_heq (coeqProj_eq (relU A) (relV A))
      (CoprodHom.mk (F := fun _ => arrowCat) (i := Sum.inr ⟨_, _, _, f, g⟩) arrowHom01)
    have h' : (coeqProj (relU A) (relV A)).map (freeArrow A (A.comp f g)) =
        (coeqProj (relU A) (relV A)).map ((freeCat A).comp (freeArrow A f) (freeArrow A g)) :=
      eq_of_heq h
    rw [h', (coeqProj (relU A) (relV A)).map_comp]

/-- Every small category `A` is isomorphic to its 2-step colimit presentation `presCat A`. -/
def presCatIso (A : SmallCat) : CatIso (presCat A) A where
  toFun := evalPres A
  invFun := inclPres A
  left_inv := by
    apply coeq_uniq
    rw [← catFunctor_comp_assoc, evalPres, coeqProj_desc, catFunctor_comp_id]
    apply coeq_uniq
    rw [← catFunctor_comp_assoc]
    have hEF : CatFunctor.comp (coeqProj (freeU A) (freeV A)) (evalFree A) =
        coprodDesc (fun
          | Sum.inl a => constObj A a
          | Sum.inr ⟨(_, _), f⟩ => constHom A f) := coeqProj_desc _ _
    rw [hEF]
    apply coprod_uniq
    intro i
    rw [← catFunctor_comp_assoc, coprodIn_desc]
    cases i with
    | inl a =>
      apply CatFunctor.ext
      · funext ⟨⟩; rfl
      · intro ⟨⟩ ⟨⟩ ⟨⟩
        have h1 : (CatFunctor.comp (constObj A a) (inclPres A)).map (terminalCat.id PUnit.unit) =
            (presCat A).id ((coeqProj (relU A) (relV A)).obj (freeObj A a)) :=
          (CatFunctor.comp (constObj A a) (inclPres A)).map_id PUnit.unit
        have h2 : (CatFunctor.comp (coprodIn (freeCodFam A) (Sum.inl a))
            (CatFunctor.comp (coeqProj (freeU A) (freeV A)) (coeqProj (relU A) (relV A)))).map
            (terminalCat.id PUnit.unit) =
            (presCat A).id ((coeqProj (relU A) (relV A)).obj (freeObj A a)) :=
          (CatFunctor.comp (coprodIn (freeCodFam A) (Sum.inl a))
            (CatFunctor.comp (coeqProj (freeU A) (freeV A)) (coeqProj (relU A) (relV A)))).map_id PUnit.unit
        exact heq_of_eq (h1.trans h2.symm)
    | inr e =>
      rcases e with ⟨⟨a, b⟩, f⟩
      have hsrc : (coeqProj (relU A) (relV A)).obj
          ((coeqProj (freeU A) (freeV A)).obj ⟨Sum.inr ⟨(a, b), f⟩, false⟩) =
          (coeqProj (relU A) (relV A)).obj (freeObj A a) :=
        congrArg (coeqProj (relU A) (relV A)).obj (freeSrc_eq A ⟨(a, b), f⟩)
      have htgt : (coeqProj (relU A) (relV A)).obj
          ((coeqProj (freeU A) (freeV A)).obj ⟨Sum.inr ⟨(a, b), f⟩, true⟩) =
          (coeqProj (relU A) (relV A)).obj (freeObj A b) :=
        congrArg (coeqProj (relU A) (relV A)).obj (freeTgt_eq A ⟨(a, b), f⟩)
      apply CatFunctor.ext
      · funext s; cases s
        · exact hsrc.symm
        · exact htgt.symm
      · intro s₁ s₂ m
        cases s₁ <;> cases s₂
        · have hm : m = arrowCat.id false := by cases m; rfl
          dsimp only []; rw [hm]
          have h1 : (CatFunctor.comp (constHom A f) (inclPres A)).map (arrowCat.id false) =
              (presCat A).id ((coeqProj (relU A) (relV A)).obj (freeObj A a)) :=
            (CatFunctor.comp (constHom A f) (inclPres A)).map_id false
          have h2 : (CatFunctor.comp (coprodIn (freeCodFam A) (Sum.inr ⟨(a, b), f⟩))
              (CatFunctor.comp (coeqProj (freeU A) (freeV A)) (coeqProj (relU A) (relV A)))).map
              (arrowCat.id false) =
              (presCat A).id ((coeqProj (relU A) (relV A)).obj
                ((coeqProj (freeU A) (freeV A)).obj ⟨Sum.inr ⟨(a, b), f⟩, false⟩)) :=
            (CatFunctor.comp (coprodIn (freeCodFam A) (Sum.inr ⟨(a, b), f⟩))
              (CatFunctor.comp (coeqProj (freeU A) (freeV A)) (coeqProj (relU A) (relV A)))).map_id false
          have hid : ∀ {x y : (presCat A).Obj}, x = y → HEq ((presCat A).id x) ((presCat A).id y) :=
            fun h => by cases h; exact HEq.rfl
          have hmid := hid hsrc.symm
          exact (heq_of_eq h1).trans (hmid.trans (heq_of_eq h2).symm)
        · have hm : m = arrowHom01 := by cases m; rfl
          rw [hm]
          exact map_eq_rec_hom_heq (coeqProj (relU A) (relV A))
            (freeSrc_eq A ⟨(a, b), f⟩) (freeTgt_eq A ⟨(a, b), f⟩) _
        · rcases m with ⟨h⟩; cases h with | inl h => cases h | inr h => cases h
        · have hm : m = arrowCat.id true := by cases m; rfl
          dsimp only []; rw [hm]
          have h1 : (CatFunctor.comp (constHom A f) (inclPres A)).map (arrowCat.id true) =
              (presCat A).id ((coeqProj (relU A) (relV A)).obj (freeObj A b)) :=
            (CatFunctor.comp (constHom A f) (inclPres A)).map_id true
          have h2 : (CatFunctor.comp (coprodIn (freeCodFam A) (Sum.inr ⟨(a, b), f⟩))
              (CatFunctor.comp (coeqProj (freeU A) (freeV A)) (coeqProj (relU A) (relV A)))).map
              (arrowCat.id true) =
              (presCat A).id ((coeqProj (relU A) (relV A)).obj
                ((coeqProj (freeU A) (freeV A)).obj ⟨Sum.inr ⟨(a, b), f⟩, true⟩)) :=
            (CatFunctor.comp (coprodIn (freeCodFam A) (Sum.inr ⟨(a, b), f⟩))
              (CatFunctor.comp (coeqProj (freeU A) (freeV A)) (coeqProj (relU A) (relV A)))).map_id true
          have hid : ∀ {x y : (presCat A).Obj}, x = y → HEq ((presCat A).id x) ((presCat A).id y) :=
            fun h => by cases h; exact HEq.rfl
          have hmid := hid htgt.symm
          exact (heq_of_eq h1).trans (hmid.trans (heq_of_eq h2).symm)
  right_inv := by
    apply CatFunctor.ext (by rfl)
    intro a b f
    change HEq ((evalPres A).map ((coeqProj (relU A) (relV A)).map (freeArrow A f))) f
    have hcomp := coeqProj_desc (u := relU A) (v := relV A) (evalFree A) (by
      apply coprod_uniq; intro i; cases i with
      | inl a =>
        apply CatFunctor.ext (by funext s; cases s <;> rfl)
        intro s₁ s₂ m; cases s₁ <;> cases s₂
        · exact heq_of_eq ((evalFree A).map_id (freeObj A a))
        · exact heq_of_eq ((evalFree_arrow A (A.id a)).trans ((evalFree A).map_id (freeObj A a)).symm)
        · rcases m with ⟨h⟩; cases h with | inl h => cases h | inr h => cases h
        · exact heq_of_eq ((evalFree A).map_id (freeObj A a))
      | inr x =>
        rcases x with ⟨a, b, c, f, g⟩
        apply CatFunctor.ext (by funext s; cases s <;> rfl)
        intro s₁ s₂ m; cases s₁ <;> cases s₂
        · exact HEq.rfl
        · change HEq ((evalFree A).map (freeArrow A (A.comp f g)))
            ((evalFree A).map ((freeCat A).comp (freeArrow A f) (freeArrow A g)))
          rw [evalFree_arrow, (evalFree A).map_comp, evalFree_arrow, evalFree_arrow]
          exact HEq.rfl
        · rcases m with ⟨h⟩; cases h with | inl h => cases h | inr h => cases h
        · exact HEq.rfl)
    have h := catFunctor_map_heq hcomp (freeArrow A f)
    exact h.trans (heq_of_eq (evalFree_arrow A f))

/-- Key theorem: any natural transformation between `LeftAdjointEndo`s that is an isomorphism on
    `terminalCat` and `arrowCat` is an isomorphism on every `SmallCat`. -/
lemma natIso_of_terminal_arrow {L₁ L₂ : LeftAdjointEndo} (η : LeftAdjointNat L₁ L₂)
    (h1 : ∃ e : CatIso (L₁.obj terminalCat) (L₂.obj terminalCat), e.toFun = η.app terminalCat)
    (h2 : ∃ e : CatIso (L₁.obj arrowCat) (L₂.obj arrowCat), e.toFun = η.app arrowCat) :
    ∀ A : SmallCat, ∃ e : CatIso (L₁.obj A) (L₂.obj A), e.toFun = η.app A := by
  intro A
  have hDom : ∃ e : CatIso (L₁.obj (coprodCat (freeDomIdx A) (fun _ => terminalCat)))
      (L₂.obj (coprodCat (freeDomIdx A) (fun _ => terminalCat))),
      e.toFun = η.app (coprodCat (freeDomIdx A) (fun _ => terminalCat)) :=
    η.iso_coprod (freeDomIdx A) (fun _ => terminalCat) (fun _ => h1)
  have hCod : ∃ e : CatIso (L₁.obj (coprodCat (freeCodIdx A) (freeCodFam A)))
      (L₂.obj (coprodCat (freeCodIdx A) (freeCodFam A))),
      e.toFun = η.app (coprodCat (freeCodIdx A) (freeCodFam A)) :=
    η.iso_coprod (freeCodIdx A) (freeCodFam A) (fun i => by cases i with | inl _ => exact h1 | inr _ => exact h2)
  have hFree : ∃ e : CatIso (L₁.obj (freeCat A)) (L₂.obj (freeCat A)), e.toFun = η.app (freeCat A) :=
    η.iso_coeq (freeU A) (freeV A) hDom hCod
  have hRel : ∃ e : CatIso (L₁.obj (coprodCat (relIdx A) (fun _ => arrowCat)))
      (L₂.obj (coprodCat (relIdx A) (fun _ => arrowCat))),
      e.toFun = η.app (coprodCat (relIdx A) (fun _ => arrowCat)) :=
    η.iso_coprod (relIdx A) (fun _ => arrowCat) (fun _ => h2)
  rcases η.iso_coeq (relU A) (relV A) hRel hFree with ⟨eP, heP⟩
  let e1 := L₁.mapIso (presCatIso A)
  let e2 := L₂.mapIso (presCatIso A)
  refine ⟨catIsoTrans (catIsoSymm e1) (catIsoTrans eP e2), ?_⟩
  apply catIso_cancel_left e1
  have hL : CatFunctor.comp e1.toFun (catIsoTrans (catIsoSymm e1) (catIsoTrans eP e2)).toFun =
      CatFunctor.comp eP.toFun e2.toFun := by
    dsimp [catIsoTrans, catIsoSymm]
    rw [← catFunctor_comp_assoc, e1.left_inv, catFunctor_id_comp]
  rw [hL, heP]
  exact (η.nat (presCatIso A).toFun).symm

/-! ## Section 4: Proof that `M.unit ≅ terminalCat` for every `MonoidalBiclosedCat` -/

lemma unit_nonempty (M : MonoidalBiclosedCat) : Nonempty M.unit.Obj := by
  by_contra hne
  have hemp : ∀ x : M.unit.Obj, False := fun x => hne ⟨x⟩
  let eEmpty : CatIso emptyCat M.unit :=
    { toFun :=
        { obj := PEmpty.elim
          map := fun {a} => PEmpty.elim a
          map_id := fun a => PEmpty.elim a
          map_comp := fun {a} => PEmpty.elim a }
      invFun :=
        { obj := fun x => False.elim (hemp x)
          map := fun {x} => False.elim (hemp x)
          map_id := fun x => False.elim (hemp x)
          map_comp := fun {x} => False.elim (hemp x) }
      left_inv := CatFunctor.ext (funext fun a => PEmpty.elim a) (fun {a} => PEmpty.elim a)
      right_inv := CatFunctor.ext (funext fun x => False.elim (hemp x))
        (fun {x} => False.elim (hemp x)) }
  let L := LeftAdjointEndo.ofRightTensor M terminalCat
  let e0 : CatIso (coprodCat PEmpty PEmpty.elim) emptyCat :=
    { toFun :=
        { obj := fun p => PEmpty.elim p.1
          map := fun {p} => PEmpty.elim p.1
          map_id := fun p => PEmpty.elim p.1
          map_comp := fun {p} => PEmpty.elim p.1 }
      invFun :=
        { obj := PEmpty.elim
          map := fun {a} => PEmpty.elim a
          map_id := fun a => PEmpty.elim a
          map_comp := fun {a} => PEmpty.elim a }
      left_inv := CatFunctor.ext (funext fun p => PEmpty.elim p.1) (fun {p} => PEmpty.elim p.1)
      right_inv := CatFunctor.ext (funext fun a => PEmpty.elim a) (fun {a} => PEmpty.elim a) }
  let e1 : CatIso (coprodCat PEmpty (fun i => L.obj (PEmpty.elim i))) terminalCat :=
    catIsoTrans (L.coprodIso PEmpty PEmpty.elim)
      (catIsoTrans (L.mapIso e0)
        (catIsoTrans (L.mapIso eEmpty) (M.leftUnitor terminalCat)))
  exact PEmpty.elim (e1.invFun.obj PUnit.unit).1

/-- Every `MonoidalBiclosedCat` has `M.unit ≅ terminalCat`. -/
noncomputable def unitIsoTerminal (M : MonoidalBiclosedCat) : CatIso M.unit terminalCat := by
  let x₀ : M.unit.Obj := Classical.choice (unit_nonempty M)
  let i : CatFunctor terminalCat M.unit := constObj M.unit x₀
  let t : CatFunctor M.unit terminalCat := toTerminal M.unit
  have hit : CatFunctor.comp i t = CatFunctor.id terminalCat := toTerminal_unique _
  let φ : ∀ A, CatFunctor (M.tensor terminalCat A) A :=
    fun A => CatFunctor.comp (M.tensorMap i (CatFunctor.id A)) (M.leftUnitor A).toFun
  let ψ : ∀ A, CatFunctor A (M.tensor terminalCat A) :=
    fun A => CatFunctor.comp (M.leftUnitor A).invFun (M.tensorMap t (CatFunctor.id A))
  have hφψ : ∀ A, CatFunctor.comp (φ A) (ψ A) = CatFunctor.id (M.tensor terminalCat A) := fun A => by
    dsimp [φ, ψ]
    rw [catFunctor_comp_assoc, ← catFunctor_comp_assoc (M.leftUnitor A).toFun,
      (M.leftUnitor A).left_inv, catFunctor_id_comp, ← M.tensorMap_comp, hit,
      catFunctor_id_comp, M.tensorMap_id]
  have hψφ_nat : ∀ {A B} (f : CatFunctor A B),
      CatFunctor.comp f (CatFunctor.comp (ψ B) (φ B)) =
        CatFunctor.comp (CatFunctor.comp (ψ A) (φ A)) f := fun {A B} f => by
    dsimp [φ, ψ]
    have hlinv : CatFunctor.comp f (M.leftUnitor B).invFun =
        CatFunctor.comp (M.leftUnitor A).invFun (M.tensorMap (CatFunctor.id M.unit) f) := by
      apply catIso_cancel_right (M.leftUnitor B)
      rw [catFunctor_comp_assoc, (M.leftUnitor B).right_inv, catFunctor_comp_id,
        catFunctor_comp_assoc, M.leftUnitor_nat, ← catFunctor_comp_assoc,
        (M.leftUnitor A).right_inv, catFunctor_id_comp]
    have hti : CatFunctor.comp (M.tensorMap t (CatFunctor.id A)) (M.tensorMap i (CatFunctor.id A)) =
        M.tensorMap (CatFunctor.comp t i) (CatFunctor.id A) := by
      rw [← M.tensorMap_comp, catFunctor_id_comp]
    have htiB : CatFunctor.comp (M.tensorMap t (CatFunctor.id B)) (M.tensorMap i (CatFunctor.id B)) =
        M.tensorMap (CatFunctor.comp t i) (CatFunctor.id B) := by
      rw [← M.tensorMap_comp, catFunctor_id_comp]
    rw [← catFunctor_comp_assoc, ← catFunctor_comp_assoc, ← catFunctor_comp_assoc f, hlinv,
      catFunctor_comp_assoc, catFunctor_comp_assoc, catFunctor_comp_assoc,
      ← catFunctor_comp_assoc (M.tensorMap t _), htiB,
      ← catFunctor_comp_assoc (M.tensorMap (CatFunctor.id M.unit) f), ← M.tensorMap_comp,
      catFunctor_id_comp, catFunctor_comp_id]
    rw [catFunctor_comp_assoc, catFunctor_comp_assoc,
      catFunctor_comp_assoc (M.tensorMap i (CatFunctor.id A)),
      ← catFunctor_comp_assoc (M.tensorMap t (CatFunctor.id A)) (M.tensorMap i (CatFunctor.id A)),
      hti, ← M.leftUnitor_nat,
      ← catFunctor_comp_assoc (M.tensorMap (CatFunctor.comp t i) _), ← M.tensorMap_comp,
      catFunctor_comp_id, catFunctor_id_comp]
  have hψφ1 : CatFunctor.comp (ψ terminalCat) (φ terminalCat) = CatFunctor.id terminalCat :=
    toTerminal_unique _
  have hψφ2 : CatFunctor.comp (ψ arrowCat) (φ arrowCat) = CatFunctor.id arrowCat := by
    let e := CatFunctor.comp (ψ arrowCat) (φ arrowCat)
    have hobj : ∀ b : Bool, e.obj b = b := fun b => by
      have h := hψφ_nat (constObj arrowCat b)
      rw [hψφ1, catFunctor_id_comp] at h
      exact catFunctor_obj_eq h PUnit.unit
    apply CatFunctor.ext (funext hobj)
    intro b₁ b₂ m
    have hsub : ∀ {x y : Bool} {p q : arrowCat.Hom x y}, p = q := fun {_ _ p q} => by
      cases p; cases q; rfl
    have hheq : ∀ {x₁ x₂ y₁ y₂ : Bool} (hx : x₁ = x₂) (hy : y₁ = y₂)
        (p : arrowCat.Hom x₁ y₁) (q : arrowCat.Hom x₂ y₂), HEq p q := by
      intro x₁ x₂ y₁ y₂ hx hy p q; cases hx; cases hy; exact heq_of_eq hsub
    exact hheq (hobj b₁) (hobj b₂) _ _
  let η : LeftAdjointNat (LeftAdjointEndo.ofLeftTensor M terminalCat)
      (LeftAdjointEndo.ofLeftTensor M M.unit) :=
    { app := fun A => M.tensorMap i (CatFunctor.id A)
      nat := fun f => by
        dsimp [LeftAdjointEndo.ofLeftTensor]
        rw [← M.tensorMap_comp, ← M.tensorMap_comp, catFunctor_comp_id, catFunctor_id_comp,
          catFunctor_id_comp, catFunctor_comp_id] }
  have hη1 : ∃ e : CatIso (M.tensor terminalCat terminalCat) (M.tensor M.unit terminalCat),
      e.toFun = η.app terminalCat := by
    let eφ : CatIso (M.tensor terminalCat terminalCat) terminalCat :=
      ⟨φ terminalCat, ψ terminalCat, hφψ terminalCat, hψφ1⟩
    refine ⟨catIsoTrans eφ (catIsoSymm (M.leftUnitor terminalCat)), ?_⟩
    dsimp [catIsoTrans, catIsoSymm, eφ, φ, η]
    rw [catFunctor_comp_assoc, (M.leftUnitor terminalCat).left_inv, catFunctor_comp_id]
  have hη2 : ∃ e : CatIso (M.tensor terminalCat arrowCat) (M.tensor M.unit arrowCat),
      e.toFun = η.app arrowCat := by
    let eφ : CatIso (M.tensor terminalCat arrowCat) arrowCat :=
      ⟨φ arrowCat, ψ arrowCat, hφψ arrowCat, hψφ2⟩
    refine ⟨catIsoTrans eφ (catIsoSymm (M.leftUnitor arrowCat)), ?_⟩
    dsimp [catIsoTrans, catIsoSymm, eφ, φ, η]
    rw [catFunctor_comp_assoc, (M.leftUnitor arrowCat).left_inv, catFunctor_comp_id]
  have hηI := natIso_of_terminal_arrow η hη1 hη2 M.unit
  let eI := Classical.choose hηI
  have heI : eI.toFun = η.app M.unit := Classical.choose_spec hηI
  let e_i := catIsoTrans (catIsoSymm (M.rightUnitor terminalCat))
    (catIsoTrans eI (M.rightUnitor M.unit))
  have he_i : e_i.toFun = i := by
    apply catIso_cancel_left (M.rightUnitor terminalCat)
    have hL : CatFunctor.comp (M.rightUnitor terminalCat).toFun e_i.toFun =
        CatFunctor.comp eI.toFun (M.rightUnitor M.unit).toFun := by
      dsimp [e_i, catIsoTrans, catIsoSymm]
      rw [← catFunctor_comp_assoc, (M.rightUnitor terminalCat).left_inv, catFunctor_id_comp]; rfl
    rw [hL, heI]
    exact M.rightUnitor_nat i
  exact
    { toFun := t
      invFun := i
      left_inv := by
        have ht : e_i.invFun = t := toTerminal_unique _
        rw [← ht, ← he_i]; exact e_i.right_inv
      right_inv := hit }

def homCast {C : SmallCat} {x₁ x₂ y₁ y₂ : C.Obj}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (f : C.Hom x₁ y₁) : C.Hom x₂ y₂ :=
  hx ▸ (Eq.rec (motive := fun y _ => C.Hom x₁ y) f hy)

lemma homCast_heq {C : SmallCat} {x₁ x₂ y₁ y₂ : C.Obj}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (f : C.Hom x₁ y₁) :
    HEq (homCast hx hy f) f := by
  cases hx; cases hy; exact HEq.rfl

lemma map_homCast_heq {C D : SmallCat} (F : CatFunctor C D) {x₁ x₂ y₁ y₂ : C.Obj}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (f : C.Hom x₁ y₁) :
    HEq (F.map (homCast hx hy f)) (F.map f) := by
  cases hx; cases hy; exact HEq.rfl

lemma homCast_id {C : SmallCat} {x y : C.Obj} (h : x = y) :
    homCast h h (C.id x) = C.id y := by
  cases h; rfl

lemma homCast_comp {C : SmallCat} {x₁ x₂ y₁ y₂ z₁ z₂ : C.Obj}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (hz : z₁ = z₂)
    (f : C.Hom x₁ y₁) (g : C.Hom y₁ z₁) :
    homCast hx hz (C.comp f g) = C.comp (homCast hx hy f) (homCast hy hz g) := by
  cases hx; cases hy; cases hz; rfl

lemma prod_heq {α₁ α₂ β₁ β₂ : Type} (hα : α₁ = α₂) (hβ : β₁ = β₂)
    {a₁ : α₁} {a₂ : α₂} {b₁ : β₁} {b₂ : β₂} (ha : HEq a₁ a₂) (hb : HEq b₁ b₂) :
    HEq (a₁, b₁) (a₂, b₂) := by
  cases hα; cases hβ; cases ha; cases hb; exact HEq.rfl


/-! ## Section 5: Canonical functors `κ, θ`, `path3Cat` pushout, and analysis of `2 ⊗ 2` -/

def tensorMapIso (M : MonoidalBiclosedCat)
    {A A' B B' : SmallCat} (eA : CatIso A A') (eB : CatIso B B') :
    CatIso (M.tensor A B) (M.tensor A' B') where
  toFun := M.tensorMap eA.toFun eB.toFun
  invFun := M.tensorMap eA.invFun eB.invFun
  left_inv := by rw [← M.tensorMap_comp, eA.left_inv, eB.left_inv, M.tensorMap_id]
  right_inv := by rw [← M.tensorMap_comp, eA.right_inv, eB.right_inv, M.tensorMap_id]

noncomputable def lUnit1 (M : MonoidalBiclosedCat) (A : SmallCat) :
    CatIso (M.tensor terminalCat A) A :=
  catIsoTrans (tensorMapIso M (catIsoSymm (unitIsoTerminal M)) (catIsoRefl A)) (M.leftUnitor A)

noncomputable def rUnit1 (M : MonoidalBiclosedCat) (A : SmallCat) :
    CatIso (M.tensor A terminalCat) A :=
  catIsoTrans (tensorMapIso M (catIsoRefl A) (catIsoSymm (unitIsoTerminal M))) (M.rightUnitor A)

lemma lUnit1_nat (M : MonoidalBiclosedCat) {A A' : SmallCat} (f : CatFunctor A A') :
    CatFunctor.comp (M.tensorMap (CatFunctor.id terminalCat) f) (lUnit1 M A').toFun =
      CatFunctor.comp (lUnit1 M A).toFun f := by
  dsimp [lUnit1, catIsoTrans, tensorMapIso, catIsoSymm, catIsoRefl]
  rw [← catFunctor_comp_assoc, ← M.tensorMap_comp, catFunctor_id_comp, catFunctor_comp_id,
    catFunctor_comp_assoc, ← M.leftUnitor_nat, ← catFunctor_comp_assoc, ← M.tensorMap_comp,
    catFunctor_comp_id, catFunctor_id_comp]

lemma lUnit1_inv_nat (M : MonoidalBiclosedCat) {A A' : SmallCat} (f : CatFunctor A A') :
    CatFunctor.comp f (lUnit1 M A').invFun =
      CatFunctor.comp (lUnit1 M A).invFun (M.tensorMap (CatFunctor.id terminalCat) f) := by
  apply catIso_cancel_right (lUnit1 M A')
  rw [catFunctor_comp_assoc, (lUnit1 M A').right_inv, catFunctor_comp_id,
    catFunctor_comp_assoc, lUnit1_nat, ← catFunctor_comp_assoc, (lUnit1 M A).right_inv,
    catFunctor_id_comp]

lemma rUnit1_nat (M : MonoidalBiclosedCat) {A A' : SmallCat} (f : CatFunctor A A') :
    CatFunctor.comp (M.tensorMap f (CatFunctor.id terminalCat)) (rUnit1 M A').toFun =
      CatFunctor.comp (rUnit1 M A).toFun f := by
  dsimp [rUnit1, catIsoTrans, tensorMapIso, catIsoSymm, catIsoRefl]
  rw [← catFunctor_comp_assoc, ← M.tensorMap_comp, catFunctor_comp_id, catFunctor_id_comp,
    catFunctor_comp_assoc, ← M.rightUnitor_nat, ← catFunctor_comp_assoc, ← M.tensorMap_comp,
    catFunctor_id_comp, catFunctor_comp_id]

lemma rUnit1_inv_nat (M : MonoidalBiclosedCat) {A A' : SmallCat} (f : CatFunctor A A') :
    CatFunctor.comp f (rUnit1 M A').invFun =
      CatFunctor.comp (rUnit1 M A).invFun (M.tensorMap f (CatFunctor.id terminalCat)) := by
  apply catIso_cancel_right (rUnit1 M A')
  rw [catFunctor_comp_assoc, (rUnit1 M A').right_inv, catFunctor_comp_id,
    catFunctor_comp_assoc, rUnit1_nat, ← catFunctor_comp_assoc, (rUnit1 M A).right_inv,
    catFunctor_id_comp]

lemma lUnit1_inv_eq_rUnit1_inv_terminal (M : MonoidalBiclosedCat) :
    (lUnit1 M terminalCat).invFun = (rUnit1 M terminalCat).invFun :=
  catIso_ext_toFun ((toTerminal_unique _).trans (toTerminal_unique _).symm)

noncomputable def proj1 (M : MonoidalBiclosedCat) (A B : SmallCat) :
    CatFunctor (M.tensor A B) A :=
  CatFunctor.comp (M.tensorMap (CatFunctor.id A) (toTerminal B)) (rUnit1 M A).toFun

noncomputable def proj2 (M : MonoidalBiclosedCat) (A B : SmallCat) :
    CatFunctor (M.tensor A B) B :=
  CatFunctor.comp (M.tensorMap (toTerminal A) (CatFunctor.id B)) (lUnit1 M B).toFun

lemma proj1_nat (M : MonoidalBiclosedCat) {A A' B B' : SmallCat}
    (f : CatFunctor A A') (g : CatFunctor B B') :
    CatFunctor.comp (M.tensorMap f g) (proj1 M A' B') =
      CatFunctor.comp (proj1 M A B) f := by
  dsimp [proj1]
  rw [← catFunctor_comp_assoc, ← M.tensorMap_comp, catFunctor_comp_id,
    toTerminal_unique (CatFunctor.comp g (toTerminal B')),
    catFunctor_comp_assoc, ← rUnit1_nat, ← catFunctor_comp_assoc, ← M.tensorMap_comp,
    catFunctor_id_comp, catFunctor_comp_id]

lemma proj2_nat (M : MonoidalBiclosedCat) {A A' B B' : SmallCat}
    (f : CatFunctor A A') (g : CatFunctor B B') :
    CatFunctor.comp (M.tensorMap f g) (proj2 M A' B') =
      CatFunctor.comp (proj2 M A B) g := by
  dsimp [proj2]
  rw [← catFunctor_comp_assoc, ← M.tensorMap_comp, catFunctor_comp_id,
    toTerminal_unique (CatFunctor.comp f (toTerminal A')),
    catFunctor_comp_assoc, ← lUnit1_nat, ← catFunctor_comp_assoc, ← M.tensorMap_comp,
    catFunctor_id_comp, catFunctor_comp_id]

/-- Canonical natural comparison functor `κ : M.tensor A B → cartProd A B`. -/
noncomputable def kappa (M : MonoidalBiclosedCat) (A B : SmallCat) :
    CatFunctor (M.tensor A B) (cartProd A B) where
  obj x := ((proj1 M A B).obj x, (proj2 M A B).obj x)
  map m := ((proj1 M A B).map m, (proj2 M A B).map m)
  map_id x := Prod.ext ((proj1 M A B).map_id x) ((proj2 M A B).map_id x)
  map_comp m n := Prod.ext ((proj1 M A B).map_comp m n) ((proj2 M A B).map_comp m n)

lemma kappa_nat (M : MonoidalBiclosedCat) {A A' B B' : SmallCat}
    (f : CatFunctor A A') (g : CatFunctor B B') :
    CatFunctor.comp (M.tensorMap f g) (kappa M A' B') =
      CatFunctor.comp (kappa M A B) (cartMap f g) := by
  have h1 := proj1_nat M f g
  have h2 := proj2_nat M f g
  apply CatFunctor.ext
  · funext x
    exact Prod.ext (catFunctor_obj_eq h1 x) (catFunctor_obj_eq h2 x)
  · intro x y m
    have hm1 := catFunctor_map_heq h1 m
    have hm2 := catFunctor_map_heq h2 m
    have ho1x := catFunctor_obj_eq h1 x
    have ho1y := catFunctor_obj_eq h1 y
    have ho2x := catFunctor_obj_eq h2 x
    have ho2y := catFunctor_obj_eq h2 y
    dsimp [CatFunctor.comp, kappa, cartMap] at ho1x ho1y ho2x ho2y hm1 hm2 ⊢
    exact prod_heq (by rw [ho1x, ho1y]) (by rw [ho2x, ho2y]) hm1 hm2

lemma kappa_terminal_left (M : MonoidalBiclosedCat) (B : SmallCat) :
    ∃ e : CatIso (M.tensor terminalCat B) (cartProd terminalCat B),
      e.toFun = kappa M terminalCat B := by
  refine ⟨catIsoTrans (lUnit1 M B) (catIsoSymm (cartLeftUnitor B)), ?_⟩
  apply CatFunctor.ext
  · funext x
    have h2 : (proj2 M terminalCat B).obj x = (lUnit1 M B).toFun.obj x := by
      dsimp [proj2]
      have h : toTerminal terminalCat = CatFunctor.id terminalCat := toTerminal_unique _
      rw [h, M.tensorMap_id, catFunctor_id_comp]
    exact Prod.ext rfl h2.symm
  · intro x y m
    have h : proj2 M terminalCat B = (lUnit1 M B).toFun := by
      dsimp [proj2]
      rw [show toTerminal terminalCat = CatFunctor.id terminalCat from toTerminal_unique _,
        M.tensorMap_id, catFunctor_id_comp]
    dsimp [catIsoTrans, catIsoSymm, cartLeftUnitor, CatFunctor.comp, kappa]
    rw [h]
    exact HEq.rfl

lemma kappa_terminal_right (M : MonoidalBiclosedCat) (A : SmallCat) :
    ∃ e : CatIso (M.tensor A terminalCat) (cartProd A terminalCat),
      e.toFun = kappa M A terminalCat := by
  refine ⟨catIsoTrans (rUnit1 M A) (catIsoSymm (cartRightUnitor A)), ?_⟩
  apply CatFunctor.ext
  · funext x
    have h1 : (proj1 M A terminalCat).obj x = (rUnit1 M A).toFun.obj x := by
      dsimp [proj1]
      rw [show toTerminal terminalCat = CatFunctor.id terminalCat from toTerminal_unique _,
        M.tensorMap_id, catFunctor_id_comp]
    exact Prod.ext h1.symm rfl
  · intro x y m
    have h : proj1 M A terminalCat = (rUnit1 M A).toFun := by
      dsimp [proj1]
      rw [show toTerminal terminalCat = CatFunctor.id terminalCat from toTerminal_unique _,
        M.tensorMap_id, catFunctor_id_comp]
    dsimp [catIsoTrans, catIsoSymm, cartRightUnitor, CatFunctor.comp, kappa]
    rw [h]
    exact HEq.rfl

/-- Horizontal slice `A → M.tensor A B` at `b : B.Obj`. -/
noncomputable def embL (M : MonoidalBiclosedCat) (A B : SmallCat) (b : B.Obj) :
    CatFunctor A (M.tensor A B) :=
  CatFunctor.comp (rUnit1 M A).invFun (M.tensorMap (CatFunctor.id A) (constObj B b))

/-- Vertical slice `B → M.tensor A B` at `a : A.Obj`. -/
noncomputable def embR (M : MonoidalBiclosedCat) (A B : SmallCat) (a : A.Obj) :
    CatFunctor B (M.tensor A B) :=
  CatFunctor.comp (lUnit1 M B).invFun (M.tensorMap (constObj A a) (CatFunctor.id B))

noncomputable def pt (M : MonoidalBiclosedCat) (A B : SmallCat) (a : A.Obj) (b : B.Obj) :
    (M.tensor A B).Obj :=
  (embL M A B b).obj a

lemma embL_obj_eq_pt (M : MonoidalBiclosedCat) (A B : SmallCat) (a : A.Obj) (b : B.Obj) :
    (embL M A B b).obj a = pt M A B a b := rfl

lemma embR_obj_eq_pt (M : MonoidalBiclosedCat) (A B : SmallCat) (a : A.Obj) (b : B.Obj) :
    (embR M A B a).obj b = pt M A B a b := by
  have h1 : CatFunctor.comp (constObj A a) (embL M A B b) =
      CatFunctor.comp (rUnit1 M terminalCat).invFun (M.tensorMap (constObj A a) (constObj B b)) := by
    dsimp [embL]
    rw [← catFunctor_comp_assoc, rUnit1_inv_nat, catFunctor_comp_assoc, ← M.tensorMap_comp,
      catFunctor_comp_id, catFunctor_id_comp]
  have h2 : CatFunctor.comp (constObj B b) (embR M A B a) =
      CatFunctor.comp (lUnit1 M terminalCat).invFun (M.tensorMap (constObj A a) (constObj B b)) := by
    dsimp [embR]
    rw [← catFunctor_comp_assoc, lUnit1_inv_nat, catFunctor_comp_assoc, ← M.tensorMap_comp,
      catFunctor_id_comp, catFunctor_comp_id]
  have h12 : CatFunctor.comp (constObj B b) (embR M A B a) =
      CatFunctor.comp (constObj A a) (embL M A B b) := by
    rw [h1, h2, lUnit1_inv_eq_rUnit1_inv_terminal]
  exact catFunctor_obj_eq h12 PUnit.unit

lemma embL_comp_proj1 (M : MonoidalBiclosedCat) (A B : SmallCat) (b : B.Obj) :
    CatFunctor.comp (embL M A B b) (proj1 M A B) = CatFunctor.id A := by
  dsimp [embL, proj1]
  rw [catFunctor_comp_assoc, ← catFunctor_comp_assoc (M.tensorMap _ _), ← M.tensorMap_comp,
    catFunctor_id_comp, show CatFunctor.comp (constObj B b) (toTerminal B) = CatFunctor.id terminalCat
      from toTerminal_unique _, M.tensorMap_id, catFunctor_id_comp, (rUnit1 M A).right_inv]

lemma embL_comp_proj2 (M : MonoidalBiclosedCat) (A B : SmallCat) (b : B.Obj) :
    CatFunctor.comp (embL M A B b) (proj2 M A B) = CatFunctor.comp (toTerminal A) (constObj B b) := by
  dsimp [embL, proj2]
  rw [catFunctor_comp_assoc, ← catFunctor_comp_assoc (M.tensorMap _ _), ← M.tensorMap_comp,
    catFunctor_id_comp, catFunctor_comp_id,
    show M.tensorMap (toTerminal A) (constObj B b) =
      CatFunctor.comp (M.tensorMap (toTerminal A) (CatFunctor.id terminalCat))
        (M.tensorMap (CatFunctor.id terminalCat) (constObj B b)) by
      rw [← M.tensorMap_comp, catFunctor_comp_id, catFunctor_id_comp],
    catFunctor_comp_assoc, lUnit1_nat, ← catFunctor_comp_assoc, ← catFunctor_comp_assoc,
    catFunctor_comp_assoc (rUnit1 M A).invFun,
    show CatFunctor.comp (rUnit1 M A).invFun
      (CatFunctor.comp (M.tensorMap (toTerminal A) (CatFunctor.id terminalCat)) (lUnit1 M terminalCat).toFun) =
      toTerminal A from toTerminal_unique _]

lemma proj1_pt (M : MonoidalBiclosedCat) (A B : SmallCat) (a : A.Obj) (b : B.Obj) :
    (proj1 M A B).obj (pt M A B a b) = a :=
  catFunctor_obj_eq (embL_comp_proj1 M A B b) a

lemma proj2_pt (M : MonoidalBiclosedCat) (A B : SmallCat) (a : A.Obj) (b : B.Obj) :
    (proj2 M A B).obj (pt M A B a b) = b :=
  catFunctor_obj_eq (embL_comp_proj2 M A B b) a

lemma embL_nat (M : MonoidalBiclosedCat) {A A' B B' : SmallCat}
    (f : CatFunctor A A') (g : CatFunctor B B') (b : B.Obj) :
    CatFunctor.comp (embL M A B b) (M.tensorMap f g) =
      CatFunctor.comp f (embL M A' B' (g.obj b)) := by
  dsimp [embL]
  rw [catFunctor_comp_assoc, ← M.tensorMap_comp, catFunctor_id_comp,
    ← catFunctor_comp_assoc, rUnit1_inv_nat, catFunctor_comp_assoc, ← M.tensorMap_comp,
    catFunctor_comp_id, catFunctor_id_comp]
  have hc : CatFunctor.comp (constObj B b) g = constObj B' (g.obj b) := by
    apply CatFunctor.ext (funext fun (x : terminalCat.Obj) => by cases x; rfl)
    intro ⟨⟩ ⟨⟩ ⟨⟩; exact heq_of_eq (g.map_id b)
  rw [hc]

lemma embR_nat (M : MonoidalBiclosedCat) {A A' B B' : SmallCat}
    (f : CatFunctor A A') (g : CatFunctor B B') (a : A.Obj) :
    CatFunctor.comp (embR M A B a) (M.tensorMap f g) =
      CatFunctor.comp g (embR M A' B' (f.obj a)) := by
  dsimp [embR]
  rw [catFunctor_comp_assoc, ← M.tensorMap_comp, catFunctor_id_comp,
    ← catFunctor_comp_assoc, lUnit1_inv_nat, catFunctor_comp_assoc, ← M.tensorMap_comp,
    catFunctor_comp_id, catFunctor_id_comp]
  have hc : CatFunctor.comp (constObj A a) f = constObj A' (f.obj a) := by
    apply CatFunctor.ext (funext fun (x : terminalCat.Obj) => by cases x; rfl)
    intro ⟨⟩ ⟨⟩ ⟨⟩; exact heq_of_eq (f.map_id a)
  rw [hc]

/-- Casted right-slice morphism `(embR M A B a).map g` with exact endpoints `pt M A B a b₁ → pt M A B a b₂`. -/
noncomputable def embRMap (M : MonoidalBiclosedCat) (A B : SmallCat) (a : A.Obj)
    {b₁ b₂ : B.Obj} (g : B.Hom b₁ b₂) :
    (M.tensor A B).Hom (pt M A B a b₁) (pt M A B a b₂) :=
  homCast (embR_obj_eq_pt M A B a b₁) (embR_obj_eq_pt M A B a b₂) ((embR M A B a).map g)

lemma embRMap_heq (M : MonoidalBiclosedCat) (A B : SmallCat) (a : A.Obj)
    {b₁ b₂ : B.Obj} (g : B.Hom b₁ b₂) :
    HEq (embRMap M A B a g) ((embR M A B a).map g) :=
  homCast_heq (embR_obj_eq_pt M A B a b₁) (embR_obj_eq_pt M A B a b₂) _

lemma embRMap_id (M : MonoidalBiclosedCat) (A B : SmallCat) (a : A.Obj) (b : B.Obj) :
    embRMap M A B a (B.id b) = (M.tensor A B).id (pt M A B a b) := by
  dsimp [embRMap]
  rw [(embR M A B a).map_id b]
  exact homCast_id (embR_obj_eq_pt M A B a b)

lemma embRMap_comp (M : MonoidalBiclosedCat) (A B : SmallCat) (a : A.Obj)
    {b₁ b₂ b₃ : B.Obj} (g₁ : B.Hom b₁ b₂) (g₂ : B.Hom b₂ b₃) :
    embRMap M A B a (B.comp g₁ g₂) =
      (M.tensor A B).comp (embRMap M A B a g₁) (embRMap M A B a g₂) := by
  dsimp [embRMap]
  rw [(embR M A B a).map_comp g₁ g₂]
  exact homCast_comp (embR_obj_eq_pt M A B a b₁) (embR_obj_eq_pt M A B a b₂)
    (embR_obj_eq_pt M A B a b₃) _ _

/-- Canonical natural comparison functor `θ : funnyProd A B → M.tensor A B`. -/
noncomputable def theta (M : MonoidalBiclosedCat) (A B : SmallCat) :
    CatFunctor (funnyProd A B) (M.tensor A B) :=
  funnyLift
    (fun a b => pt M A B a b)
    (fun f b => (embL M A B b).map f)
    (fun a g => embRMap M A B a g)
    (fun a b => (embL M A B b).map_id a)
    (fun f₁ f₂ b => (embL M A B b).map_comp f₁ f₂)
    (fun a b => embRMap_id M A B a b)
    (fun a g₁ g₂ => embRMap_comp M A B a g₁ g₂)

lemma theta_left (M : MonoidalBiclosedCat) (A B : SmallCat)
    {a₁ a₂ : A.Obj} (f : A.Hom a₁ a₂) (b : B.Obj) :
    (theta M A B).map (funnyLeftStep f b) = (embL M A B b).map f :=
  (M.tensor A B).comp_id _

lemma theta_right (M : MonoidalBiclosedCat) (A B : SmallCat)
    (a : A.Obj) {b₁ b₂ : B.Obj} (g : B.Hom b₁ b₂) :
    (theta M A B).map (funnyRightStep a g) = embRMap M A B a g :=
  (M.tensor A B).comp_id _

lemma theta_nat (M : MonoidalBiclosedCat) {A A' B B' : SmallCat}
    (f : CatFunctor A A') (g : CatFunctor B B') :
    CatFunctor.comp (funnyMap f g) (theta M A' B') =
      CatFunctor.comp (theta M A B) (M.tensorMap f g) := by
  apply funnyFunctor_ext
  · funext ⟨a, b⟩
    exact (catFunctor_obj_eq (embL_nat M f g b) a).symm
  · intro a₁ a₂ m b
    dsimp [CatFunctor.comp]
    erw [funnyMap_left, theta_left, theta_left]
    exact (catFunctor_map_heq (embL_nat M f g b) m).symm
  · intro a b₁ b₂ n
    dsimp [CatFunctor.comp]
    erw [funnyMap_right, theta_right, theta_right]
    have h1 := embRMap_heq M A' B' (f.obj a) (g.map n)
    have h2 := catFunctor_map_heq (embR_nat M f g a) n
    have h3 : HEq ((M.tensorMap f g).map (embRMap M A B a n))
        ((M.tensorMap f g).map ((embR M A B a).map n)) :=
      map_homCast_heq (M.tensorMap f g) (embR_obj_eq_pt M A B a b₁) (embR_obj_eq_pt M A B a b₂) _
    exact h1.trans (h2.symm.trans h3.symm)

lemma theta_terminal_left (M : MonoidalBiclosedCat) (B : SmallCat) :
    ∃ e : CatIso (funnyProd terminalCat B) (M.tensor terminalCat B),
      e.toFun = theta M terminalCat B := by
  refine ⟨catIsoTrans (funnyLeftUnitor B) (catIsoSymm (lUnit1 M B)), ?_⟩
  apply funnyFunctor_ext
  · funext ⟨⟨⟩, b⟩
    have h : (embR M terminalCat B PUnit.unit) = (lUnit1 M B).invFun := by
      dsimp [embR]
      have h1 : constObj terminalCat PUnit.unit = CatFunctor.id terminalCat := toTerminal_unique _
      rw [h1, M.tensorMap_id, catFunctor_comp_id]
    have hobj := embR_obj_eq_pt M terminalCat B PUnit.unit b
    rw [h] at hobj
    exact hobj
  · intro ⟨⟩ ⟨⟩ ⟨⟩ b
    dsimp [catIsoTrans, catIsoSymm, funnyLeftUnitor, CatFunctor.comp]
    erw [funnyLeftUnitorTo_left, theta_left]
    have h1 : (lUnit1 M B).invFun.map (B.id b) = (M.tensor terminalCat B).id ((lUnit1 M B).invFun.obj b) :=
      (lUnit1 M B).invFun.map_id b
    have h2 : (embL M terminalCat B b).map (terminalCat.id PUnit.unit) =
        (M.tensor terminalCat B).id (pt M terminalCat B PUnit.unit b) :=
      (embL M terminalCat B b).map_id PUnit.unit
    have hobj : (lUnit1 M B).invFun.obj b = pt M terminalCat B PUnit.unit b := by
      have h : (embR M terminalCat B PUnit.unit) = (lUnit1 M B).invFun := by
        dsimp [embR]
        rw [show constObj terminalCat PUnit.unit = CatFunctor.id terminalCat from toTerminal_unique _,
          M.tensorMap_id, catFunctor_comp_id]
      rw [← h]; exact embR_obj_eq_pt M terminalCat B PUnit.unit b
    have hid : ∀ {x y : (M.tensor terminalCat B).Obj}, x = y →
        HEq ((M.tensor terminalCat B).id x) ((M.tensor terminalCat B).id y) :=
      fun h => by cases h; exact HEq.rfl
    exact (heq_of_eq h1).trans ((hid hobj).trans (heq_of_eq h2).symm)
  · intro ⟨⟩ b₁ b₂ g
    dsimp [catIsoTrans, catIsoSymm, funnyLeftUnitor, CatFunctor.comp]
    erw [funnyLeftUnitorTo_right, theta_right]
    have h : embR M terminalCat B PUnit.unit = (lUnit1 M B).invFun := by
      dsimp [embR]
      rw [show constObj terminalCat PUnit.unit = CatFunctor.id terminalCat from toTerminal_unique _,
        M.tensorMap_id, catFunctor_comp_id]
    have h1 := embRMap_heq M terminalCat B PUnit.unit g
    rw [h] at h1
    exact h1.symm

lemma theta_terminal_right (M : MonoidalBiclosedCat) (A : SmallCat) :
    ∃ e : CatIso (funnyProd A terminalCat) (M.tensor A terminalCat),
      e.toFun = theta M A terminalCat := by
  refine ⟨catIsoTrans (funnyRightUnitor A) (catIsoSymm (rUnit1 M A)), ?_⟩
  have h : embL M A terminalCat PUnit.unit = (rUnit1 M A).invFun := by
    dsimp [embL]
    rw [show constObj terminalCat PUnit.unit = CatFunctor.id terminalCat from toTerminal_unique _,
      M.tensorMap_id, catFunctor_comp_id]
  apply funnyFunctor_ext
  · funext ⟨a, ⟨⟩⟩
    dsimp [catIsoTrans, catIsoSymm, funnyRightUnitor, funnyRightUnitorTo, CatFunctor.comp, theta, funnyLift, pt]
    rw [h]
  · intro a₁ a₂ f ⟨⟩
    dsimp [catIsoTrans, catIsoSymm, funnyRightUnitor, CatFunctor.comp]
    erw [funnyRightUnitorTo_left, theta_left]
    exact (catFunctor_map_heq h f).symm
  · intro a ⟨⟩ ⟨⟩ ⟨⟩
    dsimp [catIsoTrans, catIsoSymm, funnyRightUnitor, CatFunctor.comp]
    erw [funnyRightUnitorTo_right, theta_right, embRMap_id]
    have h1 : (rUnit1 M A).invFun.map (A.id a) = (M.tensor A terminalCat).id ((rUnit1 M A).invFun.obj a) :=
      (rUnit1 M A).invFun.map_id a
    have hobj : (rUnit1 M A).invFun.obj a = pt M A terminalCat a PUnit.unit := by
      dsimp [pt]; rw [h]
    have hid : ∀ {x y : (M.tensor A terminalCat).Obj}, x = y →
        HEq ((M.tensor A terminalCat).id x) ((M.tensor A terminalCat).id y) :=
      fun h => by cases h; exact HEq.rfl
    exact (heq_of_eq h1).trans (hid hobj)

/-! ### Pushout presentation of `path3Cat` as `arrowCat ⊔_{terminalCat} arrowCat` -/

def p3U : CatFunctor terminalCat (coprodCat Bool (fun _ => arrowCat)) :=
  CatFunctor.comp (constObj arrowCat true) (coprodIn (fun _ => arrowCat) false)

def p3V : CatFunctor terminalCat (coprodCat Bool (fun _ => arrowCat)) :=
  CatFunctor.comp (constObj arrowCat false) (coprodIn (fun _ => arrowCat) true)

def p3In0 : CatFunctor arrowCat path3Cat where
  obj b := match b with | false => ⟨0, by decide⟩ | true => ⟨1, by decide⟩
  map {x y} m := match x, y, m with
    | false, false, _ => ⟨Nat.le_refl 0⟩
    | false, true, _ => ⟨Nat.zero_le 1⟩
    | true, true, _ => ⟨Nat.le_refl 1⟩
    | true, false, ⟨h⟩ => False.elim (by cases h with | inl h => cases h | inr h => cases h)
  map_id x := by cases x <;> rfl
  map_comp {x y z} m n := rfl

def p3In1 : CatFunctor arrowCat path3Cat where
  obj b := match b with | false => ⟨1, by decide⟩ | true => ⟨2, by decide⟩
  map {x y} m := match x, y, m with
    | false, false, _ => ⟨Nat.le_refl 1⟩
    | false, true, _ => ⟨Nat.le_succ 1⟩
    | true, true, _ => ⟨Nat.le_refl 2⟩
    | true, false, ⟨h⟩ => False.elim (by cases h with | inl h => cases h | inr h => cases h)
  map_id x := by cases x <;> rfl
  map_comp {x y z} m n := rfl

def p3Comp : CatFunctor arrowCat path3Cat where
  obj b := match b with | false => ⟨0, by decide⟩ | true => ⟨2, by decide⟩
  map {x y} m := match x, y, m with
    | false, false, _ => ⟨Nat.le_refl 0⟩
    | false, true, _ => ⟨Nat.zero_le 2⟩
    | true, true, _ => ⟨Nat.le_refl 2⟩
    | true, false, ⟨h⟩ => False.elim (by cases h with | inl h => cases h | inr h => cases h)
  map_id x := by cases x <;> rfl
  map_comp {x y z} m n := rfl

def p3Ret0 : CatFunctor path3Cat arrowCat where
  obj i := match i with | ⟨0, _⟩ => false | ⟨1, _⟩ => true | ⟨2, _⟩ => true
  map {x y} m := match x, y, m with
    | ⟨0, _⟩, ⟨0, _⟩, _ => ⟨Or.inl rfl⟩
    | ⟨0, _⟩, ⟨1, _⟩, _ => ⟨Or.inl rfl⟩
    | ⟨0, _⟩, ⟨2, _⟩, _ => ⟨Or.inl rfl⟩
    | ⟨1, _⟩, ⟨1, _⟩, _ => ⟨Or.inr rfl⟩
    | ⟨1, _⟩, ⟨2, _⟩, _ => ⟨Or.inr rfl⟩
    | ⟨2, _⟩, ⟨2, _⟩, _ => ⟨Or.inr rfl⟩
    | ⟨1, _⟩, ⟨0, _⟩, ⟨h⟩ => False.elim (Nat.not_succ_le_zero 0 h)
    | ⟨2, _⟩, ⟨0, _⟩, ⟨h⟩ => False.elim (Nat.not_succ_le_zero 1 h)
    | ⟨2, _⟩, ⟨1, _⟩, ⟨h⟩ => False.elim (Nat.not_succ_le_self 1 h)
  map_id x := by rcases x with ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
  map_comp {x y z} m n := by
    rcases x with ⟨i, hi⟩; rcases y with ⟨j, hj⟩; rcases z with ⟨k, hk⟩
    match i, j, k, hi, hj, hk with
    | 0, 0, 0, _, _, _ => rfl | 0, 0, 1, _, _, _ => rfl | 0, 0, 2, _, _, _ => rfl
    | 0, 1, 1, _, _, _ => rfl | 0, 1, 2, _, _, _ => rfl | 0, 2, 2, _, _, _ => rfl
    | 1, 1, 1, _, _, _ => rfl | 1, 1, 2, _, _, _ => rfl | 1, 2, 2, _, _, _ => rfl
    | 2, 2, 2, _, _, _ => rfl
    | 1, 0, _, _, _, _ => exact False.elim (Nat.not_succ_le_zero 0 m.down)
    | 2, 0, _, _, _, _ => exact False.elim (Nat.not_succ_le_zero 1 m.down)
    | 2, 1, _, _, _, _ => exact False.elim (Nat.not_succ_le_self 1 m.down)
    | _, 1, 0, _, _, _ => exact False.elim (Nat.not_succ_le_zero 0 n.down)
    | _, 2, 0, _, _, _ => exact False.elim (Nat.not_succ_le_zero 1 n.down)
    | _, 2, 1, _, _, _ => exact False.elim (Nat.not_succ_le_self 1 n.down)
    | _ + 3, _, _, hi, _, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 _) hi)
    | _, _ + 3, _, _, hj, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 _) hj)
    | _, _, _ + 3, _, _, hk => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 _) hk)

def p3Ret1 : CatFunctor path3Cat arrowCat where
  obj i := match i with | ⟨0, _⟩ => false | ⟨1, _⟩ => false | ⟨2, _⟩ => true
  map {x y} m := match x, y, m with
    | ⟨0, _⟩, ⟨0, _⟩, _ => ⟨Or.inl rfl⟩
    | ⟨0, _⟩, ⟨1, _⟩, _ => ⟨Or.inl rfl⟩
    | ⟨0, _⟩, ⟨2, _⟩, _ => ⟨Or.inl rfl⟩
    | ⟨1, _⟩, ⟨1, _⟩, _ => ⟨Or.inl rfl⟩
    | ⟨1, _⟩, ⟨2, _⟩, _ => ⟨Or.inl rfl⟩
    | ⟨2, _⟩, ⟨2, _⟩, _ => ⟨Or.inr rfl⟩
    | ⟨1, _⟩, ⟨0, _⟩, ⟨h⟩ => False.elim (Nat.not_succ_le_zero 0 h)
    | ⟨2, _⟩, ⟨0, _⟩, ⟨h⟩ => False.elim (Nat.not_succ_le_zero 1 h)
    | ⟨2, _⟩, ⟨1, _⟩, ⟨h⟩ => False.elim (Nat.not_succ_le_self 1 h)
  map_id x := by rcases x with ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
  map_comp {x y z} m n := by
    rcases x with ⟨i, hi⟩; rcases y with ⟨j, hj⟩; rcases z with ⟨k, hk⟩
    match i, j, k, hi, hj, hk with
    | 0, 0, 0, _, _, _ => rfl | 0, 0, 1, _, _, _ => rfl | 0, 0, 2, _, _, _ => rfl
    | 0, 1, 1, _, _, _ => rfl | 0, 1, 2, _, _, _ => rfl | 0, 2, 2, _, _, _ => rfl
    | 1, 1, 1, _, _, _ => rfl | 1, 1, 2, _, _, _ => rfl | 1, 2, 2, _, _, _ => rfl
    | 2, 2, 2, _, _, _ => rfl
    | 1, 0, _, _, _, _ => exact False.elim (Nat.not_succ_le_zero 0 m.down)
    | 2, 0, _, _, _, _ => exact False.elim (Nat.not_succ_le_zero 1 m.down)
    | 2, 1, _, _, _, _ => exact False.elim (Nat.not_succ_le_self 1 m.down)
    | _, 1, 0, _, _, _ => exact False.elim (Nat.not_succ_le_zero 0 n.down)
    | _, 2, 0, _, _, _ => exact False.elim (Nat.not_succ_le_zero 1 n.down)
    | _, 2, 1, _, _, _ => exact False.elim (Nat.not_succ_le_self 1 n.down)
    | _ + 3, _, _, hi, _, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 _) hi)
    | _, _ + 3, _, _, hj, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 _) hj)
    | _, _, _ + 3, _, _, hk => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 _) hk)

lemma p3Comp_ret0 : CatFunctor.comp p3Comp p3Ret0 = CatFunctor.id arrowCat := by
  apply CatFunctor.ext (funext fun b => by cases b <;> rfl)
  intro x y m; cases x <;> cases y
  · cases m; exact HEq.rfl
  · cases m; exact HEq.rfl
  · rcases m with ⟨h⟩; cases h with | inl h => cases h | inr h => cases h
  · cases m; exact HEq.rfl

lemma p3Comp_ret1 : CatFunctor.comp p3Comp p3Ret1 = CatFunctor.id arrowCat := by
  apply CatFunctor.ext (funext fun b => by cases b <;> rfl)
  intro x y m; cases x <;> cases y
  · cases m; exact HEq.rfl
  · cases m; exact HEq.rfl
  · rcases m with ⟨h⟩; cases h with | inl h => cases h | inr h => cases h
  · cases m; exact HEq.rfl

lemma p3In0_ret0 : CatFunctor.comp p3In0 p3Ret0 = CatFunctor.id arrowCat := by
  apply CatFunctor.ext (funext fun b => by cases b <;> rfl)
  intro x y m; cases x <;> cases y
  · cases m; exact HEq.rfl
  · cases m; exact HEq.rfl
  · rcases m with ⟨h⟩; cases h with | inl h => cases h | inr h => cases h
  · cases m; exact HEq.rfl

lemma p3In1_ret1 : CatFunctor.comp p3In1 p3Ret1 = CatFunctor.id arrowCat := by
  apply CatFunctor.ext (funext fun b => by cases b <;> rfl)
  intro x y m; cases x <;> cases y
  · cases m; exact HEq.rfl
  · cases m; exact HEq.rfl
  · rcases m with ⟨h⟩; cases h with | inl h => cases h | inr h => cases h
  · cases m; exact HEq.rfl

lemma p3In0_ret1 : CatFunctor.comp p3In0 p3Ret1 =
    CatFunctor.comp (toTerminal arrowCat) (constObj arrowCat false) := by
  apply CatFunctor.ext (funext fun b => by cases b <;> rfl)
  intro x y m; cases x <;> cases y
  · cases m; exact HEq.rfl
  · cases m; exact HEq.rfl
  · rcases m with ⟨h⟩; cases h with | inl h => cases h | inr h => cases h
  · cases m; exact HEq.rfl

lemma p3In1_ret0 : CatFunctor.comp p3In1 p3Ret0 =
    CatFunctor.comp (toTerminal arrowCat) (constObj arrowCat true) := by
  apply CatFunctor.ext (funext fun b => by cases b <;> rfl)
  intro x y m; cases x <;> cases y
  · cases m; exact HEq.rfl
  · cases m; exact HEq.rfl
  · rcases m with ⟨h⟩; cases h with | inl h => cases h | inr h => cases h
  · cases m; exact HEq.rfl

/-- `path3Cat` is isomorphic to the coequalizer `coeqCat p3U p3V`. -/
def p3Iso : CatIso (coeqCat p3U p3V) path3Cat := by
  let hEq : CatFunctor.comp p3U (coprodDesc fun b => match b with | false => p3In0 | true => p3In1) =
      CatFunctor.comp p3V (coprodDesc fun b => match b with | false => p3In0 | true => p3In1) := by
    apply CatFunctor.ext (funext fun (x : terminalCat.Obj) => by cases x; rfl)
    intro ⟨⟩ ⟨⟩ ⟨⟩; exact HEq.rfl
  let toF : CatFunctor (coeqCat p3U p3V) path3Cat :=
    coeqDesc (coprodDesc fun b => match b with | false => p3In0 | true => p3In1) hEq
  let q := coeqProj p3U p3V
  have hmid : q.obj ⟨false, true⟩ = q.obj ⟨true, false⟩ :=
    catFunctor_obj_eq (coeqProj_eq p3U p3V) PUnit.unit
  let e01 : (coeqCat p3U p3V).Hom (q.obj ⟨false, false⟩) (q.obj ⟨false, true⟩) :=
    q.map (CoprodHom.mk (F := fun _ => arrowCat) false arrowHom01)
  let e12 : (coeqCat p3U p3V).Hom (q.obj ⟨false, true⟩) (q.obj ⟨true, true⟩) :=
    hmid.symm ▸ q.map (CoprodHom.mk (F := fun _ => arrowCat) true arrowHom01)
  let invF : CatFunctor path3Cat (coeqCat p3U p3V) :=
    { obj := fun i => match i with
        | ⟨0, _⟩ => q.obj ⟨false, false⟩
        | ⟨1, _⟩ => q.obj ⟨false, true⟩
        | ⟨2, _⟩ => q.obj ⟨true, true⟩
      map := fun {x y} m => match x, y, m with
        | ⟨0, _⟩, ⟨0, _⟩, _ => (coeqCat p3U p3V).id _
        | ⟨1, _⟩, ⟨1, _⟩, _ => (coeqCat p3U p3V).id _
        | ⟨2, _⟩, ⟨2, _⟩, _ => (coeqCat p3U p3V).id _
        | ⟨0, _⟩, ⟨1, _⟩, _ => e01
        | ⟨1, _⟩, ⟨2, _⟩, _ => e12
        | ⟨0, _⟩, ⟨2, _⟩, _ => (coeqCat p3U p3V).comp e01 e12
        | ⟨1, _⟩, ⟨0, _⟩, ⟨h⟩ => False.elim (Nat.not_succ_le_zero 0 h)
        | ⟨2, _⟩, ⟨0, _⟩, ⟨h⟩ => False.elim (Nat.not_succ_le_zero 1 h)
        | ⟨2, _⟩, ⟨1, _⟩, ⟨h⟩ => False.elim (Nat.not_succ_le_self 1 h)
      map_id := fun x => by rcases x with ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
      map_comp := fun {x y z} m n => by
        rcases x with ⟨i, hi⟩; rcases y with ⟨j, hj⟩; rcases z with ⟨k, hk⟩
        match i, j, k, hi, hj, hk with
        | 0, 0, 0, _, _, _ => exact ((coeqCat p3U p3V).id_comp _).symm
        | 0, 0, 1, _, _, _ => exact ((coeqCat p3U p3V).id_comp _).symm
        | 0, 0, 2, _, _, _ => exact ((coeqCat p3U p3V).id_comp _).symm
        | 0, 1, 1, _, _, _ => exact ((coeqCat p3U p3V).comp_id _).symm
        | 0, 1, 2, _, _, _ => rfl
        | 0, 2, 2, _, _, _ => exact ((coeqCat p3U p3V).comp_id _).symm
        | 1, 1, 1, _, _, _ => exact ((coeqCat p3U p3V).id_comp _).symm
        | 1, 1, 2, _, _, _ => exact ((coeqCat p3U p3V).id_comp _).symm
        | 1, 2, 2, _, _, _ => exact ((coeqCat p3U p3V).comp_id _).symm
        | 2, 2, 2, _, _, _ => exact ((coeqCat p3U p3V).id_comp _).symm
        | 1, 0, _, _, _, _ => exact False.elim (Nat.not_succ_le_zero 0 m.down)
        | 2, 0, _, _, _, _ => exact False.elim (Nat.not_succ_le_zero 1 m.down)
        | 2, 1, _, _, _, _ => exact False.elim (Nat.not_succ_le_self 1 m.down)
        | _, 1, 0, _, _, _ => exact False.elim (Nat.not_succ_le_zero 0 n.down)
        | _, 2, 0, _, _, _ => exact False.elim (Nat.not_succ_le_zero 1 n.down)
        | _, 2, 1, _, _, _ => exact False.elim (Nat.not_succ_le_self 1 n.down)
        | _ + 3, _, _, hi, _, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 _) hi)
        | _, _ + 3, _, _, hj, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 _) hj)
        | _, _, _ + 3, _, _, hk => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 _) hk) }
  exact
    { toFun := toF
      invFun := invF
      left_inv := by
        apply coeq_uniq
        rw [← catFunctor_comp_assoc, catFunctor_comp_id]
        have htd : CatFunctor.comp q toF = coprodDesc (fun b => match b with | false => p3In0 | true => p3In1) :=
          coeqProj_desc _ _
        rw [htd]
        apply coprod_uniq
        intro b
        rw [← catFunctor_comp_assoc, coprodIn_desc]
        cases b
        · apply CatFunctor.ext (funext fun s => by cases s <;> rfl)
          intro s₁ s₂ m; cases s₁ <;> cases s₂
          · have hm : m = arrowCat.id false := by cases m; rfl
            rw [hm]
            exact heq_of_eq ((q.map_id ⟨false, false⟩).symm)
          · have hm : m = arrowHom01 := by cases m; rfl
            rw [hm]; exact HEq.rfl
          · rcases m with ⟨h⟩; cases h with | inl h => cases h | inr h => cases h
          · have hm : m = arrowCat.id true := by cases m; rfl
            rw [hm]
            exact heq_of_eq ((q.map_id ⟨false, true⟩).symm)
        · apply CatFunctor.ext (funext fun s => by cases s; exact hmid; rfl)
          intro s₁ s₂ m; cases s₁ <;> cases s₂
          · have hm : m = arrowCat.id false := by cases m; rfl
            rw [hm]
            have h1 : (CatFunctor.comp (coprodIn (fun _ => arrowCat) true) q).map (arrowCat.id false) =
                (coeqCat p3U p3V).id (q.obj ⟨true, false⟩) :=
              (CatFunctor.comp (coprodIn (fun _ => arrowCat) true) q).map_id false
            have hid : ∀ {x y : (coeqCat p3U p3V).Obj}, x = y →
                HEq ((coeqCat p3U p3V).id x) ((coeqCat p3U p3V).id y) :=
              fun h => by cases h; exact HEq.rfl
            exact (hid hmid).trans (heq_of_eq h1).symm
          · have hm : m = arrowHom01 := by cases m; rfl
            rw [hm]
            have hrec : ∀ {x₁ x₂ y : (coeqCat p3U p3V).Obj} (hx : x₁ = x₂)
                (f : (coeqCat p3U p3V).Hom x₁ y), HEq (hx ▸ f) f := fun hx f => by
              cases hx; exact HEq.rfl
            exact hrec hmid.symm _
          · rcases m with ⟨h⟩; cases h with | inl h => cases h | inr h => cases h
          · have hm : m = arrowCat.id true := by cases m; rfl
            rw [hm]
            exact heq_of_eq ((q.map_id ⟨true, true⟩).symm)
      right_inv := by
        apply CatFunctor.ext
        · funext x; rcases x with ⟨i, hi⟩
          match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
        · intro x y m
          rcases x with ⟨i, hi⟩; rcases y with ⟨j, hj⟩
          have hsub : ∀ {p q : path3Cat.Hom ⟨i, hi⟩ ⟨j, hj⟩}, p = q := fun {p q} => by
            cases p; cases q; rfl
          match i, j, hi, hj with
          | 0, 0, _, _ => exact heq_of_eq hsub
          | 0, 1, _, _ => exact heq_of_eq hsub
          | 0, 2, _, _ => exact heq_of_eq hsub
          | 1, 1, _, _ => exact heq_of_eq hsub
          | 1, 2, _, _ => exact heq_of_eq hsub
          | 2, 2, _, _ => exact heq_of_eq hsub
          | 1, 0, _, _ => exact False.elim (Nat.not_succ_le_zero 0 m.down)
          | 2, 0, _, _ => exact False.elim (Nat.not_succ_le_zero 1 m.down)
          | 2, 1, _, _ => exact False.elim (Nat.not_succ_le_self 1 m.down) }

lemma p3In0_eq : CatFunctor.comp (coprodIn (fun _ => arrowCat) false)
    (CatFunctor.comp (coeqProj p3U p3V) p3Iso.toFun) = p3In0 := by
  have h1 : CatFunctor.comp (coeqProj p3U p3V) p3Iso.toFun =
      coprodDesc (fun b => match b with | false => p3In0 | true => p3In1) :=
    coeqProj_desc _ _
  rw [h1, coprodIn_desc]

lemma p3In1_eq : CatFunctor.comp (coprodIn (fun _ => arrowCat) true)
    (CatFunctor.comp (coeqProj p3U p3V) p3Iso.toFun) = p3In1 := by
  have h1 : CatFunctor.comp (coeqProj p3U p3V) p3Iso.toFun =
      coprodDesc (fun b => match b with | false => p3In0 | true => p3In1) :=
    coeqProj_desc _ _
  rw [h1, coprodIn_desc]

/-- Foltz–Kelly–Lair's pushout trick: every object of `M.tensor 2 2` is of the form `pt M 2 2 a b`,
    so `(kappa M 2 2).obj` is bijective! -/
lemma tensor22_obj_eq_pt (M : MonoidalBiclosedCat) (x : (M.tensor arrowCat arrowCat).Obj) :
    x = pt M arrowCat arrowCat ((proj1 M arrowCat arrowCat).obj x) ((proj2 M arrowCat arrowCat).obj x) := by
  let L := LeftAdjointEndo.ofRightTensor M arrowCat
  let eCop := L.coprodIso Bool (fun _ => arrowCat)
  let eCoeq := L.coeqIso p3U p3V
  let eP3 := L.mapIso p3Iso
  let eAll := catIsoTrans eCoeq eP3
  have hsurj : ∃ (k : Bool) (y : (M.tensor arrowCat arrowCat).Obj),
      (L.map p3Comp).obj x = (L.map (if k then p3In1 else p3In0)).obj y := by
    generalize hzdef : eAll.invFun.obj ((L.map p3Comp).obj x) = z
    induction z using Quot.ind with
    | _ w =>
      let p := eCop.invFun.obj w
      refine ⟨p.1, p.2, ?_⟩
      have hw : eCop.toFun.obj p = w := catFunctor_obj_eq eCop.right_inv w
      have hz : eAll.toFun.obj (Quot.mk _ w) = (L.map p3Comp).obj x := by
        rw [← hzdef]; exact catFunctor_obj_eq eAll.right_inv ((L.map p3Comp).obj x)
      rw [← hz, ← hw]
      have hcomm : ∀ (k : Bool),
          CatFunctor.comp (coprodIn (fun _ => L.obj arrowCat) k)
            (CatFunctor.comp eCop.toFun (CatFunctor.comp (coeqProj (L.map p3U) (L.map p3V)) eAll.toFun)) =
          L.map (if k then p3In1 else p3In0) := fun k => by
        dsimp [eAll, eCoeq, eP3, eCop, catIsoTrans, LeftAdjointEndo.mapIso, LeftAdjointEndo.coeqIso,
          LeftAdjointEndo.coprodIso]
        rw [← catFunctor_comp_assoc (coeqProj _ _), coeqProj_desc, ← catFunctor_comp_assoc,
          coprodIn_desc, ← L.map_comp, ← L.map_comp]
        cases k
        · exact congrArg L.map p3In0_eq
        · exact congrArg L.map p3In1_eq
      exact catFunctor_obj_eq (hcomm p.1) p.2
  rcases hsurj with ⟨k, y, hky⟩
  cases k
  · change (L.map p3Comp).obj x = (L.map p3In0).obj y at hky
    have hret := congrArg (L.map p3Ret1).obj hky
    have hL : (L.map p3Ret1).obj ((L.map p3Comp).obj x) = x := by
      have h := catFunctor_obj_eq (by rw [← L.map_comp, p3Comp_ret1, L.map_id] :
        CatFunctor.comp (L.map p3Comp) (L.map p3Ret1) = CatFunctor.id (L.obj arrowCat)) x
      exact h
    have hR : (L.map p3Ret1).obj ((L.map p3In0).obj y) =
        (embR M arrowCat arrowCat false).obj ((proj2 M arrowCat arrowCat).obj y) := by
      have h : CatFunctor.comp (L.map p3In0) (L.map p3Ret1) =
          CatFunctor.comp (proj2 M arrowCat arrowCat) (embR M arrowCat arrowCat false) := by
        rw [← L.map_comp, p3In0_ret1, L.map_comp]
        dsimp [L, LeftAdjointEndo.ofRightTensor, proj2, embR]
        rw [catFunctor_comp_assoc, ← catFunctor_comp_assoc (lUnit1 M arrowCat).toFun,
          (lUnit1 M arrowCat).left_inv, catFunctor_id_comp]
      exact catFunctor_obj_eq h y
    have hret' : x = pt M arrowCat arrowCat false ((proj2 M arrowCat arrowCat).obj y) :=
      hL.symm.trans (hret.trans (hR.trans (embR_obj_eq_pt M arrowCat arrowCat false _)))
    erw [hret', proj1_pt, proj2_pt]
  · change (L.map p3Comp).obj x = (L.map p3In1).obj y at hky
    have hret := congrArg (L.map p3Ret0).obj hky
    have hL : (L.map p3Ret0).obj ((L.map p3Comp).obj x) = x := by
      have h := catFunctor_obj_eq (by rw [← L.map_comp, p3Comp_ret0, L.map_id] :
        CatFunctor.comp (L.map p3Comp) (L.map p3Ret0) = CatFunctor.id (L.obj arrowCat)) x
      exact h
    have hR : (L.map p3Ret0).obj ((L.map p3In1).obj y) =
        (embR M arrowCat arrowCat true).obj ((proj2 M arrowCat arrowCat).obj y) := by
      have h : CatFunctor.comp (L.map p3In1) (L.map p3Ret0) =
          CatFunctor.comp (proj2 M arrowCat arrowCat) (embR M arrowCat arrowCat true) := by
        rw [← L.map_comp, p3In1_ret0, L.map_comp]
        dsimp [L, LeftAdjointEndo.ofRightTensor, proj2, embR]
        rw [catFunctor_comp_assoc, ← catFunctor_comp_assoc (lUnit1 M arrowCat).toFun,
          (lUnit1 M arrowCat).left_inv, catFunctor_id_comp]
      exact catFunctor_obj_eq h y
    erw [hL, hR, embR_obj_eq_pt] at hret
    erw [hret, proj1_pt, proj2_pt]

/-! ### Generic pushout `PQCat` for a `SquareSlice` (instantiated twice: right and left) -/

/-- Axiomatized slice of `Q := M.tensor 2 2` along one variable (`L = - ⊗ 2` or `L = 2 ⊗ -`). -/
structure SquareSlice where
  L : LeftAdjointEndo
  p1 : CatFunctor (L.obj arrowCat) arrowCat
  p2 : CatFunctor (L.obj arrowCat) arrowCat
  pt : Bool → Bool → (L.obj arrowCat).Obj
  p1_pt : ∀ a b, p1.obj (pt a b) = a
  p2_pt : ∀ a b, p2.obj (pt a b) = b
  obj_eq : ∀ x : (L.obj arrowCat).Obj, x = pt (p1.obj x) (p2.obj x)
  e1 : CatIso (L.obj terminalCat) arrowCat
  emb : Bool → CatFunctor arrowCat (L.obj arrowCat)
  emb_obj : ∀ a b, (emb a).obj b = pt a b
  emb_eq : ∀ a, CatFunctor.comp e1.invFun (L.map (constObj arrowCat a)) = emb a
  p2_eq : CatFunctor.comp (L.map (toTerminal arrowCat)) e1.toFun = p2

abbrev SquareSlice.Q (S : SquareSlice) : SmallCat := S.L.obj arrowCat

lemma SquareSlice.hom_mono (S : SquareSlice) {a₁ b₁ a₂ b₂ : Bool}
    (f : S.Q.Hom (S.pt a₁ b₁) (S.pt a₂ b₂)) :
    (a₁ = true → a₂ = true) ∧ (b₁ = true → b₂ = true) := by
  constructor
  · intro ha1
    have m1 := S.p1.map f
    rw [S.p1_pt, S.p1_pt, ha1] at m1
    cases a₂
    · rcases m1 with ⟨h⟩; cases h with | inl h => cases h | inr h => cases h
    · rfl
  · intro hb1
    have m2 := S.p2.map f
    rw [S.p2_pt, S.p2_pt, hb1] at m2
    cases b₂
    · rcases m2 with ⟨h⟩; cases h with | inl h => cases h | inr h => cases h
    · rfl

/-- Objects of the explicit pushout `PQCat S` are `Fin 3 × Bool`. -/
abbrev PQObj : Type := Fin 3 × Bool

def pqObj0 (a b : Bool) : PQObj := (if a then ⟨1, by decide⟩ else ⟨0, by decide⟩, b)
def pqObj1 (a b : Bool) : PQObj := (if a then ⟨2, by decide⟩ else ⟨1, by decide⟩, b)

inductive PQStep (S : SquareSlice) : PQObj → PQObj → Type
  | c0 {a₁ b₁ a₂ b₂ : Bool} (f : S.Q.Hom (S.pt a₁ b₁) (S.pt a₂ b₂)) :
      PQStep S (pqObj0 a₁ b₁) (pqObj0 a₂ b₂)
  | c1 {a₁ b₁ a₂ b₂ : Bool} (f : S.Q.Hom (S.pt a₁ b₁) (S.pt a₂ b₂)) :
      PQStep S (pqObj1 a₁ b₁) (pqObj1 a₂ b₂)

inductive PQPath (S : SquareSlice) : PQObj → PQObj → Type
  | nil (p : PQObj) : PQPath S p p
  | cons {p q r : PQObj} (s : PQStep S p q) (xs : PQPath S q r) : PQPath S p r

def PQPath.append {S : SquareSlice} {p q r : PQObj} :
    PQPath S p q → PQPath S q r → PQPath S p r
  | .nil _, ys => ys
  | .cons s xs, ys => .cons s (xs.append ys)

lemma PQPath.append_nil {S : SquareSlice} {p q : PQObj} (xs : PQPath S p q) :
    xs.append (.nil q) = xs := by
  induction xs with
  | nil => rfl
  | cons s xs ih => exact congrArg (PQPath.cons s) ih

lemma PQPath.append_assoc {S : SquareSlice} {p q r t : PQObj}
    (xs : PQPath S p q) (ys : PQPath S q r) (zs : PQPath S r t) :
    (xs.append ys).append zs = xs.append (ys.append zs) := by
  induction xs with
  | nil => rfl
  | cons s xs ih => exact congrArg (PQPath.cons s) (ih ys)

inductive PQRel (S : SquareSlice) : ∀ {p q : PQObj}, PQPath S p q → PQPath S p q → Prop
  | id0 (a b : Bool) :
      PQRel S (.cons (.c0 (S.Q.id (S.pt a b))) (.nil _)) (.nil _)
  | comp0 {a₁ b₁ a₂ b₂ a₃ b₃ : Bool}
      (f : S.Q.Hom (S.pt a₁ b₁) (S.pt a₂ b₂)) (g : S.Q.Hom (S.pt a₂ b₂) (S.pt a₃ b₃)) :
      PQRel S (.cons (.c0 (S.Q.comp f g)) (.nil _)) (.cons (.c0 f) (.cons (.c0 g) (.nil _)))
  | id1 (a b : Bool) :
      PQRel S (.cons (.c1 (S.Q.id (S.pt a b))) (.nil _)) (.nil _)
  | comp1 {a₁ b₁ a₂ b₂ a₃ b₃ : Bool}
      (f : S.Q.Hom (S.pt a₁ b₁) (S.pt a₂ b₂)) (g : S.Q.Hom (S.pt a₂ b₂) (S.pt a₃ b₃)) :
      PQRel S (.cons (.c1 (S.Q.comp f g)) (.nil _)) (.cons (.c1 f) (.cons (.c1 g) (.nil _)))
  | glue {b₁ b₂ : Bool} (m : arrowCat.Hom b₁ b₂) :
      PQRel S
        (.cons (.c0 (homCast (S.emb_obj true b₁) (S.emb_obj true b₂) ((S.emb true).map m))) (.nil _))
        (.cons (.c1 (homCast (S.emb_obj false b₁) (S.emb_obj false b₂) ((S.emb false).map m))) (.nil _))
  | append_left {p q r : PQObj} (xs : PQPath S p q) {ys₁ ys₂ : PQPath S q r} :
      PQRel S ys₁ ys₂ → PQRel S (xs.append ys₁) (xs.append ys₂)
  | append_right {p q r : PQObj} {xs₁ xs₂ : PQPath S p q} (ys : PQPath S q r) :
      PQRel S xs₁ xs₂ → PQRel S (xs₁.append ys) (xs₂.append ys)

def PQCat (S : SquareSlice) : SmallCat where
  Obj := PQObj
  Hom p q := Quot (@PQRel S p q)
  id p := Quot.mk _ (.nil p)
  comp := Quot.lift₂ (fun xs ys => Quot.mk _ (xs.append ys))
    (fun xs _ _ h => Quot.sound (PQRel.append_left xs h))
    (fun _ _ ys h => Quot.sound (PQRel.append_right ys h))
  id_comp := Quot.ind fun _ => rfl
  comp_id := Quot.ind fun xs => congrArg (Quot.mk _) (PQPath.append_nil xs)
  comp_assoc f g h := by
    induction f using Quot.ind with | _ xs =>
    induction g using Quot.ind with | _ ys =>
    induction h using Quot.ind with | _ zs =>
    exact congrArg (Quot.mk _) (PQPath.append_assoc xs ys zs)

def pqCopy0 (S : SquareSlice) : CatFunctor S.Q (PQCat S) where
  obj x := pqObj0 (S.p1.obj x) (S.p2.obj x)
  map {x y} f := Quot.mk _ (.cons (.c0 (homCast (S.obj_eq x) (S.obj_eq y) f)) (.nil _))
  map_id x := by
    rw [homCast_id (S.obj_eq x)]; exact Quot.sound (PQRel.id0 _ _)
  map_comp {x y z} f g := by
    rw [homCast_comp (S.obj_eq x) (S.obj_eq y) (S.obj_eq z) f g]; exact Quot.sound (PQRel.comp0 _ _)

def pqCopy1 (S : SquareSlice) : CatFunctor S.Q (PQCat S) where
  obj x := pqObj1 (S.p1.obj x) (S.p2.obj x)
  map {x y} f := Quot.mk _ (.cons (.c1 (homCast (S.obj_eq x) (S.obj_eq y) f)) (.nil _))
  map_id x := by
    rw [homCast_id (S.obj_eq x)]; exact Quot.sound (PQRel.id1 _ _)
  map_comp {x y z} f g := by
    rw [homCast_comp (S.obj_eq x) (S.obj_eq y) (S.obj_eq z) f g]; exact Quot.sound (PQRel.comp1 _ _)

lemma pqStep_c0_heq (S : SquareSlice) {a₁ b₁ a₂ b₂ a₁' b₁' a₂' b₂' : Bool}
    (ha1 : a₁ = a₁') (hb1 : b₁ = b₁') (ha2 : a₂ = a₂') (hb2 : b₂ = b₂')
    {f : S.Q.Hom (S.pt a₁ b₁) (S.pt a₂ b₂)} {g : S.Q.Hom (S.pt a₁' b₁') (S.pt a₂' b₂')}
    (hfg : HEq f g) :
    HEq (Quot.mk (@PQRel S _ _) (.cons (.c0 f) (.nil _)))
        (Quot.mk (@PQRel S _ _) (.cons (.c0 g) (.nil _))) := by
  cases ha1; cases hb1; cases ha2; cases hb2; cases hfg; exact HEq.rfl

lemma pqStep_c1_heq (S : SquareSlice) {a₁ b₁ a₂ b₂ a₁' b₁' a₂' b₂' : Bool}
    (ha1 : a₁ = a₁') (hb1 : b₁ = b₁') (ha2 : a₂ = a₂') (hb2 : b₂ = b₂')
    {f : S.Q.Hom (S.pt a₁ b₁) (S.pt a₂ b₂)} {g : S.Q.Hom (S.pt a₁' b₁') (S.pt a₂' b₂')}
    (hfg : HEq f g) :
    HEq (Quot.mk (@PQRel S _ _) (.cons (.c1 f) (.nil _)))
        (Quot.mk (@PQRel S _ _) (.cons (.c1 g) (.nil _))) := by
  cases ha1; cases hb1; cases ha2; cases hb2; cases hfg; exact HEq.rfl

lemma pqCopy_glue (S : SquareSlice) :
    CatFunctor.comp (S.emb true) (pqCopy0 S) = CatFunctor.comp (S.emb false) (pqCopy1 S) := by
  apply CatFunctor.ext
  · funext b
    dsimp [CatFunctor.comp, pqCopy0, pqCopy1]
    erw [S.emb_obj, S.emb_obj, S.p1_pt, S.p2_pt, S.p1_pt, S.p2_pt]; rfl
  · intro b₁ b₂ m
    dsimp [CatFunctor.comp, pqCopy0, pqCopy1]
    have hp1t : ∀ b : Bool, S.p1.obj ((S.emb true).obj b) = true := fun b => by erw [S.emb_obj, S.p1_pt]
    have hp2t : ∀ b : Bool, S.p2.obj ((S.emb true).obj b) = b := fun b => by erw [S.emb_obj, S.p2_pt]
    have hp1f : ∀ b : Bool, S.p1.obj ((S.emb false).obj b) = false := fun b => by erw [S.emb_obj, S.p1_pt]
    have hp2f : ∀ b : Bool, S.p2.obj ((S.emb false).obj b) = b := fun b => by erw [S.emb_obj, S.p2_pt]
    have hL := pqStep_c0_heq S (hp1t b₁) (hp2t b₁) (hp1t b₂) (hp2t b₂)
      ((homCast_heq (S.obj_eq ((S.emb true).obj b₁)) (S.obj_eq ((S.emb true).obj b₂)) ((S.emb true).map m)).trans
        (homCast_heq (S.emb_obj true b₁) (S.emb_obj true b₂) ((S.emb true).map m)).symm)
    have hR := pqStep_c1_heq S (hp1f b₁) (hp2f b₁) (hp1f b₂) (hp2f b₂)
      ((homCast_heq (S.obj_eq ((S.emb false).obj b₁)) (S.obj_eq ((S.emb false).obj b₂)) ((S.emb false).map m)).trans
        (homCast_heq (S.emb_obj false b₁) (S.emb_obj false b₂) ((S.emb false).map m)).symm)
    exact hL.trans ((heq_of_eq (Quot.sound (PQRel.glue m))).trans hR.symm)

/-- Universal property of `PQCat S`: any pair of functors `F₀, F₁ : Q → C` agreeing on the glued
    edge `S.emb true ≫ F₀ = S.emb false ≫ F₁` descends uniquely to `PQCat S → C`. -/
def pqDescObj (S : SquareSlice) {C : SmallCat} (F₀ F₁ : CatFunctor S.Q C) : PQObj → C.Obj
  | (⟨0, _⟩, b) => F₀.obj (S.pt false b)
  | (⟨1, _⟩, b) => F₀.obj (S.pt true b)
  | (⟨2, _⟩, b) => F₁.obj (S.pt true b)

lemma pqDescObj_eq0 (S : SquareSlice) {C : SmallCat} (F₀ F₁ : CatFunctor S.Q C) (a b : Bool) :
    pqDescObj S F₀ F₁ (pqObj0 a b) = F₀.obj (S.pt a b) := by
  cases a <;> rfl

lemma pqDescObj_eq1 (S : SquareSlice) {C : SmallCat} (F₀ F₁ : CatFunctor S.Q C)
    (hglue : CatFunctor.comp (S.emb true) F₀ = CatFunctor.comp (S.emb false) F₁) (a b : Bool) :
    pqDescObj S F₀ F₁ (pqObj1 a b) = F₁.obj (S.pt a b) := by
  cases a
  · have h := catFunctor_obj_eq hglue b
    dsimp [CatFunctor.comp] at h
    erw [S.emb_obj, S.emb_obj] at h
    exact h
  · rfl

def pqDescStep (S : SquareSlice) {C : SmallCat} (F₀ F₁ : CatFunctor S.Q C)
    (hglue : CatFunctor.comp (S.emb true) F₀ = CatFunctor.comp (S.emb false) F₁)
    {p q : PQObj} : PQStep S p q → C.Hom (pqDescObj S F₀ F₁ p) (pqDescObj S F₀ F₁ q)
  | .c0 (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂) f =>
      homCast (pqDescObj_eq0 S F₀ F₁ a₁ b₁).symm (pqDescObj_eq0 S F₀ F₁ a₂ b₂).symm (F₀.map f)
  | .c1 (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂) f =>
      homCast (pqDescObj_eq1 S F₀ F₁ hglue a₁ b₁).symm (pqDescObj_eq1 S F₀ F₁ hglue a₂ b₂).symm (F₁.map f)

def pqDescPath (S : SquareSlice) {C : SmallCat} (F₀ F₁ : CatFunctor S.Q C)
    (hglue : CatFunctor.comp (S.emb true) F₀ = CatFunctor.comp (S.emb false) F₁)
    {p q : PQObj} : PQPath S p q → C.Hom (pqDescObj S F₀ F₁ p) (pqDescObj S F₀ F₁ q)
  | .nil p => C.id (pqDescObj S F₀ F₁ p)
  | .cons s xs => C.comp (pqDescStep S F₀ F₁ hglue s) (pqDescPath S F₀ F₁ hglue xs)

lemma pqDescPath_append (S : SquareSlice) {C : SmallCat} (F₀ F₁ : CatFunctor S.Q C)
    (hglue : CatFunctor.comp (S.emb true) F₀ = CatFunctor.comp (S.emb false) F₁)
    {p q r : PQObj} (xs : PQPath S p q) (ys : PQPath S q r) :
    pqDescPath S F₀ F₁ hglue (xs.append ys) =
      C.comp (pqDescPath S F₀ F₁ hglue xs) (pqDescPath S F₀ F₁ hglue ys) := by
  induction xs with
  | nil => exact (C.id_comp _).symm
  | cons s xs ih =>
    dsimp [PQPath.append, pqDescPath]
    rw [ih, C.comp_assoc]

def pqDesc (S : SquareSlice) {C : SmallCat} (F₀ F₁ : CatFunctor S.Q C)
    (hglue : CatFunctor.comp (S.emb true) F₀ = CatFunctor.comp (S.emb false) F₁) :
    CatFunctor (PQCat S) C where
  obj := pqDescObj S F₀ F₁
  map := Quot.lift (pqDescPath S F₀ F₁ hglue) (by
    intro xs ys h
    induction h with
    | id0 a b =>
      dsimp [pqDescPath, pqDescStep]
      rw [C.comp_id, F₀.map_id, homCast_id]
    | comp0 f g =>
      dsimp [pqDescPath, pqDescStep]
      rw [C.comp_id, C.comp_id, F₀.map_comp, homCast_comp]
    | id1 a b =>
      dsimp [pqDescPath, pqDescStep]
      rw [C.comp_id, F₁.map_id, homCast_id]
    | comp1 f g =>
      dsimp [pqDescPath, pqDescStep]
      rw [C.comp_id, C.comp_id, F₁.map_comp, homCast_comp]
    | glue m =>
      dsimp [pqDescPath, pqDescStep]
      erw [C.comp_id, C.comp_id]
      have h1 := homCast_heq (pqDescObj_eq0 S F₀ F₁ true _).symm (pqDescObj_eq0 S F₀ F₁ true _).symm
        (F₀.map (homCast (S.emb_obj true _) (S.emb_obj true _) ((S.emb true).map m)))
      have h2 := map_homCast_heq F₀ (S.emb_obj true _) (S.emb_obj true _) ((S.emb true).map m)
      have h3 := catFunctor_map_heq hglue m
      have h4 := map_homCast_heq F₁ (S.emb_obj false _) (S.emb_obj false _) ((S.emb false).map m)
      have h5 := homCast_heq (pqDescObj_eq1 S F₀ F₁ hglue false _).symm
        (pqDescObj_eq1 S F₀ F₁ hglue false _).symm
        (F₁.map (homCast (S.emb_obj false _) (S.emb_obj false _) ((S.emb false).map m)))
      exact eq_of_heq (h1.trans (h2.trans (h3.trans (h4.symm.trans h5.symm))))
    | append_left xs _ ih =>
      rw [pqDescPath_append, pqDescPath_append, ih]
    | append_right ys _ ih =>
      rw [pqDescPath_append, pqDescPath_append, ih])
  map_id _ := rfl
  map_comp f g := by
    induction f using Quot.ind with | _ xs =>
    induction g using Quot.ind with | _ ys =>
    exact pqDescPath_append S F₀ F₁ hglue xs ys

lemma pqCopy0_desc (S : SquareSlice) {C : SmallCat} (F₀ F₁ : CatFunctor S.Q C)
    (hglue : CatFunctor.comp (S.emb true) F₀ = CatFunctor.comp (S.emb false) F₁) :
    CatFunctor.comp (pqCopy0 S) (pqDesc S F₀ F₁ hglue) = F₀ := by
  apply CatFunctor.ext
  · funext x
    dsimp [CatFunctor.comp, pqCopy0, pqDesc]
    erw [pqDescObj_eq0, ← S.obj_eq x]
  · intro x y f
    dsimp [CatFunctor.comp, pqCopy0, pqDesc, pqDescPath, pqDescStep]
    rw [C.comp_id]
    have h1 := homCast_heq (pqDescObj_eq0 S F₀ F₁ (S.p1.obj x) (S.p2.obj x)).symm
      (pqDescObj_eq0 S F₀ F₁ (S.p1.obj y) (S.p2.obj y)).symm
      (F₀.map ((S.obj_eq x) ▸ (S.obj_eq y) ▸ f))
    have h2 := map_homCast_heq F₀ (S.obj_eq x) (S.obj_eq y) f
    exact h1.trans h2

lemma pqCopy1_desc (S : SquareSlice) {C : SmallCat} (F₀ F₁ : CatFunctor S.Q C)
    (hglue : CatFunctor.comp (S.emb true) F₀ = CatFunctor.comp (S.emb false) F₁) :
    CatFunctor.comp (pqCopy1 S) (pqDesc S F₀ F₁ hglue) = F₁ := by
  apply CatFunctor.ext
  · funext x
    dsimp [CatFunctor.comp, pqCopy1, pqDesc]
    erw [pqDescObj_eq1 S F₀ F₁ hglue, ← S.obj_eq x]
  · intro x y f
    dsimp [CatFunctor.comp, pqCopy1, pqDesc, pqDescPath, pqDescStep]
    rw [C.comp_id]
    have h1 := homCast_heq (pqDescObj_eq1 S F₀ F₁ hglue (S.p1.obj x) (S.p2.obj x)).symm
      (pqDescObj_eq1 S F₀ F₁ hglue (S.p1.obj y) (S.p2.obj y)).symm
      (F₁.map ((S.obj_eq x) ▸ (S.obj_eq y) ▸ f))
    have h2 := map_homCast_heq F₁ (S.obj_eq x) (S.obj_eq y) f
    exact h1.trans h2

lemma pq_uniq (S : SquareSlice) {C : SmallCat} {H₁ H₂ : CatFunctor (PQCat S) C}
    (h0 : CatFunctor.comp (pqCopy0 S) H₁ = CatFunctor.comp (pqCopy0 S) H₂)
    (h1 : CatFunctor.comp (pqCopy1 S) H₁ = CatFunctor.comp (pqCopy1 S) H₂) :
    H₁ = H₂ := by
  have hobj : H₁.obj = H₂.obj := funext fun p => by
    rcases p with ⟨⟨i, hi⟩, b⟩
    match i, hi with
    | 0, _ =>
      have hx := catFunctor_obj_eq h0 (S.pt false b)
      dsimp [CatFunctor.comp, pqCopy0] at hx; rw [S.p1_pt, S.p2_pt] at hx; exact hx
    | 1, _ =>
      have hx := catFunctor_obj_eq h0 (S.pt true b)
      dsimp [CatFunctor.comp, pqCopy0] at hx; rw [S.p1_pt, S.p2_pt] at hx; exact hx
    | 2, _ =>
      have hx := catFunctor_obj_eq h1 (S.pt true b)
      dsimp [CatFunctor.comp, pqCopy1] at hx; rw [S.p1_pt, S.p2_pt] at hx; exact hx
  apply CatFunctor.ext hobj
  intro p q m
  induction m using Quot.ind with | _ xs =>
  induction xs with
  | nil p =>
    have h1' := H₁.map_id p; have h2' := H₂.map_id p
    have hp := congrFun hobj p
    have hid : ∀ {x y : C.Obj}, x = y → HEq (C.id x) (C.id y) := fun h => by cases h; exact HEq.rfl
    exact (heq_of_eq h1').trans ((hid hp).trans (heq_of_eq h2').symm)
  | cons s xs ih =>
    have hstep : HEq (H₁.map (Quot.mk _ (.cons s (.nil _)))) (H₂.map (Quot.mk _ (.cons s (.nil _)))) := by
      cases s with
      | c0 f =>
        rename_i a₁ b₁ a₂ b₂
        have hf := catFunctor_map_heq h0 f
        dsimp [CatFunctor.comp, pqCopy0] at hf
        have hq := pqStep_c0_heq S (S.p1_pt a₁ b₁) (S.p2_pt a₁ b₁) (S.p1_pt a₂ b₂) (S.p2_pt a₂ b₂)
          (homCast_heq (S.obj_eq (S.pt a₁ b₁)) (S.obj_eq (S.pt a₂ b₂)) f)
        have hmap : ∀ {F : CatFunctor (PQCat S) C} {p₁ p₂ q₁ q₂ : PQObj}
            (hp : p₁ = p₂) (hq' : q₁ = q₂) {u : (PQCat S).Hom p₁ q₁} {v : (PQCat S).Hom p₂ q₂},
            HEq u v → HEq (F.map u) (F.map v) := by
          intro F p₁ p₂ q₁ q₂ hp hq' u v huv; cases hp; cases hq'; cases huv; exact HEq.rfl
        have hp1 : pqObj0 (S.p1.obj (S.pt a₁ b₁)) (S.p2.obj (S.pt a₁ b₁)) = pqObj0 a₁ b₁ := by
          rw [S.p1_pt, S.p2_pt]
        have hp2 : pqObj0 (S.p1.obj (S.pt a₂ b₂)) (S.p2.obj (S.pt a₂ b₂)) = pqObj0 a₂ b₂ := by
          rw [S.p1_pt, S.p2_pt]
        exact (hmap hp1 hp2 hq).symm.trans (hf.trans (hmap hp1 hp2 hq))
      | c1 f =>
        rename_i a₁ b₁ a₂ b₂
        have hf := catFunctor_map_heq h1 f
        dsimp [CatFunctor.comp, pqCopy1] at hf
        have hq := pqStep_c1_heq S (S.p1_pt a₁ b₁) (S.p2_pt a₁ b₁) (S.p1_pt a₂ b₂) (S.p2_pt a₂ b₂)
          (homCast_heq (S.obj_eq (S.pt a₁ b₁)) (S.obj_eq (S.pt a₂ b₂)) f)
        have hmap : ∀ {F : CatFunctor (PQCat S) C} {p₁ p₂ q₁ q₂ : PQObj}
            (hp : p₁ = p₂) (hq' : q₁ = q₂) {u : (PQCat S).Hom p₁ q₁} {v : (PQCat S).Hom p₂ q₂},
            HEq u v → HEq (F.map u) (F.map v) := by
          intro F p₁ p₂ q₁ q₂ hp hq' u v huv; cases hp; cases hq'; cases huv; exact HEq.rfl
        have hp1 : pqObj1 (S.p1.obj (S.pt a₁ b₁)) (S.p2.obj (S.pt a₁ b₁)) = pqObj1 a₁ b₁ := by
          rw [S.p1_pt, S.p2_pt]
        have hp2 : pqObj1 (S.p1.obj (S.pt a₂ b₂)) (S.p2.obj (S.pt a₂ b₂)) = pqObj1 a₂ b₂ := by
          rw [S.p1_pt, S.p2_pt]
        exact (hmap hp1 hp2 hq).symm.trans (hf.trans (hmap hp1 hp2 hq))
    have h1' : H₁.map (Quot.mk _ (.cons s xs)) =
        C.comp (H₁.map (Quot.mk _ (.cons s (.nil _)))) (H₁.map (Quot.mk _ xs)) :=
      H₁.map_comp (Quot.mk _ (.cons s (.nil _))) (Quot.mk _ xs)
    have h2' : H₂.map (Quot.mk _ (.cons s xs)) =
        C.comp (H₂.map (Quot.mk _ (.cons s (.nil _)))) (H₂.map (Quot.mk _ xs)) :=
      H₂.map_comp (Quot.mk _ (.cons s (.nil _))) (Quot.mk _ xs)
    rw [h1', h2']
    exact comp_heq (congrFun hobj _) (congrFun hobj _) (congrFun hobj _) hstep ih

/-- Isomorphism `PQCat S ≅ S.L.obj path3Cat`. -/
def pqIsoPath3 (S : SquareSlice) : CatIso (PQCat S) (S.L.obj path3Cat) := by
  let L := S.L
  let in0 : CatFunctor S.Q (L.obj path3Cat) := L.map p3In0
  let in1 : CatFunctor S.Q (L.obj path3Cat) := L.map p3In1
  have hglueIn : CatFunctor.comp (S.emb true) in0 = CatFunctor.comp (S.emb false) in1 := by
    apply catIso_cancel_left S.e1
    rw [← catFunctor_comp_assoc, ← catFunctor_comp_assoc]
    have ht : CatFunctor.comp S.e1.toFun (S.emb true) = L.map (constObj arrowCat true) := by
      have h := S.emb_eq true
      apply catIso_cancel_left (catIsoSymm S.e1)
      dsimp [catIsoSymm]
      rw [← catFunctor_comp_assoc, S.e1.right_inv, catFunctor_id_comp]; exact h.symm
    have hf : CatFunctor.comp S.e1.toFun (S.emb false) = L.map (constObj arrowCat false) := by
      have h := S.emb_eq false
      apply catIso_cancel_left (catIsoSymm S.e1)
      dsimp [catIsoSymm]
      rw [← catFunctor_comp_assoc, S.e1.right_inv, catFunctor_id_comp]; exact h.symm
    rw [ht, hf, ← L.map_comp, ← L.map_comp]
    congr 1
  let toF : CatFunctor (PQCat S) (L.obj path3Cat) := pqDesc S in0 in1 hglueIn
  let eCop := L.coprodIso Bool (fun _ => arrowCat)
  let eCoeq := L.coeqIso p3U p3V
  let eP3 := L.mapIso p3Iso
  let fromCop : CatFunctor (coprodCat Bool (fun _ => L.obj arrowCat)) (PQCat S) :=
    coprodDesc fun b => match b with
      | false => pqCopy0 S
      | true => pqCopy1 S
  have hEqFrom : CatFunctor.comp (L.map p3U) (CatFunctor.comp eCop.invFun fromCop) =
      CatFunctor.comp (L.map p3V) (CatFunctor.comp eCop.invFun fromCop) := by
    have hU : CatFunctor.comp (L.map p3U) eCop.invFun =
        CatFunctor.comp (L.map (constObj arrowCat true)) (coprodIn (fun _ => L.obj arrowCat) false) := by
      dsimp [p3U]; rw [L.map_comp, catFunctor_comp_assoc]
      have hci : CatFunctor.comp (L.map (coprodIn (fun _ => arrowCat) false)) eCop.invFun =
          coprodIn (fun _ => L.obj arrowCat) false := by
        apply catIso_cancel_right eCop
        rw [catFunctor_comp_assoc, eCop.right_inv, catFunctor_comp_id]
        exact (coprodIn_desc (fun i => L.map (coprodIn (fun _ => arrowCat) i)) false).symm
      rw [hci]
    have hV : CatFunctor.comp (L.map p3V) eCop.invFun =
        CatFunctor.comp (L.map (constObj arrowCat false)) (coprodIn (fun _ => L.obj arrowCat) true) := by
      dsimp [p3V]; rw [L.map_comp, catFunctor_comp_assoc]
      have hci : CatFunctor.comp (L.map (coprodIn (fun _ => arrowCat) true)) eCop.invFun =
          coprodIn (fun _ => L.obj arrowCat) true := by
        apply catIso_cancel_right eCop
        rw [catFunctor_comp_assoc, eCop.right_inv, catFunctor_comp_id]
        exact (coprodIn_desc (fun i => L.map (coprodIn (fun _ => arrowCat) i)) true).symm
      rw [hci]
    rw [← catFunctor_comp_assoc, ← catFunctor_comp_assoc, hU, hV,
      catFunctor_comp_assoc, catFunctor_comp_assoc, coprodIn_desc, coprodIn_desc]
    dsimp
    apply catIso_cancel_left (catIsoSymm S.e1)
    dsimp [catIsoSymm]
    rw [← catFunctor_comp_assoc, ← catFunctor_comp_assoc, S.emb_eq true, S.emb_eq false]
    exact pqCopy_glue S
  let fromCoeq : CatFunctor (coeqCat (L.map p3U) (L.map p3V)) (PQCat S) :=
    coeqDesc (CatFunctor.comp eCop.invFun fromCop) hEqFrom
  let invF : CatFunctor (L.obj path3Cat) (PQCat S) :=
    CatFunctor.comp eP3.invFun (CatFunctor.comp eCoeq.invFun fromCoeq)
  have hIn0_inv : CatFunctor.comp in0 invF = pqCopy0 S := by
    dsimp [in0, invF, eP3, eCoeq, LeftAdjointEndo.mapIso]
    rw [← catFunctor_comp_assoc, ← L.map_comp]
    have h1 : CatFunctor.comp p3In0 p3Iso.invFun =
        CatFunctor.comp (coprodIn (fun _ => arrowCat) false) (coeqProj p3U p3V) := by
      apply catIso_cancel_right p3Iso
      rw [catFunctor_comp_assoc, p3Iso.right_inv, catFunctor_comp_id, catFunctor_comp_assoc, p3In0_eq]
    rw [h1, L.map_comp, catFunctor_comp_assoc, ← catFunctor_comp_assoc (L.map (coeqProj p3U p3V))]
    have h2 : CatFunctor.comp (L.map (coeqProj p3U p3V)) (L.coeqIso p3U p3V).invFun =
        coeqProj (L.map p3U) (L.map p3V) := by
      apply catIso_cancel_right (L.coeqIso p3U p3V)
      rw [catFunctor_comp_assoc, (L.coeqIso p3U p3V).right_inv, catFunctor_comp_id]
      exact (coeqProj_desc _ _).symm
    rw [h2, coeqProj_desc, ← catFunctor_comp_assoc]
    have h3 : CatFunctor.comp (L.map (coprodIn (fun _ => arrowCat) false)) eCop.invFun =
        coprodIn (fun _ => L.obj arrowCat) false := by
      apply catIso_cancel_right eCop
      rw [catFunctor_comp_assoc, eCop.right_inv, catFunctor_comp_id]
      exact (coprodIn_desc (fun i => L.map (coprodIn (fun _ => arrowCat) i)) false).symm
    rw [h3, coprodIn_desc]
  have hIn1_inv : CatFunctor.comp in1 invF = pqCopy1 S := by
    dsimp [in1, invF, eP3, eCoeq, LeftAdjointEndo.mapIso]
    rw [← catFunctor_comp_assoc, ← L.map_comp]
    have h1 : CatFunctor.comp p3In1 p3Iso.invFun =
        CatFunctor.comp (coprodIn (fun _ => arrowCat) true) (coeqProj p3U p3V) := by
      apply catIso_cancel_right p3Iso
      rw [catFunctor_comp_assoc, p3Iso.right_inv, catFunctor_comp_id, catFunctor_comp_assoc, p3In1_eq]
    rw [h1, L.map_comp, catFunctor_comp_assoc, ← catFunctor_comp_assoc (L.map (coeqProj p3U p3V))]
    have h2 : CatFunctor.comp (L.map (coeqProj p3U p3V)) (L.coeqIso p3U p3V).invFun =
        coeqProj (L.map p3U) (L.map p3V) := by
      apply catIso_cancel_right (L.coeqIso p3U p3V)
      rw [catFunctor_comp_assoc, (L.coeqIso p3U p3V).right_inv, catFunctor_comp_id]
      exact (coeqProj_desc _ _).symm
    rw [h2, coeqProj_desc, ← catFunctor_comp_assoc]
    have h3 : CatFunctor.comp (L.map (coprodIn (fun _ => arrowCat) true)) eCop.invFun =
        coprodIn (fun _ => L.obj arrowCat) true := by
      apply catIso_cancel_right eCop
      rw [catFunctor_comp_assoc, eCop.right_inv, catFunctor_comp_id]
      exact (coprodIn_desc (fun i => L.map (coprodIn (fun _ => arrowCat) i)) true).symm
    rw [h3, coprodIn_desc]
  exact
    { toFun := toF
      invFun := invF
      left_inv := by
        apply pq_uniq S
        · rw [← catFunctor_comp_assoc, pqCopy0_desc, hIn0_inv, catFunctor_comp_id]
        · rw [← catFunctor_comp_assoc, pqCopy1_desc, hIn1_inv, catFunctor_comp_id]
      right_inv := by
        apply catIso_cancel_left eP3
        apply catIso_cancel_left eCoeq
        apply coeq_uniq
        rw [← catFunctor_comp_assoc, ← catFunctor_comp_assoc, ← catFunctor_comp_assoc,
          ← catFunctor_comp_assoc, catFunctor_comp_id]
        rw [catFunctor_comp_assoc ((coeqProj (L.map p3U) (L.map p3V)).comp eCoeq.toFun),
          eP3.left_inv, catFunctor_comp_id, catFunctor_comp_assoc (coeqProj (L.map p3U) (L.map p3V)),
          ← catFunctor_comp_assoc eCoeq.toFun, eCoeq.left_inv, catFunctor_id_comp, coeqProj_desc]
        apply catIso_cancel_left eCop
        rw [← catFunctor_comp_assoc, ← catFunctor_comp_assoc, eCop.left_inv, catFunctor_id_comp]
        apply coprod_uniq
        intro b
        rw [← catFunctor_comp_assoc, coprodIn_desc]
        cases b
        · dsimp [fromCop, toF]
          rw [pqCopy0_desc]
          dsimp [in0, eCop, eCoeq, eP3, LeftAdjointEndo.coprodIso, LeftAdjointEndo.coeqIso,
            LeftAdjointEndo.mapIso]
          rw [← catFunctor_comp_assoc, ← catFunctor_comp_assoc, coprodIn_desc,
            catFunctor_comp_assoc, ← catFunctor_comp_assoc (coeqProj _ _), coeqProj_desc,
            ← L.map_comp, ← L.map_comp, p3In0_eq]
        · dsimp [fromCop, toF]
          rw [pqCopy1_desc]
          dsimp [in1, eCop, eCoeq, eP3, LeftAdjointEndo.coprodIso, LeftAdjointEndo.coeqIso,
            LeftAdjointEndo.mapIso]
          rw [← catFunctor_comp_assoc, ← catFunctor_comp_assoc, coprodIn_desc,
            catFunctor_comp_assoc, ← catFunctor_comp_assoc (coeqProj _ _), coeqProj_desc,
            ← L.map_comp, ← L.map_comp, p3In1_eq] }

/-- Explicit retractions `pqRetL, pqRetR : PQCat S → S.Q` and `pqComp : S.Q → PQCat S`. -/
lemma pqRetL_glue (S : SquareSlice) :
    CatFunctor.comp (S.emb true) (CatFunctor.id S.Q) =
    CatFunctor.comp (S.emb false) (CatFunctor.comp S.p2 (S.emb true)) := by
  rw [catFunctor_comp_id]
  have h : CatFunctor.comp (S.emb false) S.p2 = CatFunctor.id arrowCat := by
    rw [← S.p2_eq]
    have h1 : CatFunctor.comp S.e1.invFun (S.L.map (constObj arrowCat false)) = S.emb false := S.emb_eq false
    rw [← h1, catFunctor_comp_assoc, ← catFunctor_comp_assoc (S.L.map _), ← S.L.map_comp,
      show CatFunctor.comp (constObj arrowCat false) (toTerminal arrowCat) = CatFunctor.id terminalCat
        from toTerminal_unique _, S.L.map_id, catFunctor_id_comp, S.e1.right_inv]
  rw [← catFunctor_comp_assoc, h, catFunctor_id_comp]

def pqRetL (S : SquareSlice) : CatFunctor (PQCat S) S.Q :=
  pqDesc S (CatFunctor.id S.Q) (CatFunctor.comp S.p2 (S.emb true)) (pqRetL_glue S)

lemma pqRetR_glue (S : SquareSlice) :
    CatFunctor.comp (S.emb true) (CatFunctor.comp S.p2 (S.emb false)) =
    CatFunctor.comp (S.emb false) (CatFunctor.id S.Q) := by
  rw [catFunctor_comp_id]
  have h : CatFunctor.comp (S.emb true) S.p2 = CatFunctor.id arrowCat := by
    rw [← S.p2_eq]
    have h1 : CatFunctor.comp S.e1.invFun (S.L.map (constObj arrowCat true)) = S.emb true := S.emb_eq true
    rw [← h1, catFunctor_comp_assoc, ← catFunctor_comp_assoc (S.L.map _), ← S.L.map_comp,
      show CatFunctor.comp (constObj arrowCat true) (toTerminal arrowCat) = CatFunctor.id terminalCat
        from toTerminal_unique _, S.L.map_id, catFunctor_id_comp, S.e1.right_inv]
  rw [← catFunctor_comp_assoc, h, catFunctor_id_comp]

def pqRetR (S : SquareSlice) : CatFunctor (PQCat S) S.Q :=
  pqDesc S (CatFunctor.comp S.p2 (S.emb false)) (CatFunctor.id S.Q) (pqRetR_glue S)

def pqComp (S : SquareSlice) : CatFunctor S.Q (PQCat S) :=
  CatFunctor.comp (S.L.map p3Comp) (pqIsoPath3 S).invFun

lemma pqComp_retL (S : SquareSlice) :
    CatFunctor.comp (pqComp S) (pqRetL S) = CatFunctor.id S.Q := by
  have hEq : pqRetL S = CatFunctor.comp (pqIsoPath3 S).toFun (S.L.map p3Ret0) := by
    apply pq_uniq S
    · rw [pqRetL, pqCopy0_desc, ← catFunctor_comp_assoc]
      have h0 : CatFunctor.comp (pqCopy0 S) (pqIsoPath3 S).toFun = (S.L.map p3In0) :=
        pqCopy0_desc _ _ _ _
      rw [h0, ← S.L.map_comp, p3In0_ret0, S.L.map_id]
    · rw [pqRetL, pqCopy1_desc, ← catFunctor_comp_assoc]
      have h1 : CatFunctor.comp (pqCopy1 S) (pqIsoPath3 S).toFun = (S.L.map p3In1) :=
        pqCopy1_desc _ _ _ _
      rw [h1]
      rw [← S.L.map_comp, p3In1_ret0, S.L.map_comp, ← S.p2_eq, catFunctor_comp_assoc,
        ← S.emb_eq true, ← catFunctor_comp_assoc S.e1.toFun, S.e1.left_inv, catFunctor_id_comp]
  rw [hEq, pqComp, catFunctor_comp_assoc, ← catFunctor_comp_assoc (pqIsoPath3 S).invFun,
    (pqIsoPath3 S).right_inv, catFunctor_id_comp]
  rw [← S.L.map_comp, p3Comp_ret0, S.L.map_id]

lemma pqComp_retR (S : SquareSlice) :
    CatFunctor.comp (pqComp S) (pqRetR S) = CatFunctor.id S.Q := by
  have hEq : pqRetR S = CatFunctor.comp (pqIsoPath3 S).toFun (S.L.map p3Ret1) := by
    apply pq_uniq S
    · rw [pqRetR, pqCopy0_desc, ← catFunctor_comp_assoc]
      have h0 : CatFunctor.comp (pqCopy0 S) (pqIsoPath3 S).toFun = (S.L.map p3In0) :=
        pqCopy0_desc _ _ _ _
      rw [h0]
      rw [← S.L.map_comp, p3In0_ret1, S.L.map_comp, ← S.p2_eq, catFunctor_comp_assoc,
        ← S.emb_eq false, ← catFunctor_comp_assoc S.e1.toFun, S.e1.left_inv, catFunctor_id_comp]
    · rw [pqRetR, pqCopy1_desc, ← catFunctor_comp_assoc]
      have h1 : CatFunctor.comp (pqCopy1 S) (pqIsoPath3 S).toFun = (S.L.map p3In1) :=
        pqCopy1_desc _ _ _ _
      rw [h1, ← S.L.map_comp, p3In1_ret1, S.L.map_id]
  rw [hEq, pqComp, catFunctor_comp_assoc, ← catFunctor_comp_assoc (pqIsoPath3 S).invFun,
    (pqIsoPath3 S).right_inv, catFunctor_id_comp]
  rw [← S.L.map_comp, p3Comp_ret1, S.L.map_id]

lemma pqComp_obj (S : SquareSlice) (a b : Bool) :
    (pqComp S).obj (S.pt a b) = (if a then ⟨2, by decide⟩ else ⟨0, by decide⟩, b) := by
  have h : CatFunctor.comp (S.emb a) (pqComp S) =
      CatFunctor.comp (S.emb a) (if a then pqCopy1 S else pqCopy0 S) := by
    apply catIso_cancel_right (pqIsoPath3 S)
    rw [catFunctor_comp_assoc, catFunctor_comp_assoc, pqComp, catFunctor_comp_assoc,
      (pqIsoPath3 S).right_inv, catFunctor_comp_id]
    cases a
    · have h0 : CatFunctor.comp (pqCopy0 S) (pqIsoPath3 S).toFun = (S.L.map p3In0) :=
        pqCopy0_desc _ _ _ _
      dsimp; rw [h0]; apply catIso_cancel_left S.e1
      have hf : CatFunctor.comp S.e1.toFun (S.emb false) = S.L.map (constObj arrowCat false) := by
        apply catIso_cancel_left (catIsoSymm S.e1); dsimp [catIsoSymm]
        rw [← catFunctor_comp_assoc, S.e1.right_inv, catFunctor_id_comp]; exact (S.emb_eq false).symm
      rw [← catFunctor_comp_assoc, ← catFunctor_comp_assoc, hf, ← S.L.map_comp, ← S.L.map_comp]
      congr 1
    · have h1 : CatFunctor.comp (pqCopy1 S) (pqIsoPath3 S).toFun = (S.L.map p3In1) :=
        pqCopy1_desc _ _ _ _
      dsimp; rw [h1]; apply catIso_cancel_left S.e1
      have ht : CatFunctor.comp S.e1.toFun (S.emb true) = S.L.map (constObj arrowCat true) := by
        apply catIso_cancel_left (catIsoSymm S.e1); dsimp [catIsoSymm]
        rw [← catFunctor_comp_assoc, S.e1.right_inv, catFunctor_id_comp]; exact (S.emb_eq true).symm
      rw [← catFunctor_comp_assoc, ← catFunctor_comp_assoc, ht, ← S.L.map_comp, ← S.L.map_comp]
      congr 1
  have hb := catFunctor_obj_eq h b
  dsimp [CatFunctor.comp] at hb
  erw [S.emb_obj] at hb
  rw [hb]
  cases a
  · dsimp [pqCopy0]; rw [S.p1_pt, S.p2_pt]; rfl
  · dsimp [pqCopy1]; rw [S.p1_pt, S.p2_pt]; rfl

/-! ### Path inductions in `PQCat S`: endomorphisms, vertical edges, and diagonal dichotomy -/

lemma pqStep_mono {S : SquareSlice} {p q : PQObj} (s : PQStep S p q) :
    p.1.val ≤ q.1.val ∧ (p.2 = true → q.2 = true) := by
  cases s with
  | c0 f =>
    rename_i a₁ b₁ a₂ b₂
    have hm := S.hom_mono f
    constructor
    · cases a₁ <;> cases a₂
      · exact Nat.le_refl 0
      · exact Nat.zero_le 1
      · exact False.elim (by have := hm.1 rfl; cases this)
      · exact Nat.le_refl 1
    · exact hm.2
  | c1 f =>
    rename_i a₁ b₁ a₂ b₂
    have hm := S.hom_mono f
    constructor
    · cases a₁ <;> cases a₂
      · exact Nat.le_refl 1
      · exact Nat.le_succ 1
      · exact False.elim (by have := hm.1 rfl; cases this)
      · exact Nat.le_refl 2
    · exact hm.2

lemma pqPath_mono {S : SquareSlice} {p q : PQObj} (xs : PQPath S p q) :
    p.1.val ≤ q.1.val ∧ (p.2 = true → q.2 = true) := by
  induction xs with
  | nil => exact ⟨Nat.le_refl _, id⟩
  | cons s xs ih =>
    have hs := pqStep_mono s
    exact ⟨Nat.le_trans hs.1 ih.1, fun h => ih.2 (hs.2 h)⟩


def arrowHomOfMono {b₁ b₂ : Bool} (h : b₁ = true → b₂ = true) : arrowCat.Hom b₁ b₂ :=
  match b₁, b₂, h with
  | false, false, _ => arrowCat.id false
  | false, true, _ => arrowHom01
  | true, true, _ => arrowCat.id true
  | true, false, h => False.elim (by cases h rfl)

lemma arrowHom_subsingleton {b₁ b₂ : Bool} (f g : arrowCat.Hom b₁ b₂) : f = g := by
  cases f; cases g; rfl

lemma map_arrowHom_heq {C : SmallCat} (F : CatFunctor arrowCat C)
    {a₁ a₂ b₁ b₂ : Bool} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (f : arrowCat.Hom a₁ b₁) (g : arrowCat.Hom a₂ b₂) : HEq (F.map f) (F.map g) := by
  cases ha; cases hb; rw [arrowHom_subsingleton f g]

/-- Helper: value of `(pqRetR S).map` on any path staying strictly in column `0`. -/
lemma pqRetR_col0 (S : SquareSlice) {p q : PQObj} (xs : PQPath S p q)
    (hq : q.1.val = 0) :
    HEq ((pqRetR S).map (Quot.mk _ xs))
      ((S.emb false).map (arrowHomOfMono (pqPath_mono xs).2)) := by
  induction xs with
  | nil p =>
    rcases p with ⟨⟨i, hi⟩, b⟩
    have h1 : (pqRetR S).map (Quot.mk _ (.nil (⟨i, hi⟩, b))) =
        S.Q.id ((pqRetR S).obj (⟨i, hi⟩, b)) := (pqRetR S).map_id _
    have hobj : (pqRetR S).obj (⟨i, hi⟩, b) = (S.emb false).obj b := by
      match i, hi with
      | 0, _ => dsimp [pqRetR, pqDesc, pqDescObj, CatFunctor.comp]; rw [S.p2_pt]
      | 1, _ => cases hq
      | 2, _ => cases hq
    cases b <;> (
      erw [h1, (S.emb false).map_id]
      have hid : ∀ {x y : S.Q.Obj}, x = y → HEq (S.Q.id x) (S.Q.id y) := fun h => by cases h; exact HEq.rfl
      exact hid hobj)
  | cons s xs ih =>
    rename_i p q r
    have hqm : q.1.val = 0 := Nat.le_zero.mp (hq ▸ (pqPath_mono xs).1)
    have hih := ih hq
    have hstep : HEq ((pqRetR S).map (Quot.mk _ (.cons s (.nil _))))
        ((S.emb false).map (arrowHomOfMono (pqStep_mono s).2)) := by
      cases s with
      | c0 f =>
        rename_i a₁ b₁ a₂ b₂
        dsimp [pqRetR, pqDesc, pqDescPath, pqDescStep]
        rw [S.Q.comp_id]
        have hrec := homCast_heq
          (pqDescObj_eq0 S (CatFunctor.comp S.p2 (S.emb false)) (CatFunctor.id S.Q) a₁ b₁).symm
          (pqDescObj_eq0 S (CatFunctor.comp S.p2 (S.emb false)) (CatFunctor.id S.Q) a₂ b₂).symm
          ((S.emb false).map (S.p2.map f))
        have hp2f : HEq ((S.emb false).map (S.p2.map f))
            ((S.emb false).map (arrowHomOfMono (S.hom_mono f).2)) :=
          map_arrowHom_heq (S.emb false) (S.p2_pt a₁ b₁) (S.p2_pt a₂ b₂) (S.p2.map f) _
        exact hrec.trans hp2f
      | c1 f =>
        rename_i a₁ b₁ a₂ b₂
        cases a₂ <;> cases hqm
    have hcomp : (pqRetR S).map (Quot.mk _ (.cons s xs)) =
        S.Q.comp ((pqRetR S).map (Quot.mk _ (.cons s (.nil _)))) ((pqRetR S).map (Quot.mk _ xs)) :=
      (pqRetR S).map_comp (Quot.mk _ (.cons s (.nil _))) (Quot.mk _ xs)
    rw [hcomp]
    have hobp : (pqRetR S).obj p = (S.emb false).obj p.2 := by
      have hp0 : p.1.val = 0 := Nat.le_zero.mp (hqm ▸ (pqStep_mono s).1)
      rcases p with ⟨⟨i, hi⟩, b⟩; match i, hi with
      | 0, _ => dsimp [pqRetR, pqDesc, pqDescObj, CatFunctor.comp]; rw [S.p2_pt]
      | 1, _ => cases hp0
      | 2, _ => cases hp0
    have hobq : (pqRetR S).obj q = (S.emb false).obj q.2 := by
      rcases q with ⟨⟨i, hi⟩, b⟩; match i, hi with
      | 0, _ => dsimp [pqRetR, pqDesc, pqDescObj, CatFunctor.comp]; rw [S.p2_pt]
      | 1, _ => cases hqm
      | 2, _ => cases hqm
    have hobr : (pqRetR S).obj r = (S.emb false).obj r.2 := by
      rcases r with ⟨⟨i, hi⟩, b⟩; match i, hi with
      | 0, _ => dsimp [pqRetR, pqDesc, pqDescObj, CatFunctor.comp]; rw [S.p2_pt]
      | 1, _ => cases hq
      | 2, _ => cases hq
    have hprod := comp_heq hobp hobq hobr hstep hih
    refine hprod.trans (heq_of_eq ?_)
    erw [← (S.emb false).map_comp]; congr 1

/-- Helper: value of `(pqRetL S).map` on any path staying strictly in column `2`. -/
lemma pqRetL_col2 (S : SquareSlice) {p q : PQObj} (xs : PQPath S p q)
    (hp : p.1.val = 2) :
    HEq ((pqRetL S).map (Quot.mk _ xs))
      ((S.emb true).map (arrowHomOfMono (pqPath_mono xs).2)) := by
  induction xs with
  | nil p =>
    rcases p with ⟨⟨i, hi⟩, b⟩
    have h1 : (pqRetL S).map (Quot.mk _ (.nil (⟨i, hi⟩, b))) =
        S.Q.id ((pqRetL S).obj (⟨i, hi⟩, b)) := (pqRetL S).map_id _
    have hobj : (pqRetL S).obj (⟨i, hi⟩, b) = (S.emb true).obj b := by
      match i, hi with
      | 0, _ => cases hp
      | 1, _ => cases hp
      | 2, _ => dsimp [pqRetL, pqDesc, pqDescObj, CatFunctor.comp]; rw [S.p2_pt]
    cases b <;> (
      erw [h1, (S.emb true).map_id]
      have hid : ∀ {x y : S.Q.Obj}, x = y → HEq (S.Q.id x) (S.Q.id y) := fun h => by cases h; exact HEq.rfl
      exact hid hobj)
  | cons s xs ih =>
    rename_i p q r
    have hq2 : q.1.val = 2 := by
      have h1 := (pqStep_mono s).1; rw [hp] at h1
      rcases q with ⟨⟨j, hj⟩, _⟩
      match j, hj with
      | 0, _ => exact False.elim (Nat.not_succ_le_zero 1 h1)
      | 1, _ => exact False.elim (Nat.not_succ_le_self 1 h1)
      | 2, _ => rfl
    have hih := ih hq2
    have hstep : HEq ((pqRetL S).map (Quot.mk _ (.cons s (.nil _))))
        ((S.emb true).map (arrowHomOfMono (pqStep_mono s).2)) := by
      cases s with
      | c0 f =>
        rename_i a₁ b₁ a₂ b₂
        cases a₁ <;> cases hp
      | c1 f =>
        rename_i a₁ b₁ a₂ b₂
        dsimp [pqRetL, pqDesc, pqDescPath, pqDescStep]
        rw [S.Q.comp_id]
        have hrec := homCast_heq
          (pqDescObj_eq1 S (CatFunctor.id S.Q) (CatFunctor.comp S.p2 (S.emb true)) (pqRetL_glue S) a₁ b₁).symm
          (pqDescObj_eq1 S (CatFunctor.id S.Q) (CatFunctor.comp S.p2 (S.emb true)) (pqRetL_glue S) a₂ b₂).symm
          ((S.emb true).map (S.p2.map f))
        have hp2f : HEq ((S.emb true).map (S.p2.map f))
            ((S.emb true).map (arrowHomOfMono (S.hom_mono f).2)) :=
          map_arrowHom_heq (S.emb true) (S.p2_pt a₁ b₁) (S.p2_pt a₂ b₂) (S.p2.map f) _
        exact hrec.trans hp2f
    have hcomp : (pqRetL S).map (Quot.mk _ (.cons s xs)) =
        S.Q.comp ((pqRetL S).map (Quot.mk _ (.cons s (.nil _)))) ((pqRetL S).map (Quot.mk _ xs)) :=
      (pqRetL S).map_comp (Quot.mk _ (.cons s (.nil _))) (Quot.mk _ xs)
    rw [hcomp]
    have hobp : (pqRetL S).obj p = (S.emb true).obj p.2 := by
      rcases p with ⟨⟨i, hi⟩, b⟩; match i, hi with
      | 0, _ => cases hp
      | 1, _ => cases hp
      | 2, _ => dsimp [pqRetL, pqDesc, pqDescObj, CatFunctor.comp]; rw [S.p2_pt]
    have hobq : (pqRetL S).obj q = (S.emb true).obj q.2 := by
      rcases q with ⟨⟨i, hi⟩, b⟩; match i, hi with
      | 0, _ => cases hq2
      | 1, _ => cases hq2
      | 2, _ => dsimp [pqRetL, pqDesc, pqDescObj, CatFunctor.comp]; rw [S.p2_pt]
    have hobr : (pqRetL S).obj r = (S.emb true).obj r.2 := by
      have hr2 : r.1.val = 2 := by
        have h1 := (pqPath_mono xs).1; rw [hq2] at h1
        rcases r with ⟨⟨k, hk⟩, _⟩
        match k, hk with
        | 0, _ => exact False.elim (Nat.not_succ_le_zero 1 h1)
        | 1, _ => exact False.elim (Nat.not_succ_le_self 1 h1)
        | 2, _ => rfl
      rcases r with ⟨⟨k, hk⟩, b⟩; match k, hk with
      | 0, _ => cases hr2
      | 1, _ => cases hr2
      | 2, _ => dsimp [pqRetL, pqDesc, pqDescObj, CatFunctor.comp]; rw [S.p2_pt]
    have hprod := comp_heq hobp hobq hobr hstep hih
    refine hprod.trans (heq_of_eq ?_)
    erw [← (S.emb true).map_comp]; congr 1

/-- Every morphism in `S.Q` with `a₁ = a₂ = false` equals `(S.emb false).map _`. -/
lemma SquareSlice.hom_false_eq (S : SquareSlice) {b₁ b₂ : Bool}
    (f : S.Q.Hom (S.pt false b₁) (S.pt false b₂)) :
    HEq f ((S.emb false).map (arrowHomOfMono (S.hom_mono f).2)) := by
  have hf : HEq ((pqRetR S).map ((pqComp S).map f)) f := catFunctor_map_heq (pqComp_retR S) f
  have h1 := pqComp_obj S false b₁
  have h2 := pqComp_obj S false b₂
  generalize hm : (pqComp S).map f = m at hf
  induction m using Quot.ind with | _ xs =>
  have hxs := pqRetR_col0 S xs (by rw [h2]; rfl)
  have hmatch : ∀ {r₁ r₂ : Bool} (hr1 : r₁ = b₁) (hr2 : r₂ = b₂)
      (hmono1 : r₁ = true → r₂ = true) (hmono2 : b₁ = true → b₂ = true),
      HEq ((S.emb false).map (arrowHomOfMono hmono1))
      ((S.emb false).map (arrowHomOfMono hmono2)) := by
    intro r₁ r₂ hr1 hr2 _ _; cases hr1; cases hr2; exact HEq.rfl
  exact hf.symm.trans (hxs.trans (hmatch (by rw [h1]) (by rw [h2]) _ _))

/-- Every morphism in `S.Q` with `a₁ = a₂ = true` equals `(S.emb true).map _`. -/
lemma SquareSlice.hom_true_eq (S : SquareSlice) {b₁ b₂ : Bool}
    (f : S.Q.Hom (S.pt true b₁) (S.pt true b₂)) :
    HEq f ((S.emb true).map (arrowHomOfMono (S.hom_mono f).2)) := by
  have hf : HEq ((pqRetL S).map ((pqComp S).map f)) f := catFunctor_map_heq (pqComp_retL S) f
  have h1 := pqComp_obj S true b₁
  have h2 := pqComp_obj S true b₂
  generalize hm : (pqComp S).map f = m at hf
  induction m using Quot.ind with | _ xs =>
  have hxs := pqRetL_col2 S xs (by rw [h1]; rfl)
  have hmatch : ∀ {r₁ r₂ : Bool} (hr1 : r₁ = b₁) (hr2 : r₂ = b₂)
      (hmono1 : r₁ = true → r₂ = true) (hmono2 : b₁ = true → b₂ = true),
      HEq ((S.emb true).map (arrowHomOfMono hmono1))
      ((S.emb true).map (arrowHomOfMono hmono2)) := by
    intro r₁ r₂ hr1 hr2 _ _; cases hr1; cases hr2; exact HEq.rfl
  exact hf.symm.trans (hxs.trans (hmatch (by rw [h1]) (by rw [h2]) _ _))

lemma SquareSlice.endo_eq_id (S : SquareSlice) (a b : Bool) (f : S.Q.Hom (S.pt a b) (S.pt a b)) :
    f = S.Q.id (S.pt a b) := by
  cases a
  · have h := S.hom_false_eq f
    cases b <;> (
      erw [(S.emb false).map_id] at h
      have hid : ∀ {x y : S.Q.Obj}, x = y → HEq (S.Q.id x) (S.Q.id y) := fun h => by cases h; exact HEq.rfl
      exact eq_of_heq (h.trans (hid (S.emb_obj false _))))
  · have h := S.hom_true_eq f
    cases b <;> (
      erw [(S.emb true).map_id] at h
      have hid : ∀ {x y : S.Q.Obj}, x = y → HEq (S.Q.id x) (S.Q.id y) := fun h => by cases h; exact HEq.rfl
      exact eq_of_heq (h.trans (hid (S.emb_obj true _))))

lemma SquareSlice.vert_eq (S : SquareSlice) (a : Bool)
    (f : S.Q.Hom (S.pt a false) (S.pt a true)) :
    HEq f ((S.emb a).map arrowHom01) := by
  cases a
  · exact S.hom_false_eq f
  · exact S.hom_true_eq f

/-- Any path in `PQCat S` from `(0, false)` to `(2, true)` splits through some `(1, r)`. -/
lemma pqPath_split_col1 {S : SquareSlice} {p q : PQObj} (xs : PQPath S p q)
    (hp : p.1.val = 0) (hq : q.1.val = 2) :
    ∃ (r : Bool) (xs₁ : PQPath S p (⟨1, by decide⟩, r)) (xs₂ : PQPath S (⟨1, by decide⟩, r) q),
      xs = xs₁.append xs₂ := by
  induction xs with
  | nil p => rw [hp] at hq; cases hq
  | cons s xs ih =>
    rename_i p m q
    have hm_le : m.1.val ≤ 1 := by
      cases s with
      | @c0 a₁ b₁ a₂ b₂ _ =>
        dsimp [pqObj0]
        cases a₂
        · exact Nat.zero_le 1
        · exact Nat.le_refl 1
      | @c1 a₁ b₁ a₂ b₂ _ =>
        dsimp [pqObj1] at hp
        cases a₁ <;> cases hp
    rcases m with ⟨⟨j, hj⟩, r⟩
    match j, hj with
    | 0, _ =>
      rcases ih rfl hq with ⟨r', xs₁, xs₂, hEq⟩
      exact ⟨r', .cons s xs₁, xs₂, by rw [hEq]; rfl⟩
    | 1, _ =>
      exact ⟨r, .cons s (.nil _), xs, rfl⟩
    | 2, _ => exact False.elim (Nat.not_succ_le_self 1 hm_le)

/-- Helper: value of `(pqRetR S).map` on any path in columns `{0, 1}` (now using `hom_false_eq`!). -/
lemma pqRetR_col_le1 (S : SquareSlice) {p q : PQObj} (xs : PQPath S p q)
    (hq : q.1.val ≤ 1) :
    HEq ((pqRetR S).map (Quot.mk _ xs))
      ((S.emb false).map (arrowHomOfMono (pqPath_mono xs).2)) := by
  induction xs with
  | nil p =>
    rcases p with ⟨⟨i, hi⟩, b⟩
    have h1 : (pqRetR S).map (Quot.mk _ (.nil (⟨i, hi⟩, b))) =
        S.Q.id ((pqRetR S).obj (⟨i, hi⟩, b)) := (pqRetR S).map_id _
    have hobj : (pqRetR S).obj (⟨i, hi⟩, b) = (S.emb false).obj b := by
      match i, hi with
      | 0, _ => dsimp [pqRetR, pqDesc, pqDescObj, CatFunctor.comp]; rw [S.p2_pt]
      | 1, _ => dsimp [pqRetR, pqDesc, pqDescObj, CatFunctor.comp]; rw [S.p2_pt]
      | 2, _ => exact False.elim (Nat.not_succ_le_self 1 hq)
    cases b <;> (
      erw [h1, (S.emb false).map_id]
      have hid : ∀ {x y : S.Q.Obj}, x = y → HEq (S.Q.id x) (S.Q.id y) := fun h => by cases h; exact HEq.rfl
      exact hid hobj)
  | cons s xs ih =>
    rename_i p q r
    have hq1 : q.1.val ≤ 1 := Nat.le_trans (pqPath_mono xs).1 hq
    have hp1 : p.1.val ≤ 1 := Nat.le_trans (pqStep_mono s).1 hq1
    have hih := ih hq
    have hstep : HEq ((pqRetR S).map (Quot.mk _ (.cons s (.nil _))))
        ((S.emb false).map (arrowHomOfMono (pqStep_mono s).2)) := by
      cases s with
      | c0 f =>
        rename_i a₁ b₁ a₂ b₂
        dsimp [pqRetR, pqDesc, pqDescPath, pqDescStep]
        rw [S.Q.comp_id]
        have hrec := homCast_heq
          (pqDescObj_eq0 S (CatFunctor.comp S.p2 (S.emb false)) (CatFunctor.id S.Q) a₁ b₁).symm
          (pqDescObj_eq0 S (CatFunctor.comp S.p2 (S.emb false)) (CatFunctor.id S.Q) a₂ b₂).symm
          ((S.emb false).map (S.p2.map f))
        have hp2f : HEq ((S.emb false).map (S.p2.map f))
            ((S.emb false).map (arrowHomOfMono (S.hom_mono f).2)) :=
          map_arrowHom_heq (S.emb false) (S.p2_pt a₁ b₁) (S.p2_pt a₂ b₂) (S.p2.map f) _
        exact hrec.trans hp2f
      | c1 f =>
        rename_i a₁ b₁ a₂ b₂
        cases a₂ with
        | true => exact False.elim (Nat.not_succ_le_self 1 hq1)
        | false =>
          cases a₁ with
          | true => exact False.elim (by have := (S.hom_mono f).1 rfl; cases this)
          | false =>
            dsimp [pqRetR, pqDesc, pqDescPath, pqDescStep]
            rw [S.Q.comp_id]
            have hrec := homCast_heq
              (pqDescObj_eq1 S (CatFunctor.comp S.p2 (S.emb false)) (CatFunctor.id S.Q) (pqRetR_glue S) false b₁).symm
              (pqDescObj_eq1 S (CatFunctor.comp S.p2 (S.emb false)) (CatFunctor.id S.Q) (pqRetR_glue S) false b₂).symm f
            exact hrec.trans (S.hom_false_eq f)
    have hcomp : (pqRetR S).map (Quot.mk _ (.cons s xs)) =
        S.Q.comp ((pqRetR S).map (Quot.mk _ (.cons s (.nil _)))) ((pqRetR S).map (Quot.mk _ xs)) :=
      (pqRetR S).map_comp (Quot.mk _ (.cons s (.nil _))) (Quot.mk _ xs)
    rw [hcomp]
    have hob : ∀ (w : PQObj), w.1.val ≤ 1 → (pqRetR S).obj w = (S.emb false).obj w.2 := fun w hw => by
      rcases w with ⟨⟨i, hi⟩, b⟩; match i, hi with
      | 0, _ => dsimp [pqRetR, pqDesc, pqDescObj, CatFunctor.comp]; rw [S.p2_pt]
      | 1, _ => dsimp [pqRetR, pqDesc, pqDescObj, CatFunctor.comp]; rw [S.p2_pt]
      | 2, _ => exact False.elim (Nat.not_succ_le_self 1 hw)
    have hprod := comp_heq (hob p hp1) (hob q hq1) (hob r hq) hstep hih
    refine hprod.trans (heq_of_eq ?_)
    erw [← (S.emb false).map_comp]; congr 1

/-- Helper: value of `(pqRetL S).map` on any path in columns `{1, 2}` (using `hom_true_eq`). -/
lemma pqRetL_col_ge1 (S : SquareSlice) {p q : PQObj} (xs : PQPath S p q)
    (hp : 1 ≤ p.1.val) :
    HEq ((pqRetL S).map (Quot.mk _ xs))
      ((S.emb true).map (arrowHomOfMono (pqPath_mono xs).2)) := by
  induction xs with
  | nil p =>
    rcases p with ⟨⟨i, hi⟩, b⟩
    have h1 : (pqRetL S).map (Quot.mk _ (.nil (⟨i, hi⟩, b))) =
        S.Q.id ((pqRetL S).obj (⟨i, hi⟩, b)) := (pqRetL S).map_id _
    have hobj : (pqRetL S).obj (⟨i, hi⟩, b) = (S.emb true).obj b := by
      match i, hi with
      | 0, _ => exact False.elim (Nat.not_succ_le_zero 0 hp)
      | 1, _ => dsimp [pqRetL, pqDesc, pqDescObj, CatFunctor.comp]; exact (S.emb_obj true b).symm
      | 2, _ => dsimp [pqRetL, pqDesc, pqDescObj, CatFunctor.comp]; rw [S.p2_pt]
    cases b <;> (
      erw [h1, (S.emb true).map_id]
      have hid : ∀ {x y : S.Q.Obj}, x = y → HEq (S.Q.id x) (S.Q.id y) := fun h => by cases h; exact HEq.rfl
      exact hid hobj)
  | cons s xs ih =>
    rename_i p q r
    have hq1 : 1 ≤ q.1.val := Nat.le_trans hp (pqStep_mono s).1
    have hr1 : 1 ≤ r.1.val := Nat.le_trans hq1 (pqPath_mono xs).1
    have hih := ih hq1
    have hstep : HEq ((pqRetL S).map (Quot.mk _ (.cons s (.nil _))))
        ((S.emb true).map (arrowHomOfMono (pqStep_mono s).2)) := by
      cases s with
      | c0 f =>
        rename_i a₁ b₁ a₂ b₂
        cases a₁ with
        | false => exact False.elim (Nat.not_succ_le_zero 0 hp)
        | true =>
          cases a₂ with
          | false => exact False.elim (by have := (S.hom_mono f).1 rfl; cases this)
          | true =>
            dsimp [pqRetL, pqDesc, pqDescPath, pqDescStep]
            rw [S.Q.comp_id]
            have hrec := homCast_heq
              (pqDescObj_eq0 S (CatFunctor.id S.Q) (CatFunctor.comp S.p2 (S.emb true)) true b₁).symm
              (pqDescObj_eq0 S (CatFunctor.id S.Q) (CatFunctor.comp S.p2 (S.emb true)) true b₂).symm f
            exact hrec.trans (S.hom_true_eq f)
      | c1 f =>
        rename_i a₁ b₁ a₂ b₂
        dsimp [pqRetL, pqDesc, pqDescPath, pqDescStep]
        rw [S.Q.comp_id]
        have hrec := homCast_heq
          (pqDescObj_eq1 S (CatFunctor.id S.Q) (CatFunctor.comp S.p2 (S.emb true)) (pqRetL_glue S) a₁ b₁).symm
          (pqDescObj_eq1 S (CatFunctor.id S.Q) (CatFunctor.comp S.p2 (S.emb true)) (pqRetL_glue S) a₂ b₂).symm
          ((S.emb true).map (S.p2.map f))
        have hp2f : HEq ((S.emb true).map (S.p2.map f))
            ((S.emb true).map (arrowHomOfMono (S.hom_mono f).2)) :=
          map_arrowHom_heq (S.emb true) (S.p2_pt a₁ b₁) (S.p2_pt a₂ b₂) (S.p2.map f) _
        exact hrec.trans hp2f
    have hcomp : (pqRetL S).map (Quot.mk _ (.cons s xs)) =
        S.Q.comp ((pqRetL S).map (Quot.mk _ (.cons s (.nil _)))) ((pqRetL S).map (Quot.mk _ xs)) :=
      (pqRetL S).map_comp (Quot.mk _ (.cons s (.nil _))) (Quot.mk _ xs)
    rw [hcomp]
    have hob : ∀ (w : PQObj), 1 ≤ w.1.val → (pqRetL S).obj w = (S.emb true).obj w.2 := fun w hw => by
      rcases w with ⟨⟨i, hi⟩, b⟩; match i, hi with
      | 0, _ => exact False.elim (Nat.not_succ_le_zero 0 hw)
      | 1, _ => dsimp [pqRetL, pqDesc, pqDescObj, CatFunctor.comp]; exact (S.emb_obj true b).symm
      | 2, _ => dsimp [pqRetL, pqDesc, pqDescObj, CatFunctor.comp]; rw [S.p2_pt]
    have hprod := comp_heq (hob p hp) (hob q hq1) (hob r hr1) hstep hih
    refine hprod.trans (heq_of_eq ?_)
    erw [← (S.emb true).map_comp]; congr 1

/-- Helper: value of `(pqRetL S).map` on a path in row `false`, columns `{0, 1}`. -/
lemma pqRetL_row_false_le1 (S : SquareSlice)
    (h0 : S.Q.Hom (S.pt false false) (S.pt true false))
    (hh0 : ∀ g : S.Q.Hom (S.pt false false) (S.pt true false), g = h0)
    {p q : PQObj} (xs : PQPath S p q)
    (hq : q.1.val ≤ 1) (hrq : q.2 = false) :
    (p.1.val = 0 → q.1.val = 0 → HEq ((pqRetL S).map (Quot.mk _ xs)) (S.Q.id (S.pt false false))) ∧
    (p.1.val = 0 → q.1.val = 1 → HEq ((pqRetL S).map (Quot.mk _ xs)) h0) ∧
    (p.1.val = 1 → q.1.val = 1 → HEq ((pqRetL S).map (Quot.mk _ xs)) (S.Q.id (S.pt true false))) := by
  induction xs with
  | nil p =>
    rcases p with ⟨⟨i, hi⟩, b⟩
    dsimp at hrq hq; subst hrq
    have h1 : (pqRetL S).map (Quot.mk _ (.nil (⟨i, hi⟩, false))) =
        S.Q.id ((pqRetL S).obj (⟨i, hi⟩, false)) := (pqRetL S).map_id _
    refine ⟨?_, ?_, ?_⟩
    · intro h0p _; dsimp at h0p; subst h0p; exact heq_of_eq h1
    · intro h0p h1p; dsimp at h0p h1p; rw [h0p] at h1p; cases h1p
    · intro h1p _; dsimp at h1p; subst h1p; exact heq_of_eq h1
  | cons s xs ih =>
    rename_i p m q
    have hm1 : m.1.val ≤ 1 := Nat.le_trans (pqPath_mono xs).1 hq
    have hp1 : p.1.val ≤ 1 := Nat.le_trans (pqStep_mono s).1 hm1
    have hrm : m.2 = false := by
      cases hm : m.2
      · rfl
      · have := (pqPath_mono xs).2 hm; rw [hrq] at this; cases this
    have hrp : p.2 = false := by
      cases hp : p.2
      · rfl
      · have := (pqStep_mono s).2 hp; rw [hrm] at this; cases this
    rcases ih hq hrq with ⟨ih00, ih01, ih11⟩
    have hstep :
        (p.1.val = 0 → m.1.val = 0 → HEq ((pqRetL S).map (Quot.mk _ (.cons s (.nil _)))) (S.Q.id (S.pt false false))) ∧
        (p.1.val = 0 → m.1.val = 1 → HEq ((pqRetL S).map (Quot.mk _ (.cons s (.nil _)))) h0) ∧
        (p.1.val = 1 → m.1.val = 1 → HEq ((pqRetL S).map (Quot.mk _ (.cons s (.nil _)))) (S.Q.id (S.pt true false))) := by
      cases s with
      | @c0 a₁ b₁ a₂ b₂ f =>
        dsimp [pqObj0] at hrp hrm; subst hrp; subst hrm
        dsimp [pqRetL, pqDesc, pqDescPath, pqDescStep]
        rw [S.Q.comp_id]
        have hrec := homCast_heq
          (pqDescObj_eq0 S (CatFunctor.id S.Q) (CatFunctor.comp S.p2 (S.emb true)) a₁ false).symm
          (pqDescObj_eq0 S (CatFunctor.id S.Q) (CatFunctor.comp S.p2 (S.emb true)) a₂ false).symm f
        refine ⟨?_, ?_, ?_⟩
        · intro hp0 hm0
          cases a₁ <;> cases a₂
          · exact hrec.trans (heq_of_eq (S.endo_eq_id false false f))
          · cases hm0
          · cases hp0
          · cases hp0
        · intro hp0 hm1'
          cases a₁ <;> cases a₂
          · cases hm1'
          · exact hrec.trans (heq_of_eq (hh0 f))
          · cases hp0
          · cases hp0
        · intro hp1' hm1'
          cases a₁ <;> cases a₂
          · cases hp1'
          · cases hp1'
          · cases hm1'
          · exact hrec.trans (heq_of_eq (S.endo_eq_id true false f))
      | @c1 a₁ b₁ a₂ b₂ f =>
        dsimp [pqObj1] at hm1 hrp hrm; subst hrp; subst hrm
        cases a₂ with
        | true => exact False.elim (Nat.not_succ_le_self 1 hm1)
        | false =>
          cases a₁ with
          | true => exact False.elim (by have := (S.hom_mono f).1 rfl; cases this)
          | false =>
            dsimp [pqRetL, pqDesc, pqDescPath, pqDescStep]
            rw [S.Q.comp_id]
            have hrec := homCast_heq
              (pqDescObj_eq1 S (CatFunctor.id S.Q) (CatFunctor.comp S.p2 (S.emb true)) (pqRetL_glue S) false false).symm
              (pqDescObj_eq1 S (CatFunctor.id S.Q) (CatFunctor.comp S.p2 (S.emb true)) (pqRetL_glue S) false false).symm
              ((S.emb true).map (S.p2.map f))
            have hf : (S.emb true).map (S.p2.map f) = S.Q.id ((S.emb true).obj (S.p2.obj (S.pt false false))) := by
              rw [S.endo_eq_id false false f, S.p2.map_id, (S.emb true).map_id]
            have hob : (S.emb true).obj (S.p2.obj (S.pt false false)) = S.pt true false := by
              erw [S.p2_pt, S.emb_obj]
            have hid : ∀ {x y : S.Q.Obj}, x = y → HEq (S.Q.id x) (S.Q.id y) := fun h => by cases h; exact HEq.rfl
            refine ⟨fun h _ => (by cases h), fun h _ => (by cases h), fun _ _ => hrec.trans ((heq_of_eq hf).trans (hid hob))⟩
    have hcomp : (pqRetL S).map (Quot.mk _ (.cons s xs)) =
        S.Q.comp ((pqRetL S).map (Quot.mk _ (.cons s (.nil _)))) ((pqRetL S).map (Quot.mk _ xs)) :=
      (pqRetL S).map_comp (Quot.mk _ (.cons s (.nil _))) (Quot.mk _ xs)
    rw [hcomp]
    rcases hstep with ⟨hs00, hs01, hs11⟩
    rcases p with ⟨⟨ip, hip⟩, bp⟩; rcases m with ⟨⟨im, him⟩, bm⟩; rcases q with ⟨⟨iq, hiq⟩, bq⟩
    dsimp at hp1 hm1 hq hrp hrm hrq hs00 hs01 hs11 ih00 ih01 ih11 ⊢
    subst hrp; subst hrm; subst hrq
    have hle1 := (pqStep_mono s).1; have hle2 := (pqPath_mono xs).1
    dsimp at hle1 hle2
    refine ⟨?_, ?_, ?_⟩
    · intro hp0 hq0; subst hp0; subst hq0
      have hm0 : im = 0 := Nat.le_zero.mp hle2
      subst hm0
      exact (comp_heq rfl rfl rfl (hs00 rfl rfl) (ih00 rfl rfl)).trans (heq_of_eq (S.Q.id_comp _))
    · intro hp0 hq1; subst hp0; subst hq1
      cases im with
      | zero =>
        exact (comp_heq rfl rfl rfl (hs00 rfl rfl) (ih01 rfl rfl)).trans (heq_of_eq (S.Q.id_comp _))
      | succ k =>
        cases k with
        | zero =>
          exact (comp_heq rfl rfl rfl (hs01 rfl rfl) (ih11 rfl rfl)).trans (heq_of_eq (S.Q.comp_id _))
        | succ _ => exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ hm1))
    · intro hp1' hq1'; subst hp1'; subst hq1'
      have hm_eq : im = 1 := Nat.le_antisymm hm1 hle1
      subst hm_eq
      exact (comp_heq rfl rfl rfl (hs11 rfl rfl) (ih11 rfl rfl)).trans (heq_of_eq (S.Q.id_comp _))

/-- Helper: value of `(pqRetR S).map` on a path in row `true`, columns `{1, 2}`. -/
lemma pqRetR_row_true_ge1 (S : SquareSlice)
    (h1 : S.Q.Hom (S.pt false true) (S.pt true true))
    (hh1 : ∀ g : S.Q.Hom (S.pt false true) (S.pt true true), g = h1)
    {p q : PQObj} (xs : PQPath S p q)
    (hp : 1 ≤ p.1.val) (hrp : p.2 = true) :
    (p.1.val = 1 → q.1.val = 1 → HEq ((pqRetR S).map (Quot.mk _ xs)) (S.Q.id (S.pt false true))) ∧
    (p.1.val = 1 → q.1.val = 2 → HEq ((pqRetR S).map (Quot.mk _ xs)) h1) ∧
    (p.1.val = 2 → q.1.val = 2 → HEq ((pqRetR S).map (Quot.mk _ xs)) (S.Q.id (S.pt true true))) := by
  induction xs with
  | nil p =>
    rcases p with ⟨⟨i, hi⟩, b⟩
    dsimp at hrp hp; subst hrp
    have h1' : (pqRetR S).map (Quot.mk _ (.nil (⟨i, hi⟩, true))) =
        S.Q.id ((pqRetR S).obj (⟨i, hi⟩, true)) := (pqRetR S).map_id _
    refine ⟨?_, ?_, ?_⟩
    · intro h1p _; dsimp at h1p; subst h1p
      have hob : (pqRetR S).obj (⟨1, by decide⟩, true) = S.pt false true := by
        dsimp [pqRetR, pqDesc, pqDescObj, CatFunctor.comp]; erw [S.p2_pt, S.emb_obj]
      rw [h1']
      have hid : ∀ {x y : S.Q.Obj}, x = y → HEq (S.Q.id x) (S.Q.id y) := fun h => by cases h; exact HEq.rfl
      exact hid hob
    · intro h1p h2p; dsimp at h1p h2p; rw [h1p] at h2p; cases h2p
    · intro h2p _; dsimp at h2p; subst h2p; exact heq_of_eq h1'
  | cons s xs ih =>
    rename_i p m q
    have hm1 : 1 ≤ m.1.val := Nat.le_trans hp (pqStep_mono s).1
    have hq1 : 1 ≤ q.1.val := Nat.le_trans hm1 (pqPath_mono xs).1
    have hrm : m.2 = true := (pqStep_mono s).2 hrp
    have hrq : q.2 = true := (pqPath_mono xs).2 hrm
    rcases ih hm1 hrm with ⟨ih11, ih12, ih22⟩
    have hstep :
        (p.1.val = 1 → m.1.val = 1 → HEq ((pqRetR S).map (Quot.mk _ (.cons s (.nil _)))) (S.Q.id (S.pt false true))) ∧
        (p.1.val = 1 → m.1.val = 2 → HEq ((pqRetR S).map (Quot.mk _ (.cons s (.nil _)))) h1) ∧
        (p.1.val = 2 → m.1.val = 2 → HEq ((pqRetR S).map (Quot.mk _ (.cons s (.nil _)))) (S.Q.id (S.pt true true))) := by
      cases s with
      | @c0 a₁ b₁ a₂ b₂ f =>
        dsimp [pqObj0] at hp hrp hrm; subst hrp; subst hrm
        cases a₁ with
        | false => exact False.elim (Nat.not_succ_le_zero 0 hp)
        | true =>
          cases a₂ with
          | false => exact False.elim (by have := (S.hom_mono f).1 rfl; cases this)
          | true =>
            dsimp [pqRetR, pqDesc, pqDescPath, pqDescStep]
            rw [S.Q.comp_id]
            have hrec := homCast_heq
              (pqDescObj_eq0 S (CatFunctor.comp S.p2 (S.emb false)) (CatFunctor.id S.Q) true true).symm
              (pqDescObj_eq0 S (CatFunctor.comp S.p2 (S.emb false)) (CatFunctor.id S.Q) true true).symm
              ((S.emb false).map (S.p2.map f))
            have hf : (S.emb false).map (S.p2.map f) = S.Q.id ((S.emb false).obj (S.p2.obj (S.pt true true))) := by
              rw [S.endo_eq_id true true f, S.p2.map_id, (S.emb false).map_id]
            have hob : (S.emb false).obj (S.p2.obj (S.pt true true)) = S.pt false true := by
              erw [S.p2_pt, S.emb_obj]
            have hid : ∀ {x y : S.Q.Obj}, x = y → HEq (S.Q.id x) (S.Q.id y) := fun h => by cases h; exact HEq.rfl
            refine ⟨fun _ _ => hrec.trans ((heq_of_eq hf).trans (hid hob)), fun _ h => (by cases h), fun h _ => (by cases h)⟩
      | @c1 a₁ b₁ a₂ b₂ f =>
        dsimp [pqObj1] at hrp hrm; subst hrp; subst hrm
        dsimp [pqRetR, pqDesc, pqDescPath, pqDescStep]
        rw [S.Q.comp_id]
        have hrec := homCast_heq
          (pqDescObj_eq1 S (CatFunctor.comp S.p2 (S.emb false)) (CatFunctor.id S.Q) (pqRetR_glue S) a₁ true).symm
          (pqDescObj_eq1 S (CatFunctor.comp S.p2 (S.emb false)) (CatFunctor.id S.Q) (pqRetR_glue S) a₂ true).symm f
        refine ⟨?_, ?_, ?_⟩
        · intro hp1' hm1'
          cases a₁ <;> cases a₂
          · exact hrec.trans (heq_of_eq (S.endo_eq_id false true f))
          · cases hm1'
          · cases hp1'
          · cases hp1'
        · intro hp1' hm2'
          cases a₁ <;> cases a₂
          · cases hm2'
          · exact hrec.trans (heq_of_eq (hh1 f))
          · cases hp1'
          · cases hp1'
        · intro hp2' hm2'
          cases a₁ <;> cases a₂
          · cases hp2'
          · cases hp2'
          · cases hm2'
          · exact hrec.trans (heq_of_eq (S.endo_eq_id true true f))
    have hcomp : (pqRetR S).map (Quot.mk _ (.cons s xs)) =
        S.Q.comp ((pqRetR S).map (Quot.mk _ (.cons s (.nil _)))) ((pqRetR S).map (Quot.mk _ xs)) :=
      (pqRetR S).map_comp (Quot.mk _ (.cons s (.nil _))) (Quot.mk _ xs)
    rw [hcomp]
    have hob1 : (pqRetR S).obj (⟨1, by decide⟩, true) = S.pt false true := by
      dsimp [pqRetR, pqDesc, pqDescObj, CatFunctor.comp]; erw [S.p2_pt, S.emb_obj]
    rcases hstep with ⟨hs11, hs12, hs22⟩
    rcases p with ⟨⟨ip, hip⟩, bp⟩; rcases m with ⟨⟨im, him⟩, bm⟩; rcases q with ⟨⟨iq, hiq⟩, bq⟩
    dsimp at hp hm1 hq1 hrp hrm hrq hs11 hs12 hs22 ih11 ih12 ih22 ⊢
    subst hrp; subst hrm; subst hrq
    have hle1 := (pqStep_mono s).1; have hle2 := (pqPath_mono xs).1
    dsimp at hle1 hle2
    refine ⟨?_, ?_, ?_⟩
    · intro hp1' hq1'; subst hp1'; subst hq1'
      have hm_eq : im = 1 := Nat.le_antisymm hle2 hle1
      subst hm_eq
      exact (comp_heq hob1 hob1 hob1 (hs11 rfl rfl) (ih11 rfl rfl)).trans (heq_of_eq (S.Q.id_comp _))
    · intro hp1' hq2'; subst hp1'; subst hq2'
      match im, him with
      | 0, _ => exact False.elim (Nat.not_succ_le_zero 0 hm1)
      | 1, _ =>
        exact (comp_heq hob1 hob1 rfl (hs11 rfl rfl) (ih12 rfl rfl)).trans (heq_of_eq (S.Q.id_comp _))
      | 2, _ =>
        exact (comp_heq hob1 rfl rfl (hs12 rfl rfl) (ih22 rfl rfl)).trans (heq_of_eq (S.Q.comp_id _))
    · intro hp2' hq2'; subst hp2'; subst hq2'
      have hm_eq : im = 2 := by
        match im, him with
        | 0, _ => exact False.elim (Nat.not_succ_le_zero 1 hle1)
        | 1, _ => exact False.elim (Nat.not_succ_le_self 1 hle1)
        | 2, _ => rfl
      subst hm_eq
      exact (comp_heq rfl rfl rfl (hs22 rfl rfl) (ih22 rfl rfl)).trans (heq_of_eq (S.Q.id_comp _))

/-- The diagonal dichotomy in `PQCat S`: every diagonal morphism `(false,false) → (true,true)`
    factors as either `h0 ≫ v1` or `v0 ≫ h1`! -/
lemma SquareSlice.diag_dichotomy (S : SquareSlice)
    (h0 : S.Q.Hom (S.pt false false) (S.pt true false))
    (hh0 : ∀ g : S.Q.Hom (S.pt false false) (S.pt true false), g = h0)
    (h1 : S.Q.Hom (S.pt false true) (S.pt true true))
    (hh1 : ∀ g : S.Q.Hom (S.pt false true) (S.pt true true), g = h1)
    (v0 : S.Q.Hom (S.pt false false) (S.pt false true))
    (hv0 : HEq v0 ((S.emb false).map arrowHom01))
    (v1 : S.Q.Hom (S.pt true false) (S.pt true true))
    (hv1 : HEq v1 ((S.emb true).map arrowHom01))
    (f : S.Q.Hom (S.pt false false) (S.pt true true)) :
    f = S.Q.comp h0 v1 ∨ f = S.Q.comp v0 h1 := by
  have hfL : HEq ((pqRetL S).map ((pqComp S).map f)) f := catFunctor_map_heq (pqComp_retL S) f
  have hfR : HEq ((pqRetR S).map ((pqComp S).map f)) f := catFunctor_map_heq (pqComp_retR S) f
  have ho1 := pqComp_obj S false false
  have ho2 := pqComp_obj S true true
  generalize hm : (pqComp S).map f = m at hfL hfR
  induction m using Quot.ind with | _ xs =>
  rcases pqPath_split_col1 xs (by rw [ho1]; rfl) (by rw [ho2]; rfl) with ⟨r, xs₁, xs₂, hEq⟩
  rw [hEq] at hfL hfR
  cases r
  · left
    have hmc : (pqRetL S).map (Quot.mk (@PQRel S _ _) (xs₁.append xs₂)) =
        S.Q.comp ((pqRetL S).map (Quot.mk _ xs₁)) ((pqRetL S).map (Quot.mk _ xs₂)) :=
      (pqRetL S).map_comp (Quot.mk _ xs₁) (Quot.mk _ xs₂)
    rw [hmc] at hfL
    have hA := (pqRetL_row_false_le1 S h0 hh0 xs₁ (Nat.le_refl 1) rfl).2.1
    have hB := pqRetL_col_ge1 S xs₂ (Nat.le_refl 1)
    have hA' : HEq ((pqRetL S).map (Quot.mk _ xs₁)) h0 :=
      hA (by rw [ho1]; rfl) rfl
    have hB' : HEq ((pqRetL S).map (Quot.mk _ xs₂)) v1 := by
      have h2' : ((pqComp S).obj (S.pt true true)).2 = true := by rw [ho2]
      have hmatch : ∀ {b : Bool} (hb : b = true) (hm : false = true → b = true),
          HEq ((S.emb true).map (arrowHomOfMono hm))
          ((S.emb true).map arrowHom01) := fun hb _ => by cases hb; exact HEq.rfl
      exact hB.trans ((hmatch h2' _).trans hv1.symm)
    have hob0 : (pqRetL S).obj ((pqComp S).obj (S.pt false false)) = S.pt false false := by
      rw [ho1]; rfl
    have hob1 : (pqRetL S).obj (⟨1, by decide⟩, false) = S.pt true false := rfl
    have hob2 : (pqRetL S).obj ((pqComp S).obj (S.pt true true)) = S.pt true true := by
      rw [ho2]; dsimp [pqRetL, pqDesc, pqDescObj, CatFunctor.comp]; erw [S.p2_pt, S.emb_obj]
    exact eq_of_heq (hfL.symm.trans (comp_heq hob0 hob1 hob2 hA' hB'))
  · right
    have hmc : (pqRetR S).map (Quot.mk (@PQRel S _ _) (xs₁.append xs₂)) =
        S.Q.comp ((pqRetR S).map (Quot.mk _ xs₁)) ((pqRetR S).map (Quot.mk _ xs₂)) :=
      (pqRetR S).map_comp (Quot.mk _ xs₁) (Quot.mk _ xs₂)
    rw [hmc] at hfR
    have hA := pqRetR_col_le1 S xs₁ (Nat.le_refl 1)
    have hB := (pqRetR_row_true_ge1 S h1 hh1 xs₂ (Nat.le_refl 1) rfl).2.1
    have hA' : HEq ((pqRetR S).map (Quot.mk _ xs₁)) v0 := by
      have h0' : ((pqComp S).obj (S.pt false false)).2 = false := by rw [ho1]
      have hmatch : ∀ {b : Bool} (hb : b = false) (hm : b = true → true = true),
          HEq ((S.emb false).map (arrowHomOfMono hm))
          ((S.emb false).map arrowHom01) := fun hb _ => by cases hb; exact HEq.rfl
      exact hA.trans ((hmatch h0' _).trans hv0.symm)
    have hB' : HEq ((pqRetR S).map (Quot.mk _ xs₂)) h1 :=
      hB rfl (by rw [ho2]; rfl)
    have hob0 : (pqRetR S).obj ((pqComp S).obj (S.pt false false)) = S.pt false false := by
      rw [ho1]; dsimp [pqRetR, pqDesc, pqDescObj, CatFunctor.comp]; erw [S.p2_pt, S.emb_obj]
    have hob1 : (pqRetR S).obj (⟨1, by decide⟩, true) = S.pt false true := by
      dsimp [pqRetR, pqDesc, pqDescObj, CatFunctor.comp]; erw [S.p2_pt, S.emb_obj]
    have hob2 : (pqRetR S).obj ((pqComp S).obj (S.pt true true)) = S.pt true true := by
      rw [ho2]; rfl
    exact eq_of_heq (hfR.symm.trans (comp_heq hob0 hob1 hob2 hA' hB'))

/-! ### Instantiating `SquareSlice` twice for `M.tensor arrowCat arrowCat` -/

noncomputable def rightSlice (M : MonoidalBiclosedCat) : SquareSlice where
  p1 := proj1 M arrowCat arrowCat
  p2 := proj2 M arrowCat arrowCat
  pt := pt M arrowCat arrowCat
  p1_pt := proj1_pt M arrowCat arrowCat
  p2_pt := proj2_pt M arrowCat arrowCat
  obj_eq := tensor22_obj_eq_pt M
  L := LeftAdjointEndo.ofRightTensor M arrowCat
  e1 := lUnit1 M arrowCat
  emb := embR M arrowCat arrowCat
  emb_obj := embR_obj_eq_pt M arrowCat arrowCat
  emb_eq _ := rfl
  p2_eq := rfl

noncomputable def leftSlice (M : MonoidalBiclosedCat) : SquareSlice where
  p1 := proj2 M arrowCat arrowCat
  p2 := proj1 M arrowCat arrowCat
  pt a b := pt M arrowCat arrowCat b a
  p1_pt a b := proj2_pt M arrowCat arrowCat b a
  p2_pt a b := proj1_pt M arrowCat arrowCat b a
  obj_eq := tensor22_obj_eq_pt M
  L := LeftAdjointEndo.ofLeftTensor M arrowCat
  e1 := rUnit1 M arrowCat
  emb := embL M arrowCat arrowCat
  emb_obj a b := embL_obj_eq_pt M arrowCat arrowCat b a
  emb_eq _ := rfl
  p2_eq := rfl

/-- Complete characterization of all hom-sets of `Q = M.tensor arrowCat arrowCat`. -/
lemma tensor22_endo (M : MonoidalBiclosedCat) (a b : Bool)
    (f : (M.tensor arrowCat arrowCat).Hom (pt M arrowCat arrowCat a b) (pt M arrowCat arrowCat a b)) :
    f = (M.tensor arrowCat arrowCat).id (pt M arrowCat arrowCat a b) :=
  (rightSlice M).endo_eq_id a b f

lemma tensor22_vert (M : MonoidalBiclosedCat) (a : Bool)
    (f : (M.tensor arrowCat arrowCat).Hom (pt M arrowCat arrowCat a false) (pt M arrowCat arrowCat a true)) :
    f = embRMap M arrowCat arrowCat a arrowHom01 :=
  eq_of_heq (((rightSlice M).vert_eq a f).trans (embRMap_heq M arrowCat arrowCat a arrowHom01).symm)

lemma tensor22_horiz (M : MonoidalBiclosedCat) (b : Bool)
    (f : (M.tensor arrowCat arrowCat).Hom (pt M arrowCat arrowCat false b) (pt M arrowCat arrowCat true b)) :
    f = (embL M arrowCat arrowCat b).map arrowHom01 :=
  eq_of_heq ((leftSlice M).vert_eq b f)

lemma tensor22_diag (M : MonoidalBiclosedCat)
    (f : (M.tensor arrowCat arrowCat).Hom (pt M arrowCat arrowCat false false) (pt M arrowCat arrowCat true true)) :
    f = (M.tensor arrowCat arrowCat).comp
          ((embL M arrowCat arrowCat false).map arrowHom01)
          (embRMap M arrowCat arrowCat true arrowHom01) ∨
    f = (M.tensor arrowCat arrowCat).comp
          (embRMap M arrowCat arrowCat false arrowHom01)
          ((embL M arrowCat arrowCat true).map arrowHom01) :=
  (rightSlice M).diag_dichotomy
    ((embL M arrowCat arrowCat false).map arrowHom01) (tensor22_horiz M false)
    ((embL M arrowCat arrowCat true).map arrowHom01) (tensor22_horiz M true)
    (embRMap M arrowCat arrowCat false arrowHom01) (embRMap_heq M arrowCat arrowCat false arrowHom01)
    (embRMap M arrowCat arrowCat true arrowHom01) (embRMap_heq M arrowCat arrowCat true arrowHom01)
    f

/-! ## Section 6: Classification of Monoidal Biclosed Structures on `SmallCat` -/

/-! ### Symmetry of `StrongMonoidalIsoId` and coherence helpers (`triangle1`, `lUnit1_tensor`, `rUnit1_tensor`) -/

lemma map_heq_of_heq {C D : SmallCat} (F : CatFunctor C D)
    {x₁ y₁ x₂ y₂ : C.Obj} (hx : x₁ = x₂) (hy : y₁ = y₂)
    {f : C.Hom x₁ y₁} {g : C.Hom x₂ y₂} (h : HEq f g) :
    HEq (F.map f) (F.map g) := by
  subst hx; subst hy; cases eq_of_heq h; exact HEq.rfl

def StrongMonoidalIsoId.symm {M₁ M₂ : MonoidalBiclosedCat}
    (e : StrongMonoidalIsoId M₁ M₂) : StrongMonoidalIsoId M₂ M₁ where
  unitIso := catIsoSymm e.unitIso
  tensorIso A B := catIsoSymm (e.tensorIso A B)
  tensorIso_nat {A A' B B'} f g := by
    apply catIso_cancel_left (e.tensorIso A B)
    apply catIso_cancel_right (e.tensorIso A' B')
    dsimp [catIsoSymm]
    simp only [catFunctor_comp_assoc]
    rw [(e.tensorIso A' B').right_inv, catFunctor_comp_id,
      ← catFunctor_comp_assoc (e.tensorIso A B).toFun, (e.tensorIso A B).left_inv, catFunctor_id_comp]
    exact (e.tensorIso_nat f g).symm
  assoc_coh A B C := by
    let eAB := e.tensorIso A B
    let eBC := e.tensorIso B C
    let eA_BC := e.tensorIso A (M₁.tensor B C)
    let eA_BC2 := e.tensorIso A (M₂.tensor B C)
    let eAB_C := e.tensorIso (M₂.tensor A B) C
    let eAB1_C := e.tensorIso (M₁.tensor A B) C
    apply catIso_cancel_left eAB_C
    apply catIso_cancel_left (tensorMapIso M₁ eAB (catIsoRefl C))
    apply catIso_cancel_right eA_BC
    apply catIso_cancel_right (tensorMapIso M₂ (catIsoRefl A) eBC)
    dsimp [catIsoSymm, tensorMapIso, catIsoRefl]
    simp only [catFunctor_comp_assoc]
    have hL : CatFunctor.comp (M₁.tensorMap (CatFunctor.id A) eBC.invFun)
        (CatFunctor.comp eA_BC.toFun (M₂.tensorMap (CatFunctor.id A) eBC.toFun)) =
        eA_BC2.toFun := by
      rw [← catFunctor_comp_assoc, e.tensorIso_nat (CatFunctor.id A) eBC.invFun,
        catFunctor_comp_assoc, ← M₂.tensorMap_comp, catFunctor_id_comp,
        eBC.right_inv, M₂.tensorMap_id, catFunctor_comp_id]
    have hR : ∀ {X : SmallCat} (k : CatFunctor (M₁.tensor (M₁.tensor A B) C) X),
        CatFunctor.comp (M₁.tensorMap eAB.toFun (CatFunctor.id C))
          (CatFunctor.comp eAB_C.toFun
            (CatFunctor.comp (M₂.tensorMap eAB.invFun (CatFunctor.id C))
              (CatFunctor.comp eAB1_C.invFun k))) = k := by
      intro X k
      rw [← catFunctor_comp_assoc (M₁.tensorMap eAB.toFun _), e.tensorIso_nat eAB.toFun (CatFunctor.id C),
        catFunctor_comp_assoc eAB1_C.toFun, ← catFunctor_comp_assoc (M₂.tensorMap eAB.toFun _),
        ← M₂.tensorMap_comp, eAB.left_inv, catFunctor_id_comp, M₂.tensorMap_id, catFunctor_id_comp,
        ← catFunctor_comp_assoc eAB1_C.toFun, eAB1_C.left_inv, catFunctor_id_comp]
    rw [hL, eA_BC2.right_inv, catFunctor_comp_id, hR]
    exact (e.assoc_coh A B C).symm
  leftUnitor_coh A := by
    apply catIso_cancel_left (e.tensorIso M₂.unit A)
    apply catIso_cancel_left (tensorMapIso M₁ e.unitIso (catIsoRefl A))
    dsimp [catIsoSymm, tensorMapIso, catIsoRefl]
    have h1 : ∀ {X : SmallCat} (k : CatFunctor (M₁.tensor M₁.unit A) X),
        CatFunctor.comp (M₁.tensorMap e.unitIso.toFun (CatFunctor.id A))
          (CatFunctor.comp (e.tensorIso M₂.unit A).toFun
            (CatFunctor.comp (M₂.tensorMap e.unitIso.invFun (CatFunctor.id A))
              (CatFunctor.comp (e.tensorIso M₁.unit A).invFun k))) = k := by
      intro X k
      rw [← catFunctor_comp_assoc (M₁.tensorMap e.unitIso.toFun _),
        e.tensorIso_nat e.unitIso.toFun (CatFunctor.id A),
        catFunctor_comp_assoc (e.tensorIso M₁.unit A).toFun,
        ← catFunctor_comp_assoc (M₂.tensorMap e.unitIso.toFun _),
        ← M₂.tensorMap_comp, e.unitIso.left_inv, catFunctor_id_comp, M₂.tensorMap_id,
        catFunctor_id_comp, ← catFunctor_comp_assoc (e.tensorIso M₁.unit A).toFun,
        (e.tensorIso M₁.unit A).left_inv, catFunctor_id_comp]
    rw [h1]
    exact (e.leftUnitor_coh A).symm
  rightUnitor_coh A := by
    apply catIso_cancel_left (e.tensorIso A M₂.unit)
    apply catIso_cancel_left (tensorMapIso M₁ (catIsoRefl A) e.unitIso)
    dsimp [catIsoSymm, tensorMapIso, catIsoRefl]
    have h1 : ∀ {X : SmallCat} (k : CatFunctor (M₁.tensor A M₁.unit) X),
        CatFunctor.comp (M₁.tensorMap (CatFunctor.id A) e.unitIso.toFun)
          (CatFunctor.comp (e.tensorIso A M₂.unit).toFun
            (CatFunctor.comp (M₂.tensorMap (CatFunctor.id A) e.unitIso.invFun)
              (CatFunctor.comp (e.tensorIso A M₁.unit).invFun k))) = k := by
      intro X k
      rw [← catFunctor_comp_assoc (M₁.tensorMap (CatFunctor.id A) _),
        e.tensorIso_nat (CatFunctor.id A) e.unitIso.toFun,
        catFunctor_comp_assoc (e.tensorIso A M₁.unit).toFun,
        ← catFunctor_comp_assoc (M₂.tensorMap (CatFunctor.id A) _),
        ← M₂.tensorMap_comp, e.unitIso.left_inv, catFunctor_id_comp, M₂.tensorMap_id,
        catFunctor_id_comp, ← catFunctor_comp_assoc (e.tensorIso A M₁.unit).toFun,
        (e.tensorIso A M₁.unit).left_inv, catFunctor_id_comp]
    rw [h1]
    exact (e.rightUnitor_coh A).symm

lemma triangle1 (M : MonoidalBiclosedCat) (A B : SmallCat) :
    CatFunctor.comp (M.assoc A terminalCat B).toFun
      (M.tensorMap (CatFunctor.id A) (lUnit1 M B).toFun) =
    M.tensorMap (rUnit1 M A).toFun (CatFunctor.id B) := by
  dsimp [lUnit1, rUnit1, catIsoTrans, tensorMapIso, catIsoSymm, catIsoRefl]
  rw [← catFunctor_id_comp (CatFunctor.id A), M.tensorMap_comp, ← catFunctor_comp_assoc]
  have hnat := M.assoc_nat (CatFunctor.id A) (unitIsoTerminal M).invFun (CatFunctor.id B)
  have hnat' : CatFunctor.comp (M.assoc A terminalCat B).toFun
      (M.tensorMap (CatFunctor.id A) (M.tensorMap (unitIsoTerminal M).invFun (CatFunctor.id B))) =
      CatFunctor.comp (M.tensorMap (M.tensorMap (CatFunctor.id A) (unitIsoTerminal M).invFun) (CatFunctor.id B))
        (M.assoc A M.unit B).toFun := hnat.symm
  rw [hnat', catFunctor_comp_assoc, M.triangle A B, ← M.tensorMap_comp, catFunctor_id_comp, catFunctor_id_comp]

lemma lUnit1_tensor (M : MonoidalBiclosedCat) (A B : SmallCat) :
    CatFunctor.comp (M.assoc terminalCat A B).toFun (lUnit1 M (M.tensor A B)).toFun =
    M.tensorMap (lUnit1 M A).toFun (CatFunctor.id B) := by
  have h1 : M.tensorMap (CatFunctor.id terminalCat)
      (CatFunctor.comp (M.assoc terminalCat A B).toFun (lUnit1 M (M.tensor A B)).toFun) =
      M.tensorMap (CatFunctor.id terminalCat)
        (M.tensorMap (lUnit1 M A).toFun (CatFunctor.id B)) := by
    apply catIso_cancel_left (M.assoc terminalCat (M.tensor terminalCat A) B)
    apply catIso_cancel_left (tensorMapIso M (M.assoc terminalCat terminalCat A) (catIsoRefl B))
    dsimp [tensorMapIso, catIsoRefl]
    have hL : CatFunctor.comp (M.tensorMap (M.assoc terminalCat terminalCat A).toFun (CatFunctor.id B))
        (CatFunctor.comp (M.assoc terminalCat (M.tensor terminalCat A) B).toFun
          (M.tensorMap (CatFunctor.id terminalCat)
            (CatFunctor.comp (M.assoc terminalCat A B).toFun (lUnit1 M (M.tensor A B)).toFun))) =
        CatFunctor.comp (M.tensorMap (M.tensorMap (rUnit1 M terminalCat).toFun (CatFunctor.id A)) (CatFunctor.id B))
          (M.assoc terminalCat A B).toFun := by
      rw [← catFunctor_id_comp (CatFunctor.id terminalCat), M.tensorMap_comp, ← catFunctor_comp_assoc (M.assoc terminalCat (M.tensor terminalCat A) B).toFun,
        ← catFunctor_comp_assoc (M.tensorMap (M.assoc terminalCat terminalCat A).toFun _),
        M.pentagon terminalCat terminalCat A B, catFunctor_comp_assoc, triangle1 M terminalCat (M.tensor A B)]
      rw [← M.tensorMap_id A B]; exact (M.assoc_nat (rUnit1 M terminalCat).toFun (CatFunctor.id A) (CatFunctor.id B)).symm
    have hR : CatFunctor.comp (M.tensorMap (M.assoc terminalCat terminalCat A).toFun (CatFunctor.id B))
        (CatFunctor.comp (M.assoc terminalCat (M.tensor terminalCat A) B).toFun
          (M.tensorMap (CatFunctor.id terminalCat)
            (M.tensorMap (lUnit1 M A).toFun (CatFunctor.id B)))) =
        CatFunctor.comp (M.tensorMap (M.tensorMap (rUnit1 M terminalCat).toFun (CatFunctor.id A)) (CatFunctor.id B))
          (M.assoc terminalCat A B).toFun := by
      rw [← M.assoc_nat (CatFunctor.id terminalCat) (lUnit1 M A).toFun (CatFunctor.id B),
        ← catFunctor_comp_assoc, ← M.tensorMap_comp, catFunctor_id_comp, triangle1 M terminalCat A]
    exact hL.trans hR.symm
  apply catIso_cancel_left (lUnit1 M (M.tensor (M.tensor terminalCat A) B))
  rw [← lUnit1_nat M (CatFunctor.comp (M.assoc terminalCat A B).toFun (lUnit1 M (M.tensor A B)).toFun),
    ← lUnit1_nat M (M.tensorMap (lUnit1 M A).toFun (CatFunctor.id B)), h1]

lemma rUnit1_tensor (M : MonoidalBiclosedCat) (A B : SmallCat) :
    CatFunctor.comp (M.assoc A B terminalCat).toFun
      (M.tensorMap (CatFunctor.id A) (rUnit1 M B).toFun) =
    (rUnit1 M (M.tensor A B)).toFun := by
  have h1 : M.tensorMap
      (CatFunctor.comp (M.assoc A B terminalCat).toFun
        (M.tensorMap (CatFunctor.id A) (rUnit1 M B).toFun))
      (CatFunctor.id terminalCat) =
      M.tensorMap (rUnit1 M (M.tensor A B)).toFun (CatFunctor.id terminalCat) := by
    apply catIso_cancel_right (M.assoc A B terminalCat)
    have hL : CatFunctor.comp
        (M.tensorMap
          (CatFunctor.comp (M.assoc A B terminalCat).toFun
            (M.tensorMap (CatFunctor.id A) (rUnit1 M B).toFun))
          (CatFunctor.id terminalCat))
        (M.assoc A B terminalCat).toFun =
        CatFunctor.comp (M.assoc (M.tensor A B) terminalCat terminalCat).toFun
          (CatFunctor.comp (M.assoc A B (M.tensor terminalCat terminalCat)).toFun
            (M.tensorMap (CatFunctor.id A) (M.tensorMap (CatFunctor.id B) (lUnit1 M terminalCat).toFun))) := by
      rw [← catFunctor_id_comp (CatFunctor.id terminalCat), M.tensorMap_comp,
        catFunctor_comp_assoc, M.assoc_nat (CatFunctor.id A) (rUnit1 M B).toFun (CatFunctor.id terminalCat),
        ← triangle1 M B terminalCat, ← catFunctor_id_comp (CatFunctor.id A), M.tensorMap_comp,
        ← catFunctor_comp_assoc (M.assoc A (M.tensor B terminalCat) terminalCat).toFun,
        ← catFunctor_comp_assoc (M.tensorMap (M.assoc A B terminalCat).toFun _),
        M.pentagon A B terminalCat terminalCat, catFunctor_comp_assoc, catFunctor_id_comp]
    have hR : CatFunctor.comp (M.tensorMap (rUnit1 M (M.tensor A B)).toFun (CatFunctor.id terminalCat))
        (M.assoc A B terminalCat).toFun =
        CatFunctor.comp (M.assoc (M.tensor A B) terminalCat terminalCat).toFun
          (CatFunctor.comp (M.assoc A B (M.tensor terminalCat terminalCat)).toFun
            (M.tensorMap (CatFunctor.id A) (M.tensorMap (CatFunctor.id B) (lUnit1 M terminalCat).toFun))) := by
      rw [← triangle1 M (M.tensor A B) terminalCat, catFunctor_comp_assoc,
        ← M.tensorMap_id A B,
        M.assoc_nat (CatFunctor.id A) (CatFunctor.id B) (lUnit1 M terminalCat).toFun]
    exact hL.trans hR.symm
  apply catIso_cancel_left (rUnit1 M (M.tensor (M.tensor A B) terminalCat))
  rw [← rUnit1_nat M (CatFunctor.comp (M.assoc A B terminalCat).toFun
      (M.tensorMap (CatFunctor.id A) (rUnit1 M B).toFun)),
    ← rUnit1_nat M (rUnit1 M (M.tensor A B)).toFun, h1]

/-! ### Case 1: Commutative `2 ⊗ 2` gives `StrongMonoidalIsoId M M_cart` -/

lemma arrowHom_false_of_true_false (m : arrowCat.Hom true false) : False := by
  rcases m with ⟨h⟩; cases h with | inl h => cases h | inr h => cases h

noncomputable def kappa22Inv (M : MonoidalBiclosedCat)
    (hcomm : (M.tensor arrowCat arrowCat).comp
        ((embL M arrowCat arrowCat false).map arrowHom01)
        (embRMap M arrowCat arrowCat true arrowHom01) =
      (M.tensor arrowCat arrowCat).comp
        (embRMap M arrowCat arrowCat false arrowHom01)
        ((embL M arrowCat arrowCat true).map arrowHom01)) :
    CatFunctor (cartProd arrowCat arrowCat) (M.tensor arrowCat arrowCat) where
  obj p := pt M arrowCat arrowCat p.1 p.2
  map {p q} m := match p, q, m with
    | (false, false), (false, false), _ => (M.tensor arrowCat arrowCat).id (pt M arrowCat arrowCat false false)
    | (false, true),  (false, true),  _ => (M.tensor arrowCat arrowCat).id (pt M arrowCat arrowCat false true)
    | (true,  false), (true,  false), _ => (M.tensor arrowCat arrowCat).id (pt M arrowCat arrowCat true false)
    | (true,  true),  (true,  true),  _ => (M.tensor arrowCat arrowCat).id (pt M arrowCat arrowCat true true)
    | (false, false), (true,  false), _ => (embL M arrowCat arrowCat false).map arrowHom01
    | (false, true),  (true,  true),  _ => (embL M arrowCat arrowCat true).map arrowHom01
    | (false, false), (false, true),  _ => embRMap M arrowCat arrowCat false arrowHom01
    | (true,  false), (true,  true),  _ => embRMap M arrowCat arrowCat true arrowHom01
    | (false, false), (true,  true),  _ =>
        (M.tensor arrowCat arrowCat).comp
          ((embL M arrowCat arrowCat false).map arrowHom01)
          (embRMap M arrowCat arrowCat true arrowHom01)
    | (true,  _), (false, _), (m1, _) => False.elim (arrowHom_false_of_true_false m1)
    | (_,  true), (_, false), (_, m2) => False.elim (arrowHom_false_of_true_false m2)
  map_id p := by rcases p with ⟨a, b⟩; cases a <;> cases b <;> rfl
  map_comp {x y z} m n := by
    rcases x with ⟨a₁, b₁⟩; rcases y with ⟨a₂, b₂⟩; rcases z with ⟨a₃, b₃⟩
    rcases m with ⟨m1, m2⟩; rcases n with ⟨n1, n2⟩
    cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> cases a₃ <;> cases b₃
    all_goals first
      | exact False.elim (arrowHom_false_of_true_false m1)
      | exact False.elim (arrowHom_false_of_true_false m2)
      | exact False.elim (arrowHom_false_of_true_false n1)
      | exact False.elim (arrowHom_false_of_true_false n2)
      | rfl
      | exact ((M.tensor arrowCat arrowCat).id_comp _).symm
      | exact ((M.tensor arrowCat arrowCat).comp_id _).symm
      | exact hcomm

lemma kappa22_iso (M : MonoidalBiclosedCat)
    (hcomm : (M.tensor arrowCat arrowCat).comp
        ((embL M arrowCat arrowCat false).map arrowHom01)
        (embRMap M arrowCat arrowCat true arrowHom01) =
      (M.tensor arrowCat arrowCat).comp
        (embRMap M arrowCat arrowCat false arrowHom01)
        ((embL M arrowCat arrowCat true).map arrowHom01)) :
    ∃ e : CatIso (M.tensor arrowCat arrowCat) (cartProd arrowCat arrowCat),
      e.toFun = kappa M arrowCat arrowCat := by
  let Q := M.tensor arrowCat arrowCat
  refine ⟨{
    toFun := kappa M arrowCat arrowCat
    invFun := kappa22Inv M hcomm
    left_inv := by
      apply CatFunctor.ext
      · funext x
        exact (tensor22_obj_eq_pt M x).symm
      · intro x y f
        have hx := tensor22_obj_eq_pt M x
        have hy := tensor22_obj_eq_pt M y
        let a₁ : Bool := (proj1 M arrowCat arrowCat).obj x
        let b₁ : Bool := (proj2 M arrowCat arrowCat).obj x
        let a₂ : Bool := (proj1 M arrowCat arrowCat).obj y
        let b₂ : Bool := (proj2 M arrowCat arrowCat).obj y
        let f' : Q.Hom (pt M arrowCat arrowCat a₁ b₁) (pt M arrowCat arrowCat a₂ b₂) :=
          homCast hx hy f
        have hf' : HEq f' f := homCast_heq hx hy f
        have hgen : ∀ (u₁ v₁ u₂ v₂ : Bool)
            (m : (cartProd arrowCat arrowCat).Hom (u₁, v₁) (u₂, v₂))
            (g : Q.Hom (pt M arrowCat arrowCat u₁ v₁) (pt M arrowCat arrowCat u₂ v₂)),
            (kappa22Inv M hcomm).map m = g := by
          intro u₁ v₁ u₂ v₂ m g
          rcases m with ⟨m1, m2⟩
          cases u₁ <;> cases v₁ <;> cases u₂ <;> cases v₂
          all_goals first
            | exact False.elim (arrowHom_false_of_true_false m1)
            | exact False.elim (arrowHom_false_of_true_false m2)
            | exact (tensor22_endo M _ _ g).symm
            | exact (tensor22_horiz M _ g).symm
            | exact (tensor22_vert M _ g).symm
            | (rcases tensor22_diag M g with h | h
               · exact h.symm
               · exact hcomm.trans h.symm)
        have hgoal : (kappa22Inv M hcomm).map ((kappa M arrowCat arrowCat).map f) = f' :=
          hgen a₁ b₁ a₂ b₂ ((kappa M arrowCat arrowCat).map f) f'
        exact (heq_of_eq hgoal).trans hf'
    right_inv := by
      apply CatFunctor.ext
      · funext ⟨a, b⟩
        exact Prod.ext (proj1_pt M arrowCat arrowCat a b) (proj2_pt M arrowCat arrowCat a b)
      · intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ m
        have h1 : ∀ {p₁ p₂ q₁ q₂ : (cartProd arrowCat arrowCat).Obj}
            (hp : p₁ = p₂) (hq : q₁ = q₂)
            (u : (cartProd arrowCat arrowCat).Hom p₁ q₁)
            (v : (cartProd arrowCat arrowCat).Hom p₂ q₂), HEq u v := by
          intro p₁ p₂ q₁ q₂ hp hq u v; subst hp; subst hq
          exact heq_of_eq (Prod.ext (arrowHom_subsingleton _ _) (arrowHom_subsingleton _ _))
        exact h1 (Prod.ext (proj1_pt M arrowCat arrowCat a₁ b₁) (proj2_pt M arrowCat arrowCat a₁ b₁))
                 (Prod.ext (proj1_pt M arrowCat arrowCat a₂ b₂) (proj2_pt M arrowCat arrowCat a₂ b₂)) _ _
  }, rfl⟩

lemma kappa_iso_all (M : MonoidalBiclosedCat)
    (hcomm : (M.tensor arrowCat arrowCat).comp
        ((embL M arrowCat arrowCat false).map arrowHom01)
        (embRMap M arrowCat arrowCat true arrowHom01) =
      (M.tensor arrowCat arrowCat).comp
        (embRMap M arrowCat arrowCat false arrowHom01)
        ((embL M arrowCat arrowCat true).map arrowHom01)) :
    ∀ A B : SmallCat, ∃ e : CatIso (M.tensor A B) (cartProd A B), e.toFun = kappa M A B := by
  have hB2 : ∀ A : SmallCat,
      ∃ e : CatIso (M.tensor A arrowCat) (cartProd A arrowCat), e.toFun = kappa M A arrowCat := by
    let η : LeftAdjointNat (LeftAdjointEndo.ofRightTensor M arrowCat)
        (LeftAdjointEndo.ofRightTensor M_cart arrowCat) :=
      { app := fun A => kappa M A arrowCat
        nat := fun f => kappa_nat M f (CatFunctor.id arrowCat) }
    exact natIso_of_terminal_arrow η (kappa_terminal_left M arrowCat) (kappa22_iso M hcomm)
  intro A
  let η : LeftAdjointNat (LeftAdjointEndo.ofLeftTensor M A)
      (LeftAdjointEndo.ofLeftTensor M_cart A) :=
    { app := fun B => kappa M A B
      nat := fun g => kappa_nat M (CatFunctor.id A) g }
  exact natIso_of_terminal_arrow η (kappa_terminal_right M A) (hB2 A)

noncomputable def kappaIso (M : MonoidalBiclosedCat)
    (hcomm : (M.tensor arrowCat arrowCat).comp
        ((embL M arrowCat arrowCat false).map arrowHom01)
        (embRMap M arrowCat arrowCat true arrowHom01) =
      (M.tensor arrowCat arrowCat).comp
        (embRMap M arrowCat arrowCat false arrowHom01)
        ((embL M arrowCat arrowCat true).map arrowHom01))
    (A B : SmallCat) : CatIso (M.tensor A B) (cartProd A B) :=
  Classical.choose (kappa_iso_all M hcomm A B)

lemma kappaIso_toFun (M : MonoidalBiclosedCat)
    (hcomm : (M.tensor arrowCat arrowCat).comp
        ((embL M arrowCat arrowCat false).map arrowHom01)
        (embRMap M arrowCat arrowCat true arrowHom01) =
      (M.tensor arrowCat arrowCat).comp
        (embRMap M arrowCat arrowCat false arrowHom01)
        ((embL M arrowCat arrowCat true).map arrowHom01))
    (A B : SmallCat) : (kappaIso M hcomm A B).toFun = kappa M A B :=
  Classical.choose_spec (kappa_iso_all M hcomm A B)

def cartProj1 (A B : SmallCat) : CatFunctor (cartProd A B) A where
  obj p := p.1
  map m := m.1
  map_id _ := rfl
  map_comp _ _ := rfl

def cartProj2 (A B : SmallCat) : CatFunctor (cartProd A B) B where
  obj p := p.2
  map m := m.2
  map_id _ := rfl
  map_comp _ _ := rfl

lemma cartProd3_functor_ext {X A B C : SmallCat}
    {F G : CatFunctor X (cartProd A (cartProd B C))}
    (h1 : CatFunctor.comp F (cartProj1 A (cartProd B C)) =
          CatFunctor.comp G (cartProj1 A (cartProd B C)))
    (h2 : CatFunctor.comp F (CatFunctor.comp (cartProj2 A (cartProd B C)) (cartProj1 B C)) =
          CatFunctor.comp G (CatFunctor.comp (cartProj2 A (cartProd B C)) (cartProj1 B C)))
    (h3 : CatFunctor.comp F (CatFunctor.comp (cartProj2 A (cartProd B C)) (cartProj2 B C)) =
          CatFunctor.comp G (CatFunctor.comp (cartProj2 A (cartProd B C)) (cartProj2 B C))) :
    F = G := by
  apply CatFunctor.ext
  · funext x
    exact Prod.ext (catFunctor_obj_eq h1 x)
      (Prod.ext (catFunctor_obj_eq h2 x) (catFunctor_obj_eq h3 x))
  · intro x y f
    have hx1 : (F.obj x).1 = (G.obj x).1 := catFunctor_obj_eq h1 x
    have hy1 : (F.obj y).1 = (G.obj y).1 := catFunctor_obj_eq h1 y
    have hx2 : (F.obj x).2.1 = (G.obj x).2.1 := catFunctor_obj_eq h2 x
    have hy2 : (F.obj y).2.1 = (G.obj y).2.1 := catFunctor_obj_eq h2 y
    have hx3 : (F.obj x).2.2 = (G.obj x).2.2 := catFunctor_obj_eq h3 x
    have hy3 : (F.obj y).2.2 = (G.obj y).2.2 := catFunctor_obj_eq h3 y
    have hx23 : (F.obj x).2 = (G.obj x).2 := Prod.ext hx2 hx3
    have hy23 : (F.obj y).2 = (G.obj y).2 := Prod.ext hy2 hy3
    exact prod_heq (by erw [hx1, hy1]) (by erw [hx23, hy23])
      (catFunctor_map_heq h1 f)
      (prod_heq (by erw [hx2, hy2]) (by erw [hx3, hy3])
        (catFunctor_map_heq h2 f) (catFunctor_map_heq h3 f))

lemma kappa_comp_proj1 (M : MonoidalBiclosedCat) (A B : SmallCat) :
    CatFunctor.comp (kappa M A B) (cartProj1 A B) = proj1 M A B := rfl

lemma kappa_comp_proj2 (M : MonoidalBiclosedCat) (A B : SmallCat) :
    CatFunctor.comp (kappa M A B) (cartProj2 A B) = proj2 M A B := rfl

noncomputable def strongMonoidalIsoCart (M : MonoidalBiclosedCat)
    (hcomm : (M.tensor arrowCat arrowCat).comp
        ((embL M arrowCat arrowCat false).map arrowHom01)
        (embRMap M arrowCat arrowCat true arrowHom01) =
      (M.tensor arrowCat arrowCat).comp
        (embRMap M arrowCat arrowCat false arrowHom01)
        ((embL M arrowCat arrowCat true).map arrowHom01)) :
    StrongMonoidalIsoId M M_cart where
  unitIso := unitIsoTerminal M
  tensorIso := kappaIso M hcomm
  tensorIso_nat f g := by
    rw [kappaIso_toFun, kappaIso_toFun]
    exact kappa_nat M f g
  assoc_coh A B C := by
    rw [kappaIso_toFun, kappaIso_toFun, kappaIso_toFun, kappaIso_toFun]
    apply cartProd3_functor_ext
    · -- Projection to A
      change CatFunctor.comp (M.assoc A B C).toFun
          (CatFunctor.comp (kappa M A (M.tensor B C))
            (CatFunctor.comp (cartMap (CatFunctor.id A) (kappa M B C)) (cartProj1 A (cartProd B C)))) =
        CatFunctor.comp (M.tensorMap (kappa M A B) (CatFunctor.id C))
          (CatFunctor.comp (kappa M (cartProd A B) C)
            (CatFunctor.comp (cartAssoc A B C).toFun (cartProj1 A (cartProd B C))))
      have hR1 : CatFunctor.comp (cartAssoc A B C).toFun (cartProj1 A (cartProd B C)) =
          CatFunctor.comp (cartProj1 (cartProd A B) C) (cartProj1 A B) := rfl
      have hL1 : CatFunctor.comp (cartMap (CatFunctor.id A) (kappa M B C)) (cartProj1 A (cartProd B C)) =
          cartProj1 A (M.tensor B C) := rfl
      rw [hL1, hR1, kappa_comp_proj1,
        ← catFunctor_comp_assoc (kappa M (cartProd A B) C), kappa_comp_proj1,
        ← catFunctor_comp_assoc (M.tensorMap (kappa M A B) _), proj1_nat M (kappa M A B) (CatFunctor.id C),
        catFunctor_comp_assoc, kappa_comp_proj1]
      -- LHS: M.assoc A B C ≫ proj1 M A (M.tensor B C)
      -- RHS: proj1 M (M.tensor A B) C ≫ proj1 M A B
      dsimp [proj1]
      have hterm : toTerminal (M.tensor B C) =
          CatFunctor.comp (M.tensorMap (toTerminal B) (toTerminal C)) (lUnit1 M terminalCat).toFun :=
        toTerminal_unique _
      rw [hterm, ← catFunctor_id_comp (CatFunctor.id A), M.tensorMap_comp,
        ← catFunctor_comp_assoc (M.assoc A B C).toFun,
        ← catFunctor_comp_assoc (M.assoc A B C).toFun,
        ← M.assoc_nat (CatFunctor.id A) (toTerminal B) (toTerminal C),
        catFunctor_comp_assoc, catFunctor_comp_assoc,
        ← catFunctor_comp_assoc (M.assoc A terminalCat terminalCat).toFun,
        triangle1 M A terminalCat]
      rw [← catFunctor_comp_assoc (M.tensorMap (M.tensorMap (CatFunctor.id A) (toTerminal B)) (toTerminal C)),
        ← M.tensorMap_comp, catFunctor_comp_id, catFunctor_id_comp]
      rw [catFunctor_comp_assoc,
        ← rUnit1_nat M (CatFunctor.comp (M.tensorMap (CatFunctor.id A) (toTerminal B)) (rUnit1 M A).toFun),
        ← catFunctor_comp_assoc, ← M.tensorMap_comp, catFunctor_id_comp, catFunctor_comp_id]
    · -- Projection to B
      have hL1 : CatFunctor.comp (cartMap (CatFunctor.id A) (kappa M B C))
          (CatFunctor.comp (cartProj2 A (cartProd B C)) (cartProj1 B C)) =
          CatFunctor.comp (cartProj2 A (M.tensor B C)) (proj1 M B C) := rfl
      have hR1 : CatFunctor.comp (cartAssoc A B C).toFun
          (CatFunctor.comp (cartProj2 A (cartProd B C)) (cartProj1 B C)) =
          CatFunctor.comp (cartProj1 (cartProd A B) C) (cartProj2 A B) := rfl
      dsimp [M_cart]
      rw [catFunctor_comp_assoc (M.assoc A B C).toFun, catFunctor_comp_assoc (kappa M A _), hL1,
        ← catFunctor_comp_assoc (kappa M A _), kappa_comp_proj2]
      rw [catFunctor_comp_assoc (M.tensorMap (kappa M A B) _), catFunctor_comp_assoc (kappa M (cartProd A B) C), hR1,
        ← catFunctor_comp_assoc (kappa M (cartProd A B) C), kappa_comp_proj1,
        ← catFunctor_comp_assoc (M.tensorMap (kappa M A B) _), proj1_nat M (kappa M A B) (CatFunctor.id C),
        catFunctor_comp_assoc, kappa_comp_proj2]
      -- LHS: M.assoc A B C ≫ proj2 M A (M.tensor B C) ≫ proj1 M B C
      -- RHS: proj1 M (M.tensor A B) C ≫ proj2 M A B
      dsimp [proj1, proj2]
      simp only [catFunctor_comp_assoc]
      rw [← catFunctor_comp_assoc (M.assoc A B C).toFun, ← M.tensorMap_id B C,
        ← M.assoc_nat (toTerminal A) (CatFunctor.id B) (CatFunctor.id C),
        catFunctor_comp_assoc, ← catFunctor_comp_assoc (M.assoc terminalCat B C).toFun,
        lUnit1_tensor M B C,
        ← catFunctor_comp_assoc (M.tensorMap (lUnit1 M B).toFun _),
        ← M.tensorMap_comp, catFunctor_comp_id, catFunctor_id_comp,
        ← catFunctor_comp_assoc (M.tensorMap (M.tensorMap (toTerminal A) (CatFunctor.id B)) _),
        ← M.tensorMap_comp, catFunctor_id_comp]
      rw [← rUnit1_nat M (CatFunctor.comp (M.tensorMap (toTerminal A) (CatFunctor.id B)) (lUnit1 M B).toFun),
        ← catFunctor_comp_assoc, ← M.tensorMap_comp, catFunctor_id_comp, catFunctor_comp_id]
    · -- Projection to C
      have hL1 : CatFunctor.comp (cartMap (CatFunctor.id A) (kappa M B C))
          (CatFunctor.comp (cartProj2 A (cartProd B C)) (cartProj2 B C)) =
          CatFunctor.comp (cartProj2 A (M.tensor B C)) (proj2 M B C) := rfl
      have hR1 : CatFunctor.comp (cartAssoc A B C).toFun
          (CatFunctor.comp (cartProj2 A (cartProd B C)) (cartProj2 B C)) =
          cartProj2 (cartProd A B) C := rfl
      dsimp [M_cart]
      rw [catFunctor_comp_assoc (M.assoc A B C).toFun, catFunctor_comp_assoc (kappa M A _), hL1,
        ← catFunctor_comp_assoc (kappa M A _), kappa_comp_proj2]
      rw [catFunctor_comp_assoc (M.tensorMap (kappa M A B) _), catFunctor_comp_assoc (kappa M (cartProd A B) C), hR1,
        kappa_comp_proj2, proj2_nat M (kappa M A B) (CatFunctor.id C), catFunctor_comp_id]
      -- LHS: M.assoc A B C ≫ proj2 M A (M.tensor B C) ≫ proj2 M B C
      -- RHS: proj2 M (M.tensor A B) C
      dsimp [proj2]
      have hterm : toTerminal (M.tensor A B) =
          CatFunctor.comp (M.tensorMap (toTerminal A) (toTerminal B)) (rUnit1 M terminalCat).toFun :=
        toTerminal_unique _
      rw [hterm, ← catFunctor_id_comp (CatFunctor.id C), M.tensorMap_comp,
        catFunctor_comp_assoc, ← triangle1 M terminalCat C,
        ← catFunctor_comp_assoc (M.tensorMap (M.tensorMap (toTerminal A) (toTerminal B)) _),
        M.assoc_nat (toTerminal A) (toTerminal B) (CatFunctor.id C),
        catFunctor_comp_assoc, catFunctor_comp_assoc]
      congr 1
      rw [catFunctor_id_comp,
        ← lUnit1_nat M (CatFunctor.comp (M.tensorMap (toTerminal B) (CatFunctor.id C)) (lUnit1 M C).toFun),
        ← catFunctor_comp_assoc (M.tensorMap (toTerminal A) _),
        ← M.tensorMap_comp, catFunctor_comp_id, catFunctor_id_comp,
        ← catFunctor_comp_assoc (M.tensorMap (toTerminal A) _),
        ← M.tensorMap_comp, catFunctor_comp_id]
  leftUnitor_coh A := by
    rw [kappaIso_toFun]
    change CatFunctor.comp (M.tensorMap (unitIsoTerminal M).toFun (CatFunctor.id A))
        (CatFunctor.comp (kappa M terminalCat A) (cartProj2 terminalCat A)) =
      (M.leftUnitor A).toFun
    rw [kappa_comp_proj2]
    dsimp [proj2, lUnit1, catIsoTrans, tensorMapIso, catIsoSymm, catIsoRefl]
    rw [show toTerminal terminalCat = CatFunctor.id terminalCat from toTerminal_unique _,
      M.tensorMap_id, catFunctor_id_comp, ← catFunctor_comp_assoc, ← M.tensorMap_comp,
      (unitIsoTerminal M).left_inv, catFunctor_id_comp, M.tensorMap_id, catFunctor_id_comp]
  rightUnitor_coh A := by
    rw [kappaIso_toFun]
    change CatFunctor.comp (M.tensorMap (CatFunctor.id A) (unitIsoTerminal M).toFun)
        (CatFunctor.comp (kappa M A terminalCat) (cartProj1 A terminalCat)) =
      (M.rightUnitor A).toFun
    rw [kappa_comp_proj1]
    dsimp [proj1, rUnit1, catIsoTrans, tensorMapIso, catIsoSymm, catIsoRefl]
    rw [show toTerminal terminalCat = CatFunctor.id terminalCat from toTerminal_unique _,
      M.tensorMap_id, catFunctor_id_comp, ← catFunctor_comp_assoc, ← M.tensorMap_comp,
      (unitIsoTerminal M).left_inv, catFunctor_id_comp, M.tensorMap_id, catFunctor_id_comp]

/-! ### Case 2: Non-commutative `2 ⊗ 2` gives `StrongMonoidalIsoId M M_funny` -/

noncomputable def theta22InvMap (M : MonoidalBiclosedCat)
    {a₁ b₁ a₂ b₂ : Bool}
    (f' : (M.tensor arrowCat arrowCat).Hom (pt M arrowCat arrowCat a₁ b₁) (pt M arrowCat arrowCat a₂ b₂)) :
    (funnyProd arrowCat arrowCat).Hom (a₁, b₁) (a₂, b₂) :=
  match a₁, b₁, a₂, b₂, f' with
  | false, false, false, false, _ => (funnyProd arrowCat arrowCat).id (false, false)
  | false, true,  false, true,  _ => (funnyProd arrowCat arrowCat).id (false, true)
  | true,  false, true,  false, _ => (funnyProd arrowCat arrowCat).id (true, false)
  | true,  true,  true,  true,  _ => (funnyProd arrowCat arrowCat).id (true, true)
  | false, false, true,  false, _ => funnyLeftStep (A := arrowCat) (B := arrowCat) arrowHom01 false
  | false, true,  true,  true,  _ => funnyLeftStep (A := arrowCat) (B := arrowCat) arrowHom01 true
  | false, false, false, true,  _ => funnyRightStep (A := arrowCat) (B := arrowCat) false arrowHom01
  | true,  false, true,  true,  _ => funnyRightStep (A := arrowCat) (B := arrowCat) true arrowHom01
  | false, false, true,  true,  f =>
      open Classical in
      if f = (M.tensor arrowCat arrowCat).comp
          ((embL M arrowCat arrowCat false).map arrowHom01)
          (embRMap M arrowCat arrowCat true arrowHom01)
      then (funnyProd arrowCat arrowCat).comp
             (funnyLeftStep (A := arrowCat) (B := arrowCat) arrowHom01 false)
             (funnyRightStep (A := arrowCat) (B := arrowCat) true arrowHom01)
      else (funnyProd arrowCat arrowCat).comp
             (funnyRightStep (A := arrowCat) (B := arrowCat) false arrowHom01)
             (funnyLeftStep (A := arrowCat) (B := arrowCat) arrowHom01 true)
  | true,  b₁, false, b₂, f =>
      False.elim (by
        have h := (rightSlice M).hom_mono f
        exact Bool.noConfusion (h.1 rfl))
  | a₁, true, a₂, false, f =>
      False.elim (by
        have h := (rightSlice M).hom_mono f
        exact Bool.noConfusion (h.2 rfl))

lemma theta22InvMap_id (M : MonoidalBiclosedCat) (a b : Bool) :
    theta22InvMap M ((M.tensor arrowCat arrowCat).id (pt M arrowCat arrowCat a b)) =
      (funnyProd arrowCat arrowCat).id (a, b) := by
  cases a <;> cases b <;> rfl

lemma theta22InvMap_comp (M : MonoidalBiclosedCat)
    (hncomm : (M.tensor arrowCat arrowCat).comp
        ((embL M arrowCat arrowCat false).map arrowHom01)
        (embRMap M arrowCat arrowCat true arrowHom01) ≠
      (M.tensor arrowCat arrowCat).comp
        (embRMap M arrowCat arrowCat false arrowHom01)
        ((embL M arrowCat arrowCat true).map arrowHom01))
    {a₁ b₁ a₂ b₂ a₃ b₃ : Bool}
    (f : (M.tensor arrowCat arrowCat).Hom (pt M arrowCat arrowCat a₁ b₁) (pt M arrowCat arrowCat a₂ b₂))
    (g : (M.tensor arrowCat arrowCat).Hom (pt M arrowCat arrowCat a₂ b₂) (pt M arrowCat arrowCat a₃ b₃)) :
    theta22InvMap M ((M.tensor arrowCat arrowCat).comp f g) =
      (funnyProd arrowCat arrowCat).comp (theta22InvMap M f) (theta22InvMap M g) := by
  cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> cases a₃ <;> cases b₃
  all_goals first
    | exact False.elim (Bool.noConfusion (((rightSlice M).hom_mono f).1 rfl))
    | exact False.elim (Bool.noConfusion (((rightSlice M).hom_mono f).2 rfl))
    | exact False.elim (Bool.noConfusion (((rightSlice M).hom_mono g).1 rfl))
    | exact False.elim (Bool.noConfusion (((rightSlice M).hom_mono g).2 rfl))
    | (rw [tensor22_endo M _ _ f, (M.tensor arrowCat arrowCat).id_comp]; erw [theta22InvMap_id, (funnyProd arrowCat arrowCat).id_comp]; try (rw [tensor22_endo M _ _ g]; erw [theta22InvMap_id]))
    | (rw [tensor22_endo M _ _ g, (M.tensor arrowCat arrowCat).comp_id]; erw [theta22InvMap_id, (funnyProd arrowCat arrowCat).comp_id])
    | (dsimp [theta22InvMap]; rw [tensor22_horiz M false f, tensor22_vert M true g]; erw [if_pos rfl])
    | (dsimp [theta22InvMap]; rw [tensor22_vert M false f, tensor22_horiz M true g]; erw [if_neg hncomm.symm])

noncomputable def theta22Inv (M : MonoidalBiclosedCat)
    (hncomm : (M.tensor arrowCat arrowCat).comp
        ((embL M arrowCat arrowCat false).map arrowHom01)
        (embRMap M arrowCat arrowCat true arrowHom01) ≠
      (M.tensor arrowCat arrowCat).comp
        (embRMap M arrowCat arrowCat false arrowHom01)
        ((embL M arrowCat arrowCat true).map arrowHom01)) :
    CatFunctor (M.tensor arrowCat arrowCat) (funnyProd arrowCat arrowCat) where
  obj x := ((proj1 M arrowCat arrowCat).obj x, (proj2 M arrowCat arrowCat).obj x)
  map {x y} f := theta22InvMap M (homCast (tensor22_obj_eq_pt M x) (tensor22_obj_eq_pt M y) f)
  map_id x := by
    rw [homCast_id]
    exact theta22InvMap_id M _ _
  map_comp {x y z} f g := by
    rw [homCast_comp (tensor22_obj_eq_pt M x) (tensor22_obj_eq_pt M y) (tensor22_obj_eq_pt M z)]
    exact theta22InvMap_comp M hncomm _ _

lemma theta22_iso (M : MonoidalBiclosedCat)
    (hncomm : (M.tensor arrowCat arrowCat).comp
        ((embL M arrowCat arrowCat false).map arrowHom01)
        (embRMap M arrowCat arrowCat true arrowHom01) ≠
      (M.tensor arrowCat arrowCat).comp
        (embRMap M arrowCat arrowCat false arrowHom01)
        ((embL M arrowCat arrowCat true).map arrowHom01)) :
    ∃ e : CatIso (funnyProd arrowCat arrowCat) (M.tensor arrowCat arrowCat),
      e.toFun = theta M arrowCat arrowCat := by
  refine ⟨{
    toFun := theta M arrowCat arrowCat
    invFun := theta22Inv M hncomm
    left_inv := by
      apply funnyFunctor_ext
      · funext ⟨a, b⟩
        exact Prod.ext (proj1_pt M arrowCat arrowCat a b) (proj2_pt M arrowCat arrowCat a b)
      · intro a₁ a₂ f b
        change HEq (theta22InvMap M
            (homCast (tensor22_obj_eq_pt M _) (tensor22_obj_eq_pt M _)
              ((theta M arrowCat arrowCat).map (funnyLeftStep f b))))
          (funnyLeftStep f b)
        have h1 : HEq (theta22InvMap M
            (homCast (tensor22_obj_eq_pt M _) (tensor22_obj_eq_pt M _)
              ((theta M arrowCat arrowCat).map (funnyLeftStep f b))))
            (theta22InvMap M
              (homCast rfl rfl ((embL M arrowCat arrowCat b).map f))) := by
          have hp1 : (proj1 M arrowCat arrowCat).obj (pt M arrowCat arrowCat a₁ b) = a₁ :=
            proj1_pt M arrowCat arrowCat a₁ b
          have hp2 : (proj2 M arrowCat arrowCat).obj (pt M arrowCat arrowCat a₁ b) = b :=
            proj2_pt M arrowCat arrowCat a₁ b
          have hq1 : (proj1 M arrowCat arrowCat).obj (pt M arrowCat arrowCat a₂ b) = a₂ :=
            proj1_pt M arrowCat arrowCat a₂ b
          have hq2 : (proj2 M arrowCat arrowCat).obj (pt M arrowCat arrowCat a₂ b) = b :=
            proj2_pt M arrowCat arrowCat a₂ b
          have hgen : ∀ {x₁ y₁ x₂ y₂ : Bool} (hx1 : x₁ = a₁) (hy1 : y₁ = b)
              (hx2 : x₂ = a₂) (hy2 : y₂ = b)
              (u : (M.tensor arrowCat arrowCat).Hom (pt M arrowCat arrowCat x₁ y₁) (pt M arrowCat arrowCat x₂ y₂))
              (v : (M.tensor arrowCat arrowCat).Hom (pt M arrowCat arrowCat a₁ b) (pt M arrowCat arrowCat a₂ b)),
              HEq u v → HEq (theta22InvMap M u) (theta22InvMap M v) := by
            intro x₁ y₁ x₂ y₂ hx1 hy1 hx2 hy2 u v huv
            subst hx1; subst hy1; subst hx2; subst hy2
            rw [eq_of_heq huv]
          apply hgen hp1 hp2 hq1 hq2
          exact (homCast_heq _ _ _).trans (heq_of_eq (theta_left M arrowCat arrowCat f b))
        refine h1.trans (heq_of_eq ?_)
        dsimp [homCast]
        cases a₁ <;> cases a₂ <;> cases b
        all_goals first
          | exact False.elim (arrowHom_false_of_true_false f)
          | (have hf : f = arrowCat.id _ := arrowHom_subsingleton _ _; rw [hf]; erw [(embL _ _ _ _).map_id, theta22InvMap_id]; exact (Quot.sound (FunnyRel.id_left _ _)).symm)
          | (have hf : f = arrowHom01 := arrowHom_subsingleton _ _; rw [hf]; dsimp [theta22InvMap])
      · intro a b₁ b₂ g
        change HEq (theta22InvMap M
            (homCast (tensor22_obj_eq_pt M _) (tensor22_obj_eq_pt M _)
              ((theta M arrowCat arrowCat).map (funnyRightStep a g))))
          (funnyRightStep a g)
        have h1 : HEq (theta22InvMap M
            (homCast (tensor22_obj_eq_pt M _) (tensor22_obj_eq_pt M _)
              ((theta M arrowCat arrowCat).map (funnyRightStep a g))))
            (theta22InvMap M (embRMap M arrowCat arrowCat a g)) := by
          have hp1 : (proj1 M arrowCat arrowCat).obj (pt M arrowCat arrowCat a b₁) = a :=
            proj1_pt M arrowCat arrowCat a b₁
          have hp2 : (proj2 M arrowCat arrowCat).obj (pt M arrowCat arrowCat a b₁) = b₁ :=
            proj2_pt M arrowCat arrowCat a b₁
          have hq1 : (proj1 M arrowCat arrowCat).obj (pt M arrowCat arrowCat a b₂) = a :=
            proj1_pt M arrowCat arrowCat a b₂
          have hq2 : (proj2 M arrowCat arrowCat).obj (pt M arrowCat arrowCat a b₂) = b₂ :=
            proj2_pt M arrowCat arrowCat a b₂
          have hgen : ∀ {x₁ y₁ x₂ y₂ : Bool} (hx1 : x₁ = a) (hy1 : y₁ = b₁)
              (hx2 : x₂ = a) (hy2 : y₂ = b₂)
              (u : (M.tensor arrowCat arrowCat).Hom (pt M arrowCat arrowCat x₁ y₁) (pt M arrowCat arrowCat x₂ y₂))
              (v : (M.tensor arrowCat arrowCat).Hom (pt M arrowCat arrowCat a b₁) (pt M arrowCat arrowCat a b₂)),
              HEq u v → HEq (theta22InvMap M u) (theta22InvMap M v) := by
            intro x₁ y₁ x₂ y₂ hx1 hy1 hx2 hy2 u v huv
            subst hx1; subst hy1; subst hx2; subst hy2
            rw [eq_of_heq huv]
          apply hgen hp1 hp2 hq1 hq2
          exact (homCast_heq _ _ _).trans (heq_of_eq (theta_right M arrowCat arrowCat a g))
        refine h1.trans (heq_of_eq ?_)
        cases a <;> cases b₁ <;> cases b₂
        all_goals first
          | exact False.elim (arrowHom_false_of_true_false g)
          | (have hg : g = arrowCat.id _ := arrowHom_subsingleton _ _; rw [hg]; erw [embRMap_id, theta22InvMap_id]; exact (Quot.sound (FunnyRel.id_right _ _)).symm)
          | (have hg : g = arrowHom01 := arrowHom_subsingleton _ _; rw [hg]; dsimp [theta22InvMap])
    right_inv := by
      apply CatFunctor.ext
      · funext x
        exact (tensor22_obj_eq_pt M x).symm
      · intro x y f
        have hx := tensor22_obj_eq_pt M x
        have hy := tensor22_obj_eq_pt M y
        let a₁ : Bool := (proj1 M arrowCat arrowCat).obj x
        let b₁ : Bool := (proj2 M arrowCat arrowCat).obj x
        let a₂ : Bool := (proj1 M arrowCat arrowCat).obj y
        let b₂ : Bool := (proj2 M arrowCat arrowCat).obj y
        let f' : (M.tensor arrowCat arrowCat).Hom (pt M arrowCat arrowCat a₁ b₁) (pt M arrowCat arrowCat a₂ b₂) :=
          homCast hx hy f
        have hf' : HEq f' f := homCast_heq hx hy f
        have hgen : ∀ (u₁ v₁ u₂ v₂ : Bool)
            (g : (M.tensor arrowCat arrowCat).Hom (pt M arrowCat arrowCat u₁ v₁) (pt M arrowCat arrowCat u₂ v₂)),
            (theta M arrowCat arrowCat).map (theta22InvMap M g) = g := by
          intro u₁ v₁ u₂ v₂ g
          cases u₁ <;> cases v₁ <;> cases u₂ <;> cases v₂
          all_goals first
            | exact False.elim (Bool.noConfusion (((rightSlice M).hom_mono g).1 rfl))
            | exact False.elim (Bool.noConfusion (((rightSlice M).hom_mono g).2 rfl))
            | (dsimp [theta22InvMap]; erw [(theta M arrowCat arrowCat).map_id]; exact (tensor22_endo M _ _ g).symm)
            | (dsimp [theta22InvMap]; erw [theta_left M arrowCat arrowCat]; exact (tensor22_horiz M _ g).symm)
            | (dsimp [theta22InvMap]; erw [theta_right M arrowCat arrowCat]; exact (tensor22_vert M _ g).symm)
            | (dsimp [theta22InvMap]
               rcases tensor22_diag M g with h | h
               · erw [if_pos h, (theta M arrowCat arrowCat).map_comp,
                   theta_left M arrowCat arrowCat, theta_right M arrowCat arrowCat, h]; rfl
               · erw [if_neg (by rw [h]; exact hncomm.symm), (theta M arrowCat arrowCat).map_comp,
                   theta_right M arrowCat arrowCat, theta_left M arrowCat arrowCat, h]; rfl)
        have hgoal : (theta M arrowCat arrowCat).map (theta22InvMap M f') = f' :=
          hgen a₁ b₁ a₂ b₂ f'
        exact (heq_of_eq hgoal).trans hf'
  }, rfl⟩

lemma theta_iso_all (M : MonoidalBiclosedCat)
    (hncomm : (M.tensor arrowCat arrowCat).comp
        ((embL M arrowCat arrowCat false).map arrowHom01)
        (embRMap M arrowCat arrowCat true arrowHom01) ≠
      (M.tensor arrowCat arrowCat).comp
        (embRMap M arrowCat arrowCat false arrowHom01)
        ((embL M arrowCat arrowCat true).map arrowHom01)) :
    ∀ A B : SmallCat, ∃ e : CatIso (funnyProd A B) (M.tensor A B), e.toFun = theta M A B := by
  have hB2 : ∀ A : SmallCat,
      ∃ e : CatIso (funnyProd A arrowCat) (M.tensor A arrowCat), e.toFun = theta M A arrowCat := by
    let η : LeftAdjointNat (LeftAdjointEndo.ofRightTensor M_funny arrowCat)
        (LeftAdjointEndo.ofRightTensor M arrowCat) :=
      { app := fun A => theta M A arrowCat
        nat := fun f => theta_nat M f (CatFunctor.id arrowCat) }
    exact natIso_of_terminal_arrow η (theta_terminal_left M arrowCat) (theta22_iso M hncomm)
  intro A
  let η : LeftAdjointNat (LeftAdjointEndo.ofLeftTensor M_funny A)
      (LeftAdjointEndo.ofLeftTensor M A) :=
    { app := fun B => theta M A B
      nat := fun g => theta_nat M (CatFunctor.id A) g }
  exact natIso_of_terminal_arrow η (theta_terminal_right M A) (hB2 A)

noncomputable def thetaIso (M : MonoidalBiclosedCat)
    (hncomm : (M.tensor arrowCat arrowCat).comp
        ((embL M arrowCat arrowCat false).map arrowHom01)
        (embRMap M arrowCat arrowCat true arrowHom01) ≠
      (M.tensor arrowCat arrowCat).comp
        (embRMap M arrowCat arrowCat false arrowHom01)
        ((embL M arrowCat arrowCat true).map arrowHom01))
    (A B : SmallCat) : CatIso (funnyProd A B) (M.tensor A B) :=
  Classical.choose (theta_iso_all M hncomm A B)

lemma thetaIso_toFun (M : MonoidalBiclosedCat)
    (hncomm : (M.tensor arrowCat arrowCat).comp
        ((embL M arrowCat arrowCat false).map arrowHom01)
        (embRMap M arrowCat arrowCat true arrowHom01) ≠
      (M.tensor arrowCat arrowCat).comp
        (embRMap M arrowCat arrowCat false arrowHom01)
        ((embL M arrowCat arrowCat true).map arrowHom01))
    (A B : SmallCat) : (thetaIso M hncomm A B).toFun = theta M A B :=
  Classical.choose_spec (theta_iso_all M hncomm A B)

lemma embL_embL_assoc (M : MonoidalBiclosedCat) (A B C : SmallCat) (b : B.Obj) (c : C.Obj) :
    CatFunctor.comp (embL M A B b) (CatFunctor.comp (embL M (M.tensor A B) C c) (M.assoc A B C).toFun) =
    embL M A (M.tensor B C) (pt M B C b c) := by
  dsimp [embL]
  simp only [catFunctor_comp_assoc]
  have hr : CatFunctor.comp (M.tensorMap (CatFunctor.id A) (constObj B b))
        (CatFunctor.comp (rUnit1 M (M.tensor A B)).invFun
          (M.tensorMap (CatFunctor.id (M.tensor A B)) (constObj C c))) =
      CatFunctor.comp (rUnit1 M (M.tensor A terminalCat)).invFun
        (M.tensorMap (M.tensorMap (CatFunctor.id A) (constObj B b)) (constObj C c)) := by
    rw [← catFunctor_comp_assoc (M.tensorMap (CatFunctor.id A) (constObj B b)),
      rUnit1_inv_nat M (M.tensorMap (CatFunctor.id A) (constObj B b)),
      catFunctor_comp_assoc, ← M.tensorMap_comp, catFunctor_comp_id, catFunctor_id_comp]
  rw [← catFunctor_comp_assoc (M.tensorMap (CatFunctor.id A) (constObj B b)),
    ← catFunctor_comp_assoc (CatFunctor.comp (M.tensorMap (CatFunctor.id A) (constObj B b)) _),
    catFunctor_comp_assoc (M.tensorMap (CatFunctor.id A) (constObj B b)), hr,
    catFunctor_comp_assoc (rUnit1 M (M.tensor A terminalCat)).invFun,
    M.assoc_nat (CatFunctor.id A) (constObj B b) (constObj C c)]
  have hmid : CatFunctor.comp (rUnit1 M A).invFun
      (CatFunctor.comp (rUnit1 M (M.tensor A terminalCat)).invFun
        (M.assoc A terminalCat terminalCat).toFun) =
      CatFunctor.comp (rUnit1 M A).invFun
        (M.tensorMap (CatFunctor.id A) (rUnit1 M terminalCat).invFun) := by
    apply catIso_cancel_right (tensorMapIso M (catIsoRefl A) (rUnit1 M terminalCat))
    dsimp [tensorMapIso, catIsoRefl]
    rw [catFunctor_comp_assoc, catFunctor_comp_assoc, rUnit1_tensor M A terminalCat,
      (rUnit1 M (M.tensor A terminalCat)).right_inv, catFunctor_comp_id,
      catFunctor_comp_assoc, ← M.tensorMap_comp, catFunctor_id_comp,
      (rUnit1 M terminalCat).right_inv, M.tensorMap_id, catFunctor_comp_id]
  rw [← catFunctor_comp_assoc (rUnit1 M (M.tensor A terminalCat)).invFun,
    ← catFunctor_comp_assoc (rUnit1 M A).invFun, hmid,
    catFunctor_comp_assoc (rUnit1 M A).invFun, ← M.tensorMap_comp, catFunctor_id_comp]
  congr 2
  apply CatFunctor.ext
  · funext ⟨⟩
    dsimp [CatFunctor.comp, constObj, pt, embL]
    rw [← lUnit1_inv_eq_rUnit1_inv_terminal M]
    have h1 := catFunctor_obj_eq (rUnit1_inv_nat M (constObj B b)) PUnit.unit
    -- Actually `constObj (M.tensor B C) (pt M B C b c)` sends `()` to `pt M B C b c`!
    dsimp [CatFunctor.comp, constObj] at h1
    rw [lUnit1_inv_eq_rUnit1_inv_terminal M]
    have h2 : (M.tensorMap (constObj B b) (constObj C c)).obj ((rUnit1 M terminalCat).invFun.obj PUnit.unit) =
        (M.tensorMap (CatFunctor.id B) (constObj C c)).obj ((rUnit1 M B).invFun.obj b) := by
      have hn : CatFunctor.comp (constObj B b) (CatFunctor.comp (rUnit1 M B).invFun
          (M.tensorMap (CatFunctor.id B) (constObj C c))) =
          CatFunctor.comp (rUnit1 M terminalCat).invFun (M.tensorMap (constObj B b) (constObj C c)) := by
        rw [← catFunctor_comp_assoc (constObj B b), rUnit1_inv_nat M (constObj B b),
          catFunctor_comp_assoc, ← M.tensorMap_comp, catFunctor_comp_id, catFunctor_id_comp]
      exact (catFunctor_obj_eq hn PUnit.unit).symm
    exact h2
  · intro ⟨⟩ ⟨⟩ ⟨⟩
    have h1 : ∀ {x y : (M.tensor B C).Obj} (h : x = y), HEq ((M.tensor B C).id x) ((M.tensor B C).id y) :=
      fun h => by cases h; exact HEq.rfl
    have h2 : ((CatFunctor.comp (rUnit1 M terminalCat).invFun
        (M.tensorMap (constObj B b) (constObj C c))).map (terminalCat.id PUnit.unit)) =
        (M.tensor B C).id _ :=
      (CatFunctor.comp (rUnit1 M terminalCat).invFun (M.tensorMap (constObj B b) (constObj C c))).map_id PUnit.unit
    erw [h2]
    apply h1
    have hn : CatFunctor.comp (constObj B b) (CatFunctor.comp (rUnit1 M B).invFun
        (M.tensorMap (CatFunctor.id B) (constObj C c))) =
        CatFunctor.comp (rUnit1 M terminalCat).invFun (M.tensorMap (constObj B b) (constObj C c)) := by
      rw [← catFunctor_comp_assoc (constObj B b), rUnit1_inv_nat M (constObj B b),
        catFunctor_comp_assoc, ← M.tensorMap_comp, catFunctor_comp_id, catFunctor_id_comp]
    exact (catFunctor_obj_eq hn PUnit.unit).symm

lemma embR_embL_assoc (M : MonoidalBiclosedCat) (A B C : SmallCat) (a : A.Obj) (c : C.Obj) :
    CatFunctor.comp (embR M A B a) (CatFunctor.comp (embL M (M.tensor A B) C c) (M.assoc A B C).toFun) =
    CatFunctor.comp (embL M B C c) (embR M A (M.tensor B C) a) := by
  dsimp [embL, embR]
  simp only [catFunctor_comp_assoc]
  have h1 : CatFunctor.comp (M.tensorMap (constObj A a) (CatFunctor.id B))
        (CatFunctor.comp (rUnit1 M (M.tensor A B)).invFun
          (M.tensorMap (CatFunctor.id (M.tensor A B)) (constObj C c))) =
      CatFunctor.comp (rUnit1 M (M.tensor terminalCat B)).invFun
        (M.tensorMap (M.tensorMap (constObj A a) (CatFunctor.id B)) (constObj C c)) := by
    rw [← catFunctor_comp_assoc (M.tensorMap (constObj A a) _),
      rUnit1_inv_nat M (M.tensorMap (constObj A a) (CatFunctor.id B)),
      catFunctor_comp_assoc, ← M.tensorMap_comp, catFunctor_comp_id, catFunctor_id_comp]
  rw [← catFunctor_comp_assoc (M.tensorMap (constObj A a) _),
    ← catFunctor_comp_assoc (CatFunctor.comp (M.tensorMap (constObj A a) _) _),
    catFunctor_comp_assoc (M.tensorMap (constObj A a) _), h1,
    catFunctor_comp_assoc (rUnit1 M (M.tensor terminalCat B)).invFun,
    M.assoc_nat (constObj A a) (CatFunctor.id B) (constObj C c)]
  have h2 : CatFunctor.comp (M.tensorMap (CatFunctor.id B) (constObj C c))
        (CatFunctor.comp (lUnit1 M (M.tensor B C)).invFun
          (M.tensorMap (constObj A a) (CatFunctor.id (M.tensor B C)))) =
      CatFunctor.comp (lUnit1 M (M.tensor B terminalCat)).invFun
        (M.tensorMap (constObj A a) (M.tensorMap (CatFunctor.id B) (constObj C c))) := by
    rw [← catFunctor_comp_assoc (M.tensorMap (CatFunctor.id B) _),
      lUnit1_inv_nat M (M.tensorMap (CatFunctor.id B) (constObj C c)),
      catFunctor_comp_assoc, ← M.tensorMap_comp, catFunctor_id_comp, catFunctor_comp_id]
  rw [h2]
  rw [← catFunctor_comp_assoc (rUnit1 M (M.tensor terminalCat B)).invFun,
    ← catFunctor_comp_assoc (lUnit1 M B).invFun,
    ← catFunctor_comp_assoc (rUnit1 M B).invFun]
  congr 1
  -- Need: (lUnit1 B).inv ≫ (rUnit1 (1⊗B)).inv ≫ assoc 1 B 1 = (rUnit1 B).inv ≫ (lUnit1 (B⊗1)).inv
  apply catIso_cancel_right (lUnit1 M (M.tensor B terminalCat))
  apply catIso_cancel_right (rUnit1 M B)
  simp only [catFunctor_comp_assoc]
  rw [← catFunctor_comp_assoc (lUnit1 M (M.tensor B terminalCat)).invFun,
    (lUnit1 M (M.tensor B terminalCat)).right_inv, catFunctor_id_comp, (rUnit1 M B).right_inv]
  rw [← catFunctor_comp_assoc (M.assoc terminalCat B terminalCat).toFun,
    lUnit1_tensor M B terminalCat, rUnit1_nat M (lUnit1 M B).toFun,
    ← catFunctor_comp_assoc (rUnit1 M (M.tensor terminalCat B)).invFun,
    (rUnit1 M (M.tensor terminalCat B)).right_inv, catFunctor_id_comp, (lUnit1 M B).right_inv]

lemma embR_embR_assoc (M : MonoidalBiclosedCat) (A B C : SmallCat) (a : A.Obj) (b : B.Obj) :
    CatFunctor.comp (embR M (M.tensor A B) C (pt M A B a b)) (M.assoc A B C).toFun =
    CatFunctor.comp (embR M B C b) (embR M A (M.tensor B C) a) := by
  dsimp [embR]
  simp only [catFunctor_comp_assoc]
  have h1 : CatFunctor.comp (M.tensorMap (constObj B b) (CatFunctor.id C))
        (CatFunctor.comp (lUnit1 M (M.tensor B C)).invFun
          (M.tensorMap (constObj A a) (CatFunctor.id (M.tensor B C)))) =
      CatFunctor.comp (lUnit1 M (M.tensor terminalCat C)).invFun
        (M.tensorMap (constObj A a) (M.tensorMap (constObj B b) (CatFunctor.id C))) := by
    rw [← catFunctor_comp_assoc (M.tensorMap (constObj B b) _),
      lUnit1_inv_nat M (M.tensorMap (constObj B b) (CatFunctor.id C)),
      catFunctor_comp_assoc, ← M.tensorMap_comp, catFunctor_id_comp, catFunctor_comp_id]
  rw [h1]
  have hpt : constObj (M.tensor A B) (pt M A B a b) =
      CatFunctor.comp (lUnit1 M terminalCat).invFun (M.tensorMap (constObj A a) (constObj B b)) := by
    apply CatFunctor.ext
    · funext ⟨⟩
      dsimp [CatFunctor.comp, constObj, pt, embL]
      rw [lUnit1_inv_eq_rUnit1_inv_terminal M]
      have hn : CatFunctor.comp (constObj A a) (CatFunctor.comp (rUnit1 M A).invFun
          (M.tensorMap (CatFunctor.id A) (constObj B b))) =
          CatFunctor.comp (rUnit1 M terminalCat).invFun (M.tensorMap (constObj A a) (constObj B b)) := by
        rw [← catFunctor_comp_assoc (constObj A a), rUnit1_inv_nat M (constObj A a),
          catFunctor_comp_assoc, ← M.tensorMap_comp, catFunctor_comp_id, catFunctor_id_comp]
      exact catFunctor_obj_eq hn PUnit.unit
    · intro ⟨⟩ ⟨⟩ ⟨⟩
      have h2 := (CatFunctor.comp (lUnit1 M terminalCat).invFun
        (M.tensorMap (constObj A a) (constObj B b))).map_id PUnit.unit
      erw [h2]
      have h3 : ∀ {x y : (M.tensor A B).Obj} (h : x = y), HEq ((M.tensor A B).id x) ((M.tensor A B).id y) :=
        fun h => by cases h; exact HEq.rfl
      apply h3
      dsimp [CatFunctor.comp, constObj, pt, embL]
      rw [lUnit1_inv_eq_rUnit1_inv_terminal M]
      have hn : CatFunctor.comp (constObj A a) (CatFunctor.comp (rUnit1 M A).invFun
          (M.tensorMap (CatFunctor.id A) (constObj B b))) =
          CatFunctor.comp (rUnit1 M terminalCat).invFun (M.tensorMap (constObj A a) (constObj B b)) := by
        rw [← catFunctor_comp_assoc (constObj A a), rUnit1_inv_nat M (constObj A a),
          catFunctor_comp_assoc, ← M.tensorMap_comp, catFunctor_comp_id, catFunctor_id_comp]
      exact catFunctor_obj_eq hn PUnit.unit
  rw [hpt, ← catFunctor_id_comp (CatFunctor.id C), M.tensorMap_comp,
    catFunctor_comp_assoc (M.tensorMap (lUnit1 M terminalCat).invFun _),
    M.assoc_nat (constObj A a) (constObj B b) (CatFunctor.id C),
    ← catFunctor_comp_assoc (M.tensorMap (lUnit1 M terminalCat).invFun _),
    ← catFunctor_comp_assoc (lUnit1 M C).invFun,
    ← catFunctor_comp_assoc (lUnit1 M C).invFun, catFunctor_id_comp,
    ← catFunctor_comp_assoc (lUnit1 M C).invFun]
  congr 1
  apply catIso_cancel_right (lUnit1 M (M.tensor terminalCat C))
  apply catIso_cancel_right (lUnit1 M C)
  simp only [catFunctor_comp_assoc]
  rw [← catFunctor_comp_assoc (lUnit1 M (M.tensor terminalCat C)).invFun,
    (lUnit1 M (M.tensor terminalCat C)).right_inv, catFunctor_id_comp, (lUnit1 M C).right_inv]
  rw [← catFunctor_comp_assoc (M.assoc terminalCat terminalCat C).toFun,
    lUnit1_tensor M terminalCat C,
    ← catFunctor_comp_assoc (M.tensorMap (lUnit1 M terminalCat).invFun _),
    ← M.tensorMap_comp, (lUnit1 M terminalCat).right_inv, catFunctor_id_comp,
    M.tensorMap_id, catFunctor_id_comp, (lUnit1 M C).right_inv]

noncomputable def strongMonoidalIsoFunnyInv (M : MonoidalBiclosedCat)
    (hncomm : (M.tensor arrowCat arrowCat).comp
        ((embL M arrowCat arrowCat false).map arrowHom01)
        (embRMap M arrowCat arrowCat true arrowHom01) ≠
      (M.tensor arrowCat arrowCat).comp
        (embRMap M arrowCat arrowCat false arrowHom01)
        ((embL M arrowCat arrowCat true).map arrowHom01)) :
    StrongMonoidalIsoId M_funny M where
  unitIso := catIsoSymm (unitIsoTerminal M)
  tensorIso := thetaIso M hncomm
  tensorIso_nat f g := by
    rw [thetaIso_toFun, thetaIso_toFun]
    exact theta_nat M f g
  assoc_coh A B C := by
    rw [thetaIso_toFun, thetaIso_toFun, thetaIso_toFun, thetaIso_toFun]
    apply funnyFunctor3_ext
    · funext ⟨⟨a, b⟩, c⟩
      dsimp [M_funny, funnyAssoc, funnyAssocTo, funnyAssocToL, funnyLift, funnyMap, theta, CatFunctor.comp]
      have h1 := catFunctor_obj_eq (embL_nat M (CatFunctor.id A) (theta M B C) (b, c)) a
      dsimp [CatFunctor.comp, theta, funnyLift] at h1
      have h2 := catFunctor_obj_eq (embL_embL_assoc M A B C b c) a
      dsimp [CatFunctor.comp] at h2
      exact (h1.trans h2.symm)
    · intro a₁ a₂ f b c
      dsimp [M_funny, funnyAssoc, CatFunctor.comp]
      erw [funnyAssocTo_left1, theta_left M A (funnyProd B C),
        funnyMap_left, theta_left M (M.tensor A B) C, theta_left M A B]
      have hL : HEq ((M.tensorMap (CatFunctor.id A) (theta M B C)).map
          ((embL M A (funnyProd B C) (b, c)).map f))
          ((embL M A (M.tensor B C) (pt M B C b c)).map f) :=
        catFunctor_map_heq (embL_nat M (CatFunctor.id A) (theta M B C) (b, c)) f
      have hR := catFunctor_map_heq (embL_embL_assoc M A B C b c) f
      exact hL.trans hR.symm
    · intro a b₁ b₂ g c
      dsimp [M_funny, funnyAssoc, CatFunctor.comp]
      erw [funnyAssocTo_left2, theta_right M A (funnyProd B C),
        funnyMap_left, theta_left M (M.tensor A B) C, theta_right M A B]
      have hnat := embR_nat M (CatFunctor.id A) (theta M B C) a
      have hm := catFunctor_map_heq hnat (funnyLeftStep g c)
      have hl := theta_left M B C g c
      have h2 := embRMap_heq M A (funnyProd B C) a (funnyLeftStep g c)
      have h4 : HEq ((M.tensorMap (CatFunctor.id A) (theta M B C)).map
          (embRMap M A (funnyProd B C) a (funnyLeftStep g c)))
          ((M.tensorMap (CatFunctor.id A) (theta M B C)).map
            ((embR M A (funnyProd B C) a).map (funnyLeftStep g c))) :=
        map_heq_of_heq (M.tensorMap (CatFunctor.id A) (theta M B C))
          (embR_obj_eq_pt M A (funnyProd B C) a (b₁, c)).symm
          (embR_obj_eq_pt M A (funnyProd B C) a (b₂, c)).symm h2
      have h5 : HEq ((embR M A (M.tensor B C) a).map ((theta M B C).map (funnyLeftStep g c)))
          ((embR M A (M.tensor B C) a).map ((embL M B C c).map g)) := by
        rw [hl]; exact HEq.rfl
      have hR := catFunctor_map_heq (embR_embL_assoc M A B C a c) g
      have h3 := embRMap_heq M A B a g
      have h6 : HEq ((CatFunctor.comp (embL M (M.tensor A B) C c) (M.assoc A B C).toFun).map
            (embRMap M A B a g))
          ((CatFunctor.comp (embL M (M.tensor A B) C c) (M.assoc A B C).toFun).map
            ((embR M A B a).map g)) :=
        map_heq_of_heq (CatFunctor.comp (embL M (M.tensor A B) C c) (M.assoc A B C).toFun)
          (embR_obj_eq_pt M A B a b₁).symm (embR_obj_eq_pt M A B a b₂).symm h3
      exact h4.trans (hm.trans (h5.trans (hR.symm.trans h6.symm)))
    · intro a b c₁ c₂ h
      dsimp [M_funny, funnyAssoc, CatFunctor.comp]
      erw [funnyAssocTo_right, theta_right M A (funnyProd B C),
        funnyMap_right, theta_right M (M.tensor A B) C]
      have hnat := embR_nat M (CatFunctor.id A) (theta M B C) a
      have hm := catFunctor_map_heq hnat (funnyRightStep b h)
      have hr := theta_right M B C b h
      have h2 := embRMap_heq M A (funnyProd B C) a (funnyRightStep b h)
      have h4 : HEq ((M.tensorMap (CatFunctor.id A) (theta M B C)).map
          (embRMap M A (funnyProd B C) a (funnyRightStep b h)))
          ((M.tensorMap (CatFunctor.id A) (theta M B C)).map
            ((embR M A (funnyProd B C) a).map (funnyRightStep b h))) :=
        map_heq_of_heq (M.tensorMap (CatFunctor.id A) (theta M B C))
          (embR_obj_eq_pt M A (funnyProd B C) a (b, c₁)).symm
          (embR_obj_eq_pt M A (funnyProd B C) a (b, c₂)).symm h2
      have h5 : HEq ((embR M A (M.tensor B C) a).map ((theta M B C).map (funnyRightStep b h)))
          ((embR M A (M.tensor B C) a).map (embRMap M B C b h)) := by
        rw [hr]; exact HEq.rfl
      have h5' := embRMap_heq M B C b h
      have h6 : HEq ((embR M A (M.tensor B C) a).map (embRMap M B C b h))
          ((embR M A (M.tensor B C) a).map ((embR M B C b).map h)) :=
        map_heq_of_heq (embR M A (M.tensor B C) a)
          (embR_obj_eq_pt M B C b c₁).symm (embR_obj_eq_pt M B C b c₂).symm h5'
      have hR := catFunctor_map_heq (embR_embR_assoc M A B C a b) h
      have h3 := embRMap_heq M (M.tensor A B) C (pt M A B a b) h
      have h7 : HEq ((M.assoc A B C).toFun.map (embRMap M (M.tensor A B) C (pt M A B a b) h))
          ((M.assoc A B C).toFun.map ((embR M (M.tensor A B) C (pt M A B a b)).map h)) :=
        map_heq_of_heq (M.assoc A B C).toFun
          (embR_obj_eq_pt M (M.tensor A B) C (pt M A B a b) c₁).symm
          (embR_obj_eq_pt M (M.tensor A B) C (pt M A B a b) c₂).symm h3
      exact h4.trans (hm.trans (h5.trans (h6.trans (hR.symm.trans h7.symm))))
  leftUnitor_coh A := by
    rw [thetaIso_toFun]
    dsimp [M_funny, catIsoSymm]
    have hnat := theta_nat M (unitIsoTerminal M).invFun (CatFunctor.id A)
    rw [← catFunctor_comp_assoc, hnat, catFunctor_comp_assoc]
    have hL : CatFunctor.comp (theta M terminalCat A)
        (CatFunctor.comp (M.tensorMap (unitIsoTerminal M).invFun (CatFunctor.id A)) (M.leftUnitor A).toFun) =
        (funnyLeftUnitor A).toFun := by
      rcases theta_terminal_left M A with ⟨e, he⟩
      -- Directly: theta_terminal_left says `theta M 1 A = (funnyLeftUnitor A).toFun ≫ (lUnit1 M A).invFun`!
      apply funnyFunctor_ext
      · funext ⟨⟨⟩, a⟩
        dsimp [CatFunctor.comp, funnyLeftUnitor, funnyLeftUnitorTo]
        have hobj := (embR_obj_eq_pt M terminalCat A PUnit.unit a).symm
        have hemb : embR M terminalCat A PUnit.unit = (lUnit1 M A).invFun := by
          dsimp [embR]
          rw [show constObj terminalCat PUnit.unit = CatFunctor.id terminalCat from toTerminal_unique _,
            M.tensorMap_id, catFunctor_comp_id]
        rw [hemb] at hobj
        change (lUnit1 M A).toFun.obj (pt M terminalCat A PUnit.unit a) = a
        rw [hobj]
        exact catFunctor_obj_eq (lUnit1 M A).right_inv a
      · intro ⟨⟩ ⟨⟩ ⟨⟩ a
        dsimp [CatFunctor.comp, funnyLeftUnitor, funnyLeftUnitorTo]
        erw [theta_left M terminalCat A, (embL M terminalCat A a).map_id,
          (M.tensorMap (unitIsoTerminal M).invFun (CatFunctor.id A)).map_id, (M.leftUnitor A).toFun.map_id,
          funnyLeftUnitorTo_left]
        have hobj : (lUnit1 M A).toFun.obj (pt M terminalCat A PUnit.unit a) = a := by
          have h1 := (embR_obj_eq_pt M terminalCat A PUnit.unit a).symm
          have hemb : embR M terminalCat A PUnit.unit = (lUnit1 M A).invFun := by
            dsimp [embR]
            rw [show constObj terminalCat PUnit.unit = CatFunctor.id terminalCat from toTerminal_unique _,
              M.tensorMap_id, catFunctor_comp_id]
          rw [hemb] at h1; rw [h1]; exact catFunctor_obj_eq (lUnit1 M A).right_inv a
        have hid : ∀ {x y : A.Obj}, x = y → HEq (A.id x) (A.id y) := fun h => by cases h; exact HEq.rfl
        exact hid hobj
      · intro ⟨⟩ a₁ a₂ f
        dsimp [CatFunctor.comp, funnyLeftUnitor, funnyLeftUnitorTo]
        erw [theta_right M terminalCat A, funnyLeftUnitorTo_right]
        have hemb : embR M terminalCat A PUnit.unit = (lUnit1 M A).invFun := by
          dsimp [embR]
          rw [show constObj terminalCat PUnit.unit = CatFunctor.id terminalCat from toTerminal_unique _,
            M.tensorMap_id, catFunctor_comp_id]
        have hcomp : CatFunctor.comp (embR M terminalCat A PUnit.unit)
            (CatFunctor.comp (M.tensorMap (unitIsoTerminal M).invFun (CatFunctor.id A)) (M.leftUnitor A).toFun) =
            CatFunctor.id A := by
          rw [hemb]; exact (lUnit1 M A).right_inv
        have h1 := embRMap_heq M terminalCat A PUnit.unit f
        have h2 : HEq ((CatFunctor.comp (M.tensorMap (unitIsoTerminal M).invFun (CatFunctor.id A)) (M.leftUnitor A).toFun).map
              (embRMap M terminalCat A PUnit.unit f))
            ((CatFunctor.comp (M.tensorMap (unitIsoTerminal M).invFun (CatFunctor.id A)) (M.leftUnitor A).toFun).map
              ((embR M terminalCat A PUnit.unit).map f)) :=
          map_heq_of_heq _ (embR_obj_eq_pt M terminalCat A PUnit.unit a₁).symm (embR_obj_eq_pt M terminalCat A PUnit.unit a₂).symm h1
        exact h2.trans (catFunctor_map_heq hcomp f)
    exact hL
  rightUnitor_coh A := by
    rw [thetaIso_toFun]
    dsimp [M_funny, catIsoSymm]
    have hnat := theta_nat M (CatFunctor.id A) (unitIsoTerminal M).invFun
    rw [← catFunctor_comp_assoc, hnat, catFunctor_comp_assoc]
    apply funnyFunctor_ext
    · funext ⟨a, ⟨⟩⟩
      dsimp [CatFunctor.comp, funnyRightUnitor, funnyRightUnitorTo]
      have hemb : embL M A terminalCat PUnit.unit = (rUnit1 M A).invFun := by
        dsimp [embL]
        rw [show constObj terminalCat PUnit.unit = CatFunctor.id terminalCat from toTerminal_unique _,
          M.tensorMap_id, catFunctor_comp_id]
      change (rUnit1 M A).toFun.obj ((embL M A terminalCat PUnit.unit).obj a) = a
      rw [hemb]
      exact catFunctor_obj_eq (rUnit1 M A).right_inv a
    · intro a₁ a₂ f ⟨⟩
      dsimp [CatFunctor.comp, funnyRightUnitor, funnyRightUnitorTo]
      erw [theta_left M A terminalCat, funnyRightUnitorTo_left]
      have hemb : embL M A terminalCat PUnit.unit = (rUnit1 M A).invFun := by
        dsimp [embL]
        rw [show constObj terminalCat PUnit.unit = CatFunctor.id terminalCat from toTerminal_unique _,
          M.tensorMap_id, catFunctor_comp_id]
      have hcomp : CatFunctor.comp (embL M A terminalCat PUnit.unit)
          (CatFunctor.comp (M.tensorMap (CatFunctor.id A) (unitIsoTerminal M).invFun) (M.rightUnitor A).toFun) =
          CatFunctor.id A := by
        rw [hemb]; exact (rUnit1 M A).right_inv
      exact catFunctor_map_heq hcomp f
    · intro a ⟨⟩ ⟨⟩ ⟨⟩
      dsimp [CatFunctor.comp, funnyRightUnitor, funnyRightUnitorTo]
      erw [theta_right M A terminalCat, embRMap_id,
        (M.tensorMap (CatFunctor.id A) (unitIsoTerminal M).invFun).map_id, (M.rightUnitor A).toFun.map_id,
        funnyRightUnitorTo_right]
      have hobj : (rUnit1 M A).toFun.obj (pt M A terminalCat a PUnit.unit) = a := by
        have hemb : embL M A terminalCat PUnit.unit = (rUnit1 M A).invFun := by
          dsimp [embL]
          rw [show constObj terminalCat PUnit.unit = CatFunctor.id terminalCat from toTerminal_unique _,
            M.tensorMap_id, catFunctor_comp_id]
        change (rUnit1 M A).toFun.obj ((embL M A terminalCat PUnit.unit).obj a) = a
        rw [hemb]; exact catFunctor_obj_eq (rUnit1 M A).right_inv a
      have hid : ∀ {x y : A.Obj}, x = y → HEq (A.id x) (A.id y) := fun h => by cases h; exact HEq.rfl
      exact hid hobj

end OMA.P_mo_425328

theorem oma_root_main_mo_425328 : type_of% @OMA.S_mo_425328.main := by
  refine ⟨OMA.P_mo_425328.M_cart, OMA.P_mo_425328.M_funny,
    fun _ _ => rfl, fun _ _ => rfl, OMA.P_mo_425328.not_strongMonoidalIso_cart_funny, fun M => ?_⟩
  refine ⟨⟨OMA.P_mo_425328.unitIsoTerminal M⟩, ?_⟩
  by_cases hcomm :
      (M.tensor OMA.P_mo_425328.arrowCat OMA.P_mo_425328.arrowCat).comp
        ((OMA.P_mo_425328.embL M OMA.P_mo_425328.arrowCat OMA.P_mo_425328.arrowCat false).map
          OMA.P_mo_425328.arrowHom01)
        (OMA.P_mo_425328.embRMap M OMA.P_mo_425328.arrowCat OMA.P_mo_425328.arrowCat true
          OMA.P_mo_425328.arrowHom01) =
      (M.tensor OMA.P_mo_425328.arrowCat OMA.P_mo_425328.arrowCat).comp
        (OMA.P_mo_425328.embRMap M OMA.P_mo_425328.arrowCat OMA.P_mo_425328.arrowCat false
          OMA.P_mo_425328.arrowHom01)
        ((OMA.P_mo_425328.embL M OMA.P_mo_425328.arrowCat OMA.P_mo_425328.arrowCat true).map
          OMA.P_mo_425328.arrowHom01)
  · exact Or.inl ⟨OMA.P_mo_425328.strongMonoidalIsoCart M hcomm⟩
  · exact Or.inr ⟨OMA.P_mo_425328.StrongMonoidalIsoId.symm (OMA.P_mo_425328.strongMonoidalIsoFunnyInv M hcomm)⟩

theorem OMA.solution : OMA.R_mo_425328_R1.H1 := by
  refine ⟨OMA.P_mo_425328.arrowCat, Equiv.refl Bool,
    fun _ _ => ⟨fun f g => OMA.P_mo_425328.arrowHom_subsingleton f g⟩,
    ⟨OMA.P_mo_425328.arrowHom01⟩,
    ⟨fun m => OMA.P_mo_425328.arrowHom_false_of_true_false m⟩, ?_⟩
  first
  | exact ⟨_, _, OMA.P_mo_425328.funnyProd_arrow_not_comm⟩
  | exact ⟨_, _, fun h => OMA.P_mo_425328.funnyProd_arrow_not_comm h⟩
