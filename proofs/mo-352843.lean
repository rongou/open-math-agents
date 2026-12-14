import OMAStatements.S_mo_352843

/-!
# Proof of mo-352843: Promonoidal Categories as S-Algebras

Purely constructive proof (zero `Classical.choice`, axioms `[propext, Quot.sound]`) establishing:
1. Section 1: Every `PseudoSAlg A` induces a `PromonoidalCat A`, and every `PseudoSAlgMor α β p`
   induces a `StrongPromonProf (toPromon α) (toPromon β) p`.
2. Section 2: Explicit bijections (`Equiv`) `LaxPromonProf M_A M_B p ≃ LaxDayMonoidal M_A M_B p`
   and `StrongPromonProf M_A M_B p ≃ StrongDayMonoidal M_A M_B p` via Yoneda evaluation and coend
   whiskering.
3. Section 3: Negative separation witness `oddArityProf` (lax `S̄`-algebra with invertible unit,
   no pseudo `S̄`-algebra structure).
4. Section 4: Positive non-degenerate witness `xorProf` on `catDisc Bool` and the non-representable
   augmentation profunctor `augProf : catDisc Bool ⇸ catUnit` with `PseudoSAlgMor` and
   `StrongDayMonoidal` structures.
-/

namespace OMA.P_mo_352843

open OMA.S_mo_352843

/-! ## Section 1: Profunctor Calculus, `toPromon`, and `pseudoMorToStrongPromon` -/

private theorem profHom_ext {A B : SmallCat} {P Q : Prof A B} {f g : ProfHom P Q}
    (h : ∀ b a x, f.app b a x = g.app b a x) : f = g := by
  cases f; cases g
  congr
  funext b a x
  exact h b a x

private theorem profIso_ext {A B : SmallCat} {P Q : Prof A B} {f g : ProfIso P Q}
    (h : f.toHom = g.toHom) : f = g := by
  cases f with
  | mk ft fi fl fr =>
    cases g with
    | mk gt gi gl gr =>
      dsimp only at h
      subst h
      have hinv : fi = gi := profHom_ext (fun b a y => by
        calc fi.app b a y
            = fi.app b a (ft.app b a (gi.app b a y)) := by rw [gr b a y]
          _ = gi.app b a y := fl b a (gi.app b a y))
      subst hinv
      rfl

private def profIsoSymm {A B : SmallCat} {P Q : Prof A B} (e : ProfIso P Q) : ProfIso Q P where
  toHom := e.invHom
  invHom := e.toHom
  left_inv := e.right_inv
  right_inv := e.left_inv

private def profHomComp {A B : SmallCat} {P Q R : Prof A B}
    (g : ProfHom Q R) (f : ProfHom P Q) : ProfHom P R where
  app b a x := g.app b a (f.app b a x)
  nat_l k x := by rw [f.nat_l, g.nat_l]
  nat_r k x := by rw [f.nat_r, g.nat_r]

private def profIsoTrans {A B : SmallCat} {P Q R : Prof A B}
    (e₁ : ProfIso P Q) (e₂ : ProfIso Q R) : ProfIso P R where
  toHom := profHomComp e₂.toHom e₁.toHom
  invHom := profHomComp e₁.invHom e₂.invHom
  left_inv b a x := by dsimp only [profHomComp]; rw [e₂.left_inv, e₁.left_inv]
  right_inv b a y := by dsimp only [profHomComp]; rw [e₁.right_inv, e₂.right_inv]

private theorem profComp_step {A B C : SmallCat} {Q : Prof B C} {P : Prof A B}
    {c : C.Obj} {a : A.Obj} {b b' : B.Obj}
    (f : B.Hom b b') (q : Q.rel c b) (p : P.rel b' a) :
    profCompMk (Q := Q) (P := P) (c := c) (a := a) b q (P.lmap f p) =
    profCompMk (Q := Q) (P := P) (c := c) (a := a) b' (Q.rmap f q) p :=
  Quot.sound (CompRel.step f q p)

/-- Dependent eliminator for `ListRel P bs []`. -/
private def elimListRel0 {A B : SmallCat} {P : Prof A B}
    {motive : (bs : List B.Obj) → ListRel P bs [] → Sort _}
    (h : motive [] .nil) : ∀ {bs : List B.Obj} (r : ListRel P bs []), motive bs r
  | [], .nil => h

/-- Dependent eliminator for `ListRel P bs [a₁, a₂]`. -/
private def elimListRel2 {A B : SmallCat} {P : Prof A B} {a₁ a₂ : A.Obj}
    {motive : (bs : List B.Obj) → ListRel P bs [a₁, a₂] → Sort _}
    (h : ∀ b₁ b₂ (r₁ : P.rel b₁ a₁) (r₂ : P.rel b₂ a₂), motive [b₁, b₂] (.cons r₁ (.cons r₂ .nil))) :
    ∀ {bs : List B.Obj} (r : ListRel P bs [a₁, a₂]), motive bs r
  | [_, _], .cons r₁ (.cons r₂ .nil) => h _ _ r₁ r₂

/-- Nullary unit profunctor `J_α(b, *) = α.act(b, [])`. -/
private def algJ {A : SmallCat} (α : PseudoSAlg A) : Prof catUnit A where
  rel b _ := α.act.rel b []
  lmap g x := α.act.lmap g x
  rmap _ x := x
  lmap_id x := α.act.lmap_id x
  rmap_id _ := rfl
  lmap_comp g f x := α.act.lmap_comp g f x
  rmap_comp _ _ _ := rfl
  lmap_rmap _ _ _ := rfl

/-- Binary tensor profunctor `P_α(b, (a₁, a₂)) = α.act(b, [a₁, a₂])`. -/
private def algP {A : SmallCat} (α : PseudoSAlg A) : Prof (catProd A A) A where
  rel b a := α.act.rel b [a.1, a.2]
  lmap g x := α.act.lmap g x
  rmap f x := α.act.rmap (.cons f.1 (.cons f.2 .nil)) x
  lmap_id x := α.act.lmap_id x
  rmap_id x := α.act.rmap_id x
  lmap_comp g f x := α.act.lmap_comp g f x
  rmap_comp f g x := α.act.rmap_comp (.cons f.1 (.cons f.2 .nil)) (.cons g.1 (.cons g.2 .nil)) x
  lmap_rmap g f x := α.act.lmap_rmap g (.cons f.1 (.cons f.2 .nil)) x

/-- Ternary restriction profunctor `T_α(b, (a₁, (a₂, a₃))) = α.act(b, [a₁, a₂, a₃])`. -/
private def algT {A : SmallCat} (α : PseudoSAlg A) : Prof (catProd A (catProd A A)) A where
  rel b a := α.act.rel b [a.1, a.2.1, a.2.2]
  lmap g x := α.act.lmap g x
  rmap f x := α.act.rmap (.cons f.1 (.cons f.2.1 (.cons f.2.2 .nil))) x
  lmap_id x := α.act.lmap_id x
  rmap_id x := α.act.rmap_id x
  lmap_comp g f x := α.act.lmap_comp g f x
  rmap_comp f g x := α.act.rmap_comp
    (.cons f.1 (.cons f.2.1 (.cons f.2.2 .nil)))
    (.cons g.1 (.cons g.2.1 (.cons g.2.2 .nil))) x
  lmap_rmap g f x := α.act.lmap_rmap g (.cons f.1 (.cons f.2.1 (.cons f.2.2 .nil))) x

/-- Helper unpacking `(profComp α.act (profList α.act)).rel b [xs₁, [a₃]]` into `P_α ∘ (P_α × Id)`. -/
private def unpackAssocLeft {A : SmallCat} (α : PseudoSAlg A) (b : A.Obj)
    (a : (catProd A (catProd A A)).Obj) :
    (profComp α.act (profList α.act)).rel b [[a.1, a.2.1], [a.2.2]] →
    (profComp (algP α) (profProd (algP α) (profId A))).rel b ((a.1, a.2.1), a.2.2) :=
  profCompLift (Q := α.act) (P := profList α.act)
    (fun xs q r =>
      elimListRel2 (P := α.act)
        (motive := fun xs _ => α.act.rel b xs → (profComp (algP α) (profProd (algP α) (profId A))).rel b ((a.1, a.2.1), a.2.2))
        (fun x₁ x₂ r₁ r₂ q' =>
          profCompMk (Q := algP α) (P := profProd (algP α) (profId A))
            (x₁, x₂) q' (r₁, α.unitInv.app x₂ a.2.2 r₂))
        r q)
    (fun {xs xs'} f q r => by
      cases r with
      | cons r₁ r' =>
        cases r' with
        | cons r₂ r'' =>
          cases r'' with
          | nil =>
            cases f with
            | cons f₁ f' =>
              cases f' with
              | cons f₂ f'' =>
                cases f'' with
                | nil =>
                  change profCompMk (Q := algP α) (P := profProd (algP α) (profId A)) (c := b) (a := ((a.1, a.2.1), a.2.2))
                      (_, _) q (α.act.lmap f₁ r₁, α.unitInv.app _ a.2.2 (α.act.lmap f₂ r₂)) =
                    profCompMk (Q := algP α) (P := profProd (algP α) (profId A)) (c := b) (a := ((a.1, a.2.1), a.2.2))
                      (_, _) (α.act.rmap (.cons f₁ (.cons f₂ .nil)) q) (r₁, α.unitInv.app _ a.2.2 r₂)
                  exact (congrArg (fun u => profCompMk (Q := algP α) (P := profProd (algP α) (profId A))
                      (c := b) (a := ((a.1, a.2.1), a.2.2)) (_, _) q (α.act.lmap f₁ r₁, u)) (α.unitInv.nat_l f₂ r₂)).trans
                    (profComp_step (Q := algP α) (P := profProd (algP α) (profId A)) (c := b) (a := ((a.1, a.2.1), a.2.2))
                      (b := (_, _)) (b' := (_, _)) (f₁, f₂) q (r₁, α.unitInv.app _ a.2.2 r₂)))

/-- Left-parenthesized associator step: `profReassoc (P_α ∘ (P_α × Id)) ≅ T_α`. -/
private def algAssocLeft {A : SmallCat} (α : PseudoSAlg A) :
    ProfIso (profReassoc (profComp (algP α) (profProd (algP α) (profId A)))) (algT α) where
  toHom := {
    app := fun b a =>
      profCompLift (Q := algP α) (P := profProd (algP α) (profId A))
        (fun x q pr =>
          α.mul.app b [[a.1, a.2.1], [a.2.2]]
            (profCompMk [x.1, x.2] q (.cons pr.1 (.cons (α.unit.app x.2 a.2.2 pr.2) .nil))))
        (fun {x x'} f q pr => by
          have hu : α.unit.app x.2 a.2.2 (A.comp f.2 pr.2) =
              α.act.lmap f.2 (α.unit.app x'.2 a.2.2 pr.2) :=
            α.unit.nat_l f.2 pr.2
          change α.mul.app b [[a.1, a.2.1], [a.2.2]]
              (profCompMk [x.1, x.2] q (.cons (α.act.lmap f.1 pr.1) (.cons (α.unit.app x.2 a.2.2 (A.comp f.2 pr.2)) .nil))) =
            α.mul.app b [[a.1, a.2.1], [a.2.2]]
              (profCompMk [x'.1, x'.2] (α.act.rmap (.cons f.1 (.cons f.2 .nil)) q)
                (.cons pr.1 (.cons (α.unit.app x'.2 a.2.2 pr.2) .nil)))
          rw [hu]
          exact congrArg (α.mul.app b [[a.1, a.2.1], [a.2.2]])
            (profComp_step (Q := α.act) (P := profList α.act) (.cons f.1 (.cons f.2 .nil)) q
              (.cons pr.1 (.cons (α.unit.app x'.2 a.2.2 pr.2) .nil))))
    nat_l := fun g y => by
      revert y
      exact Quot.ind (fun s => by
        change α.mul.app _ _ (profCompMk _ (α.act.lmap g s.2.1) _) =
          α.act.lmap g (α.mul.app _ _ (profCompMk _ s.2.1 _))
        exact α.mul.nat_l g (profCompMk [s.1.1, s.1.2] s.2.1 (.cons s.2.2.1 (.cons (α.unit.app s.1.2 _ s.2.2.2) .nil))))
    nat_r := fun {b a a'} f y => by
      revert y
      exact Quot.ind (fun s => by
        change α.mul.app b [[a'.1, a'.2.1], [a'.2.2]]
            (profCompMk [s.1.1, s.1.2] s.2.1
              (.cons (α.act.rmap (.cons f.1 (.cons f.2.1 .nil)) s.2.2.1)
                (.cons (α.unit.app s.1.2 a'.2.2 (A.comp s.2.2.2 f.2.2)) .nil))) =
          α.act.rmap (.cons f.1 (.cons f.2.1 (.cons f.2.2 .nil)))
            (α.mul.app b [[a.1, a.2.1], [a.2.2]]
              (profCompMk [s.1.1, s.1.2] s.2.1 (.cons s.2.2.1 (.cons (α.unit.app s.1.2 a.2.2 s.2.2.2) .nil))))
        have hu : α.unit.app s.1.2 a'.2.2 (A.comp s.2.2.2 f.2.2) =
            α.act.rmap (.cons f.2.2 .nil) (α.unit.app s.1.2 a.2.2 s.2.2.2) :=
          α.unit.nat_r f.2.2 s.2.2.2
        rw [hu]
        exact α.mul.nat_r (.cons (.cons f.1 (.cons f.2.1 .nil)) (.cons (.cons f.2.2 .nil) .nil))
          (profCompMk [s.1.1, s.1.2] s.2.1 (.cons s.2.2.1 (.cons (α.unit.app s.1.2 a.2.2 s.2.2.2) .nil))))
  }
  invHom := {
    app := fun b a t => unpackAssocLeft α b a (α.mulInv.app b [[a.1, a.2.1], [a.2.2]] t)
    nat_l := fun {b' b a} g t => by
      have hm := α.mulInv.nat_l (a := [[a.1, a.2.1], [a.2.2]]) g t
      dsimp only [algT, restrictMu] at hm ⊢
      rw [hm]
      generalize α.mulInv.app b [[a.1, a.2.1], [a.2.2]] t = y
      revert y
      exact Quot.ind (fun s => by
        cases s with
        | mk xs qr =>
          cases qr with
          | mk q r =>
            cases r with
            | cons r₁ r' =>
              cases r' with
              | cons r₂ r'' =>
                cases r'' with
                | nil =>
                  dsimp only [unpackAssocLeft, profComp, profReassoc, profCompLift, elimListRel2, algP]
                  rfl)
    nat_r := fun {b a a'} f t => by
      have hm := α.mulInv.nat_r (b := b)
        (.cons (.cons f.1 (.cons f.2.1 .nil)) (.cons (.cons f.2.2 .nil) .nil)) t
      dsimp only [algT, restrictMu, ListHom.flatten, ListHom.append] at hm ⊢
      rw [hm]
      generalize α.mulInv.app b [[a.1, a.2.1], [a.2.2]] t = y
      revert y
      exact Quot.ind (fun s => by
        cases s with
        | mk xs qr =>
          cases qr with
          | mk q r =>
            cases r with
            | cons r₁ r' =>
              cases r' with
              | cons r₂ r'' =>
                cases r'' with
                | nil =>
                  change profCompMk (Q := algP α) (P := profProd (algP α) (profId A)) (c := b) (a := ((a'.1, a'.2.1), a'.2.2))
                      (_, _) q (α.act.rmap (.cons f.1 (.cons f.2.1 .nil)) r₁, α.unitInv.app _ a'.2.2 (α.act.rmap (.cons f.2.2 .nil) r₂)) =
                    profCompMk (Q := algP α) (P := profProd (algP α) (profId A)) (c := b) (a := ((a'.1, a'.2.1), a'.2.2))
                      (_, _) q (α.act.rmap (.cons f.1 (.cons f.2.1 .nil)) r₁, A.comp (α.unitInv.app _ a.2.2 r₂) f.2.2)
                  exact congrArg (fun u => profCompMk (Q := algP α) (P := profProd (algP α) (profId A))
                    (c := b) (a := ((a'.1, a'.2.1), a'.2.2)) (_, _) q (α.act.rmap (.cons f.1 (.cons f.2.1 .nil)) r₁, u))
                    (α.unitInv.nat_r f.2.2 r₂))
  }
  left_inv := fun b a y => by
    revert y
    exact Quot.ind (fun s => by
      have hm := α.mul_left_inv b [[a.1, a.2.1], [a.2.2]]
        (profCompMk (Q := α.act) (P := profList α.act) [s.1.1, s.1.2] s.2.1
          (.cons s.2.2.1 (.cons (α.unit.app s.1.2 a.2.2 s.2.2.2) .nil)))
      exact (congrArg (unpackAssocLeft α b a) hm).trans
        (congrArg (profCompMk (Q := algP α) (P := profProd (algP α) (profId A)) (c := b) (a := ((a.1, a.2.1), a.2.2)) s.1 s.2.1)
          (Prod.ext rfl (α.unit_left_inv s.1.2 a.2.2 s.2.2.2))))
  right_inv := fun b a t => by
    have hround : ∀ y : (profComp α.act (profList α.act)).rel b [[a.1, a.2.1], [a.2.2]],
        profCompLift (Q := algP α) (P := profProd (algP α) (profId A)) (c := b) (a := ((a.1, a.2.1), a.2.2))
          (fun x q pr =>
            α.mul.app b [[a.1, a.2.1], [a.2.2]]
              (profCompMk [x.1, x.2] q (.cons pr.1 (.cons (α.unit.app x.2 a.2.2 pr.2) .nil))))
          (fun {x x'} f q pr => by
            have hu : α.unit.app x.2 a.2.2 (A.comp f.2 pr.2) =
                α.act.lmap f.2 (α.unit.app x'.2 a.2.2 pr.2) := α.unit.nat_l f.2 pr.2
            change α.mul.app b [[a.1, a.2.1], [a.2.2]]
                (profCompMk [x.1, x.2] q (.cons (α.act.lmap f.1 pr.1) (.cons (α.unit.app x.2 a.2.2 (A.comp f.2 pr.2)) .nil))) =
              α.mul.app b [[a.1, a.2.1], [a.2.2]]
                (profCompMk [x'.1, x'.2] (α.act.rmap (.cons f.1 (.cons f.2 .nil)) q)
                  (.cons pr.1 (.cons (α.unit.app x'.2 a.2.2 pr.2) .nil)))
            rw [hu]
            exact congrArg (α.mul.app b [[a.1, a.2.1], [a.2.2]])
              (profComp_step (Q := α.act) (P := profList α.act) (.cons f.1 (.cons f.2 .nil)) q
                (.cons pr.1 (.cons (α.unit.app x'.2 a.2.2 pr.2) .nil))))
          (unpackAssocLeft α b a y) = α.mul.app b [[a.1, a.2.1], [a.2.2]] y := by
      intro y
      revert y
      exact Quot.ind (fun s => by
        cases s with
        | mk xs qr =>
          cases qr with
          | mk q r =>
            cases r with
            | cons r₁ r' =>
              cases r' with
              | cons r₂ r'' =>
                cases r'' with
                | nil =>
                  change α.mul.app b [[a.1, a.2.1], [a.2.2]]
                      (profCompMk [_, _] q (.cons r₁ (.cons (α.unit.app _ a.2.2 (α.unitInv.app _ a.2.2 r₂)) .nil))) =
                    α.mul.app b [[a.1, a.2.1], [a.2.2]]
                      (profCompMk [_, _] q (.cons r₁ (.cons r₂ .nil)))
                  exact congrArg (fun u => α.mul.app b [[a.1, a.2.1], [a.2.2]]
                    (profCompMk [_, _] q (.cons r₁ (.cons u .nil)))) (α.unit_right_inv _ a.2.2 r₂))
    exact (hround (α.mulInv.app b [[a.1, a.2.1], [a.2.2]] t)).trans (α.mul_right_inv b [[a.1, a.2.1], [a.2.2]] t)

/-- Helper unpacking `(profComp α.act (profList α.act)).rel b [[a₁], [a₂, a₃]]` into `P_α ∘ (Id × P_α)`. -/
private def unpackAssocRight {A : SmallCat} (α : PseudoSAlg A) (b : A.Obj)
    (a : (catProd A (catProd A A)).Obj) :
    (profComp α.act (profList α.act)).rel b [[a.1], [a.2.1, a.2.2]] →
    (profComp (algP α) (profProd (profId A) (algP α))).rel b a :=
  profCompLift (Q := α.act) (P := profList α.act)
    (fun xs q r =>
      elimListRel2 (P := α.act)
        (motive := fun xs _ => α.act.rel b xs → (profComp (algP α) (profProd (profId A) (algP α))).rel b a)
        (fun x₁ x₂ r₁ r₂ q' =>
          profCompMk (Q := algP α) (P := profProd (profId A) (algP α))
            (x₁, x₂) q' (α.unitInv.app x₁ a.1 r₁, r₂))
        r q)
    (fun {xs xs'} f q r => by
      cases r with
      | cons r₁ r' =>
        cases r' with
        | cons r₂ r'' =>
          cases r'' with
          | nil =>
            cases f with
            | cons f₁ f' =>
              cases f' with
              | cons f₂ f'' =>
                cases f'' with
                | nil =>
                  change profCompMk (Q := algP α) (P := profProd (profId A) (algP α)) (c := b) (a := a)
                      (_, _) q (α.unitInv.app _ a.1 (α.act.lmap f₁ r₁), α.act.lmap f₂ r₂) =
                    profCompMk (Q := algP α) (P := profProd (profId A) (algP α)) (c := b) (a := a)
                      (_, _) (α.act.rmap (.cons f₁ (.cons f₂ .nil)) q) (α.unitInv.app _ a.1 r₁, r₂)
                  exact (congrArg (fun u => profCompMk (Q := algP α) (P := profProd (profId A) (algP α))
                      (c := b) (a := a) (_, _) q (u, α.act.lmap f₂ r₂)) (α.unitInv.nat_l f₁ r₁)).trans
                    (profComp_step (Q := algP α) (P := profProd (profId A) (algP α)) (c := b) (a := a)
                      (b := (_, _)) (b' := (_, _)) (f₁, f₂) q (α.unitInv.app _ a.1 r₁, r₂)))

/-- Right-parenthesized associator step: `P_α ∘ (Id × P_α) ≅ T_α`. -/
private def algAssocRight {A : SmallCat} (α : PseudoSAlg A) :
    ProfIso (profComp (algP α) (profProd (profId A) (algP α))) (algT α) where
  toHom := {
    app := fun b a =>
      profCompLift (Q := algP α) (P := profProd (profId A) (algP α))
        (fun x q pr =>
          α.mul.app b [[a.1], [a.2.1, a.2.2]]
            (profCompMk [x.1, x.2] q (.cons (α.unit.app x.1 a.1 pr.1) (.cons pr.2 .nil))))
        (fun {x x'} f q pr => by
          have hu : α.unit.app x.1 a.1 (A.comp f.1 pr.1) =
              α.act.lmap f.1 (α.unit.app x'.1 a.1 pr.1) :=
            α.unit.nat_l f.1 pr.1
          change α.mul.app b [[a.1], [a.2.1, a.2.2]]
              (profCompMk [x.1, x.2] q (.cons (α.unit.app x.1 a.1 (A.comp f.1 pr.1)) (.cons (α.act.lmap f.2 pr.2) .nil))) =
            α.mul.app b [[a.1], [a.2.1, a.2.2]]
              (profCompMk [x'.1, x'.2] (α.act.rmap (.cons f.1 (.cons f.2 .nil)) q)
                (.cons (α.unit.app x'.1 a.1 pr.1) (.cons pr.2 .nil)))
          rw [hu]
          exact congrArg (α.mul.app b [[a.1], [a.2.1, a.2.2]])
            (profComp_step (Q := α.act) (P := profList α.act) (.cons f.1 (.cons f.2 .nil)) q
              (.cons (α.unit.app x'.1 a.1 pr.1) (.cons pr.2 .nil))))
    nat_l := fun g y => by
      revert y
      exact Quot.ind (fun s => by
        change α.mul.app _ _ (profCompMk _ (α.act.lmap g s.2.1) _) =
          α.act.lmap g (α.mul.app _ _ (profCompMk _ s.2.1 _))
        exact α.mul.nat_l g (profCompMk [s.1.1, s.1.2] s.2.1 (.cons (α.unit.app s.1.1 _ s.2.2.1) (.cons s.2.2.2 .nil))))
    nat_r := fun {b a a'} f y => by
      revert y
      exact Quot.ind (fun s => by
        change α.mul.app b [[a'.1], [a'.2.1, a'.2.2]]
            (profCompMk [s.1.1, s.1.2] s.2.1
              (.cons (α.unit.app s.1.1 a'.1 (A.comp s.2.2.1 f.1))
                (.cons (α.act.rmap (.cons f.2.1 (.cons f.2.2 .nil)) s.2.2.2) .nil))) =
          α.act.rmap (.cons f.1 (.cons f.2.1 (.cons f.2.2 .nil)))
            (α.mul.app b [[a.1], [a.2.1, a.2.2]]
              (profCompMk [s.1.1, s.1.2] s.2.1 (.cons (α.unit.app s.1.1 a.1 s.2.2.1) (.cons s.2.2.2 .nil))))
        have hu : α.unit.app s.1.1 a'.1 (A.comp s.2.2.1 f.1) =
            α.act.rmap (.cons f.1 .nil) (α.unit.app s.1.1 a.1 s.2.2.1) :=
          α.unit.nat_r f.1 s.2.2.1
        rw [hu]
        exact α.mul.nat_r (.cons (.cons f.1 .nil) (.cons (.cons f.2.1 (.cons f.2.2 .nil)) .nil))
          (profCompMk [s.1.1, s.1.2] s.2.1 (.cons (α.unit.app s.1.1 a.1 s.2.2.1) (.cons s.2.2.2 .nil))))
  }
  invHom := {
    app := fun b a t => unpackAssocRight α b a (α.mulInv.app b [[a.1], [a.2.1, a.2.2]] t)
    nat_l := fun {b' b a} g t => by
      have hm := α.mulInv.nat_l (a := [[a.1], [a.2.1, a.2.2]]) g t
      dsimp only [algT, restrictMu] at hm ⊢
      rw [hm]
      generalize α.mulInv.app b [[a.1], [a.2.1, a.2.2]] t = y
      revert y
      exact Quot.ind (fun s => by
        cases s with
        | mk xs qr =>
          cases qr with
          | mk q r =>
            cases r with
            | cons r₁ r' =>
              cases r' with
              | cons r₂ r'' =>
                cases r'' with
                | nil =>
                  dsimp only [unpackAssocRight, profComp, profCompLift, elimListRel2, algP]
                  rfl)
    nat_r := fun {b a a'} f t => by
      have hm := α.mulInv.nat_r (b := b)
        (.cons (.cons f.1 .nil) (.cons (.cons f.2.1 (.cons f.2.2 .nil)) .nil)) t
      dsimp only [algT, restrictMu, ListHom.flatten, ListHom.append] at hm ⊢
      rw [hm]
      generalize α.mulInv.app b [[a.1], [a.2.1, a.2.2]] t = y
      revert y
      exact Quot.ind (fun s => by
        cases s with
        | mk xs qr =>
          cases qr with
          | mk q r =>
            cases r with
            | cons r₁ r' =>
              cases r' with
              | cons r₂ r'' =>
                cases r'' with
                | nil =>
                  change profCompMk (Q := algP α) (P := profProd (profId A) (algP α)) (c := b) (a := a')
                      (_, _) q (α.unitInv.app _ a'.1 (α.act.rmap (.cons f.1 .nil) r₁), α.act.rmap (.cons f.2.1 (.cons f.2.2 .nil)) r₂) =
                    profCompMk (Q := algP α) (P := profProd (profId A) (algP α)) (c := b) (a := a')
                      (_, _) q (A.comp (α.unitInv.app _ a.1 r₁) f.1, α.act.rmap (.cons f.2.1 (.cons f.2.2 .nil)) r₂)
                  exact congrArg (fun u => profCompMk (Q := algP α) (P := profProd (profId A) (algP α))
                    (c := b) (a := a') (_, _) q (u, α.act.rmap (.cons f.2.1 (.cons f.2.2 .nil)) r₂))
                    (α.unitInv.nat_r f.1 r₁))
  }
  left_inv := fun b a y => by
    revert y
    exact Quot.ind (fun s => by
      have hm := α.mul_left_inv b [[a.1], [a.2.1, a.2.2]]
        (profCompMk (Q := α.act) (P := profList α.act) [s.1.1, s.1.2] s.2.1
          (.cons (α.unit.app s.1.1 a.1 s.2.2.1) (.cons s.2.2.2 .nil)))
      exact (congrArg (unpackAssocRight α b a) hm).trans
        (congrArg (profCompMk (Q := algP α) (P := profProd (profId A) (algP α)) (c := b) (a := a) s.1 s.2.1)
          (Prod.ext (α.unit_left_inv s.1.1 a.1 s.2.2.1) rfl)))
  right_inv := fun b a t => by
    have hround : ∀ y : (profComp α.act (profList α.act)).rel b [[a.1], [a.2.1, a.2.2]],
        profCompLift (Q := algP α) (P := profProd (profId A) (algP α)) (c := b) (a := a)
          (fun x q pr =>
            α.mul.app b [[a.1], [a.2.1, a.2.2]]
              (profCompMk [x.1, x.2] q (.cons (α.unit.app x.1 a.1 pr.1) (.cons pr.2 .nil))))
          (fun {x x'} f q pr => by
            have hu : α.unit.app x.1 a.1 (A.comp f.1 pr.1) =
                α.act.lmap f.1 (α.unit.app x'.1 a.1 pr.1) := α.unit.nat_l f.1 pr.1
            change α.mul.app b [[a.1], [a.2.1, a.2.2]]
                (profCompMk [x.1, x.2] q (.cons (α.unit.app x.1 a.1 (A.comp f.1 pr.1)) (.cons (α.act.lmap f.2 pr.2) .nil))) =
              α.mul.app b [[a.1], [a.2.1, a.2.2]]
                (profCompMk [x'.1, x'.2] (α.act.rmap (.cons f.1 (.cons f.2 .nil)) q)
                  (.cons (α.unit.app x'.1 a.1 pr.1) (.cons pr.2 .nil)))
            rw [hu]
            exact congrArg (α.mul.app b [[a.1], [a.2.1, a.2.2]])
              (profComp_step (Q := α.act) (P := profList α.act) (.cons f.1 (.cons f.2 .nil)) q
                (.cons (α.unit.app x'.1 a.1 pr.1) (.cons pr.2 .nil))))
          (unpackAssocRight α b a y) = α.mul.app b [[a.1], [a.2.1, a.2.2]] y := by
      intro y
      revert y
      exact Quot.ind (fun s => by
        cases s with
        | mk xs qr =>
          cases qr with
          | mk q r =>
            cases r with
            | cons r₁ r' =>
              cases r' with
              | cons r₂ r'' =>
                cases r'' with
                | nil =>
                  change α.mul.app b [[a.1], [a.2.1, a.2.2]]
                      (profCompMk [_, _] q (.cons (α.unit.app _ a.1 (α.unitInv.app _ a.1 r₁)) (.cons r₂ .nil))) =
                    α.mul.app b [[a.1], [a.2.1, a.2.2]]
                      (profCompMk [_, _] q (.cons r₁ (.cons r₂ .nil)))
                  exact congrArg (fun u => α.mul.app b [[a.1], [a.2.1, a.2.2]]
                    (profCompMk [_, _] q (.cons u (.cons r₂ .nil)))) (α.unit_right_inv _ a.1 r₁))
    exact (hround (α.mulInv.app b [[a.1], [a.2.1, a.2.2]] t)).trans (α.mul_right_inv b [[a.1], [a.2.1, a.2.2]] t)

/-- Helper unpacking `(profComp α.act (profList α.act)).rel b [[], [a₂]]` into `P_α ∘ (J_α × Id)`. -/
private def unpackLUnit {A : SmallCat} (α : PseudoSAlg A) (b : A.Obj)
    (a : (catProd catUnit A).Obj) :
    (profComp α.act (profList α.act)).rel b [[], [a.2]] →
    (profComp (algP α) (profProd (algJ α) (profId A))).rel b a :=
  profCompLift (Q := α.act) (P := profList α.act)
    (fun xs q r =>
      elimListRel2 (P := α.act)
        (motive := fun xs _ => α.act.rel b xs → (profComp (algP α) (profProd (algJ α) (profId A))).rel b a)
        (fun x₁ x₂ r₁ r₂ q' =>
          profCompMk (Q := algP α) (P := profProd (algJ α) (profId A))
            (x₁, x₂) q' (r₁, α.unitInv.app x₂ a.2 r₂))
        r q)
    (fun {xs xs'} f q r => by
      cases r with
      | cons r₁ r' =>
        cases r' with
        | cons r₂ r'' =>
          cases r'' with
          | nil =>
            cases f with
            | cons f₁ f' =>
              cases f' with
              | cons f₂ f'' =>
                cases f'' with
                | nil =>
                  change profCompMk (Q := algP α) (P := profProd (algJ α) (profId A)) (c := b) (a := a)
                      (_, _) q (α.act.lmap f₁ r₁, α.unitInv.app _ a.2 (α.act.lmap f₂ r₂)) =
                    profCompMk (Q := algP α) (P := profProd (algJ α) (profId A)) (c := b) (a := a)
                      (_, _) (α.act.rmap (.cons f₁ (.cons f₂ .nil)) q) (r₁, α.unitInv.app _ a.2 r₂)
                  exact (congrArg (fun u => profCompMk (Q := algP α) (P := profProd (algJ α) (profId A))
                      (c := b) (a := a) (_, _) q (α.act.lmap f₁ r₁, u)) (α.unitInv.nat_l f₂ r₂)).trans
                    (profComp_step (Q := algP α) (P := profProd (algJ α) (profId A)) (c := b) (a := a)
                      (b := (_, _)) (b' := (_, _)) (f₁, f₂) q (r₁, α.unitInv.app _ a.2 r₂)))

/-- Left unitor isomorphism: `P_α ∘ (J_α × Id) ≅ profIdLUnit A`. -/
private def algLUnit {A : SmallCat} (α : PseudoSAlg A) :
    ProfIso (profComp (algP α) (profProd (algJ α) (profId A))) (profIdLUnit A) where
  toHom := {
    app := fun b a =>
      profCompLift (Q := algP α) (P := profProd (algJ α) (profId A))
        (fun x q pr =>
          α.unitInv.app b a.2
            (α.mul.app b [[], [a.2]]
              (profCompMk [x.1, x.2] q (.cons pr.1 (.cons (α.unit.app x.2 a.2 pr.2) .nil)))))
        (fun {x x'} f q pr => by
          have hu : α.unit.app x.2 a.2 (A.comp f.2 pr.2) =
              α.act.lmap f.2 (α.unit.app x'.2 a.2 pr.2) :=
            α.unit.nat_l f.2 pr.2
          change α.unitInv.app b a.2
              (α.mul.app b [[], [a.2]]
                (profCompMk [x.1, x.2] q (.cons (α.act.lmap f.1 pr.1) (.cons (α.unit.app x.2 a.2 (A.comp f.2 pr.2)) .nil)))) =
            α.unitInv.app b a.2
              (α.mul.app b [[], [a.2]]
                (profCompMk [x'.1, x'.2] (α.act.rmap (.cons f.1 (.cons f.2 .nil)) q)
                  (.cons pr.1 (.cons (α.unit.app x'.2 a.2 pr.2) .nil))))
          rw [hu]
          exact congrArg (fun z => α.unitInv.app b a.2 (α.mul.app b [[], [a.2]] z))
            (profComp_step (Q := α.act) (P := profList α.act) (.cons f.1 (.cons f.2 .nil)) q
              (.cons pr.1 (.cons (α.unit.app x'.2 a.2 pr.2) .nil))))
    nat_l := fun {b' b a} g y => by
      revert y
      exact Quot.ind (fun s => by
        have hm := α.mul.nat_l g (profCompMk (Q := α.act) (P := profList α.act) (c := b) (a := [[], [a.2]])
          [s.1.1, s.1.2] s.2.1 (.cons s.2.2.1 (.cons (α.unit.app s.1.2 a.2 s.2.2.2) .nil)))
        change α.unitInv.app b' a.2
            (α.mul.app b' [[], [a.2]]
              (profCompMk [s.1.1, s.1.2] (α.act.lmap g s.2.1)
                (.cons s.2.2.1 (.cons (α.unit.app s.1.2 a.2 s.2.2.2) .nil)))) =
          A.comp g (α.unitInv.app b a.2
            (α.mul.app b [[], [a.2]]
              (profCompMk [s.1.1, s.1.2] s.2.1
                (.cons s.2.2.1 (.cons (α.unit.app s.1.2 a.2 s.2.2.2) .nil)))))
        exact (congrArg (α.unitInv.app b' a.2) hm).trans (α.unitInv.nat_l g _))
    nat_r := fun {b a a'} f y => by
      revert y
      exact Quot.ind (fun s => by
        change α.unitInv.app b a'.2
            (α.mul.app b [[], [a'.2]]
              (profCompMk [s.1.1, s.1.2] s.2.1
                (.cons s.2.2.1 (.cons (α.unit.app s.1.2 a'.2 (A.comp s.2.2.2 f.2)) .nil)))) =
          A.comp (α.unitInv.app b a.2
            (α.mul.app b [[], [a.2]]
              (profCompMk [s.1.1, s.1.2] s.2.1 (.cons s.2.2.1 (.cons (α.unit.app s.1.2 a.2 s.2.2.2) .nil))))) f.2
        have hu : α.unit.app s.1.2 a'.2 (A.comp s.2.2.2 f.2) =
            α.act.rmap (.cons f.2 .nil) (α.unit.app s.1.2 a.2 s.2.2.2) :=
          α.unit.nat_r f.2 s.2.2.2
        rw [hu]
        have hm := α.mul.nat_r (.cons .nil (.cons (.cons f.2 .nil) .nil))
          (profCompMk (Q := α.act) (P := profList α.act) (c := b) (a := [[], [a.2]]) [s.1.1, s.1.2] s.2.1
            (.cons s.2.2.1 (.cons (α.unit.app s.1.2 a.2 s.2.2.2) .nil)))
        have hid_lhs : α.unitInv.app b a'.2
            (α.mul.app b [[], [a'.2]]
              (profCompMk [s.1.1, s.1.2] s.2.1
                (.cons s.2.2.1 (.cons (α.act.rmap (.cons f.2 .nil) (α.unit.app s.1.2 a.2 s.2.2.2)) .nil)))) =
            α.unitInv.app b a'.2
              (α.mul.app b [[], [a'.2]]
                (profCompMk [s.1.1, s.1.2] s.2.1
                  (.cons (α.act.rmap ListHom.nil s.2.2.1) (.cons (α.act.rmap (.cons f.2 .nil) (α.unit.app s.1.2 a.2 s.2.2.2)) .nil)))) :=
          congrArg (fun u => α.unitInv.app b a'.2
            (α.mul.app b [[], [a'.2]]
              (profCompMk [s.1.1, s.1.2] s.2.1
                (.cons u (.cons (α.act.rmap (.cons f.2 .nil) (α.unit.app s.1.2 a.2 s.2.2.2)) .nil)))))
            (α.act.rmap_id s.2.2.1).symm
        exact (hid_lhs.trans (congrArg (α.unitInv.app b a'.2) hm)).trans (α.unitInv.nat_r f.2 _))
  }
  invHom := {
    app := fun b a h => unpackLUnit α b a (α.mulInv.app b [[], [a.2]] (α.unit.app b a.2 h))
    nat_l := fun {b' b a} g h => by
      have hu := α.unit.nat_l g h
      have hm := α.mulInv.nat_l (a := [[], [a.2]]) g (α.unit.app b a.2 h)
      dsimp only [profIdLUnit, profId, restrictEta, restrictMu] at hu hm ⊢
      rw [hu, hm]
      generalize α.mulInv.app b [[], [a.2]] (α.unit.app b a.2 h) = y
      revert y
      exact Quot.ind (fun s => by
        cases s with
        | mk xs qr =>
          cases qr with
          | mk q r =>
            cases r with
            | cons r₁ r' =>
              cases r' with
              | cons r₂ r'' =>
                cases r'' with
                | nil =>
                  dsimp only [unpackLUnit, profComp, profCompLift, elimListRel2, algP]
                  rfl)
    nat_r := fun {b a a'} f h => by
      have hu := α.unit.nat_r f.2 h
      have hm := α.mulInv.nat_r (b := b) (.cons .nil (.cons (.cons f.2 .nil) .nil)) (α.unit.app b a.2 h)
      dsimp only [profIdLUnit, profId, restrictEta, restrictMu, ListHom.flatten, ListHom.append] at hu hm ⊢
      rw [hu, hm]
      generalize α.mulInv.app b [[], [a.2]] (α.unit.app b a.2 h) = y
      revert y
      exact Quot.ind (fun s => by
        cases s with
        | mk xs qr =>
          cases qr with
          | mk q r =>
            cases r with
            | cons r₁ r' =>
              cases r' with
              | cons r₂ r'' =>
                cases r'' with
                | nil =>
                  change profCompMk (Q := algP α) (P := profProd (algJ α) (profId A)) (c := b) (a := a')
                      (_, _) q (α.act.rmap ListHom.nil r₁, α.unitInv.app _ a'.2 (α.act.rmap (.cons f.2 .nil) r₂)) =
                    profCompMk (Q := algP α) (P := profProd (algJ α) (profId A)) (c := b) (a := a')
                      (_, _) q (r₁, A.comp (α.unitInv.app _ a.2 r₂) f.2)
                  exact congrArg (profCompMk (Q := algP α) (P := profProd (algJ α) (profId A)) (c := b) (a := a') (_, _) q)
                    (Prod.ext (α.act.rmap_id r₁) (α.unitInv.nat_r f.2 r₂)))
  }
  left_inv := fun b a y => by
    revert y
    exact Quot.ind (fun s => by
      have hu := α.unit_right_inv b a.2
        (α.mul.app b [[], [a.2]]
          (profCompMk (Q := α.act) (P := profList α.act) [s.1.1, s.1.2] s.2.1
            (.cons s.2.2.1 (.cons (α.unit.app s.1.2 a.2 s.2.2.2) .nil))))
      have hm := α.mul_left_inv b [[], [a.2]]
        (profCompMk (Q := α.act) (P := profList α.act) [s.1.1, s.1.2] s.2.1
          (.cons s.2.2.1 (.cons (α.unit.app s.1.2 a.2 s.2.2.2) .nil)))
      exact (congrArg (fun w => unpackLUnit α b a (α.mulInv.app b [[], [a.2]] w)) hu).trans
        ((congrArg (unpackLUnit α b a) hm).trans
          (congrArg (profCompMk (Q := algP α) (P := profProd (algJ α) (profId A)) (c := b) (a := a) s.1 s.2.1)
            (Prod.ext rfl (α.unit_left_inv s.1.2 a.2 s.2.2.2)))))
  right_inv := fun b a h => by
    have hround : ∀ y : (profComp α.act (profList α.act)).rel b [[], [a.2]],
        profCompLift (Q := algP α) (P := profProd (algJ α) (profId A)) (c := b) (a := a)
          (fun x q pr =>
            α.unitInv.app b a.2
              (α.mul.app b [[], [a.2]]
                (profCompMk [x.1, x.2] q (.cons pr.1 (.cons (α.unit.app x.2 a.2 pr.2) .nil)))))
          (fun {x x'} f q pr => by
            have hu : α.unit.app x.2 a.2 (A.comp f.2 pr.2) =
                α.act.lmap f.2 (α.unit.app x'.2 a.2 pr.2) := α.unit.nat_l f.2 pr.2
            change α.unitInv.app b a.2
                (α.mul.app b [[], [a.2]]
                  (profCompMk [x.1, x.2] q (.cons (α.act.lmap f.1 pr.1) (.cons (α.unit.app x.2 a.2 (A.comp f.2 pr.2)) .nil)))) =
              α.unitInv.app b a.2
                (α.mul.app b [[], [a.2]]
                  (profCompMk [x'.1, x'.2] (α.act.rmap (.cons f.1 (.cons f.2 .nil)) q)
                    (.cons pr.1 (.cons (α.unit.app x'.2 a.2 pr.2) .nil))))
            rw [hu]
            exact congrArg (fun z => α.unitInv.app b a.2 (α.mul.app b [[], [a.2]] z))
              (profComp_step (Q := α.act) (P := profList α.act) (.cons f.1 (.cons f.2 .nil)) q
                (.cons pr.1 (.cons (α.unit.app x'.2 a.2 pr.2) .nil))))
          (unpackLUnit α b a y) = α.unitInv.app b a.2 (α.mul.app b [[], [a.2]] y) := by
      intro y
      revert y
      exact Quot.ind (fun s => by
        cases s with
        | mk xs qr =>
          cases qr with
          | mk q r =>
            cases r with
            | cons r₁ r' =>
              cases r' with
              | cons r₂ r'' =>
                cases r'' with
                | nil =>
                  change α.unitInv.app b a.2
                      (α.mul.app b [[], [a.2]]
                        (profCompMk [_, _] q (.cons r₁ (.cons (α.unit.app _ a.2 (α.unitInv.app _ a.2 r₂)) .nil)))) =
                    α.unitInv.app b a.2
                      (α.mul.app b [[], [a.2]]
                        (profCompMk [_, _] q (.cons r₁ (.cons r₂ .nil))))
                  exact congrArg (fun u => α.unitInv.app b a.2
                    (α.mul.app b [[], [a.2]] (profCompMk [_, _] q (.cons r₁ (.cons u .nil)))))
                    (α.unit_right_inv _ a.2 r₂))
    exact ((hround _).trans (congrArg (α.unitInv.app b a.2) (α.mul_right_inv b [[], [a.2]] (α.unit.app b a.2 h)))).trans
      (α.unit_left_inv b a.2 h)

/-- Helper unpacking `(profComp α.act (profList α.act)).rel b [[a₁], []]` into `P_α ∘ (Id × J_α)`. -/
private def unpackRUnit {A : SmallCat} (α : PseudoSAlg A) (b : A.Obj)
    (a : (catProd A catUnit).Obj) :
    (profComp α.act (profList α.act)).rel b [[a.1], []] →
    (profComp (algP α) (profProd (profId A) (algJ α))).rel b a :=
  profCompLift (Q := α.act) (P := profList α.act)
    (fun xs q r =>
      elimListRel2 (P := α.act)
        (motive := fun xs _ => α.act.rel b xs → (profComp (algP α) (profProd (profId A) (algJ α))).rel b a)
        (fun x₁ x₂ r₁ r₂ q' =>
          profCompMk (Q := algP α) (P := profProd (profId A) (algJ α))
            (x₁, x₂) q' (α.unitInv.app x₁ a.1 r₁, r₂))
        r q)
    (fun {xs xs'} f q r => by
      cases r with
      | cons r₁ r' =>
        cases r' with
        | cons r₂ r'' =>
          cases r'' with
          | nil =>
            cases f with
            | cons f₁ f' =>
              cases f' with
              | cons f₂ f'' =>
                cases f'' with
                | nil =>
                  change profCompMk (Q := algP α) (P := profProd (profId A) (algJ α)) (c := b) (a := a)
                      (_, _) q (α.unitInv.app _ a.1 (α.act.lmap f₁ r₁), α.act.lmap f₂ r₂) =
                    profCompMk (Q := algP α) (P := profProd (profId A) (algJ α)) (c := b) (a := a)
                      (_, _) (α.act.rmap (.cons f₁ (.cons f₂ .nil)) q) (α.unitInv.app _ a.1 r₁, r₂)
                  exact (congrArg (fun u => profCompMk (Q := algP α) (P := profProd (profId A) (algJ α))
                      (c := b) (a := a) (_, _) q (u, α.act.lmap f₂ r₂)) (α.unitInv.nat_l f₁ r₁)).trans
                    (profComp_step (Q := algP α) (P := profProd (profId A) (algJ α)) (c := b) (a := a)
                      (b := (_, _)) (b' := (_, _)) (f₁, f₂) q (α.unitInv.app _ a.1 r₁, r₂)))

/-- Right unitor isomorphism: `P_α ∘ (Id × J_α) ≅ profIdRUnit A`. -/
private def algRUnit {A : SmallCat} (α : PseudoSAlg A) :
    ProfIso (profComp (algP α) (profProd (profId A) (algJ α))) (profIdRUnit A) where
  toHom := {
    app := fun b a =>
      profCompLift (Q := algP α) (P := profProd (profId A) (algJ α))
        (fun x q pr =>
          α.unitInv.app b a.1
            (α.mul.app b [[a.1], []]
              (profCompMk [x.1, x.2] q (.cons (α.unit.app x.1 a.1 pr.1) (.cons pr.2 .nil)))))
        (fun {x x'} f q pr => by
          have hu : α.unit.app x.1 a.1 (A.comp f.1 pr.1) =
              α.act.lmap f.1 (α.unit.app x'.1 a.1 pr.1) :=
            α.unit.nat_l f.1 pr.1
          change α.unitInv.app b a.1
              (α.mul.app b [[a.1], []]
                (profCompMk [x.1, x.2] q (.cons (α.unit.app x.1 a.1 (A.comp f.1 pr.1)) (.cons (α.act.lmap f.2 pr.2) .nil)))) =
            α.unitInv.app b a.1
              (α.mul.app b [[a.1], []]
                (profCompMk [x'.1, x'.2] (α.act.rmap (.cons f.1 (.cons f.2 .nil)) q)
                  (.cons (α.unit.app x'.1 a.1 pr.1) (.cons pr.2 .nil))))
          rw [hu]
          exact congrArg (fun z => α.unitInv.app b a.1 (α.mul.app b [[a.1], []] z))
            (profComp_step (Q := α.act) (P := profList α.act) (.cons f.1 (.cons f.2 .nil)) q
              (.cons (α.unit.app x'.1 a.1 pr.1) (.cons pr.2 .nil))))
    nat_l := fun {b' b a} g y => by
      revert y
      exact Quot.ind (fun s => by
        have hm := α.mul.nat_l g (profCompMk (Q := α.act) (P := profList α.act) (c := b) (a := [[a.1], []])
          [s.1.1, s.1.2] s.2.1 (.cons (α.unit.app s.1.1 a.1 s.2.2.1) (.cons s.2.2.2 .nil)))
        change α.unitInv.app b' a.1
            (α.mul.app b' [[a.1], []]
              (profCompMk [s.1.1, s.1.2] (α.act.lmap g s.2.1)
                (.cons (α.unit.app s.1.1 a.1 s.2.2.1) (.cons s.2.2.2 .nil)))) =
          A.comp g (α.unitInv.app b a.1
            (α.mul.app b [[a.1], []]
              (profCompMk [s.1.1, s.1.2] s.2.1
                (.cons (α.unit.app s.1.1 a.1 s.2.2.1) (.cons s.2.2.2 .nil)))))
        exact (congrArg (α.unitInv.app b' a.1) hm).trans (α.unitInv.nat_l g _))
    nat_r := fun {b a a'} f y => by
      revert y
      exact Quot.ind (fun s => by
        change α.unitInv.app b a'.1
            (α.mul.app b [[a'.1], []]
              (profCompMk [s.1.1, s.1.2] s.2.1
                (.cons (α.unit.app s.1.1 a'.1 (A.comp s.2.2.1 f.1)) (.cons s.2.2.2 .nil)))) =
          A.comp (α.unitInv.app b a.1
            (α.mul.app b [[a.1], []]
              (profCompMk [s.1.1, s.1.2] s.2.1 (.cons (α.unit.app s.1.1 a.1 s.2.2.1) (.cons s.2.2.2 .nil))))) f.1
        have hu : α.unit.app s.1.1 a'.1 (A.comp s.2.2.1 f.1) =
            α.act.rmap (.cons f.1 .nil) (α.unit.app s.1.1 a.1 s.2.2.1) :=
          α.unit.nat_r f.1 s.2.2.1
        rw [hu]
        have hm := α.mul.nat_r (.cons (.cons f.1 .nil) (.cons .nil .nil))
          (profCompMk (Q := α.act) (P := profList α.act) (c := b) (a := [[a.1], []]) [s.1.1, s.1.2] s.2.1
            (.cons (α.unit.app s.1.1 a.1 s.2.2.1) (.cons s.2.2.2 .nil)))
        have hid_lhs : α.unitInv.app b a'.1
            (α.mul.app b [[a'.1], []]
              (profCompMk [s.1.1, s.1.2] s.2.1
                (.cons (α.act.rmap (.cons f.1 .nil) (α.unit.app s.1.1 a.1 s.2.2.1)) (.cons s.2.2.2 .nil)))) =
            α.unitInv.app b a'.1
              (α.mul.app b [[a'.1], []]
                (profCompMk [s.1.1, s.1.2] s.2.1
                  (.cons (α.act.rmap (.cons f.1 .nil) (α.unit.app s.1.1 a.1 s.2.2.1)) (.cons (α.act.rmap ListHom.nil s.2.2.2) .nil)))) :=
          congrArg (fun u => α.unitInv.app b a'.1
            (α.mul.app b [[a'.1], []]
              (profCompMk [s.1.1, s.1.2] s.2.1
                (.cons (α.act.rmap (.cons f.1 .nil) (α.unit.app s.1.1 a.1 s.2.2.1)) (.cons u .nil)))))
            (α.act.rmap_id s.2.2.2).symm
        exact (hid_lhs.trans (congrArg (α.unitInv.app b a'.1) hm)).trans (α.unitInv.nat_r f.1 _))
  }
  invHom := {
    app := fun b a h => unpackRUnit α b a (α.mulInv.app b [[a.1], []] (α.unit.app b a.1 h))
    nat_l := fun {b' b a} g h => by
      have hu := α.unit.nat_l g h
      have hm := α.mulInv.nat_l (a := [[a.1], []]) g (α.unit.app b a.1 h)
      dsimp only [profIdRUnit, profId, restrictEta, restrictMu] at hu hm ⊢
      rw [hu, hm]
      generalize α.mulInv.app b [[a.1], []] (α.unit.app b a.1 h) = y
      revert y
      exact Quot.ind (fun s => by
        cases s with
        | mk xs qr =>
          cases qr with
          | mk q r =>
            cases r with
            | cons r₁ r' =>
              cases r' with
              | cons r₂ r'' =>
                cases r'' with
                | nil =>
                  dsimp only [unpackRUnit, profComp, profCompLift, elimListRel2, algP]
                  rfl)
    nat_r := fun {b a a'} f h => by
      have hu := α.unit.nat_r f.1 h
      have hm := α.mulInv.nat_r (b := b) (.cons (.cons f.1 .nil) (.cons .nil .nil)) (α.unit.app b a.1 h)
      dsimp only [profIdRUnit, profId, restrictEta, restrictMu, ListHom.flatten, ListHom.append] at hu hm ⊢
      rw [hu, hm]
      generalize α.mulInv.app b [[a.1], []] (α.unit.app b a.1 h) = y
      revert y
      exact Quot.ind (fun s => by
        cases s with
        | mk xs qr =>
          cases qr with
          | mk q r =>
            cases r with
            | cons r₁ r' =>
              cases r' with
              | cons r₂ r'' =>
                cases r'' with
                | nil =>
                  change profCompMk (Q := algP α) (P := profProd (profId A) (algJ α)) (c := b) (a := a')
                      (_, _) q (α.unitInv.app _ a'.1 (α.act.rmap (.cons f.1 .nil) r₁), α.act.rmap ListHom.nil r₂) =
                    profCompMk (Q := algP α) (P := profProd (profId A) (algJ α)) (c := b) (a := a')
                      (_, _) q (A.comp (α.unitInv.app _ a.1 r₁) f.1, r₂)
                  exact congrArg (profCompMk (Q := algP α) (P := profProd (profId A) (algJ α)) (c := b) (a := a') (_, _) q)
                    (Prod.ext (α.unitInv.nat_r f.1 r₁) (α.act.rmap_id r₂)))
  }
  left_inv := fun b a y => by
    revert y
    exact Quot.ind (fun s => by
      have hu := α.unit_right_inv b a.1
        (α.mul.app b [[a.1], []]
          (profCompMk (Q := α.act) (P := profList α.act) [s.1.1, s.1.2] s.2.1
            (.cons (α.unit.app s.1.1 a.1 s.2.2.1) (.cons s.2.2.2 .nil))))
      have hm := α.mul_left_inv b [[a.1], []]
        (profCompMk (Q := α.act) (P := profList α.act) [s.1.1, s.1.2] s.2.1
          (.cons (α.unit.app s.1.1 a.1 s.2.2.1) (.cons s.2.2.2 .nil)))
      exact (congrArg (fun w => unpackRUnit α b a (α.mulInv.app b [[a.1], []] w)) hu).trans
        ((congrArg (unpackRUnit α b a) hm).trans
          (congrArg (profCompMk (Q := algP α) (P := profProd (profId A) (algJ α)) (c := b) (a := a) s.1 s.2.1)
            (Prod.ext (α.unit_left_inv s.1.1 a.1 s.2.2.1) rfl))))
  right_inv := fun b a h => by
    have hround : ∀ y : (profComp α.act (profList α.act)).rel b [[a.1], []],
        profCompLift (Q := algP α) (P := profProd (profId A) (algJ α)) (c := b) (a := a)
          (fun x q pr =>
            α.unitInv.app b a.1
              (α.mul.app b [[a.1], []]
                (profCompMk [x.1, x.2] q (.cons (α.unit.app x.1 a.1 pr.1) (.cons pr.2 .nil)))))
          (fun {x x'} f q pr => by
            have hu : α.unit.app x.1 a.1 (A.comp f.1 pr.1) =
                α.act.lmap f.1 (α.unit.app x'.1 a.1 pr.1) := α.unit.nat_l f.1 pr.1
            change α.unitInv.app b a.1
                (α.mul.app b [[a.1], []]
                  (profCompMk [x.1, x.2] q (.cons (α.unit.app x.1 a.1 (A.comp f.1 pr.1)) (.cons (α.act.lmap f.2 pr.2) .nil)))) =
              α.unitInv.app b a.1
                (α.mul.app b [[a.1], []]
                  (profCompMk [x'.1, x'.2] (α.act.rmap (.cons f.1 (.cons f.2 .nil)) q)
                    (.cons (α.unit.app x'.1 a.1 pr.1) (.cons pr.2 .nil))))
            rw [hu]
            exact congrArg (fun z => α.unitInv.app b a.1 (α.mul.app b [[a.1], []] z))
              (profComp_step (Q := α.act) (P := profList α.act) (.cons f.1 (.cons f.2 .nil)) q
                (.cons (α.unit.app x'.1 a.1 pr.1) (.cons pr.2 .nil))))
          (unpackRUnit α b a y) = α.unitInv.app b a.1 (α.mul.app b [[a.1], []] y) := by
      intro y
      revert y
      exact Quot.ind (fun s => by
        cases s with
        | mk xs qr =>
          cases qr with
          | mk q r =>
            cases r with
            | cons r₁ r' =>
              cases r' with
              | cons r₂ r'' =>
                cases r'' with
                | nil =>
                  change α.unitInv.app b a.1
                      (α.mul.app b [[a.1], []]
                        (profCompMk [_, _] q (.cons (α.unit.app _ a.1 (α.unitInv.app _ a.1 r₁)) (.cons r₂ .nil)))) =
                    α.unitInv.app b a.1
                      (α.mul.app b [[a.1], []]
                        (profCompMk [_, _] q (.cons r₁ (.cons r₂ .nil))))
                  exact congrArg (fun u => α.unitInv.app b a.1
                    (α.mul.app b [[a.1], []] (profCompMk [_, _] q (.cons u (.cons r₂ .nil)))))
                    (α.unit_right_inv _ a.1 r₁))
    exact ((hround _).trans (congrArg (α.unitInv.app b a.1) (α.mul_right_inv b [[a.1], []] (α.unit.app b a.1 h)))).trans
      (α.unit_left_inv b a.1 h)

/-- Every pseudo `S̄`-algebra in `Prof` canonically induces a promonoidal category. -/
private def toPromon {A : SmallCat} (α : PseudoSAlg A) : PromonoidalCat A where
  J := algJ α
  P := algP α
  assoc := profIsoTrans (algAssocLeft α) (profIsoSymm (algAssocRight α))
  lunit := algLUnit α
  runit := algRUnit α

/-- Unpack `(profComp β.act (profList p)).rel b []` to `β.act.rel b []`. -/
private def unpackPhi0 {A B : SmallCat} {β : PseudoSAlg B} {p : Prof A B} (b : B.Obj) :
    (profComp β.act (profList p)).rel b [] → β.act.rel b [] :=
  profCompLift (Q := β.act) (P := profList p)
    (fun bs q r => elimListRel0 (motive := fun bs _ => β.act.rel b bs → β.act.rel b []) (fun q' => q') r q)
    (fun {bs bs'} f q r => by
      cases r with
      | nil =>
        cases f with
        | nil => exact (β.act.rmap_id q).symm)

/-- Unpack `(profComp β.act (profList p)).rel b [a₁, a₂]` to `(profComp (algP β) (profProd p p)).rel b (a₁, a₂)`. -/
private def unpackPhi2 {A B : SmallCat} {β : PseudoSAlg B} {p : Prof A B} (b : B.Obj)
    (a : (catProd A A).Obj) :
    (profComp β.act (profList p)).rel b [a.1, a.2] →
    (profComp (algP β) (profProd p p)).rel b a :=
  profCompLift (Q := β.act) (P := profList p)
    (fun bs q r =>
      elimListRel2
        (motive := fun bs _ => β.act.rel b bs → (profComp (algP β) (profProd p p)).rel b a)
        (fun b₁ b₂ p₁ p₂ q' =>
          profCompMk (Q := algP β) (P := profProd p p) (b₁, b₂) q' (p₁, p₂))
        r q)
    (fun {bs bs'} f q r => by
      cases r with
      | cons p₁ r' =>
        cases r' with
        | cons p₂ r'' =>
          cases r'' with
          | nil =>
            cases f with
            | cons f₁ f' =>
              cases f' with
              | cons f₂ f'' =>
                cases f'' with
                | nil =>
                  change profCompMk (Q := algP β) (P := profProd p p) (c := b) (a := a) (_, _) q (p.lmap f₁ p₁, p.lmap f₂ p₂) =
                    profCompMk (Q := algP β) (P := profProd p p) (c := b) (a := a) (_, _) (β.act.rmap (.cons f₁ (.cons f₂ .nil)) q) (p₁, p₂)
                  exact profComp_step (Q := algP β) (P := profProd p p) (c := b) (a := a)
                    (b := (_, _)) (b' := (_, _)) (f₁, f₂) q (p₁, p₂))

/-- Every pseudo `S̄`-algebra morphism induces a strong promonoidal profunctor. -/
private def pseudoMorToStrongPromon {A B : SmallCat} {α : PseudoSAlg A} {β : PseudoSAlg B}
    {p : Prof A B} (m : PseudoSAlgMor α β p) :
    StrongPromonProf (toPromon α) (toPromon β) p where
  phi0 := {
    toHom := {
      app := fun b _ j =>
        profCompLift (Q := p) (P := α.act)
          (fun a pa ja => profCompMk (Q := p) (P := algJ α) a pa ja)
          (fun f pa ja => profComp_step (Q := p) (P := algJ α) f pa ja)
          (m.phi.toHom.app b [] (profCompMk [] j .nil))
      nat_l := fun g j => by
        have hm := m.phi.toHom.nat_l g (profCompMk (Q := β.act) (P := profList p) [] j .nil)
        dsimp only [profComp] at hm
        change profCompLift (Q := p) (P := α.act) _ _ (m.phi.toHom.app _ [] (profCompMk [] (β.act.lmap g j) .nil)) = _
        rw [hm]
        generalize m.phi.toHom.app _ [] (profCompMk [] j .nil) = y
        revert y
        exact Quot.ind (fun _ => rfl)
      nat_r := fun {_ a a'} _ j => by
        cases a; cases a'
        dsimp only [profComp, toPromon, algJ]
        generalize m.phi.toHom.app _ [] (profCompMk [] j .nil) = y
        revert y
        exact Quot.ind (fun _ => rfl)
    }
    invHom := {
      app := fun b _ z =>
        unpackPhi0 b
          (m.phi.invHom.app b []
            (profCompLift (Q := p) (P := algJ α)
              (fun a pa ja => profCompMk (Q := p) (P := α.act) a pa ja)
              (fun f pa ja => profComp_step (Q := p) (P := α.act) f pa ja) z))
      nat_l := fun g z => by
        revert z
        exact Quot.ind (fun s => by
          dsimp only [profComp, profCompLift, toPromon, algJ]
          have hm := m.phi.invHom.nat_l g (profCompMk (Q := p) (P := α.act) s.1 s.2.1 s.2.2)
          dsimp only [profComp] at hm
          rw [hm]
          generalize m.phi.invHom.app _ [] (profCompMk s.1 s.2.1 s.2.2) = y
          revert y
          exact Quot.ind (fun t => by
            cases t with
            | mk bs qr =>
              cases qr with
              | mk _ r =>
                cases r with
                | nil => rfl))
      nat_r := fun {_ a a'} _ z => by
        cases a; cases a'
        revert z
        exact Quot.ind (fun _ => rfl)
    }
    left_inv := fun b u j => by
      cases u
      have h1 : ∀ y : (profComp p α.act).rel b [],
          profCompLift (Q := p) (P := algJ α) (c := b) (a := PUnit.unit)
            (fun a pa ja => profCompMk (Q := p) (P := α.act) a pa ja)
            (fun f pa ja => profComp_step (Q := p) (P := α.act) f pa ja)
            (profCompLift (Q := p) (P := α.act) (c := b) (a := [])
              (fun a pa ja => profCompMk (Q := p) (P := algJ α) a pa ja)
              (fun f pa ja => profComp_step (Q := p) (P := algJ α) f pa ja) y) = y := by
        intro y; revert y; exact Quot.ind (fun _ => rfl)
      exact (congrArg (fun w => unpackPhi0 b (m.phi.invHom.app b [] w)) (h1 _)).trans
        (congrArg (unpackPhi0 b) (m.phi.left_inv b [] (profCompMk [] j .nil)))
    right_inv := fun b u z => by
      cases u
      have h2 : ∀ y : (profComp β.act (profList p)).rel b [],
          profCompMk (Q := β.act) (P := profList p) [] (unpackPhi0 b y) .nil = y := by
        intro y; revert y
        exact Quot.ind (fun s => by
          cases s with
          | mk bs qr =>
            cases qr with
            | mk _ r =>
              cases r with
              | nil => rfl)
      have h3 : profCompLift (Q := p) (P := α.act) (c := b) (a := [])
          (fun a pa ja => profCompMk (Q := p) (P := algJ α) (a := PUnit.unit) a pa ja)
          (fun f pa ja => profComp_step (Q := p) (P := algJ α) (a := PUnit.unit) f pa ja)
          (m.phi.toHom.app b []
            (profCompMk (Q := β.act) (P := profList p) []
              (unpackPhi0 b (m.phi.invHom.app b []
                (profCompLift (Q := p) (P := algJ α) (c := b) (a := PUnit.unit)
                  (fun a pa ja => profCompMk (Q := p) (P := α.act) (a := []) a pa ja)
                  (fun f pa ja => profComp_step (Q := p) (P := α.act) (a := []) f pa ja) z))) .nil)) =
          profCompLift (Q := p) (P := α.act) (c := b) (a := [])
            (fun a pa ja => profCompMk (Q := p) (P := algJ α) (a := PUnit.unit) a pa ja)
            (fun f pa ja => profComp_step (Q := p) (P := algJ α) (a := PUnit.unit) f pa ja)
            (profCompLift (Q := p) (P := algJ α) (c := b) (a := PUnit.unit)
              (fun a pa ja => profCompMk (Q := p) (P := α.act) (a := []) a pa ja)
              (fun f pa ja => profComp_step (Q := p) (P := α.act) (a := []) f pa ja) z) := by
        exact congrArg (profCompLift (Q := p) (P := α.act) (c := b) (a := [])
          (fun a pa ja => profCompMk (Q := p) (P := algJ α) (a := PUnit.unit) a pa ja)
          (fun f pa ja => profComp_step (Q := p) (P := algJ α) (a := PUnit.unit) f pa ja))
          ((congrArg (m.phi.toHom.app b []) (h2 _)).trans (m.phi.right_inv b [] _))
      dsimp only
      refine h3.trans ?_
      clear h3
      revert z
      exact Quot.ind (fun _ => rfl)
  }
  phi2 := {
    toHom := {
      app := fun b a z =>
        profCompLift (Q := p) (P := α.act)
          (fun a₀ pa₀ ma₀ => profCompMk (Q := p) (P := algP α) a₀ pa₀ ma₀)
          (fun f pa₀ ma₀ => profComp_step (Q := p) (P := algP α) f pa₀ ma₀)
          (m.phi.toHom.app b [a.1, a.2]
            (profCompLift (Q := algP β) (P := profProd p p)
              (fun bs q ps => profCompMk (Q := β.act) (P := profList p) [bs.1, bs.2] q (.cons ps.1 (.cons ps.2 .nil)))
              (fun f q ps => profComp_step (Q := β.act) (P := profList p) (.cons f.1 (.cons f.2 .nil)) q (.cons ps.1 (.cons ps.2 .nil)))
              z))
      nat_l := fun {b' b a} g z => by
        revert z
        exact Quot.ind (fun s => by
          dsimp only [profComp, profCompLift, toPromon, algP]
          have hm := m.phi.toHom.nat_l g (profCompMk (Q := β.act) (P := profList p) (c := b) (a := [a.1, a.2])
            [s.1.1, s.1.2] s.2.1 (.cons s.2.2.1 (.cons s.2.2.2 .nil)))
          dsimp only [profComp] at hm
          rw [hm]
          generalize m.phi.toHom.app b [a.1, a.2] (profCompMk [s.1.1, s.1.2] s.2.1 (.cons s.2.2.1 (.cons s.2.2.2 .nil))) = y
          revert y
          exact Quot.ind (fun _ => rfl))
      nat_r := fun {b a a'} f z => by
        revert z
        exact Quot.ind (fun s => by
          have hm := m.phi.toHom.nat_r (.cons f.1 (.cons f.2 .nil))
            (profCompMk (Q := β.act) (P := profList p) (c := b) (a := [a.1, a.2])
              [s.1.1, s.1.2] s.2.1 (.cons s.2.2.1 (.cons s.2.2.2 .nil)))
          change profCompLift (Q := p) (P := α.act) (c := b) (a := [a'.1, a'.2])
              (fun a₀ pa₀ ma₀ => profCompMk (Q := p) (P := algP α) a₀ pa₀ ma₀)
              (fun f pa₀ ma₀ => profComp_step (Q := p) (P := algP α) f pa₀ ma₀)
              (m.phi.toHom.app b [a'.1, a'.2]
                ((profComp β.act (profList p)).rmap (.cons f.1 (.cons f.2 .nil))
                  (profCompMk [s.1.1, s.1.2] s.2.1 (.cons s.2.2.1 (.cons s.2.2.2 .nil))))) = _
          rw [hm]
          dsimp only [profComp, profCompLift, toPromon, algP]
          generalize m.phi.toHom.app b [a.1, a.2] (profCompMk [s.1.1, s.1.2] s.2.1 (.cons s.2.2.1 (.cons s.2.2.2 .nil))) = y
          revert y
          exact Quot.ind (fun _ => rfl))
    }
    invHom := {
      app := fun b a z =>
        unpackPhi2 b a
          (m.phi.invHom.app b [a.1, a.2]
            (profCompLift (Q := p) (P := algP α)
              (fun a₀ pa₀ ma₀ => profCompMk (Q := p) (P := α.act) a₀ pa₀ ma₀)
              (fun f pa₀ ma₀ => profComp_step (Q := p) (P := α.act) f pa₀ ma₀)
              z))
      nat_l := fun {b' b a} g z => by
        revert z
        exact Quot.ind (fun s => by
          dsimp only [profComp, profCompLift, toPromon, algP]
          have hm := m.phi.invHom.nat_l g (profCompMk (Q := p) (P := α.act) (c := b) (a := [a.1, a.2]) s.1 s.2.1 s.2.2)
          dsimp only [profComp] at hm
          rw [hm]
          generalize m.phi.invHom.app b [a.1, a.2] (profCompMk s.1 s.2.1 s.2.2) = y
          revert y
          exact Quot.ind (fun t => by
            cases t with
            | mk bs qr =>
              cases qr with
              | mk _ r =>
                cases r with
                | cons _ r' =>
                  cases r' with
                  | cons _ r'' =>
                    cases r'' with
                    | nil =>
                      dsimp only [unpackPhi2, profComp, profCompLift, elimListRel2, algP]
                      rfl))
      nat_r := fun {b a a'} f z => by
        revert z
        exact Quot.ind (fun s => by
          have hm := m.phi.invHom.nat_r (.cons f.1 (.cons f.2 .nil))
            (profCompMk (Q := p) (P := α.act) (c := b) (a := [a.1, a.2]) s.1 s.2.1 s.2.2)
          change unpackPhi2 b a'
              (m.phi.invHom.app b [a'.1, a'.2]
                ((profComp p α.act).rmap (.cons f.1 (.cons f.2 .nil))
                  (profCompMk s.1 s.2.1 s.2.2))) = _
          rw [hm]
          dsimp only [profComp, profCompLift, toPromon, algP]
          generalize m.phi.invHom.app b [a.1, a.2] (profCompMk s.1 s.2.1 s.2.2) = y
          revert y
          exact Quot.ind (fun t => by
            cases t with
            | mk bs qr =>
              cases qr with
              | mk _ r =>
                cases r with
                | cons _ r' =>
                  cases r' with
                  | cons _ r'' =>
                    cases r'' with
                    | nil => rfl))
    }
    left_inv := fun b a z => by
      have h1 : ∀ y : (profComp p α.act).rel b [a.1, a.2],
          profCompLift (Q := p) (P := algP α) (c := b) (a := a)
            (fun a₀ pa₀ ma₀ => profCompMk (Q := p) (P := α.act) a₀ pa₀ ma₀)
            (fun f pa₀ ma₀ => profComp_step (Q := p) (P := α.act) f pa₀ ma₀)
            (profCompLift (Q := p) (P := α.act) (c := b) (a := [a.1, a.2])
              (fun a₀ pa₀ ma₀ => profCompMk (Q := p) (P := algP α) a₀ pa₀ ma₀)
              (fun f pa₀ ma₀ => profComp_step (Q := p) (P := algP α) f pa₀ ma₀) y) = y := by
        intro y; revert y; exact Quot.ind (fun _ => rfl)
      have hmid : unpackPhi2 b a
          (m.phi.invHom.app b [a.1, a.2]
            (profCompLift (Q := p) (P := algP α) (c := b) (a := a)
              (fun a₀ pa₀ ma₀ => profCompMk (Q := p) (P := α.act) a₀ pa₀ ma₀)
              (fun f pa₀ ma₀ => profComp_step (Q := p) (P := α.act) f pa₀ ma₀)
              (profCompLift (Q := p) (P := α.act) (c := b) (a := [a.1, a.2])
                (fun a₀ pa₀ ma₀ => profCompMk (Q := p) (P := algP α) a₀ pa₀ ma₀)
                (fun f pa₀ ma₀ => profComp_step (Q := p) (P := algP α) f pa₀ ma₀)
                (m.phi.toHom.app b [a.1, a.2]
                  (profCompLift (Q := algP β) (P := profProd p p) (c := b) (a := a)
                    (fun bs q ps => profCompMk (Q := β.act) (P := profList p) [bs.1, bs.2] q (.cons ps.1 (.cons ps.2 .nil)))
                    (fun f q ps => profComp_step (Q := β.act) (P := profList p) (.cons f.1 (.cons f.2 .nil)) q (.cons ps.1 (.cons ps.2 .nil)))
                    z))))) =
          unpackPhi2 b a
            (profCompLift (Q := algP β) (P := profProd p p) (c := b) (a := a)
              (fun bs q ps => profCompMk (Q := β.act) (P := profList p) [bs.1, bs.2] q (.cons ps.1 (.cons ps.2 .nil)))
              (fun f q ps => profComp_step (Q := β.act) (P := profList p) (.cons f.1 (.cons f.2 .nil)) q (.cons ps.1 (.cons ps.2 .nil)))
              z) := by
        exact (congrArg (fun w => unpackPhi2 b a (m.phi.invHom.app b [a.1, a.2] w)) (h1 _)).trans
          (congrArg (unpackPhi2 b a) (m.phi.left_inv b [a.1, a.2] _))
      dsimp only
      refine hmid.trans ?_
      clear hmid
      revert z
      exact Quot.ind (fun s => by
        dsimp only [unpackPhi2, profCompLift, elimListRel2]
        rfl)
    right_inv := fun b a z => by
      have h2 : ∀ y : (profComp β.act (profList p)).rel b [a.1, a.2],
          profCompLift (Q := algP β) (P := profProd p p) (c := b) (a := a)
            (fun bs q ps => profCompMk (Q := β.act) (P := profList p) [bs.1, bs.2] q (.cons ps.1 (.cons ps.2 .nil)))
            (fun f q ps => profComp_step (Q := β.act) (P := profList p) (.cons f.1 (.cons f.2 .nil)) q (.cons ps.1 (.cons ps.2 .nil)))
            (unpackPhi2 b a y) = y := by
        intro y; revert y
        exact Quot.ind (fun s => by
          cases s with
          | mk bs qr =>
            cases qr with
            | mk _ r =>
              cases r with
              | cons _ r' =>
                cases r' with
                | cons _ r'' =>
                  cases r'' with
                  | nil => rfl)
      have hmid : profCompLift (Q := p) (P := α.act) (c := b) (a := [a.1, a.2])
          (fun a₀ pa₀ ma₀ => profCompMk (Q := p) (P := algP α) a₀ pa₀ ma₀)
          (fun f pa₀ ma₀ => profComp_step (Q := p) (P := algP α) f pa₀ ma₀)
          (m.phi.toHom.app b [a.1, a.2]
            (profCompLift (Q := algP β) (P := profProd p p) (c := b) (a := a)
              (fun bs q ps => profCompMk (Q := β.act) (P := profList p) [bs.1, bs.2] q (.cons ps.1 (.cons ps.2 .nil)))
              (fun f q ps => profComp_step (Q := β.act) (P := profList p) (.cons f.1 (.cons f.2 .nil)) q (.cons ps.1 (.cons ps.2 .nil)))
              (unpackPhi2 b a (m.phi.invHom.app b [a.1, a.2]
                (profCompLift (Q := p) (P := algP α) (c := b) (a := a)
                  (fun a₀ pa₀ ma₀ => profCompMk (Q := p) (P := α.act) a₀ pa₀ ma₀)
                  (fun f pa₀ ma₀ => profComp_step (Q := p) (P := α.act) f pa₀ ma₀) z))))) =
          profCompLift (Q := p) (P := α.act) (c := b) (a := [a.1, a.2])
            (fun a₀ pa₀ ma₀ => profCompMk (Q := p) (P := algP α) a₀ pa₀ ma₀)
            (fun f pa₀ ma₀ => profComp_step (Q := p) (P := algP α) f pa₀ ma₀)
            (profCompLift (Q := p) (P := algP α) (c := b) (a := a)
              (fun a₀ pa₀ ma₀ => profCompMk (Q := p) (P := α.act) a₀ pa₀ ma₀)
              (fun f pa₀ ma₀ => profComp_step (Q := p) (P := α.act) f pa₀ ma₀) z) := by
        exact congrArg (profCompLift (Q := p) (P := α.act) (c := b) (a := [a.1, a.2])
          (fun a₀ pa₀ ma₀ => profCompMk (Q := p) (P := algP α) a₀ pa₀ ma₀)
          (fun f pa₀ ma₀ => profComp_step (Q := p) (P := algP α) f pa₀ ma₀))
          ((congrArg (m.phi.toHom.app b [a.1, a.2]) (h2 _)).trans (m.phi.right_inv b [a.1, a.2] _))
      dsimp only
      refine hmid.trans ?_
      clear hmid
      revert z
      exact Quot.ind (fun _ => rfl)
  }

/-! ## Section 2: Day Convolution Equivalence (`LaxPromonProf ≃ LaxDayMonoidal` & Strong) -/

/-- Representable presheaf `y(a) : Psh A` given by `a' ↦ A.Hom a' a`. -/
private def yonedaPsh (A : SmallCat) (a : A.Obj) : Psh A where
  rel a' _ := A.Hom a' a
  lmap g f := A.comp g f
  rmap _ f := f
  lmap_id f := A.id_comp f
  rmap_id _ := rfl
  lmap_comp g f h := A.comp_assoc g f h
  rmap_comp _ _ _ := rfl
  lmap_rmap _ _ _ := rfl

/-- Yoneda lemma morphism `y(a) → F` corresponding to `x : F.rel a ()`. -/
private def yonedaHom {A : SmallCat} {F : Psh A} {a : A.Obj} (u : PUnit) (x : F.rel a u) :
    ProfHom (yonedaPsh A a) F where
  app a' u' f :=
    match u, u', x with
    | PUnit.unit, PUnit.unit, x => F.lmap f x
  nat_l g f := by
    cases u
    dsimp only [yonedaPsh]
    exact F.lmap_comp g f x
  nat_r _ _ := by
    cases u
    exact (F.rmap_id _).symm

/-- Push an element of `(profComp p M_A.P).rel b (a₁, a₂)` into `pshMap p (dayTensor M_A F G)` via `f₁, f₂`. -/
private def pushDayRHS {A B : SmallCat} (M_A : PromonoidalCat A) (p : Prof A B) (F G : Psh A)
    (b : B.Obj) (u : catUnit.Obj) (a₁ a₂ : A.Obj) (f₁ : F.rel a₁ u) (f₂ : G.rel a₂ u) :
    (profComp p M_A.P).rel b (a₁, a₂) → (pshMap p (dayTensor M_A F G)).rel b u :=
  profCompLift (Q := p) (P := M_A.P)
    (fun a pa ma =>
      profCompMk (Q := p) (P := dayTensor M_A F G) a pa
        (profCompMk (Q := M_A.P) (P := pshProd F G) (a₁, a₂) ma (f₁, f₂)))
    (fun f pa ma =>
      profComp_step (Q := p) (P := dayTensor M_A F G) f pa
        (profCompMk (Q := M_A.P) (P := pshProd F G) (a₁, a₂) ma (f₁, f₂)))

/-- Whisker a `phi2` morphism to a Day-convolution morphism on presheaves `F, G`. -/
private def whiskerPhi2 {A B : SmallCat} {M_A : PromonoidalCat A} {M_B : PromonoidalCat B}
    {p : Prof A B} (phi2 : ProfHom (profComp M_B.P (profProd p p)) (profComp p M_A.P))
    (F G : Psh A) :
    ProfHom (dayTensor M_B (pshMap p F) (pshMap p G)) (pshMap p (dayTensor M_A F G)) where
  app b u :=
    profCompLift (Q := M_B.P) (P := pshProd (pshMap p F) (pshMap p G))
      (fun bs q xy =>
        profCompLift (Q := p) (P := F)
          (fun a₁ p₁ f₁ =>
            profCompLift (Q := p) (P := G)
              (fun a₂ p₂ f₂ =>
                pushDayRHS M_A p F G b u a₁ a₂ f₁ f₂
                  (phi2.app b (a₁, a₂) (profCompMk (Q := M_B.P) (P := profProd p p) bs q (p₁, p₂))))
              (fun {a₂ a₂'} k₂ p₂ f₂ => by
                have hnat := phi2.nat_r (a := (a₁, a₂)) (a' := (a₁, a₂')) (f := (A.id a₁, k₂))
                  (profCompMk (Q := M_B.P) (P := profProd p p) (a := (a₁, a₂)) bs q (p₁, p₂))
                dsimp only [profComp, profProd] at hnat
                rw [p.rmap_id] at hnat
                refine Eq.trans ?_ (congrArg (pushDayRHS M_A p F G b u a₁ a₂' f₁ f₂) hnat.symm)
                have hpush : ∀ z : (profComp p M_A.P).rel b (a₁, a₂),
                    pushDayRHS M_A p F G b u a₁ a₂ f₁ (G.lmap k₂ f₂) z =
                    pushDayRHS M_A p F G b u a₁ a₂' f₁ f₂
                      ((profComp p M_A.P).rmap (a := (a₁, a₂)) (a' := (a₁, a₂')) (A.id a₁, k₂) z) := by
                  intro z; revert z
                  exact Quot.ind (fun s => by
                    dsimp only [pushDayRHS, profComp, profCompLift]
                    have h1 : (F.lmap (A.id a₁) f₁, G.lmap k₂ f₂) = (f₁, G.lmap k₂ f₂) :=
                      Prod.ext (F.lmap_id f₁) rfl
                    exact (congrArg (profCompMk (Q := p) (P := dayTensor M_A F G) (c := b) (a := u) s.1 s.2.1)
                      (congrArg (profCompMk (Q := M_A.P) (P := pshProd F G) (c := s.1) (a := u) (a₁, a₂) s.2.2) h1.symm)).trans
                      (congrArg (profCompMk (Q := p) (P := dayTensor M_A F G) (c := b) (a := u) s.1 s.2.1)
                        (profComp_step (Q := M_A.P) (P := pshProd F G) (c := s.1) (a := u)
                          (b := (a₁, a₂)) (b' := (a₁, a₂')) (A.id a₁, k₂) s.2.2 (f₁, f₂))))
                exact hpush _)
              xy.2)
          (fun {a₁ a₁'} k₁ p₁ f₁ => by
            cases xy with
            | mk _ y₂ =>
              revert y₂
              exact Quot.ind (fun s₂ => by
                dsimp only [profCompLift]
                have hnat := phi2.nat_r (a := (a₁, s₂.1)) (a' := (a₁', s₂.1)) (f := (k₁, A.id s₂.1))
                  (profCompMk (Q := M_B.P) (P := profProd p p) (a := (a₁, s₂.1)) bs q (p₁, s₂.2.1))
                dsimp only [profComp, profProd] at hnat
                rw [p.rmap_id] at hnat
                refine Eq.trans ?_ (congrArg (pushDayRHS M_A p F G b u a₁' s₂.1 f₁ s₂.2.2) hnat.symm)
                have hpush : ∀ z : (profComp p M_A.P).rel b (a₁, s₂.1),
                    pushDayRHS M_A p F G b u a₁ s₂.1 (F.lmap k₁ f₁) s₂.2.2 z =
                    pushDayRHS M_A p F G b u a₁' s₂.1 f₁ s₂.2.2
                      ((profComp p M_A.P).rmap (a := (a₁, s₂.1)) (a' := (a₁', s₂.1)) (k₁, A.id s₂.1) z) := by
                  intro z; revert z
                  exact Quot.ind (fun s => by
                    dsimp only [pushDayRHS, profComp, profCompLift]
                    have h2 : (F.lmap k₁ f₁, G.lmap (A.id s₂.1) s₂.2.2) = (F.lmap k₁ f₁, s₂.2.2) :=
                      Prod.ext rfl (G.lmap_id s₂.2.2)
                    exact (congrArg (profCompMk (Q := p) (P := dayTensor M_A F G) (c := b) (a := u) s.1 s.2.1)
                      (congrArg (profCompMk (Q := M_A.P) (P := pshProd F G) (c := s.1) (a := u) (a₁, s₂.1) s.2.2) h2.symm)).trans
                      (congrArg (profCompMk (Q := p) (P := dayTensor M_A F G) (c := b) (a := u) s.1 s.2.1)
                        (profComp_step (Q := M_A.P) (P := pshProd F G) (c := s.1) (a := u)
                          (b := (a₁, s₂.1)) (b' := (a₁', s₂.1)) (k₁, A.id s₂.1) s.2.2 (f₁, s₂.2.2))))
                exact hpush _))
          xy.1)
      (fun {bs bs'} f q xy => by
        cases xy with
        | mk y₁ y₂ =>
          revert y₁ y₂
          exact Quot.ind (fun s₁ => Quot.ind (fun s₂ => by
            dsimp only [pshMap, profComp, pshProd, profCompLift]
            exact congrArg (fun z => pushDayRHS M_A p F G b u s₁.1 s₂.1 s₁.2.2 s₂.2.2 (phi2.app b (s₁.1, s₂.1) z))
              (profComp_step (Q := M_B.P) (P := profProd p p) (c := b) (a := (s₁.1, s₂.1)) f q (s₁.2.1, s₂.2.1)))))
  nat_l g x := by
    revert x
    exact Quot.ind (fun s => by
      cases s with
      | mk bs qxy =>
        cases qxy with
        | mk q xy =>
          cases xy with
          | mk y₁ y₂ =>
            revert y₁ y₂
            exact Quot.ind (fun s₁ => Quot.ind (fun s₂ => by
              dsimp only [dayTensor, pshMap, profComp, profCompLift]
              have hnat := phi2.nat_l g (profCompMk (Q := M_B.P) (P := profProd p p) (a := (s₁.1, s₂.1)) bs q (s₁.2.1, s₂.2.1))
              dsimp only [profComp] at hnat
              refine (congrArg (pushDayRHS M_A p F G _ _ s₁.1 s₂.1 s₁.2.2 s₂.2.2) hnat).trans ?_
              generalize phi2.app _ (s₁.1, s₂.1) (profCompMk bs q (s₁.2.1, s₂.2.1)) = z
              revert z
              exact Quot.ind (fun _ => rfl))))
  nat_r {b u u'} _ x := by
    cases u; cases u'
    revert x
    exact Quot.ind (fun s => by
      cases s with
      | mk bs qxy =>
        cases qxy with
        | mk q xy =>
          cases xy with
          | mk y₁ y₂ =>
            revert y₁ y₂
            exact Quot.ind (fun s₁ => Quot.ind (fun s₂ => by
              dsimp only [dayTensor, pshMap, profComp, pshProd, profCompLift]
              generalize phi2.app b (s₁.1, s₂.1) (profCompMk bs q (s₁.2.1, s₂.2.1)) = z
              revert z
              exact Quot.ind (fun _ => rfl))))

/-- Push an element of `(profComp M_B.P (profProd p p)).rel b aa` into `dayTensor M_B (p̂ F) (p̂ G)`. -/
private def pushDayLHS {A B : SmallCat} (M_B : PromonoidalCat B) (p : Prof A B) (F G : Psh A)
    (b : B.Obj) (u : catUnit.Obj) (aa : (catProd A A).Obj) (fg : (pshProd F G).rel aa u) :
    (profComp M_B.P (profProd p p)).rel b aa → (dayTensor M_B (pshMap p F) (pshMap p G)).rel b u :=
  profCompLift (Q := M_B.P) (P := profProd p p)
    (fun bs q ps =>
      profCompMk (Q := M_B.P) (P := pshProd (pshMap p F) (pshMap p G)) bs q
        (profCompMk (Q := p) (P := F) aa.1 ps.1 fg.1,
         profCompMk (Q := p) (P := G) aa.2 ps.2 fg.2))
    (fun f q ps =>
      profComp_step (Q := M_B.P) (P := pshProd (pshMap p F) (pshMap p G)) f q
        (profCompMk (Q := p) (P := F) aa.1 ps.1 fg.1,
         profCompMk (Q := p) (P := G) aa.2 ps.2 fg.2))

/-- Whisker an inverse `phi2Inv` morphism to an inverse Day-convolution morphism on presheaves `F, G`. -/
private def whiskerPhi2Inv {A B : SmallCat} {M_A : PromonoidalCat A} {M_B : PromonoidalCat B}
    {p : Prof A B} (phi2Inv : ProfHom (profComp p M_A.P) (profComp M_B.P (profProd p p)))
    (F G : Psh A) :
    ProfHom (pshMap p (dayTensor M_A F G)) (dayTensor M_B (pshMap p F) (pshMap p G)) where
  app b u :=
    profCompLift (Q := p) (P := dayTensor M_A F G)
      (fun a pa d =>
        profCompLift (Q := M_A.P) (P := pshProd F G)
          (fun aa ma fg =>
            pushDayLHS M_B p F G b u aa fg
              (phi2Inv.app b aa (profCompMk (Q := p) (P := M_A.P) a pa ma)))
          (fun {aa aa'} f ma fg => by
            have hnat := phi2Inv.nat_r f (profCompMk (Q := p) (P := M_A.P) a pa ma)
            dsimp only [profComp] at hnat
            rw [hnat]
            generalize phi2Inv.app b aa (profCompMk a pa ma) = z
            revert z
            exact Quot.ind (fun s => by
              dsimp only [pushDayLHS, profComp, profCompLift, profProd, pshProd]
              rw [profComp_step (Q := p) (P := F) f.1 s.2.2.1 fg.1,
                  profComp_step (Q := p) (P := G) f.2 s.2.2.2 fg.2]))
          d)
      (fun {a a'} k pa d => by
        revert d
        exact Quot.ind (fun s => by
          dsimp only [dayTensor, profComp, profCompLift]
          exact congrArg (fun z => pushDayLHS M_B p F G b u s.1 s.2.2 (phi2Inv.app b s.1 z))
            (profComp_step (Q := p) (P := M_A.P) k pa s.2.1)))
  nat_l g x := by
    revert x
    exact Quot.ind (fun s => by
      cases s with
      | mk a pad =>
        cases pad with
        | mk pa d =>
          revert d
          exact Quot.ind (fun t => by
            dsimp only [profComp, profCompLift]
            have hnat := phi2Inv.nat_l g (profCompMk (Q := p) (P := M_A.P) (a := t.1) a pa t.2.1)
            dsimp only [profComp] at hnat
            refine (congrArg (pushDayLHS M_B p F G _ _ t.1 t.2.2) hnat).trans ?_
            generalize phi2Inv.app _ t.1 (profCompMk a pa t.2.1) = z
            revert z
            exact Quot.ind (fun _ => rfl)))
  nat_r {b u u'} _ x := by
    cases u; cases u'
    revert x
    exact Quot.ind (fun s => by
      cases s with
      | mk a pad =>
        cases pad with
        | mk pa d =>
          revert d
          exact Quot.ind (fun t => by
            dsimp only [dayTensor, pshMap, profComp, pshProd, profCompLift]
            generalize phi2Inv.app b t.1 (profCompMk a pa t.2.1) = z
            revert z
            exact Quot.ind (fun _ => rfl)))

/-- Yoneda collapse `p̂(y(a₁) ⋆ y(a₂))(b) → (p ∘ P_A)(b, (a₁, a₂))`. -/
private def yonedaCollapseRHS {A B : SmallCat} (M_A : PromonoidalCat A) (p : Prof A B)
    (b : B.Obj) (a₁ a₂ : A.Obj) :
    (pshMap p (dayTensor M_A (yonedaPsh A a₁) (yonedaPsh A a₂))).rel b PUnit.unit →
    (profComp p M_A.P).rel b (a₁, a₂) :=
  profCompLift (Q := p) (P := dayTensor M_A (yonedaPsh A a₁) (yonedaPsh A a₂))
    (fun a pa d =>
      profCompLift (Q := M_A.P) (P := pshProd (yonedaPsh A a₁) (yonedaPsh A a₂))
        (fun _ ma fs => profCompMk (Q := p) (P := M_A.P) a pa (M_A.P.rmap fs ma))
        (fun {aa aa'} f ma fs => by
          exact congrArg (profCompMk (Q := p) (P := M_A.P) (c := b) (a := (a₁, a₂)) a pa)
            (M_A.P.rmap_comp (a := aa) (a' := aa') (a'' := (a₁, a₂)) f fs ma))
        d)
    (fun k pa d => by
      revert d
      exact Quot.ind (fun s => by
        dsimp only [dayTensor, profComp, profCompLift]
        let fs : (catProd A A).Hom s.1 (a₁, a₂) := s.2.2
        have hlr : M_A.P.rmap (a' := (a₁, a₂)) fs (M_A.P.lmap k s.2.1) =
            M_A.P.lmap k (M_A.P.rmap (a' := (a₁, a₂)) fs s.2.1) :=
          (M_A.P.lmap_rmap k fs s.2.1).symm
        exact (congrArg (profCompMk (Q := p) (P := M_A.P) (c := b) (a := (a₁, a₂)) _ pa) hlr).trans
          (profComp_step (Q := p) (P := M_A.P) (c := b) (a := (a₁, a₂)) k pa (M_A.P.rmap (a' := (a₁, a₂)) s.2.2 s.2.1))))

/-- Yoneda collapse `((p̂ y(a₁)) ⋆ (p̂ y(a₂)))(b) → (P_B ∘ (p × p))(b, (a₁, a₂))`. -/
private def yonedaCollapseLHS {A B : SmallCat} (M_B : PromonoidalCat B) (p : Prof A B)
    (b : B.Obj) (a₁ a₂ : A.Obj) :
    (dayTensor M_B (pshMap p (yonedaPsh A a₁)) (pshMap p (yonedaPsh A a₂))).rel b PUnit.unit →
    (profComp M_B.P (profProd p p)).rel b (a₁, a₂) :=
  profCompLift (Q := M_B.P) (P := pshProd (pshMap p (yonedaPsh A a₁)) (pshMap p (yonedaPsh A a₂)))
    (fun bs q xy =>
      profCompLift (Q := p) (P := yonedaPsh A a₁)
        (fun _ p₁ f₁ =>
          profCompLift (Q := p) (P := yonedaPsh A a₂)
            (fun _ p₂ f₂ =>
              profCompMk (Q := M_B.P) (P := profProd p p) bs q (p.rmap f₁ p₁, p.rmap f₂ p₂))
            (fun k₂ p₂ f₂ => by
              exact congrArg (fun z => profCompMk (Q := M_B.P) (P := profProd p p) (c := b) (a := (a₁, a₂)) bs q (p.rmap f₁ p₁, z))
                (p.rmap_comp k₂ f₂ p₂))
            xy.2)
        (fun k₁ p₁ f₁ => by
          cases xy with
          | mk _ y₂ =>
            revert y₂
            exact Quot.ind (fun s₂ => by
              dsimp only [profCompLift]
              exact congrArg (fun z => profCompMk (Q := M_B.P) (P := profProd p p) (c := b) (a := (a₁, a₂)) bs q (z, p.rmap s₂.2.2 s₂.2.1))
                (p.rmap_comp k₁ f₁ p₁)))
        xy.1)
    (fun f q xy => by
      cases xy with
      | mk y₁ y₂ =>
        revert y₁ y₂
        exact Quot.ind (fun s₁ => Quot.ind (fun s₂ => by
          dsimp only [profComp, pshProd, profCompLift]
          exact (congrArg (profCompMk (Q := M_B.P) (P := profProd p p) (c := b) (a := (a₁, a₂)) _ q)
            (Prod.ext (p.lmap_rmap f.1 s₁.2.2 s₁.2.1).symm (p.lmap_rmap f.2 s₂.2.2 s₂.2.1).symm)).trans
            (profComp_step (Q := M_B.P) (P := profProd p p) (c := b) (a := (a₁, a₂)) f q
              (p.rmap s₁.2.2 s₁.2.1, p.rmap s₂.2.2 s₂.2.1)))))

/-- Extract `phi2` from a natural family `psi2` by evaluating on representables `y(a₁), y(a₂)`. -/
private def unwhiskerPsi2 {A B : SmallCat} {M_A : PromonoidalCat A} {M_B : PromonoidalCat B}
    {p : Prof A B}
    (psi2 : ∀ F G : Psh A, ProfHom (dayTensor M_B (pshMap p F) (pshMap p G)) (pshMap p (dayTensor M_A F G)))
    (psi2_nat : ∀ {F₁ F₂ G₁ G₂ : Psh A} (α : ProfHom F₁ F₂) (β : ProfHom G₁ G₂) (b : B.Obj) (u : PUnit)
        (x : (dayTensor M_B (pshMap p F₁) (pshMap p G₁)).rel b u),
      (psi2 F₂ G₂).app b u ((dayTensorMap M_B (pshMapHom p α) (pshMapHom p β)).app b u x) =
      (pshMapHom p (dayTensorMap M_A α β)).app b u ((psi2 F₁ G₁).app b u x)) :
    ProfHom (profComp M_B.P (profProd p p)) (profComp p M_A.P) where
  app b a :=
    profCompLift (Q := M_B.P) (P := profProd p p)
      (fun bs q ps =>
        yonedaCollapseRHS M_A p b a.1 a.2
          ((psi2 (yonedaPsh A a.1) (yonedaPsh A a.2)).app b PUnit.unit
            (profCompMk (Q := M_B.P) (P := pshProd (pshMap p (yonedaPsh A a.1)) (pshMap p (yonedaPsh A a.2)))
              bs q (profCompMk a.1 ps.1 (A.id a.1), profCompMk a.2 ps.2 (A.id a.2)))))
      (fun f q ps => by
        exact congrArg (fun z => yonedaCollapseRHS M_A p b a.1 a.2
          ((psi2 (yonedaPsh A a.1) (yonedaPsh A a.2)).app b PUnit.unit z))
          (profComp_step (Q := M_B.P) (P := pshProd (pshMap p (yonedaPsh A a.1)) (pshMap p (yonedaPsh A a.2)))
            f q (profCompMk a.1 ps.1 (A.id a.1), profCompMk a.2 ps.2 (A.id a.2))))
  nat_l {b' b a} g x := by
    revert x
    exact Quot.ind (fun s => by
      dsimp only [profComp, profCompLift]
      have hnat := (psi2 (yonedaPsh A a.1) (yonedaPsh A a.2)).nat_l (a := PUnit.unit) g
        (profCompMk (Q := M_B.P) (P := pshProd (pshMap p (yonedaPsh A a.1)) (pshMap p (yonedaPsh A a.2)))
          (c := b) (a := PUnit.unit)
          s.1 s.2.1 (profCompMk a.1 s.2.2.1 (A.id a.1), profCompMk a.2 s.2.2.2 (A.id a.2)))
      change yonedaCollapseRHS M_A p b' a.1 a.2
          ((psi2 (yonedaPsh A a.1) (yonedaPsh A a.2)).app b' PUnit.unit
            ((dayTensor M_B (pshMap p (yonedaPsh A a.1)) (pshMap p (yonedaPsh A a.2))).lmap g
              (profCompMk s.1 s.2.1 (profCompMk a.1 s.2.2.1 (A.id a.1), profCompMk a.2 s.2.2.2 (A.id a.2))))) = _
      rw [hnat]
      generalize (psi2 (yonedaPsh A a.1) (yonedaPsh A a.2)).app b PUnit.unit
        (profCompMk s.1 s.2.1 (profCompMk a.1 s.2.2.1 (A.id a.1), profCompMk a.2 s.2.2.2 (A.id a.2))) = z
      revert z
      exact Quot.ind (fun t => by
        cases t with
        | mk a₀ pad =>
          cases pad with
          | mk pa₀ d =>
            revert d
            exact Quot.ind (fun _ => rfl)))
  nat_r {b a a'} f x := by
    revert x
    exact Quot.ind (fun s => by
      dsimp only [profComp, profProd, profCompLift]
      let α : ProfHom (yonedaPsh A a.1) (yonedaPsh A a'.1) := yonedaHom PUnit.unit f.1
      let β : ProfHom (yonedaPsh A a.2) (yonedaPsh A a'.2) := yonedaHom PUnit.unit f.2
      have h1 : profCompMk (Q := p) (P := yonedaPsh A a'.1) a'.1 (p.rmap f.1 s.2.2.1) (A.id a'.1) =
          (pshMapHom p α).app s.1.1 PUnit.unit (profCompMk a.1 s.2.2.1 (A.id a.1)) := by
        dsimp only [pshMapHom, profCompLift, α, yonedaHom, yonedaPsh]
        rw [A.id_comp f.1]
        have hstep := profComp_step (Q := p) (P := yonedaPsh A a'.1) (c := s.1.1) (a := PUnit.unit)
          f.1 s.2.2.1 (A.id a'.1)
        dsimp only [yonedaPsh] at hstep
        rw [A.comp_id] at hstep
        exact hstep.symm
      have h2 : profCompMk (Q := p) (P := yonedaPsh A a'.2) a'.2 (p.rmap f.2 s.2.2.2) (A.id a'.2) =
          (pshMapHom p β).app s.1.2 PUnit.unit (profCompMk a.2 s.2.2.2 (A.id a.2)) := by
        dsimp only [pshMapHom, profCompLift, β, yonedaHom, yonedaPsh]
        rw [A.id_comp f.2]
        have hstep := profComp_step (Q := p) (P := yonedaPsh A a'.2) (c := s.1.2) (a := PUnit.unit)
          f.2 s.2.2.2 (A.id a'.2)
        dsimp only [yonedaPsh] at hstep
        rw [A.comp_id] at hstep
        exact hstep.symm
      have hpair : profCompMk (Q := M_B.P)
          (P := pshProd (pshMap p (yonedaPsh A a'.1)) (pshMap p (yonedaPsh A a'.2)))
          s.1 s.2.1 (profCompMk a'.1 (p.rmap f.1 s.2.2.1) (A.id a'.1), profCompMk a'.2 (p.rmap f.2 s.2.2.2) (A.id a'.2)) =
        (dayTensorMap M_B (pshMapHom p α) (pshMapHom p β)).app b PUnit.unit
          (profCompMk s.1 s.2.1 (profCompMk a.1 s.2.2.1 (A.id a.1), profCompMk a.2 s.2.2.2 (A.id a.2))) := by
        dsimp only [dayTensorMap, profCompLift]
        rw [h1, h2]
      have hstep_nat : yonedaCollapseRHS M_A p b a'.1 a'.2
          ((psi2 (yonedaPsh A a'.1) (yonedaPsh A a'.2)).app b PUnit.unit
            (profCompMk s.1 s.2.1
              (profCompMk a'.1 (p.rmap f.1 s.2.2.1) (A.id a'.1), profCompMk a'.2 (p.rmap f.2 s.2.2.2) (A.id a'.2)))) =
          yonedaCollapseRHS M_A p b a'.1 a'.2
            ((pshMapHom p (dayTensorMap M_A α β)).app b PUnit.unit
              ((psi2 (yonedaPsh A a.1) (yonedaPsh A a.2)).app b PUnit.unit
                (profCompMk s.1 s.2.1 (profCompMk a.1 s.2.2.1 (A.id a.1), profCompMk a.2 s.2.2.2 (A.id a.2))))) :=
        congrArg (yonedaCollapseRHS M_A p b a'.1 a'.2)
          ((congrArg ((psi2 (yonedaPsh A a'.1) (yonedaPsh A a'.2)).app b PUnit.unit) hpair).trans
            (psi2_nat α β b PUnit.unit _))
      refine hstep_nat.trans ?_
      generalize (psi2 (yonedaPsh A a.1) (yonedaPsh A a.2)).app b PUnit.unit
        (profCompMk s.1 s.2.1 (profCompMk a.1 s.2.2.1 (A.id a.1), profCompMk a.2 s.2.2.2 (A.id a.2))) = z
      revert z
      exact Quot.ind (fun t => by
        cases t with
        | mk a₀ pad =>
          cases pad with
          | mk pa₀ d =>
            revert d
            exact Quot.ind (fun u => by
              dsimp only [pshMapHom, dayTensorMap, yonedaCollapseRHS, profComp, profCompLift, α, β, yonedaHom, yonedaPsh]
              exact congrArg (profCompMk (Q := p) (P := M_A.P) (c := b) (a := a') a₀ pa₀)
                (M_A.P.rmap_comp (a := u.1) (a' := a) (a'' := a') u.2.2 f u.2.1))))

private theorem unwhisker_whisker {A B : SmallCat} {M_A : PromonoidalCat A} {M_B : PromonoidalCat B}
    {p : Prof A B} (phi2 : ProfHom (profComp M_B.P (profProd p p)) (profComp p M_A.P)) :
    unwhiskerPsi2 (whiskerPhi2 phi2) (fun α β b u x => by
      revert x
      exact Quot.ind (fun s => by
        cases s with
        | mk bs qxy =>
          cases qxy with
          | mk q xy =>
            cases xy with
            | mk y₁ y₂ =>
              revert y₁ y₂
              exact Quot.ind (fun s₁ => Quot.ind (fun s₂ => by
                dsimp only [dayTensorMap, pshMapHom, whiskerPhi2, profCompLift]
                generalize phi2.app b (s₁.1, s₂.1) (profCompMk bs q (s₁.2.1, s₂.2.1)) = z
                revert z
                exact Quot.ind (fun _ => rfl))))) = phi2 := by
  apply profHom_ext
  intro b a x
  cases a with
  | mk a₁ a₂ =>
    revert x
    exact Quot.ind (fun s => by
      cases s with
      | mk bs qps =>
        cases qps with
        | mk q ps =>
          cases ps with
          | mk p₁ p₂ =>
            dsimp only [unwhiskerPsi2, whiskerPhi2, pushDayRHS, yonedaCollapseRHS, profCompLift]
            generalize phi2.app b (a₁, a₂) (profCompMk bs q (p₁, p₂)) = z
            revert z
            exact Quot.ind (fun t => by
              exact congrArg (profCompMk (Q := p) (P := M_A.P) (c := b) (a := (a₁, a₂)) t.1 t.2.1) (M_A.P.rmap_id t.2.2)))

private theorem whisker_unwhisker {A B : SmallCat} {M_A : PromonoidalCat A} {M_B : PromonoidalCat B}
    {p : Prof A B}
    (psi2 : ∀ F G : Psh A, ProfHom (dayTensor M_B (pshMap p F) (pshMap p G)) (pshMap p (dayTensor M_A F G)))
    (psi2_nat : ∀ {F₁ F₂ G₁ G₂ : Psh A} (α : ProfHom F₁ F₂) (β : ProfHom G₁ G₂) (b : B.Obj) (u : PUnit)
        (x : (dayTensor M_B (pshMap p F₁) (pshMap p G₁)).rel b u),
      (psi2 F₂ G₂).app b u ((dayTensorMap M_B (pshMapHom p α) (pshMapHom p β)).app b u x) =
      (pshMapHom p (dayTensorMap M_A α β)).app b u ((psi2 F₁ G₁).app b u x))
    (F G : Psh A) :
    whiskerPhi2 (unwhiskerPsi2 psi2 psi2_nat) F G = psi2 F G := by
  apply profHom_ext
  intro b u x
  cases u
  revert x
  exact Quot.ind (fun s => by
    cases s with
    | mk bs qxy =>
      cases qxy with
      | mk q xy =>
        cases xy with
        | mk y₁ y₂ =>
          revert y₁ y₂
          exact Quot.ind (fun s₁ => Quot.ind (fun s₂ => by
            dsimp only [whiskerPhi2, unwhiskerPsi2, profCompLift]
            let α : ProfHom (yonedaPsh A s₁.1) F := yonedaHom PUnit.unit s₁.2.2
            let β : ProfHom (yonedaPsh A s₂.1) G := yonedaHom PUnit.unit s₂.2.2
            have h1 : (pshMapHom p α).app bs.1 PUnit.unit (profCompMk s₁.1 s₁.2.1 (A.id s₁.1)) =
                profCompMk s₁.1 s₁.2.1 s₁.2.2 :=
              congrArg (profCompMk (Q := p) (P := F) (c := bs.1) (a := PUnit.unit) s₁.1 s₁.2.1) (F.lmap_id s₁.2.2)
            have h2 : (pshMapHom p β).app bs.2 PUnit.unit (profCompMk s₂.1 s₂.2.1 (A.id s₂.1)) =
                profCompMk s₂.1 s₂.2.1 s₂.2.2 :=
              congrArg (profCompMk (Q := p) (P := G) (c := bs.2) (a := PUnit.unit) s₂.1 s₂.2.1) (G.lmap_id s₂.2.2)
            have harg : profCompMk (Q := M_B.P) (P := pshProd (pshMap p F) (pshMap p G)) (c := b) (a := PUnit.unit)
                bs q (profCompMk s₁.1 s₁.2.1 s₁.2.2, profCompMk s₂.1 s₂.2.1 s₂.2.2) =
              (dayTensorMap M_B (pshMapHom p α) (pshMapHom p β)).app b PUnit.unit
                (profCompMk bs q (profCompMk s₁.1 s₁.2.1 (A.id s₁.1), profCompMk s₂.1 s₂.2.1 (A.id s₂.1))) := by
              dsimp only [dayTensorMap, profCompLift]
              rw [h1, h2]
            have hnat := (congrArg ((psi2 F G).app b PUnit.unit) harg).trans (psi2_nat α β b PUnit.unit _)
            refine Eq.trans ?_ hnat.symm
            generalize (psi2 (yonedaPsh A s₁.1) (yonedaPsh A s₂.1)).app b PUnit.unit
              (profCompMk bs q (profCompMk s₁.1 s₁.2.1 (A.id s₁.1), profCompMk s₂.1 s₂.2.1 (A.id s₂.1))) = z
            revert z
            exact Quot.ind (fun t => by
              cases t with
              | mk a₀ pad =>
                cases pad with
                | mk pa₀ d =>
                  revert d
                  exact Quot.ind (fun w => by
                    dsimp only [pushDayRHS, yonedaCollapseRHS, pshMapHom, dayTensorMap, profCompLift, α, β, yonedaHom]
                    let ws : (catProd A A).Hom w.1 (s₁.1, s₂.1) := w.2.2
                    exact congrArg (profCompMk (Q := p) (P := dayTensor M_A F G) (c := b) (a := PUnit.unit) a₀ pa₀)
                      (profComp_step (Q := M_A.P) (P := pshProd F G) (c := a₀) (a := PUnit.unit)
                        ws w.2.1 (s₁.2.2, s₂.2.2)).symm)))))

/-- Explicit equivalence `LaxPromonProf M_A M_B p ≃ LaxDayMonoidal M_A M_B p`. -/
private def laxDayEquiv {A B : SmallCat} (M_A : PromonoidalCat A) (M_B : PromonoidalCat B)
    (p : Prof A B) : LaxPromonProf M_A M_B p ≃ LaxDayMonoidal M_A M_B p where
  toFun φ := {
    psi0 := φ.phi0
    psi2 := whiskerPhi2 φ.phi2
    psi2_nat := fun α β b u x => by
      revert x
      exact Quot.ind (fun s => by
        cases s with
        | mk bs qxy =>
          cases qxy with
          | mk q xy =>
            cases xy with
            | mk y₁ y₂ =>
              revert y₁ y₂
              exact Quot.ind (fun s₁ => Quot.ind (fun s₂ => by
                dsimp only [dayTensorMap, pshMapHom, whiskerPhi2, pushDayRHS, profCompLift]
                generalize φ.phi2.app b (s₁.1, s₂.1) (profCompMk bs q (s₁.2.1, s₂.2.1)) = z
                revert z
                exact Quot.ind (fun _ => rfl))))
  }
  invFun ψ := {
    phi0 := ψ.psi0
    phi2 := unwhiskerPsi2 ψ.psi2 ψ.psi2_nat
  }
  left_inv φ := by
    cases φ with
    | mk f0 f2 =>
      dsimp only
      congr 1
      exact unwhisker_whisker f2
  right_inv ψ := by
    cases ψ with
    | mk p0 p2 pnat =>
      dsimp only
      congr 1
      funext F G
      exact whisker_unwhisker p2 pnat F G

/-- Explicit equivalence `StrongPromonProf M_A M_B p ≃ StrongDayMonoidal M_A M_B p`. -/
private def strongDayEquiv {A B : SmallCat} (M_A : PromonoidalCat A) (M_B : PromonoidalCat B)
    (p : Prof A B) : StrongPromonProf M_A M_B p ≃ StrongDayMonoidal M_A M_B p where
  toFun φ := {
    psi0 := φ.phi0
    psi2 := fun F G => {
      toHom := whiskerPhi2 φ.phi2.toHom F G
      invHom := whiskerPhi2Inv φ.phi2.invHom F G
      left_inv := fun b u x => by
        revert x
        exact Quot.ind (fun s => by
          cases s with
          | mk bs qxy =>
            cases qxy with
            | mk q xy =>
              cases xy with
              | mk y₁ y₂ =>
                revert y₁ y₂
                exact Quot.ind (fun s₁ => Quot.ind (fun s₂ => by
                  dsimp only [whiskerPhi2, whiskerPhi2Inv, profCompLift]
                  have hlin : ∀ z : (profComp p M_A.P).rel b (s₁.1, s₂.1),
                      (whiskerPhi2Inv φ.phi2.invHom F G).app b u (pushDayRHS M_A p F G b u s₁.1 s₂.1 s₁.2.2 s₂.2.2 z) =
                      pushDayLHS M_B p F G b u (s₁.1, s₂.1) (s₁.2.2, s₂.2.2)
                        (φ.phi2.invHom.app b (s₁.1, s₂.1) z) := by
                    intro z; revert z; exact Quot.ind (fun _ => rfl)
                  change (whiskerPhi2Inv φ.phi2.invHom F G).app b u
                    (pushDayRHS M_A p F G b u s₁.1 s₂.1 s₁.2.2 s₂.2.2
                      (φ.phi2.toHom.app b (s₁.1, s₂.1) (profCompMk bs q (s₁.2.1, s₂.2.1)))) = _
                  exact (hlin _).trans
                    (congrArg (pushDayLHS M_B p F G b u (s₁.1, s₂.1) (s₁.2.2, s₂.2.2))
                      (φ.phi2.left_inv b (s₁.1, s₂.1) (profCompMk bs q (s₁.2.1, s₂.2.1)))))))
      right_inv := fun b u y => by
        revert y
        exact Quot.ind (fun s => by
          cases s with
          | mk a pad =>
            cases pad with
            | mk pa d =>
              revert d
              exact Quot.ind (fun t => by
                dsimp only [whiskerPhi2, whiskerPhi2Inv, profCompLift]
                have hrin : ∀ z : (profComp M_B.P (profProd p p)).rel b t.1,
                    (whiskerPhi2 φ.phi2.toHom F G).app b u (pushDayLHS M_B p F G b u t.1 t.2.2 z) =
                    pushDayRHS M_A p F G b u t.1.1 t.1.2 t.2.2.1 t.2.2.2
                      (φ.phi2.toHom.app b t.1 z) := by
                  intro z; revert z; exact Quot.ind (fun _ => rfl)
                change (whiskerPhi2 φ.phi2.toHom F G).app b u
                  (pushDayLHS M_B p F G b u t.1 t.2.2
                    (φ.phi2.invHom.app b t.1 (profCompMk a pa t.2.1))) = _
                exact (hrin _).trans
                  (congrArg (pushDayRHS M_A p F G b u t.1.1 t.1.2 t.2.2.1 t.2.2.2)
                    (φ.phi2.right_inv b t.1 (profCompMk a pa t.2.1)))))
    }
    psi2_nat := fun α β b u x => by
      revert x
      exact Quot.ind (fun s => by
        cases s with
        | mk bs qxy =>
          cases qxy with
          | mk q xy =>
            cases xy with
            | mk y₁ y₂ =>
              revert y₁ y₂
              exact Quot.ind (fun s₁ => Quot.ind (fun s₂ => by
                dsimp only [dayTensorMap, pshMapHom, whiskerPhi2, pushDayRHS, profCompLift]
                generalize φ.phi2.toHom.app b (s₁.1, s₂.1) (profCompMk bs q (s₁.2.1, s₂.2.1)) = z
                revert z
                exact Quot.ind (fun _ => rfl))))
  }
  invFun ψ :=
    have hinv_nat : ∀ {F₁ F₂ G₁ G₂ : Psh A} (α : ProfHom F₁ F₂) (β : ProfHom G₁ G₂) (b : B.Obj) (u : PUnit)
        (y : (pshMap p (dayTensor M_A F₁ G₁)).rel b u),
      (ψ.psi2 F₂ G₂).invHom.app b u ((pshMapHom p (dayTensorMap M_A α β)).app b u y) =
      (dayTensorMap M_B (pshMapHom p α) (pshMapHom p β)).app b u ((ψ.psi2 F₁ G₁).invHom.app b u y) := by
      intro F₁ F₂ G₁ G₂ α β b u y
      calc (ψ.psi2 F₂ G₂).invHom.app b u ((pshMapHom p (dayTensorMap M_A α β)).app b u y)
          = (ψ.psi2 F₂ G₂).invHom.app b u
              ((pshMapHom p (dayTensorMap M_A α β)).app b u
                ((ψ.psi2 F₁ G₁).toHom.app b u ((ψ.psi2 F₁ G₁).invHom.app b u y))) :=
              congrArg (fun z => (ψ.psi2 F₂ G₂).invHom.app b u ((pshMapHom p (dayTensorMap M_A α β)).app b u z))
                ((ψ.psi2 F₁ G₁).right_inv b u y).symm
        _ = (ψ.psi2 F₂ G₂).invHom.app b u
              ((ψ.psi2 F₂ G₂).toHom.app b u
                ((dayTensorMap M_B (pshMapHom p α) (pshMapHom p β)).app b u ((ψ.psi2 F₁ G₁).invHom.app b u y))) :=
              congrArg ((ψ.psi2 F₂ G₂).invHom.app b u) (ψ.psi2_nat α β b u _).symm
        _ = (dayTensorMap M_B (pshMapHom p α) (pshMapHom p β)).app b u ((ψ.psi2 F₁ G₁).invHom.app b u y) :=
              (ψ.psi2 F₂ G₂).left_inv b u _
    {
      phi0 := ψ.psi0
      phi2 := {
        toHom := unwhiskerPsi2 (fun F G => (ψ.psi2 F G).toHom) ψ.psi2_nat
        invHom := {
          app := fun b a =>
            profCompLift (Q := p) (P := M_A.P)
              (fun a₀ pa₀ ma₀ =>
                yonedaCollapseLHS M_B p b a.1 a.2
                  ((ψ.psi2 (yonedaPsh A a.1) (yonedaPsh A a.2)).invHom.app b PUnit.unit
                    (profCompMk a₀ pa₀ (profCompMk a ma₀ (A.id a.1, A.id a.2)))))
              (fun f pa₀ ma₀ => by
                exact congrArg (fun z => yonedaCollapseLHS M_B p b a.1 a.2
                  ((ψ.psi2 (yonedaPsh A a.1) (yonedaPsh A a.2)).invHom.app b PUnit.unit z))
                  (profComp_step (Q := p) (P := dayTensor M_A (yonedaPsh A a.1) (yonedaPsh A a.2))
                    f pa₀ (profCompMk a ma₀ (A.id a.1, A.id a.2))))
          nat_l := fun {b' b a} g y => by
            revert y
            exact Quot.ind (fun s => by
              dsimp only [profComp, profCompLift]
              have hnat := (ψ.psi2 (yonedaPsh A a.1) (yonedaPsh A a.2)).invHom.nat_l (a := PUnit.unit) g
                (profCompMk (Q := p) (P := dayTensor M_A (yonedaPsh A a.1) (yonedaPsh A a.2)) (c := b) (a := PUnit.unit)
                  s.1 s.2.1 (profCompMk a s.2.2 (A.id a.1, A.id a.2)))
              change yonedaCollapseLHS M_B p b' a.1 a.2
                  ((ψ.psi2 (yonedaPsh A a.1) (yonedaPsh A a.2)).invHom.app b' PUnit.unit
                    ((pshMap p (dayTensor M_A (yonedaPsh A a.1) (yonedaPsh A a.2))).lmap g
                      (profCompMk s.1 s.2.1 (profCompMk a s.2.2 (A.id a.1, A.id a.2))))) = _
              rw [hnat]
              generalize (ψ.psi2 (yonedaPsh A a.1) (yonedaPsh A a.2)).invHom.app b PUnit.unit
                (profCompMk s.1 s.2.1 (profCompMk a s.2.2 (A.id a.1, A.id a.2))) = z
              revert z
              exact Quot.ind (fun t => by
                cases t with
                | mk bs qxy =>
                  cases qxy with
                  | mk q xy =>
                    cases xy with
                    | mk y₁ y₂ =>
                      revert y₁ y₂
                      exact Quot.ind (fun _ => Quot.ind (fun _ => rfl))))
          nat_r := fun {b a a'} f y => by
            revert y
            exact Quot.ind (fun s => by
              dsimp only [profComp, profCompLift]
              let α : ProfHom (yonedaPsh A a.1) (yonedaPsh A a'.1) := yonedaHom PUnit.unit f.1
              let β : ProfHom (yonedaPsh A a.2) (yonedaPsh A a'.2) := yonedaHom PUnit.unit f.2
              have hstep : profCompMk (Q := M_A.P) (P := pshProd (yonedaPsh A a'.1) (yonedaPsh A a'.2))
                  a' (M_A.P.rmap f s.2.2) (A.id a'.1, A.id a'.2) =
                (dayTensorMap M_A α β).app s.1 PUnit.unit
                  (profCompMk a s.2.2 (A.id a.1, A.id a.2)) := by
                dsimp only [dayTensorMap, profCompLift, α, β, yonedaHom, yonedaPsh]
                rw [A.id_comp f.1, A.id_comp f.2]
                have hs := profComp_step (Q := M_A.P) (P := pshProd (yonedaPsh A a'.1) (yonedaPsh A a'.2))
                  (c := s.1) (a := PUnit.unit) f s.2.2 (A.id a'.1, A.id a'.2)
                dsimp only [pshProd, yonedaPsh] at hs
                rw [A.comp_id, A.comp_id] at hs
                exact hs.symm
              have harg : profCompMk (Q := p) (P := dayTensor M_A (yonedaPsh A a'.1) (yonedaPsh A a'.2))
                  s.1 s.2.1 (profCompMk a' (M_A.P.rmap f s.2.2) (A.id a'.1, A.id a'.2)) =
                (pshMapHom p (dayTensorMap M_A α β)).app b PUnit.unit
                  (profCompMk s.1 s.2.1 (profCompMk a s.2.2 (A.id a.1, A.id a.2))) := by
                dsimp only [pshMapHom, profCompLift]
                rw [hstep]
              have hnat := (congrArg ((ψ.psi2 (yonedaPsh A a'.1) (yonedaPsh A a'.2)).invHom.app b PUnit.unit) harg).trans
                (hinv_nat α β b PUnit.unit _)
              refine (congrArg (yonedaCollapseLHS M_B p b a'.1 a'.2) hnat).trans ?_
              generalize (ψ.psi2 (yonedaPsh A a.1) (yonedaPsh A a.2)).invHom.app b PUnit.unit
                (profCompMk s.1 s.2.1 (profCompMk a s.2.2 (A.id a.1, A.id a.2))) = z
              revert z
              exact Quot.ind (fun t => by
                cases t with
                | mk bs qxy =>
                  cases qxy with
                  | mk q xy =>
                    cases xy with
                    | mk y₁ y₂ =>
                      revert y₁ y₂
                      exact Quot.ind (fun s₁ => Quot.ind (fun s₂ => by
                        dsimp only [dayTensorMap, pshMapHom, yonedaCollapseLHS, profComp, profProd,
                          profCompLift, α, β, yonedaHom, yonedaPsh]
                        have hp : (p.rmap (A.comp s₁.2.2 f.1) s₁.2.1, p.rmap (A.comp s₂.2.2 f.2) s₂.2.1) =
                            (p.rmap f.1 (p.rmap s₁.2.2 s₁.2.1), p.rmap f.2 (p.rmap s₂.2.2 s₂.2.1)) :=
                          Prod.ext (p.rmap_comp s₁.2.2 f.1 s₁.2.1) (p.rmap_comp s₂.2.2 f.2 s₂.2.1)
                        exact congrArg (profCompMk (Q := M_B.P) (P := profProd p p) (c := b) (a := a') bs q) hp))))
        }
        left_inv := fun b a x => by
          revert x
          exact Quot.ind (fun s => by
            dsimp only [unwhiskerPsi2, profCompLift]
            have hcol : ∀ z : (pshMap p (dayTensor M_A (yonedaPsh A a.1) (yonedaPsh A a.2))).rel b PUnit.unit,
                profCompLift (Q := p) (P := M_A.P) (c := b) (a := a)
                  (fun a₀ pa₀ ma₀ => yonedaCollapseLHS M_B p b a.1 a.2
                    ((ψ.psi2 (yonedaPsh A a.1) (yonedaPsh A a.2)).invHom.app b PUnit.unit
                      (profCompMk a₀ pa₀ (profCompMk a ma₀ (A.id a.1, A.id a.2)))))
                  (fun f pa₀ ma₀ => congrArg (fun z => yonedaCollapseLHS M_B p b a.1 a.2
                    ((ψ.psi2 (yonedaPsh A a.1) (yonedaPsh A a.2)).invHom.app b PUnit.unit z))
                    (profComp_step (Q := p) (P := dayTensor M_A (yonedaPsh A a.1) (yonedaPsh A a.2))
                      f pa₀ (profCompMk a ma₀ (A.id a.1, A.id a.2))))
                  (yonedaCollapseRHS M_A p b a.1 a.2 z) =
                yonedaCollapseLHS M_B p b a.1 a.2
                  ((ψ.psi2 (yonedaPsh A a.1) (yonedaPsh A a.2)).invHom.app b PUnit.unit z) := by
              intro z; revert z
              exact Quot.ind (fun t => by
                cases t with
                | mk a₀ pad =>
                  cases pad with
                  | mk pa₀ d =>
                    revert d
                    exact Quot.ind (fun w => by
                      dsimp only [yonedaCollapseRHS, profCompLift]
                      have hs := profComp_step (Q := M_A.P) (P := pshProd (yonedaPsh A a.1) (yonedaPsh A a.2))
                        (c := a₀) (a := PUnit.unit) w.2.2 w.2.1 (A.id a.1, A.id a.2)
                      dsimp only [pshProd, yonedaPsh] at hs
                      rw [A.comp_id, A.comp_id] at hs
                      exact congrArg (fun u => yonedaCollapseLHS M_B p b a.1 a.2
                        ((ψ.psi2 (yonedaPsh A a.1) (yonedaPsh A a.2)).invHom.app b PUnit.unit (profCompMk a₀ pa₀ u)))
                        hs.symm))
            refine ((hcol _).trans (congrArg (yonedaCollapseLHS M_B p b a.1 a.2)
              ((ψ.psi2 (yonedaPsh A a.1) (yonedaPsh A a.2)).left_inv b PUnit.unit _))).trans ?_
            dsimp only [yonedaCollapseLHS, profCompLift]
            exact congrArg (profCompMk (Q := M_B.P) (P := profProd p p) (c := b) (a := a) s.1 s.2.1)
              (Prod.ext (p.rmap_id s.2.2.1) (p.rmap_id s.2.2.2)))
        right_inv := fun b a y => by
          revert y
          exact Quot.ind (fun s => by
            dsimp only [unwhiskerPsi2, profCompLift]
            have hcol : ∀ z : (dayTensor M_B (pshMap p (yonedaPsh A a.1)) (pshMap p (yonedaPsh A a.2))).rel b PUnit.unit,
                profCompLift (Q := M_B.P) (P := profProd p p) (c := b) (a := a)
                  (fun bs q ps => yonedaCollapseRHS M_A p b a.1 a.2
                    ((ψ.psi2 (yonedaPsh A a.1) (yonedaPsh A a.2)).toHom.app b PUnit.unit
                      (profCompMk bs q (profCompMk a.1 ps.1 (A.id a.1), profCompMk a.2 ps.2 (A.id a.2)))))
                  (fun f q ps => congrArg (fun z => yonedaCollapseRHS M_A p b a.1 a.2
                    ((ψ.psi2 (yonedaPsh A a.1) (yonedaPsh A a.2)).toHom.app b PUnit.unit z))
                    (profComp_step (Q := M_B.P) (P := pshProd (pshMap p (yonedaPsh A a.1)) (pshMap p (yonedaPsh A a.2)))
                      f q (profCompMk a.1 ps.1 (A.id a.1), profCompMk a.2 ps.2 (A.id a.2))))
                  (yonedaCollapseLHS M_B p b a.1 a.2 z) =
                yonedaCollapseRHS M_A p b a.1 a.2
                  ((ψ.psi2 (yonedaPsh A a.1) (yonedaPsh A a.2)).toHom.app b PUnit.unit z) := by
              intro z; revert z
              exact Quot.ind (fun t => by
                cases t with
                | mk bs qxy =>
                  cases qxy with
                  | mk q xy =>
                    cases xy with
                    | mk y₁ y₂ =>
                      revert y₁ y₂
                      exact Quot.ind (fun s₁ => Quot.ind (fun s₂ => by
                        dsimp only [yonedaCollapseLHS, profCompLift]
                        have h1 := profComp_step (Q := p) (P := yonedaPsh A a.1) (c := bs.1) (a := PUnit.unit)
                          s₁.2.2 s₁.2.1 (A.id a.1)
                        have h2 := profComp_step (Q := p) (P := yonedaPsh A a.2) (c := bs.2) (a := PUnit.unit)
                          s₂.2.2 s₂.2.1 (A.id a.2)
                        dsimp only [yonedaPsh] at h1 h2
                        rw [A.comp_id] at h1 h2
                        exact congrArg (fun u => yonedaCollapseRHS M_A p b a.1 a.2
                          ((ψ.psi2 (yonedaPsh A a.1) (yonedaPsh A a.2)).toHom.app b PUnit.unit
                            (profCompMk bs q u))) (Prod.ext h1.symm h2.symm))))
            refine ((hcol _).trans (congrArg (yonedaCollapseRHS M_A p b a.1 a.2)
              ((ψ.psi2 (yonedaPsh A a.1) (yonedaPsh A a.2)).right_inv b PUnit.unit _))).trans ?_
            dsimp only [yonedaCollapseRHS, profCompLift]
            exact congrArg (profCompMk (Q := p) (P := M_A.P) (c := b) (a := a) s.1 s.2.1) (M_A.P.rmap_id s.2.2))
      }
    }
  left_inv φ := by
    cases φ with
    | mk f0 f2 =>
      dsimp only
      congr 1
      apply profIso_ext
      exact unwhisker_whisker f2.toHom
  right_inv ψ := by
    cases ψ with
    | mk p0 p2 pnat =>
      dsimp only
      congr 1
      funext F G
      apply profIso_ext
      exact whisker_unwhisker (fun F G => (p2 F G).toHom) pnat F G

/-! ## Section 3: Negative Witness (`oddArityProf`) -/

private theorem oddArity_elim {xs : List catUnit.Obj} (r : oddArityProf.rel PUnit.unit xs) :
    xs.length % 2 = 1 := by
  dsimp only [oddArityProf] at r
  split at r
  · assumption
  · cases r

private theorem ite_punit_pempty_sub (p : Prop) [d : Decidable p] (u v : if p then PUnit else PEmpty) : u = v := by
  cases d with
  | isFalse _ => cases u
  | isTrue _ => cases u; cases v; rfl

private theorem oddArity_sub {xs : List catUnit.Obj} (u v : oddArityProf.rel PUnit.unit xs) : u = v :=
  ite_punit_pempty_sub (xs.length % 2 = 1) u v

private theorem listRel_odd_parity :
    ∀ {bs : List PUnit} {xss : List (List PUnit)},
      ListRel oddArityProf bs xss → xss.flatten.length % 2 = bs.length % 2
  | [], [], .nil => rfl
  | _ :: bs', xs :: xss', .cons r rs => by
    have ih := listRel_odd_parity rs
    have hxs : xs.length % 2 = 1 := oddArity_elim r
    change (xs ++ xss'.flatten).length % 2 = (bs'.length + 1) % 2
    rw [List.length_append]
    omega

private def oddArityAlg : LaxSAlg catUnit where
  act := oddArityProf
  unit := {
    app := fun _ _ _ => PUnit.unit
    nat_l := fun _ _ => rfl
    nat_r := fun _ _ => rfl
  }
  mul := {
    app := fun _ xss =>
      profCompLift (Q := oddArityProf) (P := profList oddArityProf)
        (fun bs q r => by
          have hfl : xss.flatten.length % 2 = 1 := (listRel_odd_parity r).trans (oddArity_elim q)
          dsimp only [restrictMu, oddArityProf]
          rw [if_pos hfl]
          exact PUnit.unit)
        (fun _ _ _ => oddArity_sub _ _)
    nat_l := fun _ _ => oddArity_sub _ _
    nat_r := fun _ _ => oddArity_sub _ _
  }
  unit_left := fun _ _ _ => oddArity_sub _ _
  unit_right := fun _ _ _ => oddArity_sub _ _

private def oddArityUnitIso : ProfIso (profId catUnit) (restrictEta oddArityProf) where
  toHom := oddArityAlg.unit
  invHom := {
    app := fun _ _ _ => PUnit.unit
    nat_l := fun _ _ => rfl
    nat_r := fun _ _ => rfl
  }
  left_inv := fun _ _ _ => rfl
  right_inv := fun _ _ _ => rfl

private theorem noPseudoOddArity : ¬ ∃ P : PseudoSAlg catUnit, P.act = oddArityProf := by
  rintro ⟨P, hact⟩
  have hmem : (restrictMu P.act).rel PUnit.unit [[PUnit.unit, PUnit.unit], [PUnit.unit]] := by
    dsimp only [restrictMu]
    rw [hact]
    exact PUnit.unit
  have y : (profComp P.act (profList P.act)).rel PUnit.unit [[PUnit.unit, PUnit.unit], [PUnit.unit]] :=
    P.mulInv.app PUnit.unit [[PUnit.unit, PUnit.unit], [PUnit.unit]] hmem
  revert y
  exact Quot.ind (fun s => by
    cases s with
    | mk bs qr =>
      cases qr with
      | mk _ r =>
        cases r with
        | cons r₁ r' =>
          cases r' with
          | cons _ r'' =>
            cases r'' with
            | nil =>
              rw [hact] at r₁
              cases r₁)

/-! ## Section 4: Positive Non-Degenerate Witness (`xorProf`, `unitPseudoSAlg`, `augProf`) -/

private theorem foldl_xor_init (xs : List Bool) (b : Bool) :
    xs.foldl xor b = xor b (xs.foldl xor false) := by
  induction xs generalizing b with
  | nil => cases b <;> rfl
  | cons a tl ih =>
    simp only [List.foldl_cons]
    rw [ih (xor b a), ih (xor false a)]
    cases b <;> cases a <;> cases tl.foldl xor false <;> rfl

private theorem foldl_xor_append (xs ys : List Bool) :
    (xs ++ ys).foldl xor false = xor (xs.foldl xor false) (ys.foldl xor false) := by
  rw [List.foldl_append, foldl_xor_init]

private theorem listRel_xor :
    ∀ {bs : List Bool} {xss : List (List Bool)},
      ListRel xorProf bs xss → xss.flatten.foldl xor false = bs.foldl xor false
  | [], [], .nil => rfl
  | b :: bs', xs :: xss', .cons r rs => by
    simp only [List.flatten_cons, List.foldl_cons]
    rw [foldl_xor_append, foldl_xor_init bs' (xor false b), listRel_xor rs, r.down]
    cases b <;> rfl

private theorem listRel_xor_eq :
    ∀ {bs : List Bool} {xss : List (List Bool)},
      ListRel xorProf bs xss → bs = xss.map (fun xs => xs.foldl xor false)
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons r rs => congrArg₂ List.cons r.down.symm (listRel_xor_eq rs)

private theorem listHomListBoolEq :
    ∀ {xss yss : List (List Bool)}, ListHom (catList (catDisc Bool)) xss yss → xss = yss
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons f₁ fs => congrArg₂ List.cons (listHomBoolEq f₁).down (listHomListBoolEq fs)

private theorem listRel_xor_sub :
    ∀ {bs : List Bool} {zss : List (List Bool)} (r₁ r₂ : ListRel xorProf bs zss), r₁ = r₂
  | _, _, .nil, .nil => rfl
  | _, _, .cons r₁ rs₁, .cons r₂ rs₂ => congrArg₂ ListRel.cons (by cases r₁; cases r₂; rfl) (listRel_xor_sub rs₁ rs₂)

private def mkListRelXor :
    ∀ xss : List (List Bool), ListRel xorProf (xss.map (fun xs => xs.foldl xor false)) xss
  | [] => .nil
  | _ :: xss => .cons (PLift.up rfl) (mkListRelXor xss)

private def xorMulInvApp (c : Bool) (xss : List (List Bool)) (x : (restrictMu xorProf).rel c xss) :
    (profComp xorProf (profList xorProf)).rel c xss :=
  Quot.mk (CompRel xorProf (profList xorProf) c xss)
    ⟨xss.map (fun (xs : List Bool) => List.foldl xor false xs),
      (PLift.up ((listRel_xor (mkListRelXor xss)).symm.trans x.down), mkListRelXor xss)⟩

private def xorPseudoSAlg : PseudoSAlg (catDisc Bool) where
  act := xorProf
  unit := {
    app := fun b a f => PLift.up (by
      cases a <;> exact f.down.symm)
    nat_l := fun _ _ => rfl
    nat_r := fun _ _ => rfl
  }
  mul := {
    app := fun _ _ =>
      profCompLift (Q := xorProf) (P := profList xorProf)
        (fun _ q r => PLift.up ((listRel_xor r).trans q.down))
        (fun _ _ _ => rfl)
    nat_l := fun _ x => by revert x; exact Quot.ind (fun _ => rfl)
    nat_r := fun _ x => by revert x; exact Quot.ind (fun _ => rfl)
  }
  unit_left := fun _ _ _ => rfl
  unit_right := fun _ _ _ => rfl
  unitInv := {
    app := fun b a x => PLift.up (by
      have hx : [a].foldl xor false = b := x.down
      cases a <;> exact hx.symm)
    nat_l := fun _ _ => rfl
    nat_r := fun _ _ => rfl
  }
  unit_left_inv := fun _ _ _ => rfl
  unit_right_inv := fun _ _ _ => rfl
  mulInv := {
    app := fun c xss x => xorMulInvApp c xss x
    nat_l := fun _ _ => rfl
    nat_r := fun {c xss yss} f _ => by
      have hxy : xss = yss := listHomListBoolEq f
      subst hxy
      exact congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq (Prod.ext rfl (listRel_xor_sub _ _))))
  }
  mul_left_inv := fun c xss y => by
    revert y
    exact Quot.ind (fun s => by
      cases s with
      | mk bs qr =>
        cases qr with
        | mk q r =>
          dsimp only [profCompLift]
          have hbs : bs = xss.map (fun xs => xs.foldl xor false) := listRel_xor_eq r
          subst hbs
          exact congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq (Prod.ext rfl (listRel_xor_sub _ _)))))
  mul_right_inv := fun _ _ _ => rfl

/-- Trivial action profunctor `S(1) ⇸ 1`. -/
private def unitActProf : Prof (catList catUnit) catUnit where
  rel _ _ := PUnit
  lmap _ _ := PUnit.unit
  rmap _ _ := PUnit.unit
  lmap_id _ := rfl
  rmap_id _ := rfl
  lmap_comp _ _ _ := rfl
  rmap_comp _ _ _ := rfl
  lmap_rmap _ _ _ := rfl

private def mkListRelUnitAct :
    ∀ xss : List (List PUnit), ListRel unitActProf (xss.map (fun _ => PUnit.unit)) xss
  | [] => .nil
  | _ :: xss => .cons PUnit.unit (mkListRelUnitAct xss)

private theorem listRel_unitAct_eq :
    ∀ {bs : List PUnit} {xss : List (List PUnit)},
      ListRel unitActProf bs xss → bs = xss.map (fun _ => PUnit.unit)
  | [], [], .nil => rfl
  | PUnit.unit :: _, _ :: _, .cons _ rs => congrArg (List.cons PUnit.unit) (listRel_unitAct_eq rs)

private theorem listHomListUnitMap :
    ∀ {xss yss : List (List PUnit)}, ListHom (catList catUnit) xss yss →
      xss.map (fun _ => PUnit.unit) = yss.map (fun _ => PUnit.unit)
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons _ fs => congrArg (List.cons PUnit.unit) (listHomListUnitMap fs)

private theorem listRel_unitAct_sub :
    ∀ {bs : List PUnit} {xss : List (List PUnit)} (r₁ r₂ : ListRel unitActProf bs xss), r₁ = r₂
  | _, _, .nil, .nil => rfl
  | _, _, .cons PUnit.unit r₁, .cons PUnit.unit r₂ => congrArg (ListRel.cons PUnit.unit) (listRel_unitAct_sub r₁ r₂)

private def unitPseudoSAlg : PseudoSAlg catUnit where
  act := unitActProf
  unit := { app := fun _ _ _ => PUnit.unit, nat_l := fun _ _ => rfl, nat_r := fun _ _ => rfl }
  mul := { app := fun _ _ _ => PUnit.unit, nat_l := fun _ _ => rfl, nat_r := fun _ _ => rfl }
  unit_left := fun _ _ _ => rfl
  unit_right := fun _ _ _ => rfl
  unitInv := { app := fun _ _ _ => PUnit.unit, nat_l := fun _ _ => rfl, nat_r := fun _ _ => rfl }
  unit_left_inv := fun _ _ _ => rfl
  unit_right_inv := fun _ _ _ => rfl
  mulInv := {
    app := fun _ xss _ =>
      profCompMk (Q := unitActProf) (P := profList unitActProf) (xss.map (fun _ => PUnit.unit)) PUnit.unit (mkListRelUnitAct xss)
    nat_l := fun _ _ => rfl
    nat_r := fun {_ xss yss} f _ => by
      have hmap : xss.map (fun _ => PUnit.unit) = yss.map (fun _ => PUnit.unit) :=
        listHomListUnitMap f
      have hsig : ∀ {bs₁ bs₂ : List PUnit} (h : bs₁ = bs₂)
          (r₁ : ListRel unitActProf bs₁ yss) (r₂ : ListRel unitActProf bs₂ yss),
          (⟨bs₁, (PUnit.unit, r₁)⟩ : (bs : (catList catUnit).Obj) × unitActProf.rel PUnit.unit bs × (profList unitActProf).rel bs yss) =
          ⟨bs₂, (PUnit.unit, r₂)⟩ := by
        intro bs₁ bs₂ h r₁ r₂
        subst h
        exact congrArg
          (fun r => (⟨bs₁, (PUnit.unit, r)⟩ : (bs : (catList catUnit).Obj) × unitActProf.rel PUnit.unit bs × (profList unitActProf).rel bs yss))
          (listRel_unitAct_sub r₁ r₂)
      exact congrArg (Quot.mk _) (hsig hmap.symm _ _)
  }
  mul_left_inv := fun _ xss y => by
    revert y
    exact Quot.ind (fun s => by
      cases s with
      | mk bs qr =>
        cases qr with
        | mk q r =>
          have hbs := listRel_unitAct_eq r
          subst hbs
          exact congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq (Prod.ext rfl (listRel_unitAct_sub _ _)))))
  mul_right_inv := fun _ _ _ => rfl

/-- `augProf : catDisc Bool ⇸ catUnit` is not representable. -/
private theorem augProf_not_rep :
    ¬ ∃ a₀ : Bool, Nonempty (ProfIso augProf (repProfToUnit (catDisc Bool) a₀)) := by
  rintro ⟨a₀, ⟨iso⟩⟩
  have h : (repProfToUnit (catDisc Bool) a₀).rel PUnit.unit (!a₀) :=
    iso.toHom.app PUnit.unit (!a₀) PUnit.unit
  cases a₀ <;> cases h.down

private def mkListRelAug :
    ∀ xs : List Bool, ListRel augProf (xs.map (fun _ => PUnit.unit)) xs
  | [] => .nil
  | _ :: xs => .cons PUnit.unit (mkListRelAug xs)

private theorem listRel_aug_eq :
    ∀ {bs : List PUnit} {xs : List Bool},
      ListRel augProf bs xs → bs = xs.map (fun _ => PUnit.unit)
  | [], [], .nil => rfl
  | PUnit.unit :: _, _ :: _, .cons _ rs => congrArg (List.cons PUnit.unit) (listRel_aug_eq rs)

private theorem listRel_aug_sub :
    ∀ {bs : List PUnit} {xs : List Bool} (r₁ r₂ : ListRel augProf bs xs), r₁ = r₂
  | _, _, .nil, .nil => rfl
  | _, _, .cons PUnit.unit r₁, .cons PUnit.unit r₂ => congrArg (ListRel.cons PUnit.unit) (listRel_aug_sub r₁ r₂)

/-- `augProf` carries a `PseudoSAlgMor` from `xorPseudoSAlg` to `unitPseudoSAlg`. -/
private def augPseudoMor : PseudoSAlgMor xorPseudoSAlg unitPseudoSAlg augProf where
  phi := {
    toHom := {
      app := fun _ xs _ => profCompMk (xs.foldl xor false) PUnit.unit (PLift.up rfl)
      nat_l := fun _ _ => rfl
      nat_r := fun {_ xs ys} f _ => by
        have hxy : xs = ys := (listHomBoolEq f).down
        subst hxy
        rfl
    }
    invHom := {
      app := fun _ xs _ => profCompMk (xs.map (fun _ => PUnit.unit)) PUnit.unit (mkListRelAug xs)
      nat_l := fun _ _ => rfl
      nat_r := fun {_ xs ys} f _ => by
        have hxy : xs = ys := (listHomBoolEq f).down
        subst hxy
        dsimp only [profComp, profList]
        exact congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq (Prod.ext rfl (listRel_aug_sub _ _))))
    }
    left_inv := fun _ xs y => by
      revert y
      exact Quot.ind (fun s => by
        cases s with
        | mk bs qr =>
          cases qr with
          | mk q r =>
            have hbs := listRel_aug_eq r
            subst hbs
            exact congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq (Prod.ext rfl (listRel_aug_sub _ _)))))
    right_inv := fun _ xs y => by
      revert y
      exact Quot.ind (fun s => by
        cases s with
        | mk c pq =>
          cases pq with
          | mk p₀ q =>
            have hc : xs.foldl xor false = c := q.down
            subst hc
            rfl)
  }

end OMA.P_mo_352843

theorem OMA.solution : type_of% @OMA.S_mo_352843.main := by
  refine ⟨⟨@OMA.P_mo_352843.toPromon, ?_, ?_⟩, ?_, ?_⟩
  · intro A B α β p m
    exact ⟨OMA.P_mo_352843.pseudoMorToStrongPromon m⟩
  · refine ⟨OMA.P_mo_352843.xorPseudoSAlg, OMA.P_mo_352843.unitPseudoSAlg, rfl,
      OMA.P_mo_352843.augProf_not_rep, ⟨OMA.P_mo_352843.augPseudoMor⟩, ?_⟩
    exact ⟨(OMA.P_mo_352843.strongDayEquiv _ _ _).toFun
      (OMA.P_mo_352843.pseudoMorToStrongPromon OMA.P_mo_352843.augPseudoMor)⟩
  · intro A B M_A M_B p
    exact ⟨⟨OMA.P_mo_352843.laxDayEquiv M_A M_B p⟩, ⟨OMA.P_mo_352843.strongDayEquiv M_A M_B p⟩⟩
  · exact ⟨⟨OMA.P_mo_352843.oddArityAlg, rfl, ⟨OMA.P_mo_352843.oddArityUnitIso⟩⟩,
      OMA.P_mo_352843.noPseudoOddArity⟩
