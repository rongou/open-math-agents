import Mathlib.Logic.Basic

namespace OMA.S_mo_485000

/-!
# Day Convolution and the Monoidal Yoneda Embedding (MO 485000)

Formalization of MathOverflow question 485000:
"On the $(\infty, n)$ Day convolution and monoidal Yoneda embedding:
Given a monoidal (or symmetric / $E_k$-monoidal) category $\mathcal{C}$, how does
Day convolution endow $\mathrm{Psh}(\mathcal{C})$ with a monoidal structure making
the Yoneda embedding $y : \mathcal{C} \to \mathrm{Psh}(\mathcal{C})$ monoidal, why
does this follow directly from the universal property (HA 2.2.6) as well as the coend
formula, and how does the fibrational / Grothendieck-construction route work?"

We formalize the complete answer in four parts:
1. **Yoneda Lemma and Full Faithfulness**: Constructive bijection
   `PshHom (yonedaObj C a) F ≃ F(a)` and full faithfulness of `yonedaObj C`.
2. **Day Convolution Coend, Universal Property (HA 2.2.6.12), and Monoidal Structure**:
   Construct the Day convolution `dayConv M F G` explicitly as a dinaturality quotient
   `Quot (DayRel M F G c)`, prove its universal property
   `PshHom (dayConv M F G) H ≃ DayBilin M F G H` (left Kan extension of the external
   product along `⊗`), and prove the full symmetric monoidal structure on `Psh M.cat`
   (left/right unitors with `dayUnit M = yonedaObj M.cat M.unit`, associator, symmetry).
3. **Strong Symmetric Monoidal Yoneda Embedding**:
   Prove the canonical presheaf isomorphism
   `dayConv M (yonedaObj M.cat a) (yonedaObj M.cat b) ≅ yonedaObj M.cat (M.tensorObj a b)`
   compatible with the symmetry `M.swap a b`.
4. **Fibrational / Grothendieck Route (`Cart/C` prototype)**:
   Formalize discrete fibrations over `C` (`DiscFib C`), the Grothendieck elements
   fibration `elFib F`, and the slice fibration `sliceFib C a`, proving fiber recovery
   `FibOver (elFib F) c ≃ F(c)`, representable identification `sliceFib C a ≅ elFib (y a)`,
   and fibrational Day convolution `elFib (dayConv M (y a) (y b)) ≅ sliceFib M.cat (a ⊗ b)`.
-/

/-! ## Section 1: Small Categories, Strict Symmetric Monoidal Categories, and Presheaves -/

/-- A small category. -/
structure Cat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ x : Obj, Hom x x
  comp : ∀ {x y z : Obj}, Hom y z → Hom x y → Hom x z
  id_comp : ∀ {x y : Obj} (f : Hom x y), comp (id y) f = f
  comp_id : ∀ {x y : Obj} (f : Hom x y), comp f (id x) = f
  comp_assoc : ∀ {w x y z : Obj} (h : Hom y z) (g : Hom x y) (f : Hom w x),
    comp h (comp g f) = comp (comp h g) f

/-- A strict symmetric monoidal category `(C, ⊗, I, swap)`. -/
structure StrictSymMonCat where
  cat : Cat
  unit : cat.Obj
  tensorObj : cat.Obj → cat.Obj → cat.Obj
  tensorHom : ∀ {a1 a2 b1 b2 : cat.Obj},
    cat.Hom a1 a2 → cat.Hom b1 b2 → cat.Hom (tensorObj a1 b1) (tensorObj a2 b2)
  tensor_id : ∀ (a b : cat.Obj), tensorHom (cat.id a) (cat.id b) = cat.id (tensorObj a b)
  tensor_comp : ∀ {a1 a2 a3 b1 b2 b3 : cat.Obj}
    (f2 : cat.Hom a2 a3) (f1 : cat.Hom a1 a2) (g2 : cat.Hom b2 b3) (g1 : cat.Hom b1 b2),
    tensorHom (cat.comp f2 f1) (cat.comp g2 g1) =
      cat.comp (tensorHom f2 g2) (tensorHom f1 g1)
  tensor_assoc : ∀ a b c : cat.Obj, tensorObj (tensorObj a b) c = tensorObj a (tensorObj b c)
  unit_left : ∀ a : cat.Obj, tensorObj unit a = a
  unit_right : ∀ a : cat.Obj, tensorObj a unit = a
  tensorHom_assoc : ∀ {a1 a2 b1 b2 c1 c2 : cat.Obj}
    (f : cat.Hom a1 a2) (g : cat.Hom b1 b2) (h : cat.Hom c1 c2),
    HEq (tensorHom (tensorHom f g) h) (tensorHom f (tensorHom g h))
  tensorHom_unit_left : ∀ {a1 a2 : cat.Obj} (f : cat.Hom a1 a2),
    HEq (tensorHom (cat.id unit) f) f
  tensorHom_unit_right : ∀ {a1 a2 : cat.Obj} (f : cat.Hom a1 a2),
    HEq (tensorHom f (cat.id unit)) f
  swap : ∀ a b : cat.Obj, cat.Hom (tensorObj a b) (tensorObj b a)
  swap_inv : ∀ a b : cat.Obj, cat.comp (swap b a) (swap a b) = cat.id (tensorObj a b)
  swap_nat : ∀ {a1 a2 b1 b2 : cat.Obj} (f : cat.Hom a1 a2) (g : cat.Hom b1 b2),
    cat.comp (swap a2 b2) (tensorHom f g) = cat.comp (tensorHom g f) (swap a1 b1)

/-- A constructive bijection (isomorphism of types) between `α` and `β`. -/
structure TypeIso (α β : Type) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ x : α, invFun (toFun x) = x
  right_inv : ∀ y : β, toFun (invFun y) = y

/-- A contravariant presheaf `F : C^{op} → Type`. -/
structure Psh (C : Cat) where
  obj : C.Obj → Type
  map : ∀ {x y : C.Obj}, C.Hom x y → obj y → obj x
  map_id : ∀ (x : C.Obj) (s : obj x), map (C.id x) s = s
  map_comp : ∀ {x y z : C.Obj} (g : C.Hom y z) (f : C.Hom x y) (s : obj z),
    map (C.comp g f) s = map f (map g s)

/-- A natural transformation of presheaves `F → G`. -/
structure PshHom {C : Cat} (F G : Psh C) where
  app : ∀ x : C.Obj, F.obj x → G.obj x
  nat : ∀ {x y : C.Obj} (f : C.Hom x y) (s : F.obj y),
    app x (F.map f s) = G.map f (app y s)

/-- Identity natural transformation on a presheaf. -/
def PshHom.id {C : Cat} (F : Psh C) : PshHom F F where
  app := fun _ s => s
  nat := fun _ _ => rfl

/-- Composition of presheaf morphisms. -/
def PshHom.comp {C : Cat} {F G H : Psh C} (β : PshHom G H) (α : PshHom F G) : PshHom F H where
  app := fun x s => β.app x (α.app x s)
  nat := fun f s => by rw [α.nat, β.nat]

/-- An isomorphism of presheaves `F ≅ G`. -/
structure PshIso {C : Cat} (F G : Psh C) where
  toHom : PshHom F G
  invHom : PshHom G F
  left_inv : PshHom.comp invHom toHom = PshHom.id F
  right_inv : PshHom.comp toHom invHom = PshHom.id G

/-- The representable presheaf `y(a) = Hom_C(-, a)` (Yoneda embedding on objects). -/
def yonedaObj (C : Cat) (a : C.Obj) : Psh C where
  obj := fun x => C.Hom x a
  map := fun f g => C.comp g f
  map_id := fun _ g => C.comp_id g
  map_comp := fun g f h => C.comp_assoc h g f

/-- The Yoneda embedding on morphisms `f : a → b ↦ y(f) : y(a) → y(b)`. -/
def yonedaHom (C : Cat) {a b : C.Obj} (f : C.Hom a b) :
    PshHom (yonedaObj C a) (yonedaObj C b) where
  app := fun _ g => C.comp f g
  nat := fun u g => C.comp_assoc f g u

/-! ## Section 2: Day Convolution Coend and Universal Property (HA 2.2.6) -/

/-- Generators `(a, b, x ∈ F(a), y ∈ G(b), h : c → a ⊗ b)` for the Day convolution coend
    `(F ⊛ G)(c) = ∫^{a, b} F(a) × G(b) × Hom(c, a ⊗ b)`. -/
structure DayGen (M : StrictSymMonCat) (F G : Psh M.cat) (c : M.cat.Obj) where
  a : M.cat.Obj
  b : M.cat.Obj
  x : F.obj a
  y : G.obj b
  h : M.cat.Hom c (M.tensorObj a b)

/-- The dinaturality relation generating the Day convolution coend quotient. -/
inductive DayRel (M : StrictSymMonCat) (F G : Psh M.cat) (c : M.cat.Obj) :
    DayGen M F G c → DayGen M F G c → Prop where
  | step_left {a1 a2 b : M.cat.Obj} (u : M.cat.Hom a1 a2)
      (x : F.obj a2) (y : G.obj b) (h : M.cat.Hom c (M.tensorObj a1 b)) :
      DayRel M F G c
        ⟨a1, b, F.map u x, y, h⟩
        ⟨a2, b, x, y, M.cat.comp (M.tensorHom u (M.cat.id b)) h⟩
  | step_right {a b1 b2 : M.cat.Obj} (v : M.cat.Hom b1 b2)
      (x : F.obj a) (y : G.obj b2) (h : M.cat.Hom c (M.tensorObj a b1)) :
      DayRel M F G c
        ⟨a, b1, x, G.map v y, h⟩
        ⟨a, b2, x, y, M.cat.comp (M.tensorHom (M.cat.id a) v) h⟩

/-- The Day convolution presheaf `F ⊛ G : Psh M.cat`. -/
def dayConv (M : StrictSymMonCat) (F G : Psh M.cat) : Psh M.cat where
  obj := fun c => Quot (DayRel M F G c)
  map := fun {c1 c2} f =>
    Quot.lift
      (fun g => Quot.mk (DayRel M F G c1) ⟨g.a, g.b, g.x, g.y, M.cat.comp g.h f⟩)
      (fun _ _ hr => by
        cases hr with
        | step_left u x y h =>
          rw [← M.cat.comp_assoc]
          exact Quot.sound (DayRel.step_left u x y (M.cat.comp h f))
        | step_right v x y h =>
          rw [← M.cat.comp_assoc]
          exact Quot.sound (DayRel.step_right v x y (M.cat.comp h f)))
  map_id := fun c s => by
    induction s using Quot.ind with
    | _ g =>
      show Quot.mk (DayRel M F G c) ⟨g.a, g.b, g.x, g.y, M.cat.comp g.h (M.cat.id c)⟩ =
        Quot.mk (DayRel M F G c) g
      rw [M.cat.comp_id]
  map_comp := fun {c1 c2 c3} g f s => by
    induction s using Quot.ind with
    | _ gen =>
      show Quot.mk (DayRel M F G c1) ⟨gen.a, gen.b, gen.x, gen.y, M.cat.comp gen.h (M.cat.comp g f)⟩ =
        Quot.mk (DayRel M F G c1) ⟨gen.a, gen.b, gen.x, gen.y, M.cat.comp (M.cat.comp gen.h g) f⟩
      rw [M.cat.comp_assoc]

/-- The monoidal unit of Day convolution: the representable presheaf `y(I)`. -/
def dayUnit (M : StrictSymMonCat) : Psh M.cat :=
  yonedaObj M.cat M.unit

/-- A bilinear / external-product natural transformation `F ⊠ G → H ∘ ⊗`, representing
    the right-hand side of the universal property of Day convolution (HA 2.2.6.12). -/
structure DayBilin (M : StrictSymMonCat) (F G H : Psh M.cat) where
  app : ∀ (a b : M.cat.Obj), F.obj a → G.obj b → H.obj (M.tensorObj a b)
  nat_left : ∀ {a1 a2 b : M.cat.Obj} (u : M.cat.Hom a1 a2) (x : F.obj a2) (y : G.obj b),
    app a1 b (F.map u x) y = H.map (M.tensorHom u (M.cat.id b)) (app a2 b x y)
  nat_right : ∀ {a b1 b2 : M.cat.Obj} (v : M.cat.Hom b1 b2) (x : F.obj a) (y : G.obj b2),
    app a b1 x (G.map v y) = H.map (M.tensorHom (M.cat.id a) v) (app a b2 x y)

/-! ## Section 3: Fibrational / Grothendieck Construction Route (`DiscFib C`) -/

/-- A discrete fibration `p : E → C` (the 1-categorical prototype of Cartesian fibrations
    `Cart_{/C}` in Route 2 of MO 485000): a total category `tot` with a functor `proj` to `C`
    admitting unique Cartesian lifts of morphisms in `C`. -/
structure DiscFib (C : Cat) where
  tot : Cat
  projObj : tot.Obj → C.Obj
  projHom : ∀ {e1 e2 : tot.Obj}, tot.Hom e1 e2 → C.Hom (projObj e1) (projObj e2)
  proj_id : ∀ e : tot.Obj, projHom (tot.id e) = C.id (projObj e)
  proj_comp : ∀ {e1 e2 e3 : tot.Obj} (g : tot.Hom e2 e3) (f : tot.Hom e1 e2),
    projHom (tot.comp g f) = C.comp (projHom g) (projHom f)
  liftObj : ∀ (e : tot.Obj) {c : C.Obj}, C.Hom c (projObj e) → tot.Obj
  liftObj_proj : ∀ (e : tot.Obj) {c : C.Obj} (f : C.Hom c (projObj e)),
    projObj (liftObj e f) = c
  liftHom : ∀ (e : tot.Obj) {c : C.Obj} (f : C.Hom c (projObj e)),
    tot.Hom (liftObj e f) e
  liftHom_proj : ∀ (e : tot.Obj) {c : C.Obj} (f : C.Hom c (projObj e)),
    HEq (projHom (liftHom e f)) f

/-- A morphism of discrete fibrations over `C` (functor commuting strictly with projections). -/
structure DiscFibHom {C : Cat} (E1 E2 : DiscFib C) where
  onObj : E1.tot.Obj → E2.tot.Obj
  onHom : ∀ {x y : E1.tot.Obj}, E1.tot.Hom x y → E2.tot.Hom (onObj x) (onObj y)
  on_id : ∀ x : E1.tot.Obj, onHom (E1.tot.id x) = E2.tot.id (onObj x)
  on_comp : ∀ {x y z : E1.tot.Obj} (g : E1.tot.Hom y z) (f : E1.tot.Hom x y),
    onHom (E1.tot.comp g f) = E2.tot.comp (onHom g) (onHom f)
  comm_proj : ∀ x : E1.tot.Obj, E2.projObj (onObj x) = E1.projObj x

/-- An isomorphism of discrete fibrations over `C`. -/
structure DiscFibIso {C : Cat} (E1 E2 : DiscFib C) where
  toHom : DiscFibHom E1 E2
  invHom : DiscFibHom E2 E1
  left_inv_obj : ∀ x : E1.tot.Obj, invHom.onObj (toHom.onObj x) = x
  right_inv_obj : ∀ y : E2.tot.Obj, toHom.onObj (invHom.onObj y) = y
  left_inv_hom : ∀ {x y : E1.tot.Obj} (f : E1.tot.Hom x y),
    HEq (invHom.onHom (toHom.onHom f)) f
  right_inv_hom : ∀ {x y : E2.tot.Obj} (g : E2.tot.Hom x y),
    HEq (toHom.onHom (invHom.onHom g)) g

/-- The fiber of a discrete fibration `E` over an object `c : C.Obj`. -/
def fibOver {C : Cat} (E : DiscFib C) (c : C.Obj) : Type :=
  { e : E.tot.Obj // E.projObj e = c }

/-- Objects of the category of elements `∫ F` of a presheaf `F : Psh C`. -/
structure ElObj {C : Cat} (F : Psh C) where
  base : C.Obj
  elem : F.obj base

/-- Morphisms in the category of elements `∫ F`. -/
structure ElHom {C : Cat} {F : Psh C} (x y : ElObj F) where
  hom : C.Hom x.base y.base
  compat : F.map hom y.elem = x.elem

/-- The Grothendieck category of elements `elFib F : DiscFib C` of a presheaf `F : Psh C`. -/
def elFib {C : Cat} (F : Psh C) : DiscFib C where
  tot := {
    Obj := ElObj F
    Hom := ElHom
    id := fun x => { hom := C.id x.base, compat := F.map_id x.base x.elem }
    comp := fun g f => {
      hom := C.comp g.hom f.hom
      compat := by rw [F.map_comp, g.compat, f.compat]
    }
    id_comp := fun f => by cases f; dsimp only; congr 1; exact C.id_comp _
    comp_id := fun f => by cases f; dsimp only; congr 1; exact C.comp_id _
    comp_assoc := fun h g f => by
      cases h; cases g; cases f; dsimp only; congr 1; exact C.comp_assoc _ _ _
  }
  projObj := fun x => x.base
  projHom := fun f => f.hom
  proj_id := fun _ => rfl
  proj_comp := fun _ _ => rfl
  liftObj := fun e {c} f => ⟨c, F.map f e.elem⟩
  liftObj_proj := fun _ {_} _ => rfl
  liftHom := fun _ {_} f => ⟨f, rfl⟩
  liftHom_proj := fun _ {_} _ => HEq.rfl

/-- The slice fibration `C_{/a} → C` over an object `a : C.Obj`. -/
def sliceFib (C : Cat) (a : C.Obj) : DiscFib C :=
  elFib (yonedaObj C a)

/-! ## Main Theorem (MO 485000) -/

/--
**Main Theorem (MO 485000 — Day Convolution and the Monoidal Yoneda Embedding)**:

1. **Yoneda Lemma & Full Faithfulness**:
   For every small category `C`, object `a : C.Obj`, and presheaf `F : Psh C`, there is a
   constructive bijection `PshHom (yonedaObj C a) F ≃ F.obj a`, and for all `a, b : C.Obj`
   the Yoneda map `yonedaHom C : C.Hom a b → PshHom (yonedaObj C a) (yonedaObj C b)` is a
   bijection (full faithfulness).

2. **Day Convolution Universal Property (HA 2.2.6.12) & Symmetric Monoidal Structure**:
   For every strict symmetric monoidal category `M` and presheaves `F, G, H : Psh M.cat`:
   - Universal adjunction: `PshHom (dayConv M F G) H ≃ DayBilin M F G H` (characterizing
     `F ⊛ G` as the left Kan extension of `F ⊠ G` along `⊗`).
   - Symmetric monoidal structure on `Psh M.cat`:
     - Left unitor: `dayConv M (dayUnit M) F ≅ F`,
     - Right unitor: `dayConv M F (dayUnit M) ≅ F`,
     - Associator: `dayConv M (dayConv M F G) H ≅ dayConv M F (dayConv M G H)`,
     - Symmetry: `dayConv M F G ≅ dayConv M G F`.

3. **Strong Symmetric Monoidal Yoneda Embedding**:
   For every strict symmetric monoidal category `M` and objects `a, b : M.cat.Obj`:
   - Canonical monoidal isomorphism `φ : dayConv M (yonedaObj M.cat a) (yonedaObj M.cat b) ≅
     yonedaObj M.cat (M.tensorObj a b)` (with `dayUnit M = yonedaObj M.cat M.unit`),
   - Compatibility with symmetry: `φ` intertwines the Day symmetry isomorphism on
     `y(a) ⊛ y(b)` with `yonedaHom M.cat (M.swap a b)`.

4. **Fibrational / Grothendieck Construction Route (`DiscFib C`)**:
   - For every `C`, `F : Psh C`, and `c : C.Obj`, the fiber `fibOver (elFib F) c` is
     canonically bijective to `F.obj c`.
   - For every strict symmetric monoidal category `M` and `a, b : M.cat.Obj`, the
     Grothendieck fibration of the Day convolution of representables is canonically
     isomorphic as a discrete fibration over `M.cat` to the slice fibration of `a ⊗ b`:
     `DiscFibIso (elFib (dayConv M (yonedaObj M.cat a) (yonedaObj M.cat b)))
       (sliceFib M.cat (M.tensorObj a b))`.
-/
theorem main :
    -- (1) Yoneda lemma and full faithfulness
    (∀ (C : Cat) (a : C.Obj) (F : Psh C),
      Nonempty (TypeIso (PshHom (yonedaObj C a) F) (F.obj a))) ∧
    (∀ (C : Cat) (a b : C.Obj),
      ∃ iso : TypeIso (C.Hom a b) (PshHom (yonedaObj C a) (yonedaObj C b)),
        iso.toFun = yonedaHom C) ∧
    -- (2) Day convolution universal property (HA 2.2.6.12) and symmetric monoidal structure
    (∀ (M : StrictSymMonCat) (F G H : Psh M.cat),
      Nonempty (TypeIso (PshHom (dayConv M F G) H) (DayBilin M F G H)) ∧
      Nonempty (PshIso (dayConv M (dayUnit M) F) F) ∧
      Nonempty (PshIso (dayConv M F (dayUnit M)) F) ∧
      Nonempty (PshIso (dayConv M (dayConv M F G) H) (dayConv M F (dayConv M G H))) ∧
      Nonempty (PshIso (dayConv M F G) (dayConv M G F))) ∧
    -- (3) Strong symmetric monoidal Yoneda embedding
    (∀ (M : StrictSymMonCat) (a b : M.cat.Obj),
      ∃ (isoAB : PshIso (dayConv M (yonedaObj M.cat a) (yonedaObj M.cat b))
          (yonedaObj M.cat (M.tensorObj a b)))
        (isoBA : PshIso (dayConv M (yonedaObj M.cat b) (yonedaObj M.cat a))
          (yonedaObj M.cat (M.tensorObj b a)))
        (sym : PshIso (dayConv M (yonedaObj M.cat a) (yonedaObj M.cat b))
          (dayConv M (yonedaObj M.cat b) (yonedaObj M.cat a))),
        PshHom.comp isoBA.toHom sym.toHom =
          PshHom.comp (yonedaHom M.cat (M.swap a b)) isoAB.toHom) ∧
    -- (4) Fibrational / Grothendieck construction route
    ((∀ (C : Cat) (F : Psh C) (c : C.Obj), Nonempty (TypeIso (fibOver (elFib F) c) (F.obj c))) ∧
      (∀ (M : StrictSymMonCat) (a b : M.cat.Obj),
        Nonempty (DiscFibIso
          (elFib (dayConv M (yonedaObj M.cat a) (yonedaObj M.cat b)))
          (sliceFib M.cat (M.tensorObj a b))))) := by
  sorry

end OMA.S_mo_485000
