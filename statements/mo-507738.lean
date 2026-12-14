import Mathlib.Init

/-!
# Change of Base for Double Categories (MO 507738)

We formalize strict double categories (with vertical category `B₀` and 2-cell
category `B₁` over `B₀ × B₀`), vertical pullbacks, slice categories `B₁ / M`,
strict double fibrations `F : E → B`, and framed bicategories, and establish:
1. (Question 1) Given a double category `B` with vertical pullbacks and any
   2-cell `θ : N → M` in `B₁`, pulling back along `θ` defines a base change
   functor `θ* : B₁ / M → B₁ / N` right adjoint to post-composition `Σ_θ ⊣ θ*`;
   this is witnessed on the concrete double category `sqDoubleCat` of
   commutative squares in `Type`.
2. (Question 2a) Given any strict double fibration `F : E → B` (with no framing
   or pullback assumptions on `B`), cartesian lifting along any `θ : N → M`
   induces a reindexing functor `θ* : Fiber(F₁, M) → Fiber(F₁, N)`, unique up
   to fiber isomorphism and pseudofunctorial in `θ`.
3. (Question 2b) Base change via vertical pullbacks is a special case of
   fibration reindexing: a commutative square in `B₁` is a vertical pullback
   iff it is cartesian for the codomain projection `Arr(B₁) → B₁`.
4. (Question 2c) When `B` is additionally a framed bicategory, lifting the
   `(src, tgt)`-cartesian cell over any vertical boundary pair `(f, g)` in `B₀`
   along `F₁` yields an `F₁`-cartesian restriction `φ : e' → e` in `E₁` whose
   source and target vertical morphisms are `F₀`-cartesian lifts of `f` and `g`.
-/

namespace OMA.S_mo_507738

/-! ### Strict Double Categories -/

structure DoubleCat where
  Obj0 : Type 1
  Hom0 : Obj0 → Obj0 → Type
  id0 : ∀ A : Obj0, Hom0 A A
  comp0 : ∀ {A B C : Obj0}, Hom0 B C → Hom0 A B → Hom0 A C
  id0_comp0 : ∀ {A B : Obj0} (f : Hom0 A B), comp0 (id0 B) f = f
  comp0_id0 : ∀ {A B : Obj0} (f : Hom0 A B), comp0 f (id0 A) = f
  comp0_assoc : ∀ {A B C D : Obj0} (h : Hom0 C D) (g : Hom0 B C) (f : Hom0 A B),
    comp0 (comp0 h g) f = comp0 h (comp0 g f)
  Obj1 : Type 1
  src : Obj1 → Obj0
  tgt : Obj1 → Obj0
  Mor1 : Obj1 → Obj1 → Type
  mor1Src : ∀ {N M : Obj1}, Mor1 N M → Hom0 (src N) (src M)
  mor1Tgt : ∀ {N M : Obj1}, Mor1 N M → Hom0 (tgt N) (tgt M)
  mor1Id : ∀ M : Obj1, Mor1 M M
  mor1Comp : ∀ {L N M : Obj1}, Mor1 N M → Mor1 L N → Mor1 L M
  mor1Id_src : ∀ M : Obj1, mor1Src (mor1Id M) = id0 (src M)
  mor1Id_tgt : ∀ M : Obj1, mor1Tgt (mor1Id M) = id0 (tgt M)
  mor1Comp_src : ∀ {L N M : Obj1} (θ₂ : Mor1 N M) (θ₁ : Mor1 L N),
    mor1Src (mor1Comp θ₂ θ₁) = comp0 (mor1Src θ₂) (mor1Src θ₁)
  mor1Comp_tgt : ∀ {L N M : Obj1} (θ₂ : Mor1 N M) (θ₁ : Mor1 L N),
    mor1Tgt (mor1Comp θ₂ θ₁) = comp0 (mor1Tgt θ₂) (mor1Tgt θ₁)
  mor1_id_comp : ∀ {N M : Obj1} (θ : Mor1 N M), mor1Comp (mor1Id M) θ = θ
  mor1_comp_id : ∀ {N M : Obj1} (θ : Mor1 N M), mor1Comp θ (mor1Id N) = θ
  mor1_assoc : ∀ {K L N M : Obj1} (θ₃ : Mor1 N M) (θ₂ : Mor1 L N) (θ₁ : Mor1 K L),
    mor1Comp (mor1Comp θ₃ θ₂) θ₁ = mor1Comp θ₃ (mor1Comp θ₂ θ₁)

def mor1Cast {B : DoubleCat} {A₁ A₂ C₁ C₂ : B.Obj1}
    (hA : A₁ = A₂) (hC : C₁ = C₂) (θ : B.Mor1 A₁ C₁) : B.Mor1 A₂ C₂ := by
  subst hA; subst hC; exact θ

/-! ### Concrete Double Category of Commutative Squares in `Type` -/

def sqDoubleCat : DoubleCat where
  Obj0 := Type
  Hom0 A B := A → B
  id0 _ := fun x => x
  comp0 g f := fun x => g (f x)
  id0_comp0 _ := rfl
  comp0_id0 _ := rfl
  comp0_assoc _ _ _ := rfl
  Obj1 := Σ (A B : Type), (A → B)
  src N := N.1
  tgt N := N.2.1
  Mor1 N M := { p : (N.1 → M.1) × (N.2.1 → M.2.1) // ∀ x : N.1, M.2.2 (p.1 x) = p.2 (N.2.2 x) }
  mor1Src θ := θ.1.1
  mor1Tgt θ := θ.1.2
  mor1Id _ := ⟨⟨fun x => x, fun y => y⟩, fun _ => rfl⟩
  mor1Comp θ₂ θ₁ := ⟨⟨fun x => θ₂.1.1 (θ₁.1.1 x), fun y => θ₂.1.2 (θ₁.1.2 y)⟩,
    fun x => (θ₂.2 (θ₁.1.1 x)).trans (congrArg θ₂.1.2 (θ₁.2 x))⟩
  mor1Id_src _ := rfl
  mor1Id_tgt _ := rfl
  mor1Comp_src _ _ := rfl
  mor1Comp_tgt _ _ := rfl
  mor1_id_comp _ := rfl
  mor1_comp_id _ := rfl
  mor1_assoc _ _ _ := rfl

/-! ### Vertical Pullbacks and Slice Base Change `B₁ / M → B₁ / N` -/

def IsVertPullback (B : DoubleCat) {N M X P : B.Obj1}
    (θ : B.Mor1 N M) (p : B.Mor1 X M) (π₁ : B.Mor1 P N) (π₂ : B.Mor1 P X) : Prop :=
  B.mor1Comp θ π₁ = B.mor1Comp p π₂ ∧
  ∀ {W : B.Obj1} (q₁ : B.Mor1 W N) (q₂ : B.Mor1 W X),
    B.mor1Comp θ q₁ = B.mor1Comp p q₂ →
    ∃ u : B.Mor1 W P,
      B.mor1Comp π₁ u = q₁ ∧ B.mor1Comp π₂ u = q₂ ∧
      ∀ u' : B.Mor1 W P, B.mor1Comp π₁ u' = q₁ → B.mor1Comp π₂ u' = q₂ → u' = u

structure HasVertPullbacks (B : DoubleCat) where
  pbObj : ∀ {N M X : B.Obj1}, B.Mor1 N M → B.Mor1 X M → B.Obj1
  pbPr1 : ∀ {N M X : B.Obj1} (θ : B.Mor1 N M) (p : B.Mor1 X M), B.Mor1 (pbObj θ p) N
  pbPr2 : ∀ {N M X : B.Obj1} (θ : B.Mor1 N M) (p : B.Mor1 X M), B.Mor1 (pbObj θ p) X
  pbSpec : ∀ {N M X : B.Obj1} (θ : B.Mor1 N M) (p : B.Mor1 X M),
    IsVertPullback B θ p (pbPr1 θ p) (pbPr2 θ p)

structure SliceObj (B : DoubleCat) (M : B.Obj1) where
  dom : B.Obj1
  proj : B.Mor1 dom M

structure SliceHom {B : DoubleCat} {M : B.Obj1} (x y : SliceObj B M) where
  hom : B.Mor1 x.dom y.dom
  comm : B.mor1Comp y.proj hom = x.proj

def sliceId {B : DoubleCat} {M : B.Obj1} (x : SliceObj B M) : SliceHom x x :=
  ⟨B.mor1Id x.dom, B.mor1_comp_id x.proj⟩

def sliceComp {B : DoubleCat} {M : B.Obj1} {x y z : SliceObj B M}
    (g : SliceHom y z) (f : SliceHom x y) : SliceHom x z :=
  ⟨B.mor1Comp g.hom f.hom, by
    rw [← B.mor1_assoc, g.comm, f.comm]⟩

def postCompObj {B : DoubleCat} {N M : B.Obj1} (θ : B.Mor1 N M) (x : SliceObj B N) :
    SliceObj B M :=
  ⟨x.dom, B.mor1Comp θ x.proj⟩

def baseChangeObj {B : DoubleCat} (hb : HasVertPullbacks B)
    {N M : B.Obj1} (θ : B.Mor1 N M) (y : SliceObj B M) : SliceObj B N :=
  ⟨hb.pbObj θ y.proj, hb.pbPr1 θ y.proj⟩

noncomputable def baseChangeMap {B : DoubleCat} (hb : HasVertPullbacks B)
    {N M : B.Obj1} (θ : B.Mor1 N M) {y₁ y₂ : SliceObj B M} (f : SliceHom y₁ y₂) :
    SliceHom (baseChangeObj hb θ y₁) (baseChangeObj hb θ y₂) :=
  let hcomm : B.mor1Comp θ (hb.pbPr1 θ y₁.proj) =
      B.mor1Comp y₂.proj (B.mor1Comp f.hom (hb.pbPr2 θ y₁.proj)) := by
    rw [← B.mor1_assoc, f.comm, (hb.pbSpec θ y₁.proj).1]
  let hex := (hb.pbSpec θ y₂.proj).2 (hb.pbPr1 θ y₁.proj)
    (B.mor1Comp f.hom (hb.pbPr2 θ y₁.proj)) hcomm
  ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩

/-! ### Codomain Projection Cartesian Squares -/

def IsCodCartesian (B : DoubleCat) {N M X P : B.Obj1}
    (θ : B.Mor1 N M) (p : B.Mor1 X M) (π₁ : B.Mor1 P N) (π₂ : B.Mor1 P X) : Prop :=
  B.mor1Comp θ π₁ = B.mor1Comp p π₂ ∧
  ∀ {K W : B.Obj1} (r : B.Mor1 W K) (α : B.Mor1 K N) (ψ : B.Mor1 W X),
    B.mor1Comp (B.mor1Comp θ α) r = B.mor1Comp p ψ →
    ∃ u : B.Mor1 W P,
      B.mor1Comp π₁ u = B.mor1Comp α r ∧ B.mor1Comp π₂ u = ψ ∧
      ∀ u' : B.Mor1 W P,
        B.mor1Comp π₁ u' = B.mor1Comp α r → B.mor1Comp π₂ u' = ψ → u' = u

/-! ### Strict Double Functors, Fibrations, Fibers, and Framed Bicategories -/

structure StrictDoubleFunctor (E B : DoubleCat) where
  F0 : E.Obj0 → B.Obj0
  F0Map : ∀ {a b : E.Obj0}, E.Hom0 a b → B.Hom0 (F0 a) (F0 b)
  F0_id : ∀ a : E.Obj0, F0Map (E.id0 a) = B.id0 (F0 a)
  F0_comp : ∀ {a b c : E.Obj0} (g : E.Hom0 b c) (f : E.Hom0 a b),
    F0Map (E.comp0 g f) = B.comp0 (F0Map g) (F0Map f)
  F1 : E.Obj1 → B.Obj1
  F1_src : ∀ e : E.Obj1, B.src (F1 e) = F0 (E.src e)
  F1_tgt : ∀ e : E.Obj1, B.tgt (F1 e) = F0 (E.tgt e)
  F1Map : ∀ {e₁ e₂ : E.Obj1}, E.Mor1 e₁ e₂ → B.Mor1 (F1 e₁) (F1 e₂)
  F1_id : ∀ e : E.Obj1, F1Map (E.mor1Id e) = B.mor1Id (F1 e)
  F1_comp : ∀ {e₁ e₂ e₃ : E.Obj1} (φ₂ : E.Mor1 e₂ e₃) (φ₁ : E.Mor1 e₁ e₂),
    F1Map (E.mor1Comp φ₂ φ₁) = B.mor1Comp (F1Map φ₂) (F1Map φ₁)
  F1Map_src : ∀ {e₁ e₂ : E.Obj1} (φ : E.Mor1 e₁ e₂),
    B.mor1Src (F1Map φ) = F1_src e₂ ▸ F1_src e₁ ▸ F0Map (E.mor1Src φ)
  F1Map_tgt : ∀ {e₁ e₂ : E.Obj1} (φ : E.Mor1 e₁ e₂),
    B.mor1Tgt (F1Map φ) = F1_tgt e₂ ▸ F1_tgt e₁ ▸ F0Map (E.mor1Tgt φ)

def IsCartesian0 {E B : DoubleCat} (F : StrictDoubleFunctor E B)
    {a' a : E.Obj0} (u : E.Hom0 a' a) : Prop :=
  ∀ {c : E.Obj0} (v : E.Hom0 c a) (α : B.Hom0 (F.F0 c) (F.F0 a')),
    B.comp0 (F.F0Map u) α = F.F0Map v →
    ∃ w : E.Hom0 c a',
      F.F0Map w = α ∧ E.comp0 u w = v ∧
      ∀ w' : E.Hom0 c a', F.F0Map w' = α → E.comp0 u w' = v → w' = w

def IsCartesian1 {E B : DoubleCat} (F : StrictDoubleFunctor E B)
    {e' e : E.Obj1} (φ : E.Mor1 e' e) : Prop :=
  ∀ {d : E.Obj1} (ψ : E.Mor1 d e) (α : B.Mor1 (F.F1 d) (F.F1 e')),
    B.mor1Comp (F.F1Map φ) α = F.F1Map ψ →
    ∃ h : E.Mor1 d e',
      F.F1Map h = α ∧ E.mor1Comp φ h = ψ ∧
      ∀ h' : E.Mor1 d e', F.F1Map h' = α → E.mor1Comp φ h' = ψ → h' = h

structure StrictDoubleFibration (E B : DoubleCat) extends StrictDoubleFunctor E B where
  lift0Obj : ∀ {b' : B.Obj0} {a : E.Obj0}, B.Hom0 b' (F0 a) → E.Obj0
  lift0Over : ∀ {b' : B.Obj0} {a : E.Obj0} (f : B.Hom0 b' (F0 a)), F0 (lift0Obj f) = b'
  lift0Hom : ∀ {b' : B.Obj0} {a : E.Obj0} (f : B.Hom0 b' (F0 a)), E.Hom0 (lift0Obj f) a
  lift0Map : ∀ {b' : B.Obj0} {a : E.Obj0} (f : B.Hom0 b' (F0 a)),
    F0Map (lift0Hom f) = (lift0Over f).symm ▸ f
  lift0Cart : ∀ {b' : B.Obj0} {a : E.Obj0} (f : B.Hom0 b' (F0 a)),
    IsCartesian0 toStrictDoubleFunctor (lift0Hom f)
  lift1Obj : ∀ {N : B.Obj1} {e : E.Obj1}, B.Mor1 N (F1 e) → E.Obj1
  lift1Over : ∀ {N : B.Obj1} {e : E.Obj1} (θ : B.Mor1 N (F1 e)), F1 (lift1Obj θ) = N
  lift1Mor : ∀ {N : B.Obj1} {e : E.Obj1} (θ : B.Mor1 N (F1 e)), E.Mor1 (lift1Obj θ) e
  lift1Map : ∀ {N : B.Obj1} {e : E.Obj1} (θ : B.Mor1 N (F1 e)),
    F1Map (lift1Mor θ) = (lift1Over θ).symm ▸ θ
  lift1Cart : ∀ {N : B.Obj1} {e : E.Obj1} (θ : B.Mor1 N (F1 e)),
    IsCartesian1 toStrictDoubleFunctor (lift1Mor θ)
  src_preserves_cart : ∀ {e' e : E.Obj1} (φ : E.Mor1 e' e),
    IsCartesian1 toStrictDoubleFunctor φ → IsCartesian0 toStrictDoubleFunctor (E.mor1Src φ)
  tgt_preserves_cart : ∀ {e' e : E.Obj1} (φ : E.Mor1 e' e),
    IsCartesian1 toStrictDoubleFunctor φ → IsCartesian0 toStrictDoubleFunctor (E.mor1Tgt φ)

structure FiberObj {E B : DoubleCat} (F : StrictDoubleFunctor E B) (M : B.Obj1) where
  obj : E.Obj1
  over : F.F1 obj = M

structure FiberHom {E B : DoubleCat} (F : StrictDoubleFunctor E B) {M : B.Obj1}
    (x y : FiberObj F M) where
  hom : E.Mor1 x.obj y.obj
  over : F.F1Map hom = mor1Cast x.over.symm y.over.symm (B.mor1Id M)

def fiberId {E B : DoubleCat} (F : StrictDoubleFunctor E B) {M : B.Obj1}
    (x : FiberObj F M) : FiberHom F x x :=
  ⟨E.mor1Id x.obj, by
    rcases x with ⟨xo, rfl⟩
    exact F.F1_id xo⟩

def fiberComp {E B : DoubleCat} (F : StrictDoubleFunctor E B) {M : B.Obj1}
    {x y z : FiberObj F M} (g : FiberHom F y z) (f : FiberHom F x y) : FiberHom F x z :=
  ⟨E.mor1Comp g.hom f.hom, by
    have haux : ∀ {A₁ A₂ A₃ : B.Obj1} (h₁ : A₁ = M) (h₂ : A₂ = M) (h₃ : A₃ = M),
        B.mor1Comp (mor1Cast h₂.symm h₃.symm (B.mor1Id M)) (mor1Cast h₁.symm h₂.symm (B.mor1Id M)) =
          mor1Cast h₁.symm h₃.symm (B.mor1Id M) := by
      intro A₁ A₂ A₃ h₁ h₂ h₃
      subst h₁; subst h₂; subst h₃
      dsimp only [mor1Cast]
      exact B.mor1_id_comp (B.mor1Id _)
    rw [F.F1_comp, g.over, f.over]
    exact haux x.over y.over z.over⟩

structure FiberIso {E B : DoubleCat} (F : StrictDoubleFunctor E B) {M : B.Obj1}
    (x y : FiberObj F M) where
  toHom : FiberHom F x y
  invHom : FiberHom F y x
  inv_to : fiberComp F invHom toHom = fiberId F x
  to_inv : fiberComp F toHom invHom = fiberId F y

def reindexObj {E B : DoubleCat} (F : StrictDoubleFibration E B)
    {N M : B.Obj1} (θ : B.Mor1 N M) (x : FiberObj F.toStrictDoubleFunctor M) :
    FiberObj F.toStrictDoubleFunctor N :=
  ⟨F.lift1Obj (x.over.symm ▸ θ), F.lift1Over (x.over.symm ▸ θ)⟩

noncomputable def reindexMap {E B : DoubleCat} (F : StrictDoubleFibration E B)
    {N M : B.Obj1} (θ : B.Mor1 N M) {x y : FiberObj F.toStrictDoubleFunctor M}
    (f : FiberHom F.toStrictDoubleFunctor x y) :
    FiberHom F.toStrictDoubleFunctor (reindexObj F θ x) (reindexObj F θ y) :=
  let θx : B.Mor1 N (F.F1 x.obj) := x.over.symm ▸ θ
  let θy : B.Mor1 N (F.F1 y.obj) := y.over.symm ▸ θ
  let α : B.Mor1 (F.F1 (F.lift1Obj θx)) (F.F1 (F.lift1Obj θy)) :=
    mor1Cast (F.lift1Over θx).symm (F.lift1Over θy).symm (B.mor1Id N)
  have hcomm : B.mor1Comp (F.F1Map (F.lift1Mor θy)) α =
      F.F1Map (E.mor1Comp f.hom (F.lift1Mor θx)) := by
    have haux : ∀ {A₁ A₂ C₁ C₂ : B.Obj1}
        (hA₁ : A₁ = N) (hA₂ : A₂ = N) (hC₁ : C₁ = M) (hC₂ : C₂ = M),
        B.mor1Comp (hA₂.symm ▸ (hC₂.symm ▸ θ)) (mor1Cast hA₁.symm hA₂.symm (B.mor1Id N)) =
          B.mor1Comp (mor1Cast hC₁.symm hC₂.symm (B.mor1Id M)) (hA₁.symm ▸ (hC₁.symm ▸ θ)) := by
      intro A₁ A₂ C₁ C₂ hA₁ hA₂ hC₁ hC₂
      subst hA₁; subst hA₂; subst hC₁; subst hC₂
      dsimp only [mor1Cast]
      rw [B.mor1_comp_id, B.mor1_id_comp]
    rw [F.F1_comp, F.lift1Map θy, F.lift1Map θx, f.over]
    exact haux (F.lift1Over θx) (F.lift1Over θy) x.over y.over
  let hex := F.lift1Cart θy (E.mor1Comp f.hom (F.lift1Mor θx)) α hcomm
  ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩

/-! ### Framed Bicategories -/

def IsBoundaryCartesian (B : DoubleCat) {N M : B.Obj1} (θ : B.Mor1 N M) : Prop :=
  ∀ {L : B.Obj1} (ψ : B.Mor1 L M)
    (u : B.Hom0 (B.src L) (B.src N)) (v : B.Hom0 (B.tgt L) (B.tgt N)),
    B.comp0 (B.mor1Src θ) u = B.mor1Src ψ →
    B.comp0 (B.mor1Tgt θ) v = B.mor1Tgt ψ →
    ∃ χ : B.Mor1 L N,
      B.mor1Src χ = u ∧ B.mor1Tgt χ = v ∧ B.mor1Comp θ χ = ψ ∧
      ∀ χ' : B.Mor1 L N,
        B.mor1Src χ' = u → B.mor1Tgt χ' = v → B.mor1Comp θ χ' = ψ → χ' = χ

structure IsFramedBicategory (B : DoubleCat) where
  resObj : ∀ {A' B' : B.Obj0} (M : B.Obj1),
    B.Hom0 A' (B.src M) → B.Hom0 B' (B.tgt M) → B.Obj1
  resSrc : ∀ {A' B' : B.Obj0} (M : B.Obj1)
    (f : B.Hom0 A' (B.src M)) (g : B.Hom0 B' (B.tgt M)),
    B.src (resObj M f g) = A'
  resTgt : ∀ {A' B' : B.Obj0} (M : B.Obj1)
    (f : B.Hom0 A' (B.src M)) (g : B.Hom0 B' (B.tgt M)),
    B.tgt (resObj M f g) = B'
  resCell : ∀ {A' B' : B.Obj0} (M : B.Obj1)
    (f : B.Hom0 A' (B.src M)) (g : B.Hom0 B' (B.tgt M)),
    B.Mor1 (resObj M f g) M
  resCell_src : ∀ {A' B' : B.Obj0} (M : B.Obj1)
    (f : B.Hom0 A' (B.src M)) (g : B.Hom0 B' (B.tgt M)),
    B.mor1Src (resCell M f g) = (resSrc M f g).symm ▸ f
  resCell_tgt : ∀ {A' B' : B.Obj0} (M : B.Obj1)
    (f : B.Hom0 A' (B.src M)) (g : B.Hom0 B' (B.tgt M)),
    B.mor1Tgt (resCell M f g) = (resTgt M f g).symm ▸ g
  resCart : ∀ {A' B' : B.Obj0} (M : B.Obj1)
    (f : B.Hom0 A' (B.src M)) (g : B.Hom0 B' (B.tgt M)),
    IsBoundaryCartesian B (resCell M f g)

/-! ### Main Theorem -/

theorem main :
    -- (1) Question 1: Vertical pullbacks induce base change θ* : B₁ / M → B₁ / N with Σ_θ ⊣ θ*
    (∀ (B : DoubleCat) (hb : HasVertPullbacks B) {N M : B.Obj1} (θ : B.Mor1 N M),
      (∀ y : SliceObj B M, baseChangeMap hb θ (sliceId y) = sliceId (baseChangeObj hb θ y)) ∧
      (∀ {y₁ y₂ y₃ : SliceObj B M} (g : SliceHom y₂ y₃) (f : SliceHom y₁ y₂),
        baseChangeMap hb θ (sliceComp g f) =
          sliceComp (baseChangeMap hb θ g) (baseChangeMap hb θ f)) ∧
      (∀ (x : SliceObj B N) (y : SliceObj B M),
        ∃ (toAdj : SliceHom (postCompObj θ x) y → SliceHom x (baseChangeObj hb θ y))
          (invAdj : SliceHom x (baseChangeObj hb θ y) → SliceHom (postCompObj θ x) y),
          (∀ f, invAdj (toAdj f) = f) ∧ (∀ g, toAdj (invAdj g) = g))) ∧
    -- Concrete witness: commutative squares in Type form a double category with vertical pullbacks
    (Nonempty (HasVertPullbacks sqDoubleCat)) ∧
    -- (2a) Question 2: A strict double fibration ALONE (without framing/pullbacks on B)
    --      induces functorial, pseudofunctorial, and canonical base change Fiber(F₁, M) → Fiber(F₁, N)
    (∀ {E B : DoubleCat} (F : StrictDoubleFibration E B),
      (∀ {N M : B.Obj1} (θ : B.Mor1 N M) (x : FiberObj F.toStrictDoubleFunctor M),
        reindexMap F θ (fiberId F.toStrictDoubleFunctor x) =
          fiberId F.toStrictDoubleFunctor (reindexObj F θ x)) ∧
      (∀ {N M : B.Obj1} (θ : B.Mor1 N M) {x y z : FiberObj F.toStrictDoubleFunctor M}
        (g : FiberHom F.toStrictDoubleFunctor y z) (f : FiberHom F.toStrictDoubleFunctor x y),
        reindexMap F θ (fiberComp F.toStrictDoubleFunctor g f) =
          fiberComp F.toStrictDoubleFunctor (reindexMap F θ g) (reindexMap F θ f)) ∧
      (∀ {M : B.Obj1} (x : FiberObj F.toStrictDoubleFunctor M),
        Nonempty (FiberIso F.toStrictDoubleFunctor (reindexObj F (B.mor1Id M) x) x)) ∧
      (∀ {L N M : B.Obj1} (θ₂ : B.Mor1 N M) (θ₁ : B.Mor1 L N)
        (x : FiberObj F.toStrictDoubleFunctor M),
        Nonempty (FiberIso F.toStrictDoubleFunctor
          (reindexObj F (B.mor1Comp θ₂ θ₁) x)
          (reindexObj F θ₁ (reindexObj F θ₂ x)))) ∧
      (∀ {N M : B.Obj1} (θ : B.Mor1 N M) (x : FiberObj F.toStrictDoubleFunctor M)
        (e' : E.Obj1) (hover : F.F1 e' = N) (φ : E.Mor1 e' x.obj),
        F.F1Map φ = mor1Cast hover.symm x.over.symm θ →
        IsCartesian1 F.toStrictDoubleFunctor φ →
        Nonempty (FiberIso F.toStrictDoubleFunctor ⟨e', hover⟩ (reindexObj F θ x)))) ∧
    -- (2b) Unification of Q1 and Q2: vertical pullbacks are precisely codomain-cartesian squares
    (∀ (B : DoubleCat) {N M X P : B.Obj1}
      (θ : B.Mor1 N M) (p : B.Mor1 X M) (π₁ : B.Mor1 P N) (π₂ : B.Mor1 P X),
      IsVertPullback B θ p π₁ π₂ ↔ IsCodCartesian B θ p π₁ π₂) ∧
    -- (2c) Role of framed bicategory: lifting (src, tgt)-cartesian cells along F₁
    (∀ {E B : DoubleCat} (F : StrictDoubleFibration E B) (fb : IsFramedBicategory B)
      (e : E.Obj1) {A' B' : B.Obj0}
      (f : B.Hom0 A' (B.src (F.F1 e))) (g : B.Hom0 B' (B.tgt (F.F1 e))),
      ∃ (e' : E.Obj1) (φ : E.Mor1 e' e),
        F.F1 e' = fb.resObj (F.F1 e) f g ∧
        IsCartesian1 F.toStrictDoubleFunctor φ ∧
        IsBoundaryCartesian B (F.F1Map φ) ∧
        IsCartesian0 F.toStrictDoubleFunctor (E.mor1Src φ) ∧
        IsCartesian0 F.toStrictDoubleFunctor (E.mor1Tgt φ)) := by
  sorry

end OMA.S_mo_507738
