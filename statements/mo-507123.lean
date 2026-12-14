import Mathlib

namespace OMA.S_mo_507123

/-- A strict 2-category. -/
structure StrictTwoCat where
  Obj : Type
  Hom : Obj → Obj → Type
  TwoCell : ∀ {a b : Obj}, Hom a b → Hom a b → Type
  id₁ : ∀ (a : Obj), Hom a a
  comp₁ : ∀ {a b c : Obj}, Hom a b → Hom b c → Hom a c
  id₂ : ∀ {a b : Obj} (f : Hom a b), TwoCell f f
  vcomp : ∀ {a b : Obj} {f g h : Hom a b}, TwoCell f g → TwoCell g h → TwoCell f h
  hcomp : ∀ {a b c : Obj} {f f' : Hom a b} {g g' : Hom b c},
    TwoCell f f' → TwoCell g g' → TwoCell (comp₁ f g) (comp₁ f' g')
  id₁_comp₁ : ∀ {a b : Obj} (f : Hom a b), comp₁ (id₁ a) f = f
  comp₁_id₁ : ∀ {a b : Obj} (f : Hom a b), comp₁ f (id₁ b) = f
  comp₁_assoc : ∀ {a b c d : Obj} (f : Hom a b) (g : Hom b c) (h : Hom c d),
    comp₁ (comp₁ f g) h = comp₁ f (comp₁ g h)
  id₂_vcomp : ∀ {a b : Obj} {f g : Hom a b} (α : TwoCell f g), vcomp (id₂ f) α = α
  vcomp_id₂ : ∀ {a b : Obj} {f g : Hom a b} (α : TwoCell f g), vcomp α (id₂ g) = α
  vcomp_assoc : ∀ {a b : Obj} {f g h k : Hom a b}
    (α : TwoCell f g) (β : TwoCell g h) (γ : TwoCell h k),
    vcomp (vcomp α β) γ = vcomp α (vcomp β γ)

/-- An invertible 2-cell in a strict 2-category. -/
structure TwoIso (K : StrictTwoCat) {a b : K.Obj} (f g : K.Hom a b) where
  hom : K.TwoCell f g
  inv : K.TwoCell g f
  hom_inv : K.vcomp hom inv = K.id₂ f
  inv_hom : K.vcomp inv hom = K.id₂ g

/-- A strict 2-functor between strict 2-categories. -/
structure StrictTwoFunctor (K L : StrictTwoCat) where
  obj : K.Obj → L.Obj
  map₁ : ∀ {a b : K.Obj}, K.Hom a b → L.Hom (obj a) (obj b)
  map₂ : ∀ {a b : K.Obj} {f g : K.Hom a b}, K.TwoCell f g → L.TwoCell (map₁ f) (map₁ g)
  map₁_id : ∀ (a : K.Obj), map₁ (K.id₁ a) = L.id₁ (obj a)
  map₁_comp : ∀ {a b c : K.Obj} (f : K.Hom a b) (g : K.Hom b c),
    map₁ (K.comp₁ f g) = L.comp₁ (map₁ f) (map₁ g)
  map₂_id : ∀ {a b : K.Obj} (f : K.Hom a b), map₂ (K.id₂ f) = L.id₂ (map₁ f)
  map₂_vcomp : ∀ {a b : K.Obj} {f g h : K.Hom a b}
    (α : K.TwoCell f g) (β : K.TwoCell g h),
    map₂ (K.vcomp α β) = L.vcomp (map₂ α) (map₂ β)

/-- A strict 2-monad on a strict 2-category `K`. -/
structure StrictTwoMonad (K : StrictTwoCat) where
  T : StrictTwoFunctor K K
  η : ∀ (a : K.Obj), K.Hom a (T.obj a)
  μ : ∀ (a : K.Obj), K.Hom (T.obj (T.obj a)) (T.obj a)
  left_unit : ∀ (a : K.Obj), K.comp₁ (η (T.obj a)) (μ a) = K.id₁ (T.obj a)
  right_unit : ∀ (a : K.Obj), K.comp₁ (T.map₁ (η a)) (μ a) = K.id₁ (T.obj a)
  assoc : ∀ (a : K.Obj),
    K.comp₁ (T.map₁ (μ a)) (μ a) = K.comp₁ (μ (T.obj a)) (μ a)

/-- A strict algebra for a strict 2-monad `M` on `K`. -/
structure StrictAlg {K : StrictTwoCat} (M : StrictTwoMonad K) where
  carrier : K.Obj
  act : K.Hom (M.T.obj carrier) carrier
  unit_law : K.comp₁ (M.η carrier) act = K.id₁ carrier
  mult_law : K.comp₁ (M.T.map₁ act) act = K.comp₁ (M.μ carrier) act

/-- A strict morphism of strict `M`-algebras. -/
structure StrictAlgHom {K : StrictTwoCat} {M : StrictTwoMonad K}
    (A B : StrictAlg M) where
  hom : K.Hom A.carrier B.carrier
  comm : K.comp₁ (M.T.map₁ hom) B.act = K.comp₁ A.act hom

/-- A pseudo morphism of strict `M`-algebras. -/
structure PseudoAlgHom {K : StrictTwoCat} {M : StrictTwoMonad K}
    (A B : StrictAlg M) where
  hom : K.Hom A.carrier B.carrier
  cell : TwoIso K (K.comp₁ (M.T.map₁ hom) B.act) (K.comp₁ A.act hom)

/-- A strict 2-comonad on a strict 2-category `K`. -/
structure StrictTwoComonad (K : StrictTwoCat) where
  Q : StrictTwoFunctor K K
  ε : ∀ (a : K.Obj), K.Hom (Q.obj a) a
  δ : ∀ (a : K.Obj), K.Hom (Q.obj a) (Q.obj (Q.obj a))
  left_counit : ∀ (a : K.Obj), K.comp₁ (δ a) (ε (Q.obj a)) = K.id₁ (Q.obj a)
  right_counit : ∀ (a : K.Obj), K.comp₁ (δ a) (Q.map₁ (ε a)) = K.id₁ (Q.obj a)
  coassoc : ∀ (a : K.Obj),
    K.comp₁ (δ a) (Q.map₁ (δ a)) = K.comp₁ (δ a) (δ (Q.obj a))

/-- A 2-comonad `Q` is pseudo-idempotent if `δ` is an equivalence with quasi-inverse `ε_Q`
(i.e. `ε_Q ∘ δ ≅ id` and `δ ∘ ε_Q ≅ id`). -/
def IsPseudoIdempotentComonad {K : StrictTwoCat} (G : StrictTwoComonad K) : Prop :=
  ∀ (a : K.Obj),
    Nonempty (TwoIso K (K.comp₁ (G.δ a) (G.ε (G.Q.obj a))) (K.id₁ (G.Q.obj a))) ∧
    Nonempty (TwoIso K (K.comp₁ (G.ε (G.Q.obj a)) (G.δ a)) (K.id₁ (G.Q.obj (G.Q.obj a))))

/-- A strict 2-category has a terminal object if there is an object with a unique 1-cell
from every object. -/
def HasTerminalObj (K : StrictTwoCat) : Prop :=
  ∃ t : K.Obj, ∀ x : K.Obj, Nonempty (Unique (K.Hom x t))

/-- Answer to MathOverflow 507123: the existence of limits (even a terminal object) in `K`
is not necessary for the pseudo morphism classifier 2-adjunction to exist and induce a
pseudo-idempotent 2-comonad on `T-Alg_s`. Specifically, there exists a strict 2-category `K`
with no terminal object and a strict 2-monad `M` on `K` such that every pseudo `M`-algebra
morphism has a strict `M`-algebra morphism with the same underlying 1-cell (so `T-Alg_s`
and `T-Alg_p` have the same 1-cells via the inclusion) and there is a pseudo-idempotent
2-comonad on `K` (namely the identity 2-comonad) induced by the identity 2-adjunction. -/
theorem main :
    ∃ (K : StrictTwoCat) (M : StrictTwoMonad K) (G : StrictTwoComonad K),
      ¬ HasTerminalObj K ∧
      (∀ (A B : StrictAlg M) (f : PseudoAlgHom A B),
        ∃ g : StrictAlgHom A B, g.hom = f.hom) ∧
      IsPseudoIdempotentComonad G := by
  sorry

end OMA.S_mo_507123
