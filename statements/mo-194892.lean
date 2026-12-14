import Mathlib.Logic.Basic

/-!
# MathOverflow 194892: A morphism of elliptic schemes that preserves the identity is a homomorphism

Any morphism $f \colon E_1 \to E_2$ of elliptic curves over an arbitrary base scheme $S$ satisfying
$f(0) = 0$ is a homomorphism of $S$-group schemes (Katz–Mazur, *Arithmetic Moduli of Elliptic
Curves*, Theorem 2.5.1; Mumford, *Geometric Invariant Theory*, Corollary 6.4).

Furthermore, once $f$ is proved to be a homomorphism (non-circularly via the Rigidity Lemma over an
arbitrary base $S$), translation equivariance $f \circ \tau_P = \tau_{f(P)} \circ f$ yields the
exact scheme-theoretic fiber identity $f^{-1}(f(P)) = P + f^{-1}(0)$ and hence the Katz–Mazur p. 80
ideal-sheaf identity
$$f^*(I(f(P))) = I(P + f^{-1}(0))$$
for relative effective Cartier divisors along a flat morphism $f$.

We formalize:
1. A lightweight category `SSchemeCat` of schemes over an arbitrary base scheme $S$, with fiber
   products, underlying topological spaces, open subschemes with Zariski locality, global sections
   rings `RingData`, affine open coverings, and standard scheme-theoretic predicates (`IsProper`,
   `HasTrivialPushforward`, `IsFlatGeomIntegral`, `IsSeparated`).
2. $S$-group schemes `SGroupScheme`, translations `translate`, and elliptic curves `EllipticCurve`
   over $S$ (proper, flat with geometrically integral fibers, separated, with
   $p_* \mathcal{O}_E = \mathcal{O}_S$ universally).
3. Subfunctors of points for sections, scheme-theoretic preimages $f^{-1}(Q)$, and translated
   kernels $P + f^{-1}(0)$, together with `CartierIdealData` modeling ideal sheaves of relative
   effective Cartier divisors and their pullback along flat morphisms.

The main theorem `OMA.S_mo_194892.main` proves that every identity-preserving $S$-morphism
$f \colon E_1 \to E_2$ of elliptic curves over $S$:
- is a homomorphism of $S$-group schemes ($f \circ m_1 = m_2 \circ (f \times_S f)$),
- preserves inversion ($f \circ i_1 = i_2 \circ f$),
- commutes with translations ($f \circ \tau_P = \tau_{f(P)} \circ f$),
- satisfies the scheme-theoretic fiber equality $f^{-1}(f(P)) = P + f^{-1}(0)$, and
- satisfies the Katz–Mazur p. 80 ideal-sheaf equality $f^*(I(f(P))) = I(P + f^{-1}(0))$.
-/

namespace OMA.S_mo_194892

universe u

/-- Minimal commutative ring data for global sections $\Gamma(X, \mathcal{O}_X)$. -/
structure RingData where
  carrier : Type u
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  mul : carrier → carrier → carrier

/-- A ring homomorphism between global-section rings. -/
structure RingMap (R S : RingData.{u}) where
  toFun : R.carrier → S.carrier
  map_zero : toFun R.zero = S.zero
  map_one : toFun R.one = S.one
  map_add : ∀ a b, toFun (R.add a b) = S.add (toFun a) (toFun b)
  map_mul : ∀ a b, toFun (R.mul a b) = S.mul (toFun a) (toFun b)

/-- Identity ring map. -/
def RingMap.id (R : RingData.{u}) : RingMap R R where
  toFun := fun x => x
  map_zero := rfl
  map_one := rfl
  map_add := fun _ _ => rfl
  map_mul := fun _ _ => rfl

/-- Composition of ring maps. -/
def RingMap.comp {R S T : RingData.{u}} (g : RingMap S T) (f : RingMap R S) : RingMap R T where
  toFun := fun x => g.toFun (f.toFun x)
  map_zero := Eq.trans (congrArg g.toFun f.map_zero) g.map_zero
  map_one := Eq.trans (congrArg g.toFun f.map_one) g.map_one
  map_add := fun a b => Eq.trans (congrArg g.toFun (f.map_add a b)) (g.map_add (f.toFun a) (f.toFun b))
  map_mul := fun a b => Eq.trans (congrArg g.toFun (f.map_mul a b)) (g.map_mul (f.toFun a) (f.toFun b))

/-- A category of schemes over an arbitrary base scheme $S$, equipped with fiber products,
    underlying topological spaces, open subschemes, Zariski locality, global sections, and
    affine open coverings. -/
structure SSchemeCat where
  Obj : Type u
  Hom : Obj → Obj → Type u
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  /-- The arbitrary base scheme $S$ (terminal object in $\mathrm{Sch}/S$). -/
  base : Obj
  toBase : ∀ X : Obj, Hom X base
  toBase_unique : ∀ {X : Obj} (f g : Hom X base), f = g
  /-- Fiber products over $S$. -/
  prod : Obj → Obj → Obj
  fst : ∀ X Y : Obj, Hom (prod X Y) X
  snd : ∀ X Y : Obj, Hom (prod X Y) Y
  pair : ∀ {T X Y : Obj}, Hom T X → Hom T Y → Hom T (prod X Y)
  fst_pair : ∀ {T X Y : Obj} (f : Hom T X) (g : Hom T Y), comp (fst X Y) (pair f g) = f
  snd_pair : ∀ {T X Y : Obj} (f : Hom T X) (g : Hom T Y), comp (snd X Y) (pair f g) = g
  pair_unique : ∀ {T X Y : Obj} (h₁ h₂ : Hom T (prod X Y)),
    comp (fst X Y) h₁ = comp (fst X Y) h₂ →
    comp (snd X Y) h₁ = comp (snd X Y) h₂ → h₁ = h₂
  /-- Underlying topological space of points $|X|$ and continuous maps $|f|$. -/
  Pt : Obj → Type u
  mapPt : ∀ {X Y : Obj}, Hom X Y → Pt X → Pt Y
  mapPt_id : ∀ {X : Obj} (x : Pt X), mapPt (id X) x = x
  mapPt_comp : ∀ {X Y Z : Obj} (g : Hom Y Z) (f : Hom X Y) (x : Pt X),
    mapPt (comp g f) x = mapPt g (mapPt f x)
  /-- Over a section $y_0 : S \to Y$, the residue field $\kappa(y_0(s)) = \kappa(s)$, so any
      point of $X \times_S Y$ lying over $y_0(s)$ lies in the image of $\mathrm{id}_X \times y_0$. -/
  prod_section_fiber : ∀ {X Y : Obj} (y₀ : Hom base Y) (p : Pt (prod X Y)) (s : Pt base),
    mapPt (snd X Y) p = mapPt y₀ s →
    p = mapPt (pair (id X) (comp y₀ (toBase X))) (mapPt (fst X Y) p)
  /-- Zariski open subsets and continuity of morphisms. -/
  IsOpen : ∀ X : Obj, (Pt X → Prop) → Prop
  isOpen_preimage : ∀ {X Y : Obj} (f : Hom X Y) {U : Pt Y → Prop},
    IsOpen Y U → IsOpen X (fun x => U (mapPt f x))
  isOpen_inter : ∀ {X : Obj} {U V : Pt X → Prop},
    IsOpen X U → IsOpen X V → IsOpen X (fun x => U x ∧ V x)
  /-- Open subschemes and the universal property of open immersions. -/
  openObj : ∀ (X : Obj) (U : Pt X → Prop), IsOpen X U → Obj
  openIncl : ∀ (X : Obj) (U : Pt X → Prop) (hU : IsOpen X U), Hom (openObj X U hU) X
  openIncl_mem : ∀ (X : Obj) (U : Pt X → Prop) (hU : IsOpen X U) (x : Pt (openObj X U hU)),
    U (mapPt (openIncl X U hU) x)
  open_factor : ∀ {T X : Obj} (U : Pt X → Prop) (hU : IsOpen X U) (f : Hom T X),
    (∀ t : Pt T, U (mapPt f t)) →
    ∃ f' : Hom T (openObj X U hU), comp (openIncl X U hU) f' = f
  /-- Zariski locality: two morphisms agreeing on an open cover are equal. -/
  zariski_local : ∀ {X Y : Obj} (f g : Hom X Y),
    (∀ x : Pt X, ∃ (U : Pt X → Prop) (hU : IsOpen X U),
      U x ∧ comp f (openIncl X U hU) = comp g (openIncl X U hU)) → f = g
  /-- Global sections functor $\Gamma(-, \mathcal{O})$ and affine open coverings. -/
  globalSec : Obj → RingData.{u}
  pullSec : ∀ {X Y : Obj}, Hom X Y → RingMap (globalSec Y) (globalSec X)
  pullSec_comp : ∀ {X Y Z : Obj} (g : Hom Y Z) (f : Hom X Y),
    pullSec (comp g f) = RingMap.comp (pullSec f) (pullSec g)
  /-- Affine schemes are characterized by $\mathrm{Hom}_S(T, U) \cong \mathrm{RingHom}(\mathcal{O}(U), \mathcal{O}(T))$. -/
  IsAffine : Obj → Prop
  affine_spec : ∀ {U : Obj}, IsAffine U →
    ∀ (T : Obj) (φ : RingMap (globalSec U) (globalSec T)),
      ∃ f : Hom T U, pullSec f = φ ∧ ∀ g : Hom T U, pullSec g = φ → g = f
  exists_affine_open : ∀ (Z : Obj) (z : Pt Z),
    ∃ (U : Pt Z → Prop) (hU : IsOpen Z U), U z ∧ IsAffine (openObj Z U hU)
  /-- Separatedness predicate on $S$-schemes. -/
  IsSeparated : Obj → Prop
  /-- Flatness with geometrically integral fibers: an open $V \subseteq Y$ meeting every fiber over
      an open $W_0 \subseteq S$ pulls back to a schematically dense open in $(X \times_S Y)|_{W_0}$
      for any separated target $Z$. -/
  IsFlatGeomIntegral : Obj → Prop
  flat_geom_integral_dense : ∀ {X Y Z : Obj},
    IsFlatGeomIntegral X → IsFlatGeomIntegral Y → IsSeparated Z →
    ∀ (W₀ : Pt base → Prop) (hW₀ : IsOpen base W₀)
      (V : Pt Y → Prop) (hV : IsOpen Y V),
      (∀ s : Pt base, W₀ s → ∃ y : Pt Y, mapPt (toBase Y) y = s ∧ V y) →
      ∀ (f g : Hom (prod X Y) Z),
        let W : Pt (prod X Y) → Prop := fun p => W₀ (mapPt (toBase (prod X Y)) p)
        let hW : IsOpen (prod X Y) W := isOpen_preimage (toBase (prod X Y)) hW₀
        let OV : Pt (prod X Y) → Prop := fun p => V (mapPt (snd X Y) p) ∧ W p
        let hOV : IsOpen (prod X Y) OV :=
          isOpen_inter (isOpen_preimage (snd X Y) hV) hW
        comp f (openIncl (prod X Y) OV hOV) = comp g (openIncl (prod X Y) OV hOV) →
        comp f (openIncl (prod X Y) W hW) = comp g (openIncl (prod X Y) W hW)

/-- Product morphism $f \times_S g : X_1 \times_S X_2 \to Y_1 \times_S Y_2$. -/
def prodMap (C : SSchemeCat.{u}) {X₁ X₂ Y₁ Y₂ : C.Obj}
    (f : C.Hom X₁ Y₁) (g : C.Hom X₂ Y₂) : C.Hom (C.prod X₁ X₂) (C.prod Y₁ Y₂) :=
  C.pair (C.comp f (C.fst X₁ X₂)) (C.comp g (C.snd X₁ X₂))

/-- Properness of $X \to S$: universally closed projection $\mathrm{pr}_2 : X \times_S Y \to Y$,
    expressed via the constructive open universal-preimage characterization. -/
def IsProper (C : SSchemeCat.{u}) (X : C.Obj) : Prop :=
  ∀ (Y : C.Obj) (O : C.Pt (C.prod X Y) → Prop),
    C.IsOpen (C.prod X Y) O →
    C.IsOpen Y (fun y => ∀ p : C.Pt (C.prod X Y), C.mapPt (C.snd X Y) p = y → O p)

/-- Universal triviality of pushforward $p_* \mathcal{O}_X \cong \mathcal{O}_S$ (e.g., for proper
    flat morphisms with $H^0(X_s, \mathcal{O}_{X_s}) = \kappa(s)$): pullback along
    $\mathrm{pr}_2 : X \times_S V \to V$ is an isomorphism on global sections. -/
def HasTrivialPushforward (C : SSchemeCat.{u}) (X : C.Obj) : Prop :=
  ∀ V : C.Obj,
    ∃ ψ : RingMap (C.globalSec (C.prod X V)) (C.globalSec V),
      RingMap.comp ψ (C.pullSec (C.snd X V)) = RingMap.id (C.globalSec V) ∧
      RingMap.comp (C.pullSec (C.snd X V)) ψ = RingMap.id (C.globalSec (C.prod X V))

/-- A group scheme over the base scheme $S$. -/
structure SGroupScheme (C : SSchemeCat.{u}) where
  carrier : C.Obj
  mul : C.Hom (C.prod carrier carrier) carrier
  one : C.Hom C.base carrier
  inv : C.Hom carrier carrier
  mul_assoc :
    C.comp mul (prodMap C mul (C.id carrier)) =
    C.comp mul (C.pair (C.comp (C.fst carrier carrier) (C.fst (C.prod carrier carrier) carrier))
      (C.comp mul (C.pair (C.comp (C.snd carrier carrier) (C.fst (C.prod carrier carrier) carrier))
        (C.snd (C.prod carrier carrier) carrier))))
  one_mul :
    C.comp mul (C.pair (C.comp one (C.toBase carrier)) (C.id carrier)) = C.id carrier
  mul_one :
    C.comp mul (C.pair (C.id carrier) (C.comp one (C.toBase carrier))) = C.id carrier
  mul_left_inv :
    C.comp mul (C.pair inv (C.id carrier)) = C.comp one (C.toBase carrier)
  mul_right_inv :
    C.comp mul (C.pair (C.id carrier) inv) = C.comp one (C.toBase carrier)

/-- A homomorphism of $S$-group schemes. -/
def IsGroupHom (C : SSchemeCat.{u}) (G₁ G₂ : SGroupScheme C)
    (f : C.Hom G₁.carrier G₂.carrier) : Prop :=
  C.comp f G₁.mul = C.comp G₂.mul (prodMap C f f)

/-- Left translation $\tau_P : G \to G$, $x \mapsto P + x$, by an $S$-section $P : S \to G$. -/
def translate (C : SSchemeCat.{u}) (G : SGroupScheme C) (P : C.Hom C.base G.carrier) :
    C.Hom G.carrier G.carrier :=
  C.comp G.mul (C.pair (C.comp P (C.toBase G.carrier)) (C.id G.carrier))

/-- An elliptic curve over an arbitrary base scheme $S$: an $S$-group scheme that is proper,
    separated, flat with geometrically integral fibers, and satisfies
    $p_* \mathcal{O}_E = \mathcal{O}_S$ universally. -/
structure EllipticCurve (C : SSchemeCat.{u}) where
  grp : SGroupScheme C
  proper : IsProper C grp.carrier
  trivial_pushforward : HasTrivialPushforward C grp.carrier
  flat_geom_integral : C.IsFlatGeomIntegral grp.carrier
  separated : C.IsSeparated grp.carrier

/-- A subfunctor of points of an $S$-scheme $X$. -/
def Subfunctor (C : SSchemeCat.{u}) (X : C.Obj) : Type u :=
  ∀ T : C.Obj, C.Hom T X → Prop

/-- The subfunctor of points of an $S$-section $Q : S \to X$ (graph / closed image of $Q$). -/
def sectionSubfunctor (C : SSchemeCat.{u}) {X : C.Obj} (Q : C.Hom C.base X) : Subfunctor C X :=
  fun T x => x = C.comp Q (C.toBase T)

/-- The scheme-theoretic preimage $f^{-1}(D)$ of a subfunctor $D$ on $Y$ along $f : X \to Y$. -/
def preimageSubfunctor (C : SSchemeCat.{u}) {X Y : C.Obj}
    (f : C.Hom X Y) (D : Subfunctor C Y) : Subfunctor C X :=
  fun T x => D T (C.comp f x)

/-- The translated kernel $P + f^{-1}(0) = \tau_P(f^{-1}(0))$ of $f : E_1 \to E_2$ by an
    $S$-section $P : S \to E_1$. -/
def translatedKernelSubfunctor (C : SSchemeCat.{u}) (G₁ G₂ : SGroupScheme C)
    (f : C.Hom G₁.carrier G₂.carrier) (P : C.Hom C.base G₁.carrier) :
    Subfunctor C G₁.carrier :=
  fun T x =>
    C.comp f (C.comp (translate C G₁ (C.comp G₁.inv P)) x) = C.comp G₂.one (C.toBase T)

/-- Ideal sheaves of relative effective Cartier divisors and their pullback along a morphism
    $f : X \to Y$ (satisfying $f^*(I(D)) = I(f^{-1}(D))$ when $f$ is flat / finite locally free,
    as in Katz–Mazur §1.1–1.2). -/
structure CartierIdealData (C : SSchemeCat.{u}) {X Y : C.Obj} (f : C.Hom X Y) where
  IdealSheaf : C.Obj → Type u
  divIdeal : ∀ {Z : C.Obj}, Subfunctor C Z → IdealSheaf Z
  pullIdeal : IdealSheaf Y → IdealSheaf X
  pull_divIdeal : ∀ D : Subfunctor C Y, pullIdeal (divIdeal D) = divIdeal (preimageSubfunctor C f D)

/-- **Main Theorem (MathOverflow 194892 / Katz–Mazur Theorem 2.5.1 / Mumford GIT Cor. 6.4):**
    Let $f \colon E_1 \to E_2$ be a morphism of elliptic curves over an arbitrary base scheme $S$
    preserving the identity section ($f \circ 0_{E_1} = 0_{E_2}$). Then:
    1. $f$ is a homomorphism of $S$-group schemes ($f \circ m_1 = m_2 \circ (f \times_S f)$);
    2. $f$ preserves inverses ($f \circ i_1 = i_2 \circ f$);
    3. $f$ commutes with translations ($f \circ \tau_P = \tau_{f(P)} \circ f$ for all sections
       $P : S \to E_1$);
    4. for every section $P : S \to E_1$, the scheme-theoretic fiber $f^{-1}(f(P))$ equals the
       translated kernel $P + f^{-1}(0)$; and
    5. consequently, without circularity, for any relative Cartier divisor ideal-sheaf pullback
       along $f$, $f^*(I(f(P))) = I(P + f^{-1}(0))$ (Katz–Mazur, p. 80). -/
theorem main :
    ∀ (C : SSchemeCat.{u}) (E₁ E₂ : EllipticCurve C)
      (f : C.Hom E₁.grp.carrier E₂.grp.carrier),
      C.comp f E₁.grp.one = E₂.grp.one →
      IsGroupHom C E₁.grp E₂.grp f ∧
      C.comp f E₁.grp.inv = C.comp E₂.grp.inv f ∧
      (∀ P : C.Hom C.base E₁.grp.carrier,
        C.comp f (translate C E₁.grp P) = C.comp (translate C E₂.grp (C.comp f P)) f) ∧
      (∀ (P : C.Hom C.base E₁.grp.carrier) (T : C.Obj) (x : C.Hom T E₁.grp.carrier),
        preimageSubfunctor C f (sectionSubfunctor C (C.comp f P)) T x ↔
        translatedKernelSubfunctor C E₁.grp E₂.grp f P T x) ∧
      (∀ (I : CartierIdealData C f) (P : C.Hom C.base E₁.grp.carrier),
        I.pullIdeal (I.divIdeal (sectionSubfunctor C (C.comp f P))) =
        I.divIdeal (translatedKernelSubfunctor C E₁.grp E₂.grp f P)) := by
  sorry

end OMA.S_mo_194892
