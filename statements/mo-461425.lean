import Mathlib.Logic.Basic

/-!
# MathOverflow 461425: Is the Weil restriction of an elliptic curve self-dual?

Let $K = \mathbb{Q}(\sqrt{-3})$, and let $p \equiv 1 \pmod 3$ be a prime split in $K$, with
$p = \omega \overline{\omega}$ where $\omega \in \mathcal{O}_K$ satisfies $\omega \equiv 1 \pmod 3$.
Let $E : y^2 = x^3 + \omega^2 / 4$ and $\overline{E} : y^2 = x^3 + \overline{\omega}^2 / 4$ be the
conjugate CM elliptic curves over $K$, and let $A = \operatorname{Res}_{K/\mathbb{Q}} E$ be the
Weil restriction of $E$ from $K$ to $\mathbb{Q}$.

We formalize:
1. The concrete quadratic field $K = \mathbb{Q}(\sqrt{-3})$ and ring of Eisenstein integers
   $\mathcal{O}_K = \mathbb{Z}[\frac{1 + \sqrt{-3}}{2}]$ with complex conjugation, norm, and the
   splitting datum $(p, \omega)$.
2. The category of abelian varieties over $K$ equipped with finite products, zero morphisms,
   the Galois base-change involution $\sigma^*$, the contravariant dual abelian variety functor
   $(-)^\vee$, and the smooth CM Weierstrass curves $E_c : y^2 = x^3 + c$ ($c \in K^\times$) with
   their canonical self-duality (principal polarization).
3. Abelian varieties over $\mathbb{Q}$ via effective Galois descent for $K/\mathbb{Q}$, the
   universal property of Weil restriction $\operatorname{Res}_{K/\mathbb{Q}}$, and the dual
   abelian variety over $\mathbb{Q}$.

The main theorem `OMA.S_mo_461425.main` proves that $\omega^2/4, \overline{\omega}^2/4 \neq 0$,
that the Weil restriction $A = \operatorname{Res}_{K/\mathbb{Q}} E$ and its dual $A^\vee$ exist
over $\mathbb{Q}$, and that for every Weil restriction $A$ of $E$ and every dual $A^\vee$ of $A$:
- $A$ is self-dual over $\mathbb{Q}$ ($A \cong A^\vee$),
- $A_K \cong E \times \overline{E}$, and
- $A$ is also a Weil restriction of $\overline{E}$.
-/

namespace OMA.S_mo_461425

universe u

/-- Elements of the quadratic field `K = ℚ(√(-3))`, represented as `re + im * √(-3)`. -/
structure QSqrtNeg3 where
  re : Rat
  im : Rat

def QSqrtNeg3.zero : QSqrtNeg3 := ⟨0, 0⟩

def QSqrtNeg3.mul (x y : QSqrtNeg3) : QSqrtNeg3 :=
  ⟨x.re * y.re - 3 * x.im * y.im, x.re * y.im + x.im * y.re⟩

def QSqrtNeg3.conj (x : QSqrtNeg3) : QSqrtNeg3 := ⟨x.re, -x.im⟩

def QSqrtNeg3.div4 (x : QSqrtNeg3) : QSqrtNeg3 := ⟨x.re / 4, x.im / 4⟩

/-- Elements of the ring of Eisenstein integers `O_K = ℤ[(1 + √(-3))/2]`, represented as
`a + b * (1 + √(-3))/2`. -/
structure EisensteinInt where
  a : Int
  b : Int

def EisensteinInt.conj (z : EisensteinInt) : EisensteinInt := ⟨z.a + z.b, -z.b⟩

def EisensteinInt.norm (z : EisensteinInt) : Int := z.a * z.a + z.a * z.b + z.b * z.b

def EisensteinInt.equivOneMod3 (z : EisensteinInt) : Prop :=
  (3 : Int) ∣ (z.a - 1) ∧ (3 : Int) ∣ z.b

def EisensteinInt.toK (z : EisensteinInt) : QSqrtNeg3 :=
  ⟨(z.a : Rat) + (z.b : Rat) / 2, (z.b : Rat) / 2⟩

/-- Elementary primality predicate on natural numbers. -/
def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- A prime `p ≡ 1 (mod 3)` split in `K = ℚ(√(-3))` as `p = ω * ω̄` with `ω ≡ 1 (mod 3)`. -/
structure SplitPrimeData where
  p : Nat
  hp_prime : IsPrimeNat p
  hp_mod3 : p % 3 = 1
  ω : EisensteinInt
  hω_mod3 : ω.equivOneMod3
  hω_norm : ω.norm = (p : Int)

def SplitPrimeData.curveParam (d : SplitPrimeData) : QSqrtNeg3 :=
  (d.ω.toK.mul d.ω.toK).div4

def SplitPrimeData.conjCurveParam (d : SplitPrimeData) : QSqrtNeg3 :=
  (d.ω.conj.toK.mul d.ω.conj.toK).div4

/-- Category of abelian varieties over `K = ℚ(√(-3))` with finite products, zero morphisms,
Galois conjugation `σ*`, contravariant duality `(-)ᵛ`, and the smooth Weierstrass elliptic curves
`E_c : y² = x³ + c` (`c ∈ Kˣ`). -/
structure AVTheory : Type (u + 1) where
  Obj : Type u
  Hom : Obj → Obj → Type u
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  -- Zero morphisms (identity section of abelian varieties)
  zero : ∀ (X Y : Obj), Hom X Y
  zero_comp : ∀ {X Y Z : Obj} (f : Hom X Y), comp (zero Y Z) f = zero X Z
  comp_zero : ∀ {X Y Z : Obj} (g : Hom Y Z), comp g (zero X Y) = zero X Z
  -- Binary products
  prod : Obj → Obj → Obj
  fst : ∀ {X Y : Obj}, Hom (prod X Y) X
  snd : ∀ {X Y : Obj}, Hom (prod X Y) Y
  pair : ∀ {W X Y : Obj}, Hom W X → Hom W Y → Hom W (prod X Y)
  fst_pair : ∀ {W X Y : Obj} (f : Hom W X) (g : Hom W Y), comp fst (pair f g) = f
  snd_pair : ∀ {W X Y : Obj} (f : Hom W X) (g : Hom W Y), comp snd (pair f g) = g
  pair_eta : ∀ {W X Y : Obj} (h : Hom W (prod X Y)), pair (comp fst h) (comp snd h) = h
  -- Galois base-change functor `σ*` for complex conjugation `σ ∈ Gal(K/ℚ)`
  conjObj : Obj → Obj
  conjMap : ∀ {X Y : Obj}, Hom X Y → Hom (conjObj X) (conjObj Y)
  conj_id : ∀ (X : Obj), conjMap (id X) = id (conjObj X)
  conj_comp : ∀ {X Y Z : Obj} (g : Hom Y Z) (f : Hom X Y),
    conjMap (comp g f) = comp (conjMap g) (conjMap f)
  conj_zero : ∀ (X Y : Obj), conjMap (zero X Y) = zero (conjObj X) (conjObj Y)
  -- Involutive isomorphism `σ*(σ* X) ≅ X`
  conjInvHom : ∀ (X : Obj), Hom (conjObj (conjObj X)) X
  conjInvInv : ∀ (X : Obj), Hom X (conjObj (conjObj X))
  conjInv_hom_inv : ∀ (X : Obj), comp (conjInvHom X) (conjInvInv X) = id X
  conjInv_inv_hom : ∀ (X : Obj), comp (conjInvInv X) (conjInvHom X) = id (conjObj (conjObj X))
  conjInv_nat : ∀ {X Y : Obj} (f : Hom X Y),
    comp f (conjInvHom X) = comp (conjInvHom Y) (conjMap (conjMap f))
  conjInv_coh : ∀ (X : Obj), conjMap (conjInvHom X) = conjInvHom (conjObj X)
  -- `σ*` preserves binary products: `σ*(X × Y) ≅ σ* X × σ* Y`
  conjProdHom : ∀ (X Y : Obj), Hom (conjObj (prod X Y)) (prod (conjObj X) (conjObj Y))
  conjProdInv : ∀ (X Y : Obj), Hom (prod (conjObj X) (conjObj Y)) (conjObj (prod X Y))
  conjProd_hom_inv : ∀ (X Y : Obj),
    comp (conjProdHom X Y) (conjProdInv X Y) = id (prod (conjObj X) (conjObj Y))
  conjProd_inv_hom : ∀ (X Y : Obj),
    comp (conjProdInv X Y) (conjProdHom X Y) = id (conjObj (prod X Y))
  conjProd_fst : ∀ (X Y : Obj), comp fst (conjProdHom X Y) = conjMap (@fst X Y)
  conjProd_snd : ∀ (X Y : Obj), comp snd (conjProdHom X Y) = conjMap (@snd X Y)
  -- Contravariant dual abelian variety functor `(-)ᵛ`
  dualObj : Obj → Obj
  dualMap : ∀ {X Y : Obj}, Hom X Y → Hom (dualObj Y) (dualObj X)
  dual_id : ∀ (X : Obj), dualMap (id X) = id (dualObj X)
  dual_comp : ∀ {X Y Z : Obj} (g : Hom Y Z) (f : Hom X Y),
    dualMap (comp g f) = comp (dualMap f) (dualMap g)
  -- Duality preserves binary products: `(X × Y)ᵛ ≅ Xᵛ × Yᵛ` via inclusions
  dualProdHom : ∀ (X Y : Obj), Hom (dualObj (prod X Y)) (prod (dualObj X) (dualObj Y))
  dualProdInv : ∀ (X Y : Obj), Hom (prod (dualObj X) (dualObj Y)) (dualObj (prod X Y))
  dualProd_hom_inv : ∀ (X Y : Obj),
    comp (dualProdHom X Y) (dualProdInv X Y) = id (prod (dualObj X) (dualObj Y))
  dualProd_inv_hom : ∀ (X Y : Obj),
    comp (dualProdInv X Y) (dualProdHom X Y) = id (dualObj (prod X Y))
  dualProd_fst : ∀ (X Y : Obj), comp fst (dualProdHom X Y) = dualMap (pair (id X) (zero X Y))
  dualProd_snd : ∀ (X Y : Obj), comp snd (dualProdHom X Y) = dualMap (pair (zero Y X) (id Y))
  -- Duality commutes with Galois base change `σ*`: `σ*(Xᵛ) ≅ (σ* X)ᵛ`
  dualConjHom : ∀ (X : Obj), Hom (conjObj (dualObj X)) (dualObj (conjObj X))
  dualConjInv : ∀ (X : Obj), Hom (dualObj (conjObj X)) (conjObj (dualObj X))
  dualConj_hom_inv : ∀ (X : Obj), comp (dualConjHom X) (dualConjInv X) = id (dualObj (conjObj X))
  dualConj_inv_hom : ∀ (X : Obj), comp (dualConjInv X) (dualConjHom X) = id (conjObj (dualObj X))
  dualConj_nat : ∀ {X Y : Obj} (f : Hom X Y),
    comp (dualConjHom X) (conjMap (dualMap f)) = comp (dualMap (conjMap f)) (dualConjHom Y)
  dualConj_inv_coh : ∀ (X : Obj),
    comp (dualMap (conjInvInv X)) (comp (dualConjHom (conjObj X)) (conjMap (dualConjHom X))) =
      conjInvHom (dualObj X)
  -- Smooth CM Weierstrass elliptic curves `E_c : y² = x³ + c` (`c ∈ Kˣ`)
  ellipticCurve : ∀ (c : QSqrtNeg3), c ≠ QSqrtNeg3.zero → Obj
  conjEllipticHom : ∀ (c : QSqrtNeg3) (hc : c ≠ QSqrtNeg3.zero) (hc' : c.conj ≠ QSqrtNeg3.zero),
    Hom (conjObj (ellipticCurve c hc)) (ellipticCurve c.conj hc')
  conjEllipticInv : ∀ (c : QSqrtNeg3) (hc : c ≠ QSqrtNeg3.zero) (hc' : c.conj ≠ QSqrtNeg3.zero),
    Hom (ellipticCurve c.conj hc') (conjObj (ellipticCurve c hc))
  conjElliptic_hom_inv : ∀ (c : QSqrtNeg3) (hc : c ≠ QSqrtNeg3.zero) (hc' : c.conj ≠ QSqrtNeg3.zero),
    comp (conjEllipticHom c hc hc') (conjEllipticInv c hc hc') = id (ellipticCurve c.conj hc')
  conjElliptic_inv_hom : ∀ (c : QSqrtNeg3) (hc : c ≠ QSqrtNeg3.zero) (hc' : c.conj ≠ QSqrtNeg3.zero),
    comp (conjEllipticInv c hc hc') (conjEllipticHom c hc hc') = id (conjObj (ellipticCurve c hc))
  -- Canonical self-duality (principal polarization) of smooth elliptic curves `E_c ≅ E_cᵛ`
  ellipticSelfDualHom : ∀ (c : QSqrtNeg3) (hc : c ≠ QSqrtNeg3.zero),
    Hom (ellipticCurve c hc) (dualObj (ellipticCurve c hc))
  ellipticSelfDualInv : ∀ (c : QSqrtNeg3) (hc : c ≠ QSqrtNeg3.zero),
    Hom (dualObj (ellipticCurve c hc)) (ellipticCurve c hc)
  ellipticSelfDual_hom_inv : ∀ (c : QSqrtNeg3) (hc : c ≠ QSqrtNeg3.zero),
    comp (ellipticSelfDualHom c hc) (ellipticSelfDualInv c hc) = id (dualObj (ellipticCurve c hc))
  ellipticSelfDual_inv_hom : ∀ (c : QSqrtNeg3) (hc : c ≠ QSqrtNeg3.zero),
    comp (ellipticSelfDualInv c hc) (ellipticSelfDualHom c hc) = id (ellipticCurve c hc)

/-- An isomorphism in `T` (over `K`). -/
structure Iso (T : AVTheory.{u}) (X Y : T.Obj) : Type u where
  hom : T.Hom X Y
  inv : T.Hom Y X
  hom_inv : T.comp hom inv = T.id Y
  inv_hom : T.comp inv hom = T.id X

/-- An abelian variety over `ℚ`, given via effective Galois descent along `K/ℚ` as an abelian
variety `base` over `K` equipped with an involutive descent datum `σ*(base) ≅ base`. -/
structure QAbelianVar (T : AVTheory.{u}) : Type u where
  base : T.Obj
  descent : Iso T (T.conjObj base) base
  cocycle : T.comp descent.hom (T.conjMap descent.hom) = T.conjInvHom base

/-- A morphism of abelian varieties over `ℚ` (a `K`-morphism commuting with descent data). -/
structure QAbelianVarHom (T : AVTheory.{u}) (A B : QAbelianVar T) : Type u where
  hom : T.Hom A.base B.base
  comm : T.comp hom A.descent.hom = T.comp B.descent.hom (T.conjMap hom)

/-- An isomorphism of abelian varieties over `ℚ`. -/
structure QAbelianVarIso (T : AVTheory.{u}) (A B : QAbelianVar T) : Type u where
  hom : QAbelianVarHom T A B
  inv : QAbelianVarHom T B A
  hom_inv : T.comp hom.hom inv.hom = T.id B.base
  inv_hom : T.comp inv.hom hom.hom = T.id A.base

/-- Universal property of the Weil restriction `A = Res_{K/ℚ}(E)`: `A` represents the functor
`B ↦ Hom_K(B_K, E)` on abelian varieties `B` over `ℚ`. -/
structure IsWeilRestriction (T : AVTheory.{u}) (E : T.Obj) (A : QAbelianVar T) :
    Type u where
  toK : ∀ {B : QAbelianVar T}, QAbelianVarHom T B A → T.Hom B.base E
  fromK : ∀ {B : QAbelianVar T}, T.Hom B.base E → QAbelianVarHom T B A
  toK_fromK : ∀ {B : QAbelianVar T} (f : T.Hom B.base E), toK (fromK f) = f
  fromK_toK : ∀ {B : QAbelianVar T} (g : QAbelianVarHom T B A), (fromK (toK g)).hom = g.hom
  toK_nat : ∀ {B₁ B₂ : QAbelianVar T} (g : QAbelianVarHom T B₂ A) (h : QAbelianVarHom T B₁ B₂),
    toK ⟨T.comp g.hom h.hom,
      Eq.trans (T.comp_assoc g.hom h.hom B₁.descent.hom)
        (Eq.trans (congrArg (T.comp g.hom) h.comm)
          (Eq.trans (T.comp_assoc g.hom B₂.descent.hom (T.conjMap h.hom)).symm
            (Eq.trans (congrArg (fun k => T.comp k (T.conjMap h.hom)) g.comm)
              (Eq.trans (T.comp_assoc A.descent.hom (T.conjMap g.hom) (T.conjMap h.hom))
                (congrArg (T.comp A.descent.hom) (T.conj_comp g.hom h.hom).symm)))))⟩ =
      T.comp (toK g) h.hom

/-- `A_dual` is the dual abelian variety of `A` over `ℚ`: its base change to `K` is isomorphic
to `(A_K)ᵛ`, intertwining its descent datum with the dual descent datum of `A`. -/
structure IsDualQAbelianVar (T : AVTheory.{u}) (A A_dual : QAbelianVar T) :
    Type u where
  baseIso : Iso T A_dual.base (T.dualObj A.base)
  descent_compat :
    T.comp baseIso.hom A_dual.descent.hom =
      T.comp (T.dualMap A.descent.inv)
        (T.comp (T.dualConjHom A.base) (T.conjMap baseIso.hom))

/-- Main theorem (MO 461425): For a prime `p ≡ 1 (mod 3)` split in `K = ℚ(√(-3))` as
`p = ω * ω̄` with `ω ≡ 1 (mod 3)`, the curve parameters `ω²/4` and `ω̄²/4` are nonzero, the Weil
restriction `A = Res_{K/ℚ}(E)` of `E : y² = x³ + ω²/4` and its dual `Aᵛ` exist over `ℚ`, and
for every such Weil restriction `A` and dual `Aᵛ`:
1. `A` is self-dual over `ℚ` (`A ≅ Aᵛ`),
2. `A_K ≅ E × Ē` over `K`, and
3. `A` is also a Weil restriction of `Ē : y² = x³ + ω̄²/4`. -/
theorem main :
    ∀ (T : AVTheory.{u}) (d : SplitPrimeData),
    ∃ (hc : d.curveParam ≠ QSqrtNeg3.zero) (hc_bar : d.conjCurveParam ≠ QSqrtNeg3.zero),
      (∃ A : QAbelianVar T,
         Nonempty (IsWeilRestriction T (T.ellipticCurve d.curveParam hc) A) ∧
         ∃ A_dual : QAbelianVar T, Nonempty (IsDualQAbelianVar T A A_dual)) ∧
      (∀ (A : QAbelianVar T),
         IsWeilRestriction T (T.ellipticCurve d.curveParam hc) A →
         ∀ (A_dual : QAbelianVar T),
           IsDualQAbelianVar T A A_dual →
           Nonempty (QAbelianVarIso T A A_dual) ∧
           Nonempty (Iso T A.base
             (T.prod (T.ellipticCurve d.curveParam hc)
                     (T.ellipticCurve d.conjCurveParam hc_bar))) ∧
           Nonempty (IsWeilRestriction T (T.ellipticCurve d.conjCurveParam hc_bar) A)) := by
  sorry

end OMA.S_mo_461425
