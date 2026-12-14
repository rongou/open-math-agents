import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Anti-commutativity of the Index and Exponential Squares in C*-Algebra K-Theory (MO 185471)

Given a commutative 3 x 3 grid of short exact sequences of (possibly non-unital) complex
C*-algebras:
- horizontal short exact sequences H0, H1, H2
- vertical short exact sequences V0, V1, V2

any 6-term exact K-theory functor (K_0, K_1, exponential map delta_0, index map delta_1)
satisfies anti-commutativity of the two boundary squares:
1. delta_0^{V0} (delta_1^{H2} g) = -(delta_0^{H0} (delta_1^{V2} g)) for all g in K_1(A_{22}),
2. delta_1^{V0} (delta_0^{H2} g) = -(delta_1^{H0} (delta_0^{V2} g)) for all g in K_0(A_{22}).
-/

namespace OMA.S_mo_185471

universe u

/-- A continuous non-unital *-algebra homomorphism between complex C*-algebras. -/
structure CStarHom (A B : Type u) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] where
  /-- The underlying non-unital C-linear *-homomorphism. -/
  toHom : A →⋆ₙₐ[ℂ] B
  /-- Continuity of the *-homomorphism. -/
  continuous_toFun : Continuous toHom

/-- The identity morphism on a C*-algebra. -/
def CStarHom.id (A : Type u) [NonUnitalCStarAlgebra A] : CStarHom A A where
  toHom := NonUnitalStarAlgHom.id ℂ A
  continuous_toFun := continuous_id

/-- Composition of continuous *-homomorphisms between C*-algebras. -/
def CStarHom.comp {A B C : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [NonUnitalCStarAlgebra C] (g : CStarHom B C) (f : CStarHom A B) : CStarHom A C where
  toHom := g.toHom.comp f.toHom
  continuous_toFun := g.continuous_toFun.comp f.continuous_toFun

/-- A short exact sequence 0 -> I -> A -> Q -> 0 of complex C*-algebras. -/
structure ShortExactSeq (I A Q : Type u)
    [NonUnitalCStarAlgebra I] [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra Q] where
  /-- The injective *-homomorphism I -> A. -/
  iota : CStarHom I A
  /-- The surjective *-homomorphism A -> Q. -/
  pi : CStarHom A Q
  /-- Injectivity of iota. -/
  injective_iota : Function.Injective iota.toHom
  /-- Surjectivity of pi. -/
  surjective_pi : Function.Surjective pi.toHom
  /-- Exactness at A: ker(pi) = im(iota). -/
  exact : ∀ a : A, pi.toHom a = 0 ↔ ∃ x : I, iota.toHom x = a

/-- A morphism between two short exact sequences of C*-algebras. -/
structure SESMorphism {I₁ A₁ Q₁ I₂ A₂ Q₂ : Type u}
    [NonUnitalCStarAlgebra I₁] [NonUnitalCStarAlgebra A₁] [NonUnitalCStarAlgebra Q₁]
    [NonUnitalCStarAlgebra I₂] [NonUnitalCStarAlgebra A₂] [NonUnitalCStarAlgebra Q₂]
    (E₁ : ShortExactSeq I₁ A₁ Q₁) (E₂ : ShortExactSeq I₂ A₂ Q₂) where
  /-- Map on the ideals. -/
  fI : CStarHom I₁ I₂
  /-- Map on the middle C*-algebras. -/
  fA : CStarHom A₁ A₂
  /-- Map on the quotients. -/
  fQ : CStarHom Q₁ Q₂
  /-- Commutativity of the left square. -/
  comm_left : ∀ x : I₁, fA.toHom (E₁.iota.toHom x) = E₂.iota.toHom (fI.toHom x)
  /-- Commutativity of the right square. -/
  comm_right : ∀ a : A₁, fQ.toHom (E₁.pi.toHom a) = E₂.pi.toHom (fA.toHom a)

/-- A 6-term exact K-theory functor on complex C*-algebras, equipped with covariant functors
K_0, K_1 and natural exponential (delta_0) and index (delta_1) connecting homomorphisms. -/
structure CStarKTheory where
  /-- The K_0 abelian group of a C*-algebra. -/
  K0 : ∀ (A : Type u) [NonUnitalCStarAlgebra A], Type u
  /-- The K_1 abelian group of a C*-algebra. -/
  K1 : ∀ (A : Type u) [NonUnitalCStarAlgebra A], Type u
  /-- Abelian group structure on K_0(A). -/
  [instK0 : ∀ (A : Type u) [NonUnitalCStarAlgebra A], AddCommGroup (K0 A)]
  /-- Abelian group structure on K_1(A). -/
  [instK1 : ∀ (A : Type u) [NonUnitalCStarAlgebra A], AddCommGroup (K1 A)]
  /-- Functorial action on K_0. -/
  map0 : ∀ {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B],
    CStarHom A B → K0 A →+ K0 B
  /-- Functorial action on K_1. -/
  map1 : ∀ {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B],
    CStarHom A B → K1 A →+ K1 B
  /-- Identity preservation for K_0. -/
  map0_id : ∀ (A : Type u) [NonUnitalCStarAlgebra A] (x : K0 A),
    map0 (CStarHom.id A) x = x
  /-- Composition preservation for K_0. -/
  map0_comp : ∀ {A B C : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [NonUnitalCStarAlgebra C] (g : CStarHom B C) (f : CStarHom A B) (x : K0 A),
    map0 (g.comp f) x = map0 g (map0 f x)
  /-- Identity preservation for K_1. -/
  map1_id : ∀ (A : Type u) [NonUnitalCStarAlgebra A] (x : K1 A),
    map1 (CStarHom.id A) x = x
  /-- Composition preservation for K_1. -/
  map1_comp : ∀ {A B C : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [NonUnitalCStarAlgebra C] (g : CStarHom B C) (f : CStarHom A B) (x : K1 A),
    map1 (g.comp f) x = map1 g (map1 f x)
  /-- Exponential connecting homomorphism delta_0 : K_0(Q) -> K_1(I). -/
  delta0 : ∀ {I A Q : Type u} [NonUnitalCStarAlgebra I] [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra Q], ShortExactSeq I A Q → K0 Q →+ K1 I
  /-- Index connecting homomorphism delta_1 : K_1(Q) -> K_0(I). -/
  delta1 : ∀ {I A Q : Type u} [NonUnitalCStarAlgebra I] [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra Q], ShortExactSeq I A Q → K1 Q →+ K0 I
  /-- Naturality of the exponential map delta_0 with respect to morphisms of extensions. -/
  delta0_natural : ∀ {I₁ A₁ Q₁ I₂ A₂ Q₂ : Type u}
    [NonUnitalCStarAlgebra I₁] [NonUnitalCStarAlgebra A₁] [NonUnitalCStarAlgebra Q₁]
    [NonUnitalCStarAlgebra I₂] [NonUnitalCStarAlgebra A₂] [NonUnitalCStarAlgebra Q₂]
    {E₁ : ShortExactSeq I₁ A₁ Q₁} {E₂ : ShortExactSeq I₂ A₂ Q₂}
    (φ : SESMorphism E₁ E₂) (x : K0 Q₁),
    map1 φ.fI (delta0 E₁ x) = delta0 E₂ (map0 φ.fQ x)
  /-- Naturality of the index map delta_1 with respect to morphisms of extensions. -/
  delta1_natural : ∀ {I₁ A₁ Q₁ I₂ A₂ Q₂ : Type u}
    [NonUnitalCStarAlgebra I₁] [NonUnitalCStarAlgebra A₁] [NonUnitalCStarAlgebra Q₁]
    [NonUnitalCStarAlgebra I₂] [NonUnitalCStarAlgebra A₂] [NonUnitalCStarAlgebra Q₂]
    {E₁ : ShortExactSeq I₁ A₁ Q₁} {E₂ : ShortExactSeq I₂ A₂ Q₂}
    (φ : SESMorphism E₁ E₂) (x : K1 Q₁),
    map0 φ.fI (delta1 E₁ x) = delta1 E₂ (map1 φ.fQ x)
  /-- Exactness at K_0(A): ker(K_0(pi)) = im(K_0(iota)). -/
  exact_K0_mid : ∀ {I A Q : Type u} [NonUnitalCStarAlgebra I] [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra Q] (E : ShortExactSeq I A Q) (x : K0 A),
    map0 E.pi x = 0 ↔ ∃ y : K0 I, map0 E.iota y = x
  /-- Exactness at K_0(Q): ker(delta_0) = im(K_0(pi)). -/
  exact_K0_right : ∀ {I A Q : Type u} [NonUnitalCStarAlgebra I] [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra Q] (E : ShortExactSeq I A Q) (x : K0 Q),
    delta0 E x = 0 ↔ ∃ y : K0 A, map0 E.pi y = x
  /-- Exactness at K_1(I): ker(K_1(iota)) = im(delta_0). -/
  exact_K1_left : ∀ {I A Q : Type u} [NonUnitalCStarAlgebra I] [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra Q] (E : ShortExactSeq I A Q) (x : K1 I),
    map1 E.iota x = 0 ↔ ∃ y : K0 Q, delta0 E y = x
  /-- Exactness at K_1(A): ker(K_1(pi)) = im(K_1(iota)). -/
  exact_K1_mid : ∀ {I A Q : Type u} [NonUnitalCStarAlgebra I] [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra Q] (E : ShortExactSeq I A Q) (x : K1 A),
    map1 E.pi x = 0 ↔ ∃ y : K1 I, map1 E.iota y = x
  /-- Exactness at K_1(Q): ker(delta_1) = im(K_1(pi)). -/
  exact_K1_right : ∀ {I A Q : Type u} [NonUnitalCStarAlgebra I] [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra Q] (E : ShortExactSeq I A Q) (x : K1 Q),
    delta1 E x = 0 ↔ ∃ y : K1 A, map1 E.pi y = x
  /-- Exactness at K_0(I): ker(K_0(iota)) = im(delta_1). -/
  exact_K0_left : ∀ {I A Q : Type u} [NonUnitalCStarAlgebra I] [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra Q] (E : ShortExactSeq I A Q) (x : K0 I),
    map0 E.iota x = 0 ↔ ∃ y : K1 Q, delta1 E y = x

/-- A commutative 3 x 3 diagram of complex C*-algebras whose three rows (H0, H1, H2)
and three columns (V0, V1, V2) are short exact sequences. -/
structure Grid3x3 where
  /-- Top-left C*-algebra A_{00}. -/
  A00 : Type u
  /-- Top-middle C*-algebra A_{01}. -/
  A01 : Type u
  /-- Top-right C*-algebra A_{02}. -/
  A02 : Type u
  /-- Middle-left C*-algebra A_{10}. -/
  A10 : Type u
  /-- Center C*-algebra A_{11}. -/
  A11 : Type u
  /-- Middle-right C*-algebra A_{12}. -/
  A12 : Type u
  /-- Bottom-left C*-algebra A_{20}. -/
  A20 : Type u
  /-- Bottom-middle C*-algebra A_{21}. -/
  A21 : Type u
  /-- Bottom-right C*-algebra A_{22}. -/
  A22 : Type u
  /-- C*-algebra structure on A_{00}. -/
  [inst00 : NonUnitalCStarAlgebra A00]
  /-- C*-algebra structure on A_{01}. -/
  [inst01 : NonUnitalCStarAlgebra A01]
  /-- C*-algebra structure on A_{02}. -/
  [inst02 : NonUnitalCStarAlgebra A02]
  /-- C*-algebra structure on A_{10}. -/
  [inst10 : NonUnitalCStarAlgebra A10]
  /-- C*-algebra structure on A_{11}. -/
  [inst11 : NonUnitalCStarAlgebra A11]
  /-- C*-algebra structure on A_{12}. -/
  [inst12 : NonUnitalCStarAlgebra A12]
  /-- C*-algebra structure on A_{20}. -/
  [inst20 : NonUnitalCStarAlgebra A20]
  /-- C*-algebra structure on A_{21}. -/
  [inst21 : NonUnitalCStarAlgebra A21]
  /-- C*-algebra structure on A_{22}. -/
  [inst22 : NonUnitalCStarAlgebra A22]
  /-- Top horizontal short exact sequence 0 -> A_{00} -> A_{01} -> A_{02} -> 0. -/
  H0 : ShortExactSeq A00 A01 A02
  /-- Middle horizontal short exact sequence 0 -> A_{10} -> A_{11} -> A_{12} -> 0. -/
  H1 : ShortExactSeq A10 A11 A12
  /-- Bottom horizontal short exact sequence 0 -> A_{20} -> A_{21} -> A_{22} -> 0. -/
  H2 : ShortExactSeq A20 A21 A22
  /-- Left vertical short exact sequence 0 -> A_{00} -> A_{10} -> A_{20} -> 0. -/
  V0 : ShortExactSeq A00 A10 A20
  /-- Middle vertical short exact sequence 0 -> A_{01} -> A_{11} -> A_{21} -> 0. -/
  V1 : ShortExactSeq A01 A11 A21
  /-- Right vertical short exact sequence 0 -> A_{02} -> A_{12} -> A_{22} -> 0. -/
  V2 : ShortExactSeq A02 A12 A22
  /-- Commutativity of the top-left square. -/
  comm_00 : ∀ x : A00, V1.iota.toHom (H0.iota.toHom x) = H1.iota.toHom (V0.iota.toHom x)
  /-- Commutativity of the top-right square. -/
  comm_01 : ∀ x : A01, V2.iota.toHom (H0.pi.toHom x) = H1.pi.toHom (V1.iota.toHom x)
  /-- Commutativity of the bottom-left square. -/
  comm_10 : ∀ x : A10, H2.iota.toHom (V0.pi.toHom x) = V1.pi.toHom (H1.iota.toHom x)
  /-- Commutativity of the bottom-right square. -/
  comm_11 : ∀ x : A11, H2.pi.toHom (V1.pi.toHom x) = V2.pi.toHom (H1.pi.toHom x)

instance (K : CStarKTheory.{u}) (A : Type u) [NonUnitalCStarAlgebra A] :
    AddCommGroup (K.K0 A) := K.instK0 A

instance (K : CStarKTheory.{u}) (A : Type u) [NonUnitalCStarAlgebra A] :
    AddCommGroup (K.K1 A) := K.instK1 A

instance (G : Grid3x3.{u}) : NonUnitalCStarAlgebra G.A00 := G.inst00
instance (G : Grid3x3.{u}) : NonUnitalCStarAlgebra G.A01 := G.inst01
instance (G : Grid3x3.{u}) : NonUnitalCStarAlgebra G.A02 := G.inst02
instance (G : Grid3x3.{u}) : NonUnitalCStarAlgebra G.A10 := G.inst10
instance (G : Grid3x3.{u}) : NonUnitalCStarAlgebra G.A11 := G.inst11
instance (G : Grid3x3.{u}) : NonUnitalCStarAlgebra G.A12 := G.inst12
instance (G : Grid3x3.{u}) : NonUnitalCStarAlgebra G.A20 := G.inst20
instance (G : Grid3x3.{u}) : NonUnitalCStarAlgebra G.A21 := G.inst21
instance (G : Grid3x3.{u}) : NonUnitalCStarAlgebra G.A22 := G.inst22

/-- Main theorem (MO 185471): In any commutative 3 x 3 grid of short exact sequences of
complex C*-algebras, both boundary squares formed by the index map delta_1 and the
exponential map delta_0 in 6-term exact K-theory are anti-commutative. -/
theorem main :
    ∀ (K : CStarKTheory.{u}) (G : Grid3x3.{u}),
      (∀ g : K.K1 G.A22,
        K.delta0 G.V0 (K.delta1 G.H2 g) = -(K.delta0 G.H0 (K.delta1 G.V2 g))) ∧
      (∀ g : K.K0 G.A22,
        K.delta1 G.V0 (K.delta0 G.H2 g) = -(K.delta1 G.H0 (K.delta0 G.V2 g))) := by
  sorry

end OMA.S_mo_185471
