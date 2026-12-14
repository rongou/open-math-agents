import Mathlib.Algebra.Ring.Int.Defs

/-!
# Cubic Fields, $3$-Torsion Ideal Classes, and Order-$3$ Characters via Binary Cubic Forms

Over $\mathbb{Z}$, $\mathrm{SL}_2(\mathbb{Z})$-orbits on the lattice
$V(\mathbb{Z}) = \{a x^3 + b x^2 y + c x y^2 + d y^3\}$ parametrize cubic rings (whose
unramified $S_3$-fields of discriminant $D$ correspond by class field theory to pairs of
inverse order-$3$ characters $\mathrm{Cl}(\mathbb{Q}(\sqrt{D})) \to \mathbb{Z}/3\mathbb{Z}$),
whereas orbits on the sublattice $V^*(\mathbb{Z}) = \{a x^3 + 3 b x^2 y + 3 c x y^2 + d y^3\}$
parametrize $3$-torsion ideal classes in the **reflected** quadratic field
$\mathbb{Q}(\sqrt{-3D})$.

This formalization resolves the apparent paradox between $\mathrm{Cl}(K)[3]$ and
$\mathrm{Hom}(\mathrm{Cl}(K), \mathbb{Z}/3\mathbb{Z})$ at four structural levels:
1. **Non-naturality**: For $A = (\mathbb{Z}/3\mathbb{Z})^2$, every $\mathrm{Aut}(A)$-equivariant
   map $\Phi : A \to \mathrm{Hom}(A, \mathbb{Z}/3\mathbb{Z})$ vanishes on all non-zero elements,
   so no $\mathrm{Aut}(A)$-equivariant bijection exists between $A[3]$ and
   $\mathrm{Hom}(A, \mathbb{Z}/3\mathbb{Z})$.
2. **$\mathrm{SL}_2$-Symplectic Duality**: The generators $S, T \in \mathrm{SL}_2$ preserve
   both the cubic discriminant $D(f)$ and the alternating symplectic pairing
   $\omega(f, g) = 3(a d' - d a') - (b c' - c b')$, and over $\mathbb{Z}$ the $3$-divisible
   sublattice $V^*(\mathbb{Z})$ is precisely the $3$-dual lattice
   $\{g \in V(\mathbb{Z}) : \forall f \in V(\mathbb{Z}),\, 3 \mid \omega(f, g)\}$.
3. **Hessian Discriminant Reflection & Cayley--Eisenstein Syzygy**: For every binary cubic
   form $f$ over any commutative ring $R$, the Hessian quadratic covariant $H_f$ satisfies
   $\mathrm{Disc}(H_f) = -3\,\mathrm{Disc}(f)$, and the Jacobian cubic covariant $J_f$
   satisfies $J_f(x,y)^2 + 27\,\mathrm{Disc}(f)\,f(x,y)^2 = 4\,H_f(x,y)^3$ (exhibiting $H_f^3$
   as a norm in the reflected quadratic ring of discriminant $-3\,\mathrm{Disc}(f)$).
4. **Dual Lattice Primitive Scaling**: On $V^*(R)$ ($b = 3 b_0, c = 3 c_0$), one has
   $D(f^*) = 27\,D^*$, $H_{f^*} = 9\,H^*$ with $\mathrm{Disc}(H^*) = -D^*$, $J_{f^*} = 27\,J^*$,
   and the primitive syzygy $(J^*)^2 + D^*\,(f^*)^2 = 4\,(H^*)^3$.
-/

namespace OMA.S_mo_179626

/-! ### Part 1: Elementary $3$-Group $A = (\mathbb{Z}/3\mathbb{Z})^2$ -/

/-- Elements of $\mathbb{Z}/3\mathbb{Z}$ represented by `Fin 3`. -/
abbrev Z3 := Fin 3

/-- Addition on $\mathbb{Z}/3\mathbb{Z}$. -/
def z3Add (x y : Z3) : Z3 := ⟨(x.val + y.val) % 3, Nat.mod_lt _ (by decide)⟩

/-- Addition on $A = (\mathbb{Z}/3\mathbb{Z})^2$. -/
def z3PairAdd (u v : Z3 × Z3) : Z3 × Z3 := (z3Add u.1 v.1, z3Add u.2 v.2)

/-- An additive homomorphism $A \to \mathbb{Z}/3\mathbb{Z}$ (an order-$3$ or trivial character). -/
def IsZ3Char (χ : Z3 × Z3 → Z3) : Prop :=
  ∀ u v : Z3 × Z3, χ (z3PairAdd u v) = z3Add (χ u) (χ v)

/-- An additive automorphism of $A = (\mathbb{Z}/3\mathbb{Z})^2$. -/
structure Z3PairAut where
  toFun : Z3 × Z3 → Z3 × Z3
  invFun : Z3 × Z3 → Z3 × Z3
  left_inv : ∀ u, invFun (toFun u) = u
  right_inv : ∀ u, toFun (invFun u) = u
  map_add : ∀ u v, toFun (z3PairAdd u v) = z3PairAdd (toFun u) (toFun v)

/-! ### Part 2: Binary Cubic Forms, $\mathrm{SL}_2$-Action, and Covariants -/

/-- A binary cubic form $f(x, y) = a x^3 + b x^2 y + c x y^2 + d y^3$ over a commutative ring $R$. -/
structure BinCubic (R : Type) where
  a : R
  b : R
  c : R
  d : R

/-- Evaluation of a binary cubic form at $(x, y)$. -/
def BinCubic.eval {R : Type} [CommRing R] (f : BinCubic R) (x y : R) : R :=
  f.a * x ^ 3 + f.b * x ^ 2 * y + f.c * x * y ^ 2 + f.d * y ^ 3

/-- Action of the $\mathrm{SL}_2$ generator $S : (x, y) \mapsto (-y, x)$ on binary cubic forms. -/
def BinCubic.actS {R : Type} [CommRing R] (f : BinCubic R) : BinCubic R :=
  ⟨f.d, -f.c, f.b, -f.a⟩

/-- Action of the $\mathrm{SL}_2$ generator $T : (x, y) \mapsto (x + y, y)$ on binary cubic forms. -/
def BinCubic.actT {R : Type} [CommRing R] (f : BinCubic R) : BinCubic R :=
  ⟨f.a, 3 * f.a + f.b, 3 * f.a + 2 * f.b + f.c, f.a + f.b + f.c + f.d⟩

/-- The discriminant $D(f) = b^2 c^2 - 4 a c^3 - 4 b^3 d - 27 a^2 d^2 + 18 a b c d$. -/
def cubicDisc {R : Type} [CommRing R] (f : BinCubic R) : R :=
  f.b ^ 2 * f.c ^ 2 - 4 * f.a * f.c ^ 3 - 4 * f.b ^ 3 * f.d -
  27 * f.a ^ 2 * f.d ^ 2 + 18 * f.a * f.b * f.c * f.d

/-- The $\mathrm{SL}_2$-invariant alternating symplectic pairing on binary cubic forms. -/
def sympPairing {R : Type} [CommRing R] (f g : BinCubic R) : R :=
  3 * (f.a * g.d - f.d * g.a) - (f.b * g.c - f.c * g.b)

/-- A binary quadratic form $A x^2 + B x y + C y^2$. -/
structure BinQuad (R : Type) where
  A : R
  B : R
  C : R

/-- Evaluation of a binary quadratic form at $(x, y)$. -/
def BinQuad.eval {R : Type} [CommRing R] (q : BinQuad R) (x y : R) : R :=
  q.A * x ^ 2 + q.B * x * y + q.C * y ^ 2

/-- Discriminant $B^2 - 4 A C$ of a binary quadratic form. -/
def quadDisc {R : Type} [CommRing R] (q : BinQuad R) : R :=
  q.B ^ 2 - 4 * q.A * q.C

/-- The Eisenstein Hessian quadratic covariant of a binary cubic form. -/
def hessian {R : Type} [CommRing R] (f : BinCubic R) : BinQuad R :=
  ⟨f.b ^ 2 - 3 * f.a * f.c, f.b * f.c - 9 * f.a * f.d, f.c ^ 2 - 3 * f.b * f.d⟩

/-- The Jacobian cubic covariant of a binary cubic form. -/
def jacobian {R : Type} [CommRing R] (f : BinCubic R) : BinCubic R :=
  ⟨27 * f.a ^ 2 * f.d - 9 * f.a * f.b * f.c + 2 * f.b ^ 3,
   27 * f.a * f.b * f.d - 18 * f.a * f.c ^ 2 + 3 * f.b ^ 2 * f.c,
   -27 * f.a * f.c * f.d + 18 * f.b ^ 2 * f.d - 3 * f.b * f.c ^ 2,
   -27 * f.a * f.d ^ 2 + 9 * f.b * f.c * f.d - 2 * f.c ^ 3⟩

/-- Embedding of a dual-lattice tuple $(a, b, c, d)$ into $V^*(R)$ as
$a x^3 + 3 b x^2 y + 3 c x y^2 + d y^3$. -/
def dualForm {R : Type} [CommRing R] (a b c d : R) : BinCubic R :=
  ⟨a, 3 * b, 3 * c, d⟩

/-- Primitive reduced discriminant $D^*(a, b, c, d) = D(a, 3b, 3c, d) / 27$. -/
def dualDisc {R : Type} [CommRing R] (a b c d : R) : R :=
  3 * b ^ 2 * c ^ 2 - 4 * a * c ^ 3 - 4 * b ^ 3 * d - a ^ 2 * d ^ 2 + 6 * a * b * c * d

/-- Primitive Hessian quadratic covariant $H^*(a, b, c, d) = H(a, 3b, 3c, d) / 9$. -/
def dualHessian {R : Type} [CommRing R] (a b c d : R) : BinQuad R :=
  ⟨b ^ 2 - a * c, b * c - a * d, c ^ 2 - b * d⟩

/-- Primitive Jacobian cubic covariant $J^*(a, b, c, d) = J(a, 3b, 3c, d) / 27$. -/
def dualJacobian {R : Type} [CommRing R] (a b c d : R) : BinCubic R :=
  ⟨a ^ 2 * d - 3 * a * b * c + 2 * b ^ 3,
   3 * a * b * d - 6 * a * c ^ 2 + 3 * b ^ 2 * c,
   -3 * a * c * d + 6 * b ^ 2 * d - 3 * b * c ^ 2,
   -a * d ^ 2 + 3 * b * c * d - 2 * c ^ 3⟩

/-- Complete resolution of the correspondence between binary cubic forms, order-$3$
characters of quadratic class groups, and $3$-torsion ideal classes in reflected
quadratic fields. -/
theorem main :
    -- (1) No Aut(A)-equivariant bijection exists between A[3] = A and Hom(A, Z/3Z)
    -- for A = (Z/3Z)^2: every Aut(A)-equivariant map vanishes on all non-zero elements.
    (∀ Φ : (Z3 × Z3) → (Z3 × Z3 → Z3),
      (∀ v, IsZ3Char (Φ v)) →
      (∀ (g : Z3PairAut) (v w : Z3 × Z3), Φ (g.toFun v) (g.toFun w) = Φ v w) →
      ∀ v w : Z3 × Z3, v ≠ (⟨0, by decide⟩, ⟨0, by decide⟩) → Φ v w = ⟨0, by decide⟩) ∧
    -- (2) SL_2(R) action preserves the cubic form, discriminant, and symplectic pairing;
    -- over Z, V*(Z) = {3 | b and 3 | c} is exactly the 3-dual lattice under sympPairing
    -- and is stable under S and T.
    (∀ (R : Type) [CommRing R] (f g : BinCubic R) (x y : R),
      f.actS.eval x y = f.eval (-y) x ∧
      f.actT.eval x y = f.eval (x + y) y ∧
      cubicDisc f.actS = cubicDisc f ∧
      cubicDisc f.actT = cubicDisc f ∧
      sympPairing f.actS g.actS = sympPairing f g ∧
      sympPairing f.actT g.actT = sympPairing f g) ∧
    (∀ g : BinCubic Int,
      ((∃ b0 : Int, g.b = 3 * b0) ∧ (∃ c0 : Int, g.c = 3 * c0)) ↔
        (∀ f : BinCubic Int, ∃ k : Int, sympPairing f g = 3 * k)) ∧
    (∀ a b c d : Int,
      (∃ b1 c1 : Int, (dualForm a b c d).actS.b = 3 * b1 ∧ (dualForm a b c d).actS.c = 3 * c1) ∧
      (∃ b2 c2 : Int, (dualForm a b c d).actT.b = 3 * b2 ∧ (dualForm a b c d).actT.c = 3 * c2)) ∧
    -- (3) Hessian Discriminant Reflection (-3 factor) and Cayley--Eisenstein Syzygy.
    (∀ (R : Type) [CommRing R] (f : BinCubic R) (x y : R),
      quadDisc (hessian f) = -3 * cubicDisc f ∧
      (jacobian f).eval x y ^ 2 + 27 * cubicDisc f * f.eval x y ^ 2 =
        4 * (hessian f).eval x y ^ 3) ∧
    -- (4) Dual-lattice V*(R) primitive discriminant, Hessian, Jacobian, and syzygy.
    (∀ (R : Type) [CommRing R] (a b c d x y : R),
      cubicDisc (dualForm a b c d) = 27 * dualDisc a b c d ∧
      (hessian (dualForm a b c d)).eval x y = 9 * (dualHessian a b c d).eval x y ∧
      quadDisc (dualHessian a b c d) = -dualDisc a b c d ∧
      (jacobian (dualForm a b c d)).eval x y = 27 * (dualJacobian a b c d).eval x y ∧
      (dualJacobian a b c d).eval x y ^ 2 +
          dualDisc a b c d * (dualForm a b c d).eval x y ^ 2 =
        4 * (dualHessian a b c d).eval x y ^ 3) := by
  sorry

end OMA.S_mo_179626
