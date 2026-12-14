import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Cobordism Invariance and "Reverse-Extended TQFTs" (mo-250781)

We formalize the algebraic and categorical characterization of cobordism-invariant
("reverse-extended") TQFTs, answering the three questions of mo-250781:

1. **Invertible TQFTs (General Dimension $n$)**: In a cobordism-invariant TQFT,
   every $n$-bordism $W : X \to Y$ satisfies $\overline{W} \circ W \sim \mathrm{id}_X$
   and $W \circ \overline{W} \sim \mathrm{id}_Y$ via the $(n+1)$-bordism with corners
   $W \times [0,1]$. Consequently:
   - Every bordism maps to a linear isomorphism (`Function.Bijective`).
   - Using the cylinder evaluation $X \sqcup \overline{X} \to \emptyset$, every
     state space $Z(X)$ over a field $k$ is unconditionally $1$-dimensional
     (`Module.finrank k (ZObj X) = 1`), and every null-cobordant $(n-1)$-manifold
     satisfies $Z(X) \simeq_k k$.
   - The partition function on closed $n$-manifolds (`Hom unitObj unitObj`) lands
     in the unit group $k^\times$ and is multiplicative with reversal sent to
     the inverse.

2. **Complete Classification in Dimension 2 (Commutative Frobenius Algebras)**:
   In 2D, cobordism invariance ($S^1 \times I \sim D^2 \sqcup D^2$ and
   $S^2 \sim \emptyset$) forces a commutative Frobenius $k$-algebra $(A, \varepsilon)$
   to collapse to the trivial $1$-dimensional $k$-algebra $k \simeq_k A$.

3. **Independence from Ordinary TQFT Axioms**: Over every nontrivial commutative
   ring $k$, the two-point commutative Frobenius algebra $k \times k$ with
   $\varepsilon(x, y) = x + y$ satisfies the nondegenerate Frobenius axioms
   (hence defines an ordinary 2D TQFT) while admitting no cobordism-invariant
   counit. Conversely, $(k, \mathrm{id}_k)$ is always a cobordism-invariant 2D TQFT.
-/

namespace OMA.S_mo_250781

open TensorProduct

/-- A linear functor from a bordism-like category `(Obj, Hom, idHom, compHom)` to
`k`-modules. -/
def IsLinearFunctor (k : Type*) [CommRing k]
    {Obj : Type*} (Hom : Obj → Obj → Type*)
    (idHom : ∀ X, Hom X X)
    (compHom : ∀ {X Y Z}, Hom X Y → Hom Y Z → Hom X Z)
    (ZObj : Obj → Type*) [∀ X, AddCommGroup (ZObj X)] [∀ X, Module k (ZObj X)]
    (ZHom : ∀ {X Y}, Hom X Y → ZObj X →ₗ[k] ZObj Y) : Prop :=
  (∀ X, ZHom (idHom X) = LinearMap.id) ∧
  (∀ {X Y Z} (f : Hom X Y) (g : Hom Y Z),
    ZHom (compHom f g) = (ZHom g).comp (ZHom f))

/-- Cobordism invariance ("reverse-extended TQFT" condition): because $W \times [0,1]$
gives an $(n+1)$-bordism with corners between $\overline{W} \circ W$ and $\mathrm{id}_X$
(and between $W \circ \overline{W}$ and $\mathrm{id}_Y$), a cobordism-invariant TQFT
identifies $Z(\overline{W} \circ W) = Z(\mathrm{id}_X)$ and
$Z(W \circ \overline{W}) = Z(\mathrm{id}_Y)$. -/
def IsCobordismInvariant (k : Type*) [CommRing k]
    {Obj : Type*} (Hom : Obj → Obj → Type*)
    (idHom : ∀ X, Hom X X)
    (compHom : ∀ {X Y Z}, Hom X Y → Hom Y Z → Hom X Z)
    (revHom : ∀ {X Y}, Hom X Y → Hom Y X)
    (ZObj : Obj → Type*) [∀ X, AddCommGroup (ZObj X)] [∀ X, Module k (ZObj X)]
    (ZHom : ∀ {X Y}, Hom X Y → ZObj X →ₗ[k] ZObj Y) : Prop :=
  (∀ {X Y} (f : Hom X Y), ZHom (compHom f (revHom f)) = ZHom (idHom X)) ∧
  (∀ {X Y} (f : Hom X Y), ZHom (compHom (revHom f) f) = ZHom (idHom Y))

/-- Scalar partition function of a closed $n$-manifold $w : \emptyset \to \emptyset$,
extracted via the monoidal unit isomorphism $Z(\emptyset) \simeq_k k$. -/
noncomputable def partitionScalar (k : Type*) [CommRing k]
    {Obj : Type*} (Hom : Obj → Obj → Type*) (unitObj : Obj)
    (ZObj : Obj → Type*) [∀ X, AddCommGroup (ZObj X)] [∀ X, Module k (ZObj X)]
    (ZUnit : ZObj unitObj ≃ₗ[k] k)
    (ZHom : ∀ {X Y}, Hom X Y → ZObj X →ₗ[k] ZObj Y)
    (w : Hom unitObj unitObj) : k :=
  ZUnit (ZHom w (ZUnit.symm 1))

/-- Nondegeneracy of the Frobenius pairing $(a, b) \mapsto \varepsilon(ab)$ for a
commutative $k$-algebra $A$ with $k$-linear counit $\varepsilon : A \to_k k$. -/
def IsCommFrobeniusCounit (k A : Type*) [CommRing k] [CommRing A] [Algebra k A]
    (ε : A →ₗ[k] k) : Prop :=
  ∀ a : A, (∀ b : A, ε (a * b) = 0) → a = 0

/-- Cobordism invariance for a 2D TQFT represented by a commutative $k$-algebra $A$
with counit $\varepsilon : A \to_k k$: the cylinder $S^1 \times I$ is cobordant rel
boundary to $D^2 \sqcup D^2$ ($\mathrm{id}_A = \eta \circ \varepsilon$), and the
sphere $S^2$ is cobordant to $\emptyset$ ($\varepsilon(1_A) = 1_k$). -/
def IsCobordismInvariant2D (k A : Type*) [CommRing k] [CommRing A] [Algebra k A]
    (ε : A →ₗ[k] k) : Prop :=
  (∀ a : A, ε a • (1 : A) = a) ∧ ε 1 = 1

/-- The standard Frobenius counit $(x, y) \mapsto x + y$ on the two-point algebra
$k \times k$. -/
def twoPointCounit (k : Type*) [CommRing k] : (k × k) →ₗ[k] k where
  toFun p := p.1 + p.2
  map_add' p q := by
    change (p.1 + q.1) + (p.2 + q.2) = (p.1 + p.2) + (q.1 + q.2)
    ring
  map_smul' c p := by
    change c * p.1 + c * p.2 = c * (p.1 + p.2)
    ring

theorem main :
    -- Part 1: Every cobordism-invariant ("reverse-extended") TQFT is an invertible TQFT.
    (∀ (k : Type) [Field k]
        (Obj : Type) (Hom : Obj → Obj → Type)
        (idHom : ∀ X, Hom X X)
        (compHom : ∀ {X Y Z}, Hom X Y → Hom Y Z → Hom X Z)
        (revHom : ∀ {X Y}, Hom X Y → Hom Y X)
        (tens : Obj → Obj → Obj) (unitObj : Obj) (revObj : Obj → Obj)
        (cylEval : ∀ X, Hom (tens X (revObj X)) unitObj)
        (ZObj : Obj → Type) [∀ X, AddCommGroup (ZObj X)] [∀ X, Module k (ZObj X)]
        (ZUnit : ZObj unitObj ≃ₗ[k] k)
        (ZTens : ∀ X Y, ZObj (tens X Y) ≃ₗ[k] TensorProduct k (ZObj X) (ZObj Y))
        (ZHom : ∀ {X Y}, Hom X Y → ZObj X →ₗ[k] ZObj Y),
      IsLinearFunctor k Hom idHom compHom ZObj ZHom →
      IsCobordismInvariant k Hom idHom compHom revHom ZObj ZHom →
        -- (1a) Every bordism induces a linear isomorphism.
        (∀ {X Y} (f : Hom X Y), Function.Bijective (ZHom f)) ∧
        -- (1b) Every state space is unconditionally 1-dimensional.
        (∀ X, Module.finrank k (ZObj X) = 1) ∧
        -- (1c) Every null-cobordant manifold has Z(X) ≃ₗ[k] k.
        (∀ X, Nonempty (Hom unitObj X) → Nonempty (ZObj X ≃ₗ[k] k)) ∧
        -- (1d) The partition function on closed n-manifolds is a multiplicative
        -- invariant valued in kˣ sending orientation reversal to the inverse.
        (partitionScalar k Hom unitObj ZObj ZUnit ZHom (idHom unitObj) = 1 ∧
         (∀ w₁ w₂ : Hom unitObj unitObj,
           partitionScalar k Hom unitObj ZObj ZUnit ZHom (compHom w₁ w₂) =
             partitionScalar k Hom unitObj ZObj ZUnit ZHom w₁ *
             partitionScalar k Hom unitObj ZObj ZUnit ZHom w₂) ∧
         (∀ w : Hom unitObj unitObj,
           IsUnit (partitionScalar k Hom unitObj ZObj ZUnit ZHom w) ∧
           partitionScalar k Hom unitObj ZObj ZUnit ZHom (revHom w) *
             partitionScalar k Hom unitObj ZObj ZUnit ZHom w = 1))) ∧
    -- Part 2: Complete classification in 2D — cobordism invariance collapses every
    -- commutative Frobenius algebra (A, ε) to the trivial 1-dimensional algebra k.
    (∀ (k A : Type) [CommRing k] [CommRing A] [Algebra k A] (ε : A →ₗ[k] k),
      IsCobordismInvariant2D k A ε →
        IsCommFrobeniusCounit k A ε ∧
        Nonempty (k ≃ₐ[k] A) ∧
        (∀ a : A, algebraMap k A (ε a) = a) ∧
        (∀ c : k, ε (algebraMap k A c) = c)) ∧
    -- Part 3: Cobordism invariance does NOT follow from ordinary TQFT axioms:
    -- k × k is a genuine nondegenerate commutative Frobenius k-algebra, yet admits
    -- no cobordism-invariant counit over any nontrivial commutative ring k.
    (∀ (k : Type) [CommRing k] [Nontrivial k],
      IsCommFrobeniusCounit k (k × k) (twoPointCounit k) ∧
      ¬ ∃ ε : (k × k) →ₗ[k] k, IsCobordismInvariant2D k (k × k) ε) ∧
    -- Part 4: The trivial 1-dimensional 2D TQFT (k, id) is always cobordism-invariant.
    (∀ (k : Type) [CommRing k],
      IsCommFrobeniusCounit k k (LinearMap.id : k →ₗ[k] k) ∧
      IsCobordismInvariant2D k k (LinearMap.id : k →ₗ[k] k)) := by
  sorry

end OMA.S_mo_250781
