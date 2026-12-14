import Mathlib.Algebra.Algebra.Pi
import Mathlib.Data.Matrix.Mul

namespace OMA.S_mo_65719

/-!
# Formalization of MO-65719: Functoriality and Adjoints of the Groupoid Convolution Algebra

We formalize from first principles (with zero custom structures, directly on
Mathlib's `Matrix`, `RingHom`, `AlgHom`, `MonoidHom`, `Units`, `Fintype`, and `Equiv`):
1. **Finite Groupoid Convolution *-Algebra**: For any finite groupoid `(V, Hom, gid, gcomp, ginv)`
   and involutive ring anti-automorphism `st : R → R`, the convolution product `gconvMul`,
   identity `gconvOne`, and involution `gconvStar` satisfy associativity, left/right unit
   laws, and `*-anti-homomorphism` laws.
2. **Specialization to Matrix Algebras and Group Algebras**:
   - On the pair groupoid on `Fin n`, `(gconvMul, gconvOne, gconvStar)` is explicitly
     isomorphic to the `n × n` matrix algebra `Matrix (Fin n) (Fin n) R` with conjugate
     transpose `fun M i j => st (M j i)`.
   - On a one-object finite group `G`, `(gconvMul, gconvOne)` recovers the group convolution
     algebra `(groupConvMul, groupConvOne)`.
3. **Obstruction to Functoriality on Ordinary Groupoid Morphisms**:
   For any nontrivial commutative ring `R`, there is NO unital ring homomorphism
   `Matrix (Fin 2) (Fin 2) R →+* R` (`IsEmpty (Matrix (Fin 2) (Fin 2) R →+* R)`).
   Consequently, the groupoid convolution algebra `GCA` does NOT extend to either a
   contravariant unital functor (obstructed by the inclusion `I₁ ↪ I₂`) or a covariant
   unital functor (obstructed by the collapse `I₂ ↠ I₁`) on ordinary groupoid morphisms.
4. **Exact Adjoints on Canonical Restrictions**:
   - *Discrete spaces (identity groupoids)*: the contravariant function-algebra functor
     `X ↦ (X → R)` is adjoint to the character spectrum `A ↦ (A →ₐ[R] R)`:
     `(A →ₐ[R] (X → R)) ≃ (X → (A →ₐ[R] R))`.
   - *Finite groups (one-object groupoids)*: the covariant group convolution algebra functor
     `G ↦ GCA_R(G)` is left adjoint to the unit group functor `A ↦ Aˣ`:
     `{ Φ : (G → R) → A // IsGroupConvAlgHom R G A Φ } ≃ (G →* Aˣ)`.
-/

/-- Groupoid axioms for a finite family `Hom : V → V → Type` with identity, composition, and inverse. -/
def IsGroupoid {V : Type} (Hom : V → V → Type)
    (gid : ∀ x : V, Hom x x)
    (gcomp : ∀ {x y z : V}, Hom x y → Hom y z → Hom x z)
    (ginv : ∀ {x y : V}, Hom x y → Hom y x) : Prop :=
  (∀ {x y : V} (α : Hom x y), gcomp (gid x) α = α) ∧
  (∀ {x y : V} (α : Hom x y), gcomp α (gid y) = α) ∧
  (∀ {w x y z : V} (α : Hom w x) (β : Hom x y) (γ : Hom y z),
    gcomp (gcomp α β) γ = gcomp α (gcomp β γ)) ∧
  (∀ {x y : V} (α : Hom x y), gcomp (ginv α) α = gid y) ∧
  (∀ {x y : V} (α : Hom x y), gcomp α (ginv α) = gid x)

/-- Involutive anti-automorphism (star operation) on a ring `R`. -/
def IsStarOp {R : Type} [Ring R] (st : R → R) : Prop :=
  (∀ r : R, st (st r) = r) ∧
  (∀ a b : R, st (a + b) = st a + st b) ∧
  (∀ a b : R, st (a * b) = st b * st a)

/-- Convolution multiplication on the finite groupoid algebra `∀ x y, Hom x y → R`. -/
def gconvMul {V : Type} [Fintype V] {Hom : V → V → Type} [∀ x y, Fintype (Hom x y)]
    (gcomp : ∀ {x y z : V}, Hom x y → Hom y z → Hom x z)
    (ginv : ∀ {x y : V}, Hom x y → Hom y x)
    {R : Type} [Semiring R]
    (f g : ∀ x y : V, Hom x y → R) (x z : V) (α : Hom x z) : R :=
  ∑ y : V, ∑ β : Hom x y, f x y β * g y z (gcomp (ginv β) α)

/-- Convolution identity on the finite groupoid algebra `∀ x y, Hom x y → R`. -/
def gconvOne {V : Type} [DecidableEq V] {Hom : V → V → Type} [∀ x y, DecidableEq (Hom x y)]
    (gid : ∀ x : V, Hom x x)
    {R : Type} [Semiring R] (x y : V) (α : Hom x y) : R :=
  if h : x = y then (if α = h ▸ gid x then 1 else 0) else 0

/-- Convolution involution `(f*)(α) = st (f(α⁻¹))` on the finite groupoid algebra. -/
def gconvStar {V : Type} {Hom : V → V → Type}
    (ginv : ∀ {x y : V}, Hom x y → Hom y x)
    {R : Type} (st : R → R)
    (f : ∀ x y : V, Hom x y → R) (x y : V) (α : Hom x y) : R :=
  st (f y x (ginv α))

/-- Group convolution multiplication on `G → R` for a finite group `G`. -/
def groupConvMul {G : Type} [Group G] [Fintype G] {R : Type} [Semiring R]
    (f g : G → R) (x : G) : R :=
  ∑ y : G, f y * g (y⁻¹ * x)

/-- Group convolution identity on `G → R`. -/
def groupConvOne {G : Type} [Group G] [DecidableEq G] {R : Type} [Semiring R] (x : G) : R :=
  if x = 1 then 1 else 0

/-- Predicate that `Φ : (G → R) → A` is a unital `R`-algebra homomorphism from the
    group convolution algebra `(G → R, groupConvMul, groupConvOne)` to `A`. -/
def IsGroupConvAlgHom (R G A : Type) [CommRing R] [Group G] [Fintype G] [DecidableEq G]
    [Ring A] [Algebra R A] (Φ : (G → R) → A) : Prop :=
  (∀ f g : G → R, Φ (fun x => f x + g x) = Φ f + Φ g) ∧
  (∀ (r : R) (f : G → R), Φ (fun x => r * f x) = r • Φ f) ∧
  (∀ f g : G → R, Φ (groupConvMul f g) = Φ f * Φ g) ∧
  Φ groupConvOne = 1

theorem main :
    (∀ {V : Type} [Fintype V] [DecidableEq V]
      {Hom : V → V → Type} [∀ x y, Fintype (Hom x y)] [∀ x y, DecidableEq (Hom x y)]
      {gid : ∀ x : V, Hom x x}
      {gcomp : ∀ {x y z : V}, Hom x y → Hom y z → Hom x z}
      {ginv : ∀ {x y : V}, Hom x y → Hom y x},
      IsGroupoid Hom gid gcomp ginv →
      ∀ {R : Type} [Ring R] {st : R → R}, IsStarOp st →
        ∀ (f g h : ∀ x y : V, Hom x y → R),
          gconvMul (V := V) (Hom := Hom) gcomp ginv (gconvMul (V := V) (Hom := Hom) gcomp ginv f g) h =
            gconvMul (V := V) (Hom := Hom) gcomp ginv f (gconvMul (V := V) (Hom := Hom) gcomp ginv g h) ∧
          gconvMul (V := V) (Hom := Hom) gcomp ginv (gconvOne (V := V) (Hom := Hom) gid) f = f ∧
          gconvMul (V := V) (Hom := Hom) gcomp ginv f (gconvOne (V := V) (Hom := Hom) gid) = f ∧
          gconvStar (V := V) (Hom := Hom) ginv st (gconvStar (V := V) (Hom := Hom) ginv st f) = f ∧
          gconvStar (V := V) (Hom := Hom) ginv st (gconvMul (V := V) (Hom := Hom) gcomp ginv f g) =
            gconvMul (V := V) (Hom := Hom) gcomp ginv (gconvStar (V := V) (Hom := Hom) ginv st g)
              (gconvStar (V := V) (Hom := Hom) ginv st f)) ∧
    (∀ (n : Nat) {R : Type} [Ring R] (st : R → R),
      ∃ e : (∀ _ _ : Fin n, Unit → R) ≃ Matrix (Fin n) (Fin n) R,
        (∀ f g, e (gconvMul (V := Fin n) (Hom := fun _ _ => Unit) (fun _ _ => ()) (fun _ => ()) f g) = e f * e g) ∧
        e (gconvOne (V := Fin n) (Hom := fun _ _ => Unit) (fun _ => ())) = 1 ∧
        (∀ f i j, e (gconvStar (V := Fin n) (Hom := fun _ _ => Unit) (fun _ => ()) st f) i j = st (e f j i))) ∧
    (∀ {G : Type} [Group G] [Fintype G] [DecidableEq G] {R : Type} [Semiring R]
      (f g : G → R) (x : G),
      gconvMul (V := Unit) (Hom := fun _ _ => G) (fun a b => a * b) (fun a => a⁻¹)
        (fun _ _ => f) (fun _ _ => g) () () x = groupConvMul f g x ∧
      gconvOne (V := Unit) (Hom := fun _ _ => G) (R := R) (fun _ => (1 : G)) () () x =
        groupConvOne x) ∧
    (∀ {R : Type} [CommRing R] [Nontrivial R],
      IsEmpty (Matrix (Fin 2) (Fin 2) R →+* R)) ∧
    (∀ {R A X : Type} [CommRing R] [Ring A] [Algebra R A],
      Nonempty ((A →ₐ[R] (X → R)) ≃ (X → (A →ₐ[R] R)))) ∧
    (∀ {R G A : Type} [CommRing R] [Group G] [Fintype G] [DecidableEq G]
      [Ring A] [Algebra R A],
      Nonempty ({Φ : (G → R) → A // IsGroupConvAlgHom R G A Φ} ≃ (G →* Aˣ))) := by
  sorry

end OMA.S_mo_65719
