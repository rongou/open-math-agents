import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.DualNumber
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Rat.Defs

/-!
# MathOverflow 180515: Infinite-dimensional germs of schemes and tangent spaces

Given a commutative local `k`-algebra `(R, m)` over a field `k` of characteristic `0`,
the matrix space `Mat_n(R)` and a subgroup `G ⊆ GL_n(R)` acting on the left on a matrix
`A ∈ Mat_n(R)`, the functor-of-points approach via dual numbers `R[ε]/(ε²)` defines the
Zariski tangent space `T_{(GA, A)} ⊆ T_{(Mat_n(R), A)} ≅ Mat_n(R)` without requiring `R`
to be `m`-adically complete or choosing a Hamel basis.

This statement formalizes:
1. The canonical dual-number tangent group structure on `GL_n(R[ε]/(ε²))` and orbit
   action `(I + ε X) · A = A + ε (X A)` over any local `k`-algebra `R`.
2. For any subgroup `G_D ≤ GL_n(R[ε]/(ε²))` functorial under dual-number `k`-scaling
   `ε ↦ c ε`, both the Lie tangent space `T_1 G` and the orbit Zariski tangent space
   `T_{(GA, A)}` are `k`-linear subspaces of `Mat_n(R)`, with `T_{(GA, A)} = (T_1 G) · A`.
3. Compatibility of `T_{(GA, A)}` with all jet projections `jet_p : R → R / m^(p+1)`
   and the projective transition maps `R / m^(p+2) → R / m^(p+1)`.
4. Exact characterization of when the projective limit of jets faithfully embeds
   `Mat_n(R)` (and hence `T_{(GA, A)}`): `⋂_{p ≥ 1} m^p = 0`.
5. Non-separated obstruction: over any field `k` of characteristic `0`, there exists a
   local `k`-algebra `(R, m)` for which both the orbit `GL_n(R) · A` and its Zariski
   tangent space contain nonzero flat elements invisible to every jet projection `jet_p`.
-/

namespace OMA.S_mo_180515

universe u

/-- Embed a base matrix `A` and tangent matrix `V` over `R` into `Mat_n(R[ε]/(ε²))`
as `A + ε V`. -/
def dualMatrix {R : Type u} [CommRing R] {n : ℕ}
    (A V : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) (DualNumber R) :=
  Matrix.of fun i j => TrivSqZeroExt.inl (A i j) + TrivSqZeroExt.inr (V i j)

/-- The base (augmentation `ε ↦ 0`) projection `Mat_n(R[ε]/(ε²)) → Mat_n(R)`. -/
def dualFst {R : Type u} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (DualNumber R)) : Matrix (Fin n) (Fin n) R :=
  M.map TrivSqZeroExt.fst

/-- The tangent (`ε`-coefficient) projection `Mat_n(R[ε]/(ε²)) → Mat_n(R)`. -/
def dualSnd {R : Type u} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (DualNumber R)) : Matrix (Fin n) (Fin n) R :=
  M.map TrivSqZeroExt.snd

/-- The `k`-algebra endomorphism `ε ↦ c ε` of `R[ε]/(ε²)` applied entrywise to matrices. -/
def scaleDual {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] {n : ℕ}
    (c : k) (M : Matrix (Fin n) (Fin n) (DualNumber R)) :
    Matrix (Fin n) (Fin n) (DualNumber R) :=
  dualMatrix (dualFst M) (c • dualSnd M)

/-- A subgroup `G_D ≤ GL_n(R[ε]/(ε²))` is functorial on `k`-dual numbers if it is
preserved by every `k`-algebra endomorphism `ε ↦ c ε`. -/
def IsDualFunctorial (k : Type u) {R : Type u} [CommRing k] [CommRing R] [Algebra k R] {n : ℕ}
    (G_D : Subgroup (Matrix (Fin n) (Fin n) (DualNumber R))ˣ) : Prop :=
  ∀ (c : k) (g : (Matrix (Fin n) (Fin n) (DualNumber R))ˣ),
    g ∈ G_D →
      ∃ h ∈ G_D,
        (h : Matrix (Fin n) (Fin n) (DualNumber R)) =
          scaleDual c (g : Matrix (Fin n) (Fin n) (DualNumber R))

/-- The Zariski tangent space `T_1 G ⊆ Mat_n(R)` of `G_D` at the identity matrix `1`. -/
def lieTangentSet {R : Type u} [CommRing R] {n : ℕ}
    (G_D : Subgroup (Matrix (Fin n) (Fin n) (DualNumber R))ˣ) :
    Set (Matrix (Fin n) (Fin n) R) :=
  { X | ∃ g ∈ G_D, (g : Matrix (Fin n) (Fin n) (DualNumber R)) = dualMatrix 1 X }

/-- The Zariski tangent space `T_{(GA, A)} ⊆ Mat_n(R)` of the left orbit `G · A` at `A`,
defined via dual-number points of `G` reducing to `1` modulo `ε`. -/
def orbitTangentSet {R : Type u} [CommRing R] {n : ℕ}
    (G_D : Subgroup (Matrix (Fin n) (Fin n) (DualNumber R))ˣ)
    (A : Matrix (Fin n) (Fin n) R) : Set (Matrix (Fin n) (Fin n) R) :=
  { V | ∃ g ∈ G_D,
        dualFst (g : Matrix (Fin n) (Fin n) (DualNumber R)) = 1 ∧
        (g : Matrix (Fin n) (Fin n) (DualNumber R)) * dualMatrix A 0 = dualMatrix A V }

/-- The `p`-th jet projection `Mat_n(R) → Mat_n(R / m^(p+1))` for a local ring `(R, m)`. -/
def jetMatrix {R : Type u} [CommRing R] [IsLocalRing R] {n : ℕ} (p : ℕ) :
    Matrix (Fin n) (Fin n) R →+*
      Matrix (Fin n) (Fin n) (R ⧸ IsLocalRing.maximalIdeal R ^ (p + 1)) :=
  (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ (p + 1))).mapMatrix

/-- Matrices whose `p`-jet vanishes for every `p : ℕ` (the kernel of the map into the
projective limit `varprojlim_p Mat_n(R / m^(p+1))`). -/
def flatMatrixKernel {R : Type u} [CommRing R] [IsLocalRing R] (n : ℕ) :
    Set (Matrix (Fin n) (Fin n) R) :=
  { V | ∀ p : ℕ, jetMatrix p V = 0 }

/-- Complete algebraic resolution of MathOverflow 180515:
functor-of-points Zariski tangent spaces for matrix orbits over arbitrary local
`k`-algebras, compatibility with jet projections and projective limits, exact
`m`-adic separability criterion, and non-separated flat obstruction. -/
theorem main :
    ∀ (k : Type u) [Field k] [CharZero k],
    (∀ (R : Type u) [CommRing R] [IsLocalRing R] [Algebra k R] (n : ℕ)
        (X Y A : Matrix (Fin n) (Fin n) R),
      dualMatrix 1 X * dualMatrix 1 (-X) = 1 ∧
      dualMatrix 1 (-X) * dualMatrix 1 X = 1 ∧
      dualMatrix 1 X * dualMatrix 1 Y = dualMatrix 1 (X + Y) ∧
      dualMatrix 1 X * dualMatrix A 0 = dualMatrix A (X * A)) ∧
    (∀ (R : Type u) [CommRing R] [IsLocalRing R] [Algebra k R] (n : ℕ)
        (G_D : Subgroup (Matrix (Fin n) (Fin n) (DualNumber R))ˣ)
        (_hG : IsDualFunctorial k G_D) (A : Matrix (Fin n) (Fin n) R),
      ∃ (L T : Submodule k (Matrix (Fin n) (Fin n) R)),
        (L : Set (Matrix (Fin n) (Fin n) R)) = lieTangentSet G_D ∧
        (T : Set (Matrix (Fin n) (Fin n) R)) = orbitTangentSet G_D A ∧
        ∀ V : Matrix (Fin n) (Fin n) R, V ∈ T ↔ ∃ X ∈ L, V = X * A) ∧
    (∀ (R : Type u) [CommRing R] [IsLocalRing R] [Algebra k R] (n : ℕ)
        (G_D : Subgroup (Matrix (Fin n) (Fin n) (DualNumber R))ˣ)
        (A V : Matrix (Fin n) (Fin n) R),
      V ∈ orbitTangentSet G_D A →
        ∀ p : ℕ,
          (∃ X ∈ lieTangentSet G_D, jetMatrix p V = jetMatrix p X * jetMatrix p A) ∧
          (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ (p + 1)))).mapMatrix
            (jetMatrix (p + 1) V) = jetMatrix p V) ∧
    (∀ (R : Type u) [CommRing R] [IsLocalRing R] [Algebra k R] (n : ℕ),
      0 < n →
        (flatMatrixKernel (R := R) n = {0} ↔
          ∀ r : R, (∀ p : ℕ, r ∈ IsLocalRing.maximalIdeal R ^ (p + 1)) → r = 0)) ∧
    (∀ n : ℕ, 0 < n →
      ∃ (R : Type u) (_ : CommRing R) (_ : IsLocalRing R) (_ : Algebra k R)
        (A : Matrix (Fin n) (Fin n) R) (g : (Matrix (Fin n) (Fin n) R)ˣ)
        (V : Matrix (Fin n) (Fin n) R),
        V ∈ orbitTangentSet (⊤ : Subgroup (Matrix (Fin n) (Fin n) (DualNumber R))ˣ) A ∧
        V ≠ 0 ∧
        V ∈ flatMatrixKernel (R := R) n ∧
        (g : Matrix (Fin n) (Fin n) R) * A ≠ A ∧
        ∀ p : ℕ, jetMatrix p ((g : Matrix (Fin n) (Fin n) R) * A) = jetMatrix p A) := by
  sorry

end OMA.S_mo_180515
