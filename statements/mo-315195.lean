import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Generalization of Bieberbach's Second Theorem (MO 315195)

Let `F_0 = R^k / Gamma_0` and `F_1 = R^m / Gamma_1` be compact flat manifolds
realized as quotients of `R^k` and `R^m` by normalized torsion-free Bieberbach
groups `Gamma_0` and `Gamma_1` whose translation lattices are the standard
integer lattices `Z^k` and `Z^m`. Given a surjective group homomorphism
`f : Gamma_0 -> Gamma_1`, the MathOverflow question asks whether the linear
map `T : R^k -> R^m` induced by `f` on the standard lattices descends through
the torus covering maps `R^k -> T^k -> F_0` and `R^m -> T^m -> F_1` to a map
`T_hat : F_0 -> F_1`, and whether there is a generalization of Bieberbach's
second theorem when `m < k`.

We formalize the complete answer:
1. Generalized Bieberbach second theorem (for all `k, m` and surjective `f`):
   `f` automatically preserves the standard lattices via a unique integer
   matrix `C`, whose real linear map `T` intertwines the holonomy actions and
   is surjective (forcing `k >= m`); moreover, there exists a translation shift
   `d in R^m` such that the affine map `S(x) = T(x) + d` is `f`-equivariant,
   surjective, and descends to surjective maps `S_tilde : T^k -> T^m` and
   `S_hat : F_0 -> F_1` making the entire covering diagram commute.
2. Exact characterization of `k = m` and recovery of Bieberbach's second
   theorem: for any surjective `f : Gamma_0 -> Gamma_1`, `k = m` holds if and
   only if `f` is bijective, and when `k = m` the affine lift is an invertible
   element `S` of `Aff(R^k)` conjugating `Gamma_0` to `Gamma_1` via `f`.
3. Counterexample for the unshifted purely linear map `T`: even for `k = m = 2`
   (two Klein bottle Bieberbach groups sharing the standard lattice `Z^2`) and
   a bijective homomorphism `f` acting as the identity on `Z^2` (so `T = id`),
   no map `T_hat : F_0 -> F_1` makes the diagram commute with `id : T^2 -> T^2`.
-/

namespace OMA.S_mo_315195

/-- Elements of the real affine group `Aff(R^n) = GL_n(R) x R^n`. -/
abbrev AffElem (n : ℕ) : Type :=
  Matrix.GeneralLinearGroup (Fin n) ℝ × (Fin n → ℝ)

/-- Identity affine transformation on `R^n`. -/
def affOne (n : ℕ) : AffElem n :=
  (1, 0)

/-- Composition of affine transformations `(A, a) * (B, b) = (A B, a + A b)`. -/
def affMul {n : ℕ} (g h : AffElem n) : AffElem n :=
  (g.1 * h.1, g.2 + g.1.val.mulVec h.2)

/-- Inverse of an affine transformation `(A, a)^{-1} = (A^{-1}, - A^{-1} a)`. -/
def affInv {n : ℕ} (g : AffElem n) : AffElem n :=
  (g.1⁻¹, -(g.1⁻¹.val.mulVec g.2))

/-- Standard affine action `(A, a) . x = A x + a` on `R^n`. -/
def affAct {n : ℕ} (g : AffElem n) (x : Fin n → ℝ) : Fin n → ℝ :=
  g.1.val.mulVec x + g.2

/-- Pure translation by an integer lattice vector `v in Z^n`. -/
def intTrans {n : ℕ} (v : Fin n → ℤ) : AffElem n :=
  (1, fun i => (v i : ℝ))

/-- A normalized torsion-free Bieberbach group in `Aff(R^n)` whose translation
subgroup is the standard integer lattice `Z^n`, with finite holonomy group and
free action on `R^n`. -/
structure BieberbachGroup (n : ℕ) where
  carrier : Set (AffElem n)
  one_mem : affOne n ∈ carrier
  mul_mem : ∀ {g h}, g ∈ carrier → h ∈ carrier → affMul g h ∈ carrier
  inv_mem : ∀ {g}, g ∈ carrier → affInv g ∈ carrier
  contains_lattice : ∀ v : Fin n → ℤ, intTrans v ∈ carrier
  lattice_exact : ∀ g ∈ carrier, g.1 = 1 → ∃ v : Fin n → ℤ, g = intTrans v
  holonomy_finite : Finite (Set.range (fun g : carrier => g.1.1))
  free_action : ∀ g ∈ carrier, ∀ x : Fin n → ℝ, affAct g x = x → g = affOne n

/-- Group homomorphism predicate between normalized Bieberbach groups. -/
def IsGroupHom {k m : ℕ} (Γ₀ : BieberbachGroup k) (Γ₁ : BieberbachGroup m)
    (f : Γ₀.carrier → Γ₁.carrier) : Prop :=
  ∀ a b : Γ₀.carrier,
    (f ⟨affMul a.1 b.1, Γ₀.mul_mem a.2 b.2⟩).1 = affMul (f a).1 (f b).1

/-- Orbit relation of the standard integer lattice `Z^n` on `R^n`. -/
def TorusRel (n : ℕ) (x y : Fin n → ℝ) : Prop :=
  ∃ v : Fin n → ℤ, affAct (intTrans v) x = y

/-- Standard `n`-torus `T^n = R^n / Z^n`. -/
def Torus (n : ℕ) : Type :=
  Quot (TorusRel n)

/-- Universal covering projection `phi_0 : R^n -> T^n`. -/
def torusProj (n : ℕ) : (Fin n → ℝ) → Torus n :=
  Quot.mk (TorusRel n)

/-- Orbit relation of a Bieberbach group `Gamma` on `R^n`. -/
def FlatRel {n : ℕ} (Γ : BieberbachGroup n) (x y : Fin n → ℝ) : Prop :=
  ∃ g ∈ Γ.carrier, affAct g x = y

/-- Compact flat manifold `F = R^n / Gamma`. -/
def FlatManifold {n : ℕ} (Γ : BieberbachGroup n) : Type :=
  Quot (FlatRel Γ)

/-- Universal covering projection `R^n -> F`. -/
def flatProj {n : ℕ} (Γ : BieberbachGroup n) : (Fin n → ℝ) → FlatManifold Γ :=
  Quot.mk (FlatRel Γ)

/-- Finite torus covering projection `phi_1 : T^n -> F`. -/
def coverProj {n : ℕ} (Γ : BieberbachGroup n) : Torus n → FlatManifold Γ :=
  Quot.lift (flatProj Γ)
    (fun _ _ ⟨v, hv⟩ => Quot.sound ⟨intTrans v, Γ.contains_lattice v, hv⟩)

/-- Real linear map `R^k -> R^m` defined by an integer matrix `C`. -/
def linMapOfIntMat {k m : ℕ} (C : Matrix (Fin m) (Fin k) ℤ) (x : Fin k → ℝ) : Fin m → ℝ :=
  (C.map (Int.cast : ℤ → ℝ)).mulVec x

/-- Complete resolution of MO 315195:
(1) Generalized Bieberbach second theorem for all surjective homomorphisms
    `f : Gamma_0 -> Gamma_1`: `f` preserves the integer lattices via a unique
    integer matrix `C` whose real linear map `T` intertwines holonomy and is
    surjective (forcing `k >= m`), and there exists a translation shift
    `d in R^m` such that `S(x) = T(x) + d` is `f`-equivariant, surjective, and
    descends to surjective maps `S_tilde : T^k -> T^m` and `S_hat : F_0 -> F_1`
    making the covering diagram commute.
(2) Dimension equality characterization and Bieberbach's second theorem:
    `k = m <-> Function.Bijective f`, and when `k = m`, `f` is realized by
    conjugation with an invertible affine map `S in Aff(R^k)`.
(3) Counterexample for the unshifted linear map `T`: even for `k = m = 2` with
    `f` bijective and acting as the identity on `Z^2` (so `T = id`), the
    unshifted map `id : T^2 -> T^2` need not descend to `F_0 -> F_1`. -/
theorem main :
    (∀ (k m : ℕ) (Γ₀ : BieberbachGroup k) (Γ₁ : BieberbachGroup m)
      (f : Γ₀.carrier → Γ₁.carrier),
      IsGroupHom Γ₀ Γ₁ f → Function.Surjective f →
      ∃ C : Matrix (Fin m) (Fin k) ℤ,
        (∀ v : Fin k → ℤ,
          (f ⟨intTrans v, Γ₀.contains_lattice v⟩).1 = intTrans (C.mulVec v)) ∧
        (∀ C' : Matrix (Fin m) (Fin k) ℤ,
          (∀ v : Fin k → ℤ,
            (f ⟨intTrans v, Γ₀.contains_lattice v⟩).1 = intTrans (C'.mulVec v)) →
          C' = C) ∧
        (∀ (g : Γ₀.carrier) (x : Fin k → ℝ),
          linMapOfIntMat C (g.1.1.val.mulVec x) =
            (f g).1.1.val.mulVec (linMapOfIntMat C x)) ∧
        Function.Surjective (linMapOfIntMat C) ∧
        m ≤ k ∧
        ∃ (d : Fin m → ℝ) (Stilde : Torus k → Torus m)
          (Shat : FlatManifold Γ₀ → FlatManifold Γ₁),
          (∀ (g : Γ₀.carrier) (x : Fin k → ℝ),
            linMapOfIntMat C (affAct g.1 x) + d =
              affAct (f g).1 (linMapOfIntMat C x + d)) ∧
          Function.Surjective (fun x : Fin k → ℝ => linMapOfIntMat C x + d) ∧
          Function.Surjective Stilde ∧
          Function.Surjective Shat ∧
          (∀ x : Fin k → ℝ,
            Stilde (torusProj k x) = torusProj m (linMapOfIntMat C x + d)) ∧
          (∀ t : Torus k,
            Shat (coverProj Γ₀ t) = coverProj Γ₁ (Stilde t))) ∧
    (∀ (k m : ℕ) (Γ₀ : BieberbachGroup k) (Γ₁ : BieberbachGroup m)
      (f : Γ₀.carrier → Γ₁.carrier),
      IsGroupHom Γ₀ Γ₁ f → Function.Surjective f →
      (k = m ↔ Function.Bijective f)) ∧
    (∀ (k : ℕ) (Γ₀ Γ₁ : BieberbachGroup k) (f : Γ₀.carrier → Γ₁.carrier),
      IsGroupHom Γ₀ Γ₁ f → Function.Surjective f →
      ∃ S : AffElem k, ∀ g : Γ₀.carrier,
        (f g).1 = affMul (affMul S g.1) (affInv S)) ∧
    (∃ (Γ₀ Γ₁ : BieberbachGroup 2) (f : Γ₀.carrier → Γ₁.carrier),
      IsGroupHom Γ₀ Γ₁ f ∧ Function.Bijective f ∧
      (∀ v : Fin 2 → ℤ,
        (f ⟨intTrans v, Γ₀.contains_lattice v⟩).1 = intTrans v) ∧
      ¬ ∃ That : FlatManifold Γ₀ → FlatManifold Γ₁,
          ∀ t : Torus 2, That (coverProj Γ₀ t) = coverProj Γ₁ t) := by
  sorry

end OMA.S_mo_315195
