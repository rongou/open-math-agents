import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Data.Complex.Basic

namespace OMA.S_mo_481569

/-!
# Algebraicity of Hecke Eigenvalues for Genus-2 Siegel Eigenforms (MO 481569)

Formalization of why eigenvalues of Hecke operators for genus-2 Siegel
eigenforms on Sp_4(Z) are algebraic (and algebraic integers for integral
Hecke operators), even without a genus-1-style proportionality between
Fourier coefficients and Hecke eigenvalues:

1. Explicit genus-2 Siegel Fourier expansions supported on half-integral
   positive semidefinite 2x2 symmetric matrices and Andrianov's explicit
   genus-2 Hecke operator T_k(p): preserves half-integral support, is
   R-linear, commutes with every ring homomorphism (hence preserves rational
   and integer Fourier coefficients for k >= 3), and exhibits the explicit
   genus-2 coefficient mixing at T_0 = I_2 for p = 2.
2. Rational structure & algebraicity: for any finite-dimensional C-subspace V
   of genus-2 Siegel Fourier expansions with a Q-rational basis of dimension d,
   every C-linear operator T preserving V and rational Fourier expansions
   (in particular T_k(p) for k >= 3) has a unique rational matrix A in M_d(Q),
   and every eigenvalue lambda of a nonzero eigenform F in V is algebraic over Q
   of degree <= d (root of the monic degree-d characteristic polynomial of A).
3. Integral basis & algebraic integrality: if V has an integral basis of
   dimension d preserved as a Z-lattice by T, every eigenvalue is an algebraic
   integer of degree <= d (root of a monic polynomial in Z[X] of degree d).
4. Self-adjointness & simultaneous eigenforms: for a family of self-adjoint
   rational-preserving (or integral-preserving) Hecke operators with respect
   to a positive-definite Hermitian inner product (such as the Petersson inner
   product), every eigenvalue of a simultaneous nonzero eigenform is a real
   algebraic number (resp. real algebraic integer) of degree <= d.
-/

/-- Support predicate for half-integral positive semidefinite 2x2 symmetric
    matrices T = ((a, b/2), (b/2, c)) represented by triples (a, b, c) in Z^3. -/
def IsHalfIntSym2 (T : ℤ × ℤ × ℤ) : Prop :=
  0 ≤ T.1 ∧ 0 ≤ T.2.2 ∧ T.2.1 * T.2.1 ≤ 4 * T.1 * T.2.2

/-- Formal genus-2 Siegel Fourier expansion with coefficients in a ring R. -/
abbrev SiegelQExp (R : Type) : Type := ℤ × ℤ × ℤ → R

/-- Support condition: coefficients vanish outside half-integral positive
    semidefinite matrices. -/
def SupportedOnHalfInt {R : Type} [Zero R] (f : SiegelQExp R) : Prop :=
  ∀ T, ¬ IsHalfIntSym2 T → f T = 0

/-- Andrianov's explicit genus-2 Hecke operator T_k(p) on formal Siegel Fourier
    expansions of weight k >= 3 for an integer p >= 2 (e.g. a prime p). -/
def siegelHeckeP {R : Type} [CommRing R] (k p : ℕ) (f : SiegelQExp R) : SiegelQExp R :=
  fun T =>
    let a := T.1
    let b := T.2.1
    let c := T.2.2
    let pz : ℤ := (p : ℤ)
    let termScale : R := f (pz * a, pz * b, pz * c)
    let termInf : R := if pz ∣ c then f (pz * a, b, c / pz) else 0
    let termJ : R :=
      ∑ j : Fin p,
        let jz : ℤ := (j.val : ℤ)
        if pz ∣ (a + b * jz + c * jz * jz) then
          f ((a + b * jz + c * jz * jz) / pz, b + 2 * c * jz, pz * c)
        else 0
    let termDiv : R :=
      if pz ∣ a ∧ pz ∣ b ∧ pz ∣ c then f (a / pz, b / pz, c / pz) else 0
    termScale + (p : R) ^ (k - 2) * (termInf + termJ) + (p : R) ^ (2 * k - 3) * termDiv

/-- Embedding of a Siegel Fourier expansion along a ring homomorphism. -/
def mapQExp {R S : Type} [Semiring R] [Semiring S] (φ : R →+* S) (f : SiegelQExp R) : SiegelQExp S :=
  fun T => φ (f T)

/-- Complex linear combination of a finite family of Siegel Fourier expansions. -/
def linCombC {d : ℕ} (basis : Fin d → SiegelQExp ℂ) (c : Fin d → ℂ) : SiegelQExp ℂ :=
  fun T => ∑ i : Fin d, c i * basis i T

/-- A finite-dimensional C-subspace V of Siegel Fourier expansions spanned by a
    C-linearly independent basis of rational Fourier expansions. -/
def HasRatBasis (d : ℕ) (basis : Fin d → SiegelQExp ℚ) (V : SiegelQExp ℂ → Prop) : Prop :=
  (∀ f, V f ↔ ∃ c : Fin d → ℂ, f = linCombC (fun i => mapQExp (Rat.castHom ℂ) (basis i)) c) ∧
  (∀ c : Fin d → ℂ, linCombC (fun i => mapQExp (Rat.castHom ℂ) (basis i)) c = 0 → ∀ i, c i = 0)

/-- A finite-dimensional C-subspace V of Siegel Fourier expansions spanned by a
    C-linearly independent basis of integer Fourier expansions. -/
def HasIntBasis (d : ℕ) (basis : Fin d → SiegelQExp ℤ) (V : SiegelQExp ℂ → Prop) : Prop :=
  (∀ f, V f ↔ ∃ c : Fin d → ℂ, f = linCombC (fun i => mapQExp (Int.castRingHom ℂ) (basis i)) c) ∧
  (∀ c : Fin d → ℂ, linCombC (fun i => mapQExp (Int.castRingHom ℂ) (basis i)) c = 0 → ∀ i, c i = 0)

/-- A Siegel Fourier expansion over C has rational coefficients. -/
def HasRatCoeffs (f : SiegelQExp ℂ) : Prop :=
  ∃ g : SiegelQExp ℚ, f = mapQExp (Rat.castHom ℂ) g

/-- C-linearity of an operator on Siegel Fourier expansions. -/
def IsCLinearOp (T : SiegelQExp ℂ → SiegelQExp ℂ) : Prop :=
  (∀ f g, T (f + g) = T f + T g) ∧ (∀ (α : ℂ) f, T (α • f) = α • T f)

/-- A positive-definite Hermitian inner product on a subspace V of Siegel Fourier expansions. -/
structure HermitianInnerProd (V : SiegelQExp ℂ → Prop) where
  ip : SiegelQExp ℂ → SiegelQExp ℂ → ℂ
  map_smul_left : ∀ (α : ℂ) f g, V f → V g → ip (α • f) g = α * ip f g
  conj_symm : ∀ f g, V f → V g → ip g f = starRingEnd ℂ (ip f g)
  pos_def : ∀ f, V f → f ≠ 0 → ip f f ≠ 0

/-- Main theorem: eigenvalues of Hecke operators for genus-2 Siegel eigenforms
    are algebraic (and algebraic integers when preserving an integral lattice),
    and real algebraic when self-adjoint. -/
theorem main :
    -- Part 1: Explicit properties of Andrianov's genus-2 Hecke operator T_k(p)
    (∀ (k p : ℕ), 2 ≤ p →
      -- 1a. Preserves support on half-integral positive semidefinite matrices
      (∀ (R : Type) [CommRing R] (f : SiegelQExp R),
        SupportedOnHalfInt f → SupportedOnHalfInt (siegelHeckeP k p f)) ∧
      -- 1b. Commutes with every ring homomorphism (preserving Q- and Z-coefficients)
      (∀ (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S) (f : SiegelQExp R),
        siegelHeckeP k p (mapQExp φ f) = mapQExp φ (siegelHeckeP k p f)) ∧
      -- 1c. C-linearity of T_k(p)
      IsCLinearOp (siegelHeckeP (R := ℂ) k p)) ∧
    -- 1d. Explicit genus-2 mixing at T_0 = I_2 for p = 2 (contrast with genus 1)
    (∀ (k : ℕ) (f : SiegelQExp ℂ),
      siegelHeckeP k 2 f (1, 0, 1) = f (2, 0, 2) + (2 : ℂ) ^ (k - 2) * f (1, 2, 2)) ∧
    -- Part 2: Rational basis & algebraicity of eigenvalues (general & for T_k(p))
    (∀ (d : ℕ) (basis : Fin d → SiegelQExp ℚ) (V : SiegelQExp ℂ → Prop),
      HasRatBasis d basis V →
      (∀ (T : SiegelQExp ℂ → SiegelQExp ℂ),
        IsCLinearOp T →
        (∀ f, V f → V (T f)) →
        (∀ f, V f → HasRatCoeffs f → HasRatCoeffs (T f)) →
        (∃ A : Matrix (Fin d) (Fin d) ℚ,
          (∀ i, T (mapQExp (Rat.castHom ℂ) (basis i)) =
            linCombC (fun j => mapQExp (Rat.castHom ℂ) (basis j)) (fun j => (A j i : ℂ))) ∧
          (∀ (F : SiegelQExp ℂ) (lam : ℂ),
            V F → F ≠ 0 → T F = lam • F →
            A.charpoly.Monic ∧ A.charpoly.natDegree = d ∧
            Polynomial.eval₂ (Rat.castHom ℂ) lam A.charpoly = 0))) ∧
      (∀ (k p : ℕ), 2 ≤ p →
        (∀ f, V f → V (siegelHeckeP k p f)) →
        ∀ (F : SiegelQExp ℂ) (lam : ℂ),
          V F → F ≠ 0 → siegelHeckeP k p F = lam • F →
          ∃ P : Polynomial ℚ, P.Monic ∧ P.natDegree = d ∧
            Polynomial.eval₂ (Rat.castHom ℂ) lam P = 0)) ∧
    -- Part 3: Integral basis & algebraic integrality of eigenvalues
    (∀ (d : ℕ) (basis : Fin d → SiegelQExp ℤ) (V : SiegelQExp ℂ → Prop),
      HasIntBasis d basis V →
      ∀ (T : SiegelQExp ℂ → SiegelQExp ℂ),
        IsCLinearOp T →
        (∀ i, ∃ c : Fin d → ℤ,
          T (mapQExp (Int.castRingHom ℂ) (basis i)) =
            linCombC (fun j => mapQExp (Int.castRingHom ℂ) (basis j)) (fun j => (c j : ℂ))) →
        ∀ (F : SiegelQExp ℂ) (lam : ℂ),
          V F → F ≠ 0 → T F = lam • F →
          ∃ P : Polynomial ℤ, P.Monic ∧ P.natDegree = d ∧
            Polynomial.eval₂ (Int.castRingHom ℂ) lam P = 0) ∧
    -- Part 4: Self-adjoint simultaneous eigenforms have real algebraic eigenvalues
    (∀ (d : ℕ) (basis : Fin d → SiegelQExp ℚ) (V : SiegelQExp ℂ → Prop)
      (H : HermitianInnerProd V) (Ts : ℕ → SiegelQExp ℂ → SiegelQExp ℂ)
      (F : SiegelQExp ℂ) (lams : ℕ → ℂ),
      HasRatBasis d basis V →
      V F → F ≠ 0 →
      (∀ n, IsCLinearOp (Ts n)) →
      (∀ n f, V f → V (Ts n f)) →
      (∀ n f, V f → HasRatCoeffs f → HasRatCoeffs (Ts n f)) →
      (∀ n f g, V f → V g → H.ip (Ts n f) g = H.ip f (Ts n g)) →
      (∀ n, Ts n F = lams n • F) →
      ∀ n, (lams n).im = 0 ∧
        ∃ P : Polynomial ℚ, P.Monic ∧ P.natDegree = d ∧
          Polynomial.eval₂ (Rat.castHom ℂ) (lams n) P = 0) := by
  sorry

end OMA.S_mo_481569
