import Mathlib

/-!
# Level lowering for weight 1 forms

Source: https://mathoverflow.net/questions/110023, asked by sibilant.
Credit: @evnsnclr

This states the lifting step in part 0. Let f be a weight-one cuspidal
eigenform of level N and character χ, and let p > 5 be a prime not dividing N.
Suppose its residual representation is unramified at a prime q dividing N
and has projective image A₄, S₄, or A₅. Then it has a p-adic lift with the
same image under reduction.

The projective image and the prime range come from the two consecutive
sentences beginning So the projective image and In particular, if p > 5.
The reference to a mod p Galois representation attached to f supplies the
absolute Galois group of ℚ as the source and the algebraic closure of 𝔽ₚ as
the residue coefficients. An open kernel encodes continuity for this
discrete target. The lifting step uses the residual representation as input.

The opening sentences specify f in S₁(N, χ), p not dividing N, and q dividing
N with residual unramifiedness at q. The form on Γ₁(N) satisfies the weight-one
slash relation on Γ₀(N) with character χ. Its q-expansion at infinity records
the eigenvalue equations for T_ℓ and U_ℓ with the eigenvalues supplied
explicitly, allowing any scaling of f. The character is extended by zero on
nonunits.

For the representation attached to f, the determinant at complex conjugation
is −1 and the representation is unramified outside N, including at p. We
use the trace and determinant at arithmetic Frobenius away from pN to specify
the residual attachment, reducing the Hecke eigenvalue and character value
via a single choice of reduction of the algebraic integers. This is the
weight-one attachment of Deligne and Serre, §4.
https://numdam.org/item/10.24033/asens.1277.pdf#page=9

The p-adic lift is written on a stable integral lattice. Its coefficient ring
is a characteristic-zero complete discrete valuation ring with finite residue
field embedded in the algebraic closure of 𝔽ₚ. Reduction identifies the two
images because the kernels agree. The common open kernel gives continuity of
the lift and preserves triviality on each inertia subgroup, as in the
following sentence about unchanged ramification.

Not stated here: The rest of part 0 asks about the argument for existence of
a lower-level eigenform. Part 1 asks for a route avoiding Artin's conjecture,
and part 2 concerns p = 2, 3, and 5. This statement is the lifting step only.

The numerical controls used projective images of orders 12 and 24 at p = 7
and of order 60 at p = 11. In each case the projective generators
had orders 2 and 3, and the product had order 3, 4, or 5, respectively. The
computations compared the products of every pair before and after lifting
modulo p² and p³, and checked entrywise reduction at each stage. The linear
image orders stayed 72, 144, and 600, respectively.
-/

namespace OMA.S_mo_110023

open scoped ModularForm

abbrev AbsoluteGaloisGroup := (AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)

abbrev ResidualCoefficients (p : ℕ) [Fact p.Prime] := AlgebraicClosure (ZMod p)

noncomputable abbrev AlgebraicIntegers := integralClosure ℤ (AlgebraicClosure ℚ)

abbrev WeightOneCuspForm (N : ℕ) :=
  CuspForm (↑(CongruenceSubgroup.Gamma1 N) :
    Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)) 1

def IsWeightOneEigenform {N : ℕ} (χ : DirichletCharacter ℂ N)
    (f : WeightOneCuspForm N) (eigenvalue : ℕ → ℂ) : Prop :=
  let a := fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n
  f ≠ 0 ∧
    (∀ γ : CongruenceSubgroup.Gamma0 N,
      (⇑f ∣[(1 : ℤ)] γ.1) = χ (CongruenceSubgroup.Gamma0Map N γ) • ⇑f) ∧
    ∀ ℓ n : ℕ, ℓ.Prime → 0 < n →
      a (ℓ * n) + (if ℓ ∣ n then χ (ℓ : ZMod N) * a (n / ℓ) else 0) = eigenvalue ℓ * a n

def IsPrimeAbove (ℓ : ℕ) (P : Ideal AlgebraicIntegers) : Prop :=
  P.IsPrime ∧ (ℓ : AlgebraicIntegers) ∈ P

def IsArithmeticFrobenius (ℓ : ℕ) (P : Ideal AlgebraicIntegers)
    (σ : AbsoluteGaloisGroup) : Prop :=
  ∀ x : AlgebraicIntegers, σ • x - x ^ ℓ ∈ P

def IsUnramifiedAt {p : ℕ} [Fact p.Prime]
    (ρ : AbsoluteGaloisGroup →* Matrix.GeneralLinearGroup (Fin 2) (ResidualCoefficients p))
    (ℓ : ℕ) : Prop :=
  ∀ P : Ideal AlgebraicIntegers, IsPrimeAbove ℓ P → P.inertia AbsoluteGaloisGroup ≤ ρ.ker

def IsOdd {p : ℕ} [Fact p.Prime]
    (ρ : AbsoluteGaloisGroup →* Matrix.GeneralLinearGroup (Fin 2) (ResidualCoefficients p)) : Prop :=
  ∃ (e : AlgebraicClosure ℚ →ₐ[ℚ] ℂ) (c : AbsoluteGaloisGroup),
    (∀ x, e (c x) = star (e x)) ∧ (↑(ρ c).det : ResidualCoefficients p) = -1

def IsAttachedToWeightOneEigenform {p N : ℕ} [Fact p.Prime] (χ : DirichletCharacter ℂ N)
    (f : WeightOneCuspForm N)
    (ρ : AbsoluteGaloisGroup →* Matrix.GeneralLinearGroup (Fin 2) (ResidualCoefficients p)) : Prop :=
  (∀ ℓ : ℕ, ℓ.Prime → ¬ ℓ ∣ N → IsUnramifiedAt ρ ℓ) ∧
    ∃ (eigenvalue : ℕ → ℂ) (e : AlgebraicClosure ℚ →ₐ[ℚ] ℂ)
        (red : AlgebraicIntegers →+* ResidualCoefficients p),
      IsWeightOneEigenform χ f eigenvalue ∧
      ∀ ℓ : ℕ, ℓ.Prime → ¬ ℓ ∣ N → ℓ ≠ p →
        ∃ a d : AlgebraicIntegers,
          e a = eigenvalue ℓ ∧ e d = χ (ℓ : ZMod N) ∧
          ∀ (P : Ideal AlgebraicIntegers) (σ : AbsoluteGaloisGroup),
            IsPrimeAbove ℓ P → IsArithmeticFrobenius ℓ P σ →
              Matrix.trace (↑(ρ σ) : Matrix (Fin 2) (Fin 2) (ResidualCoefficients p)) = red a ∧
                (↑(ρ σ).det : ResidualCoefficients p) = red d

def HasExceptionalProjectiveImage {p : ℕ} [Fact p.Prime]
    (ρ : AbsoluteGaloisGroup →* Matrix.GeneralLinearGroup (Fin 2) (ResidualCoefficients p)) : Prop :=
  let image := (Matrix.ProjGenLinGroup.mk.comp ρ).range
  Nonempty (image ≃* alternatingGroup (Fin 4)) ∨
    Nonempty (image ≃* Equiv.Perm (Fin 4)) ∨
    Nonempty (image ≃* alternatingGroup (Fin 5))

theorem main :
    ∀ {p : ℕ} [Fact p.Prime], 5 < p →
      ∀ (N q : ℕ), ¬ p ∣ N → q.Prime → q ∣ N →
      ∀ (χ : DirichletCharacter ℂ N) (f : WeightOneCuspForm N),
      ∀ (ρ : AbsoluteGaloisGroup →* Matrix.GeneralLinearGroup (Fin 2) (ResidualCoefficients p)),
        IsAttachedToWeightOneEigenform χ f ρ → IsOdd ρ → IsUnramifiedAt ρ q →
        IsOpen (ρ.ker : Set AbsoluteGaloisGroup) → HasExceptionalProjectiveImage ρ →
        ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsDiscreteValuationRing R)
          (_ : CharZero R) (_ : IsAdicComplete (IsLocalRing.maximalIdeal R) R)
          (_ : Finite (IsLocalRing.ResidueField R))
          (ι : IsLocalRing.ResidueField R →+* ResidualCoefficients p)
          (lift : AbsoluteGaloisGroup →* Matrix.GeneralLinearGroup (Fin 2) R),
          (Matrix.GeneralLinearGroup.map (ι.comp (IsLocalRing.residue R))).comp lift = ρ ∧
            lift.ker = ρ.ker := by
  sorry

end OMA.S_mo_110023

