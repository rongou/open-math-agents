import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Effective Upper Bound on the Greatest Prime of Bad Reduction for a Plane Curve (MO 19982)

Source: https://mathoverflow.net/questions/19982
Title: Upper bound on greatest prime of bad reduction for a plane curve

Let C : F(X, Y, Z) = 0 be a projective plane curve defined by a homogeneous integer polynomial
F ∈ ℤ[X, Y, Z] of degree d with coefficient ℓ₁-norm ‖F‖₁ = ∑_m |F_m|. When C is smooth over ℚ̄,
Hilbert's Nullstellensatz (and Macaulay's theorem at degree D = 3d - 5 for d ≥ 2) yields a degree
D ≥ d - 1 such that every homogeneous polynomial of degree D in ℚ[X, Y, Z] lies in the Jacobian
ideal (∂F/∂X, ∂F/∂Y, ∂F/∂Z).

1. **Effective Macaulay minor bound on all primes of bad reduction**: There exists a nonzero
   integer Macaulay minor Δ ≠ 0 with |Δ| ≤ (d · ‖F‖₁)^C(D + 2, 2) such that every prime p for
   which F mod p has a singular projective point x ∈ K³ \ {0} over some field K of characteristic p
   satisfies p ∣ Δ and therefore p ≤ (d · ‖F‖₁)^C(D + 2, 2).
2. **Leibniz and column ℓ₁-norm bound**: For any nonsingular integer matrix M ∈ M_n(ℤ) (such as a
   Sylvester or Macaulay resultant matrix) and any prime p ∣ det(M),
     p ≤ |det(M)| ≤ ∑_{σ ∈ S_n} ∏_i |M_{σ(i), i}| ≤ ∏_i ∑_j |M_{j, i}|.
-/

namespace OMA.S_mo_19982

theorem main :
    (∀ (d D : ℕ) (F : MvPolynomial (Fin 3) ℤ),
      (∀ m ∈ F.support, m 0 + m 1 + m 2 = d) →
      d - 1 ≤ D →
      (∀ g : MvPolynomial (Fin 3) ℚ,
        (∀ m ∈ g.support, m 0 + m 1 + m 2 = D) →
        ∃ A B C : MvPolynomial (Fin 3) ℚ,
          g = A * (MvPolynomial.pderiv 0 F).map (Int.castRingHom ℚ) +
              B * (MvPolynomial.pderiv 1 F).map (Int.castRingHom ℚ) +
              C * (MvPolynomial.pderiv 2 F).map (Int.castRingHom ℚ)) →
      ∃ Δ : ℤ,
        Δ ≠ 0 ∧
        Δ.natAbs ≤ (d * ∑ m ∈ F.support, (F.coeff m).natAbs) ^ ((D + 2).choose 2) ∧
        ∀ (p : ℕ), p.Prime →
          ∀ (K : Type) [Field K] [CharP K p] (x : Fin 3 → K),
            x ≠ 0 →
            (∀ v : Fin 3, MvPolynomial.eval x ((MvPolynomial.pderiv v F).map (Int.castRingHom K)) = 0) →
            (p : ℤ) ∣ Δ ∧
              p ≤ (d * ∑ m ∈ F.support, (F.coeff m).natAbs) ^ ((D + 2).choose 2)) ∧
    (∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ) (p : ℕ),
      M.det ≠ 0 →
      (p : ℤ) ∣ M.det →
      p ≤ M.det.natAbs ∧
      M.det.natAbs ≤ ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, (M (σ i) i).natAbs ∧
      (∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, (M (σ i) i).natAbs) ≤
        ∏ i : Fin n, ∑ j : Fin n, (M j i).natAbs) := by
  sorry

end OMA.S_mo_19982
