import Mathlib

namespace OMA.S_mo_49925

-- Exterior forms on R^6 represented by coefficients on subsets of Fin 6.
abbrev Form6 : Type := Finset (Fin 6) → ℝ

-- A homogeneous k-form on R^6 is supported on subsets of cardinality k.
def isDeg (k : ℕ) (α : Form6) : Prop :=
  ∀ S : Finset (Fin 6), S.card ≠ k → α S = 0

-- Basis exterior form e_S corresponding to an ordered subset S of Fin 6.
def eBasis (S : Finset (Fin 6)) : Form6 :=
  fun T => if T = S then 1 else 0

-- Shuffle sign (-1)^|{(a, b) in A x B | b < a}| for the exterior product on R^6.
def shuffleSign (A B : Finset (Fin 6)) : ℝ :=
  if ((A ×ˢ B).filter fun p => p.2 < p.1).card % 2 = 0 then 1 else -1

-- Exterior (wedge) product on the full exterior algebra Lambda^*(R^6).
def wedge (α β : Form6) : Form6 :=
  fun S => ∑ A ∈ S.powerset, shuffleSign A (S \ A) * α A * β (S \ A)

-- Chevalley-Eilenberg differential on the 6-dimensional 2-step nilpotent Lie algebra
-- with structure equations d(e_4) = e_0 ^ e_1, d(e_5) = e_0 ^ e_2, d(e_i) = 0 (i <= 3).
def dBasis (T : Finset (Fin 6)) : Form6 :=
  (if 4 ∈ T then
      (if (T.filter fun j => j < 4).card % 2 = 0 then (1 : ℝ) else -1) •
        wedge (eBasis {0, 1}) (eBasis (T.erase 4))
    else 0) +
  (if 5 ∈ T then
      (if (T.filter fun j => j < 5).card % 2 = 0 then (1 : ℝ) else -1) •
        wedge (eBasis {0, 2}) (eBasis (T.erase 5))
    else 0)

def dNil (α : Form6) : Form6 :=
  fun S => ∑ T : Finset (Fin 6), α T * dBasis T S

-- Standard symplectic form omega_0 = e_0^e_1 + e_2^e_3 + e_4^e_5 on the 6-torus T^6.
def omegaTorus : Form6 :=
  eBasis {0, 1} + eBasis {2, 3} + eBasis {4, 5}

-- Symplectic form omega = e_0^e_5 + e_1^e_4 + e_2^e_3 on the 6-dimensional nilmanifold N^6.
def omegaNil : Form6 :=
  eBasis {0, 5} + eBasis {1, 4} + eBasis {2, 3}

-- Main theorem characterizing non-degeneracy of the Hodge-Riemann bilinear form
-- HR(a, b) = <b, L(a)> on closed symplectic manifolds:
-- (1) General Poincare duality criterion: on finite-dimensional spaces with a
--     nondegenerate pairing P : H^2 x H^{2n-2} -> R, the Hodge-Riemann form
--     HR(a, b) = P(b, L(a)) has left kernel ker(L), and is nondegenerate iff
--     the Lefschetz operator L : H^2 -> H^{2n-2} is an isomorphism.
--     In particular, for 4-manifolds (n = 2, L = id), HR is always nondegenerate.
-- (2) Positive Hard-Lefschetz benchmark on T^6: omegaTorus^3 != 0 and the
--     Hodge-Riemann form (a, b) |-> (a ^ b ^ omegaTorus)(univ) is nondegenerate
--     on 2-forms.
-- (3) Negative symplectic non-Kahler counterexample on the 6-dimensional nilmanifold
--     N^6: dNil^2 = 0, dNil(omegaNil) = 0, omegaNil^3 != 0, Stokes vanishing
--     (dNil gamma)(univ) = 0, and alpha_0 = e_1 ^ e_2 is a closed non-exact 2-form
--     whose Lefschetz image alpha_0 ^ omegaNil = dNil(-e_2 ^ e_4 ^ e_5) is exact,
--     making alpha_0 a nonzero radical vector of HR on H^2(N^6; R).
theorem main :
    (∀ {H₂ H₂nm₂ : Type} [AddCommGroup H₂] [Module ℝ H₂] [FiniteDimensional ℝ H₂]
      [AddCommGroup H₂nm₂] [Module ℝ H₂nm₂] [FiniteDimensional ℝ H₂nm₂]
      (P : H₂ →ₗ[ℝ] H₂nm₂ →ₗ[ℝ] ℝ),
      (∀ α : H₂, (∀ γ : H₂nm₂, P α γ = 0) → α = 0) →
      (∀ γ : H₂nm₂, (∀ α : H₂, P α γ = 0) → γ = 0) →
      (∀ L : H₂ →ₗ[ℝ] H₂nm₂,
        (∀ α : H₂, (∀ β : H₂, P β (L α) = 0) ↔ L α = 0) ∧
        ((∀ α : H₂, (∀ β : H₂, P β (L α) = 0) → α = 0) ↔ Function.Bijective L)) ∧
      (∀ (P₄ : H₂ →ₗ[ℝ] H₂ →ₗ[ℝ] ℝ),
        (∀ γ : H₂, (∀ β : H₂, P₄ β γ = 0) → γ = 0) →
        ∀ α : H₂, (∀ β : H₂, P₄ β (LinearMap.id (R := ℝ) α) = 0) → α = 0)) ∧
    (wedge (wedge omegaTorus omegaTorus) omegaTorus Finset.univ ≠ 0 ∧
      ∀ α : Form6, isDeg 2 α →
        (∀ β : Form6, isDeg 2 β → wedge (wedge α β) omegaTorus Finset.univ = 0) →
        α = 0) ∧
    ((∀ α : Form6, dNil (dNil α) = 0) ∧
      (∀ γ : Form6, dNil γ Finset.univ = 0) ∧
      dNil omegaNil = 0 ∧
      wedge (wedge omegaNil omegaNil) omegaNil Finset.univ ≠ 0 ∧
      isDeg 2 (eBasis {1, 2}) ∧
      dNil (eBasis {1, 2}) = 0 ∧
      (∀ γ : Form6, dNil γ ≠ eBasis {1, 2}) ∧
      wedge (eBasis {1, 2}) omegaNil = dNil (-eBasis {2, 4, 5}) ∧
      (∀ β : Form6, isDeg 2 β → dNil β = 0 →
        wedge (wedge (eBasis {1, 2}) β) omegaNil Finset.univ = 0)) := by
  sorry

end OMA.S_mo_49925
