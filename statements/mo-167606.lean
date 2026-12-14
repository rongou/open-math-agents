import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# MathOverflow 167606: Simple Sheaves Need Not Be Smooth Points of the Quot Scheme

Let `k` be any field and `X = P^4_k = Proj k[x_0, x_1, x_2, x_3, w]`. Consider the
reduced connected curve `C = V(I_C) ⊂ P^4_k` consisting of the four coordinate lines
through `(0 : 0 : 0 : 0 : 1)`, defined by the homogeneous ideal
`I_C = (x_0 x_1, x_0 x_2, x_0 x_3, x_1 x_2, x_1 x_3, x_2 x_3)`,
with homogeneous coordinate ring `R_C = k[x_0, x_1, x_2, x_3, w] / I_C` and structure
sheaf `O_C = R_C~` viewed as a quotient `O_{P^4_k} ↠ O_C` in `Quot(O_{P^4_k}, 4m + 1)`.

We prove over every field `k` that:
1. `I_C` is radical and `R_C` has exact Hilbert function `dim_k (R_C)_m = 4m + 1` for all `m`.
2. `O_C` is a simple coherent sheaf: the two affine opens `D_+(w)` and
   `D_+(x_0 + x_1 + x_2 + x_3)` cover `C = Proj R_C`, and every compatible Cech global
   section `(z_1, z_2) ∈ O_C(D_+(w)) × O_C(D_+(u))` is a constant in `k`, so
   `End_{O_C}(O_C) ≅ H^0(C, O_C) ≅ k`.
3. The Zariski tangent space `Hom_S(I_C, R_C)_0` to `Quot(O_{P^4_k}, 4m + 1)` at `[O_C]`
   has exact dimension `24`.
4. There is an explicit first-order deformation `J_1 ⊂ S ⊗_k k[ε]/(ε^2)` reducing to `I_C`
   modulo `ε` such that `(S ⊗_k k[ε]/(ε^2)) / J_1` is flat over `k[ε]/(ε^2)`.
5. `J_1` admits NO flat second-order lift `J_2 ⊂ S ⊗_k k[ε]/(ε^3)` over `k[ε]/(ε^3)`.
   Hence the infinitesimal lifting criterion for smoothness fails at `[O_C]`, showing that
   a simple coherent sheaf on a smooth projective variety need not be a smooth point of
   the Quot scheme.
-/

namespace OMA.S_mo_167606

/-- Homogeneous defining ideal `I_C = (x_i x_j : 0 ≤ i < j ≤ 3)` of the union of the four
coordinate lines through `(0 : 0 : 0 : 0 : 1)` in `P^4_k`. -/
noncomputable def fourLinesIdeal (k : Type*) [Field k] : Ideal (MvPolynomial (Fin 5) k) :=
  Ideal.span
    { MvPolynomial.X (0 : Fin 5) * MvPolynomial.X 1,
      MvPolynomial.X 0 * MvPolynomial.X 2,
      MvPolynomial.X 0 * MvPolynomial.X 3,
      MvPolynomial.X 1 * MvPolynomial.X 2,
      MvPolynomial.X 1 * MvPolynomial.X 3,
      MvPolynomial.X 2 * MvPolynomial.X 3 }

/-- Homogeneous coordinate ring `R_C = k[x_0, x_1, x_2, x_3, w] / I_C` of the four lines. -/
abbrev FourLinesRing (k : Type*) [Field k] : Type _ :=
  MvPolynomial (Fin 5) k ⧸ fourLinesIdeal k

/-- Degree-`m` homogeneous component `(R_C)_m` as a `k`-submodule of `R_C`. -/
noncomputable def gradedPart (k : Type*) [Field k] (m : ℕ) : Submodule k (FourLinesRing k) :=
  Submodule.map (Ideal.Quotient.mkₐ k (fourLinesIdeal k)).toLinearMap
    (MvPolynomial.homogeneousSubmodule (Fin 5) k m)

/-- Class of `w = X_4` in `R_C`. -/
noncomputable def wBar (k : Type*) [Field k] : FourLinesRing k :=
  Ideal.Quotient.mk (fourLinesIdeal k) (MvPolynomial.X 4)

/-- Class of `u = x_0 + x_1 + x_2 + x_3` in `R_C`. -/
noncomputable def uBar (k : Type*) [Field k] : FourLinesRing k :=
  Ideal.Quotient.mk (fourLinesIdeal k)
    (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 + MvPolynomial.X 3)

/-- Degree-`0` homogeneous localization `((R_C)_f)_0 ⊂ (R_C)_f` for a degree-`1` element `f`. -/
def degZeroLoc (k : Type*) [Field k] (f : FourLinesRing k) : Set (Localization.Away f) :=
  { z | ∃ (n : ℕ) (x : FourLinesRing k),
      x ∈ gradedPart k n ∧ z = Localization.mk x (⟨f ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers f) }

/-- Restriction map `O_C(D_+(w)) → O_C(D_+(w u))` on localizations. -/
noncomputable def resW (k : Type*) [Field k] :
    Localization.Away (wBar k) →+* Localization.Away (wBar k * uBar k) :=
  IsLocalization.Away.lift (wBar k)
    (g := algebraMap (FourLinesRing k) (Localization.Away (wBar k * uBar k)))
    (isUnit_of_mul_isUnit_left (by
      rw [← map_mul]
      exact IsLocalization.Away.algebraMap_isUnit (wBar k * uBar k)))

/-- Restriction map `O_C(D_+(u)) → O_C(D_+(w u))` on localizations. -/
noncomputable def resU (k : Type*) [Field k] :
    Localization.Away (uBar k) →+* Localization.Away (wBar k * uBar k) :=
  IsLocalization.Away.lift (uBar k)
    (g := algebraMap (FourLinesRing k) (Localization.Away (wBar k * uBar k)))
    (isUnit_of_mul_isUnit_right (by
      rw [← map_mul]
      exact IsLocalization.Away.algebraMap_isUnit (wBar k * uBar k)))

/-- Zariski tangent space `Hom_S(I_C, R_C)_0` to `Quot(O_{P^4_k}, 4m + 1)` at `[O_C]`. -/
noncomputable def QuotTangentSpace (k : Type*) [Field k] :
    Submodule k (fourLinesIdeal k →ₗ[MvPolynomial (Fin 5) k] FourLinesRing k) where
  carrier := { φ | ∀ (m : ℕ) (p : fourLinesIdeal k),
    p.1 ∈ MvPolynomial.homogeneousSubmodule (Fin 5) k m → φ p ∈ gradedPart k m }
  zero_mem' m _ _ := by simp
  add_mem' hφ hψ m p hp := Submodule.add_mem _ (hφ m p hp) (hψ m p hp)
  smul_mem' c φ hφ m p hp := Submodule.smul_mem _ c (hφ m p hp)

/-- Ring of dual numbers `A_2 = k[ε]/(ε^2)`. -/
abbrev DualNumbers (k : Type*) [Field k] : Type _ :=
  AdjoinRoot ((Polynomial.X : Polynomial k) ^ 2)

/-- Second-order Artin ring `A_3 = k[ε]/(ε^3)`. -/
abbrev SecondOrderRing (k : Type*) [Field k] : Type _ :=
  AdjoinRoot ((Polynomial.X : Polynomial k) ^ 3)

/-- Canonical reduction `A_2 → k` sending `ε ↦ 0`. -/
noncomputable def dualToBase (k : Type*) [Field k] : DualNumbers k →+* k :=
  AdjoinRoot.lift (RingHom.id k) 0 (by simp)

/-- Canonical reduction `A_3 → A_2` modulo `ε^2`. -/
noncomputable def secondToDual (k : Type*) [Field k] : SecondOrderRing k →+* DualNumbers k :=
  AdjoinRoot.lift (AdjoinRoot.of ((Polynomial.X : Polynomial k) ^ 2))
    (AdjoinRoot.root ((Polynomial.X : Polynomial k) ^ 2)) (by
      have h2 := AdjoinRoot.eval₂_root ((Polynomial.X : Polynomial k) ^ 2)
      rw [Polynomial.eval₂_X_pow] at h2
      rw [Polynomial.eval₂_X_pow, pow_succ, h2, zero_mul])

/-- Reduction `k[x_0, x_1, x_2, x_3, w] ⊗_k A_2 → k[x_0, x_1, x_2, x_3, w]` modulo `ε`. -/
noncomputable def pi21 (k : Type*) [Field k] :
    MvPolynomial (Fin 5) (DualNumbers k) →+* MvPolynomial (Fin 5) k :=
  MvPolynomial.map (dualToBase k)

/-- Reduction `k[x_0, x_1, x_2, x_3, w] ⊗_k A_3 → k[x_0, x_1, x_2, x_3, w] ⊗_k A_2` modulo `ε^2`. -/
noncomputable def pi32 (k : Type*) [Field k] :
    MvPolynomial (Fin 5) (SecondOrderRing k) →+* MvPolynomial (Fin 5) (DualNumbers k) :=
  MvPolynomial.map (secondToDual k)

/-- Explicit obstructed first-order deformation `J_1 ⊂ S ⊗_k A_2` of `I_C`:
`x_0 x_1 + ε x_0 w`, `x_0 x_2 + ε x_2 w`, `x_1 x_2 + ε x_1 w`, `x_0 x_3`, `x_1 x_3`, `x_2 x_3`. -/
noncomputable def obstructedFirstOrderIdeal (k : Type*) [Field k] :
    Ideal (MvPolynomial (Fin 5) (DualNumbers k)) :=
  let ε : DualNumbers k := AdjoinRoot.root ((Polynomial.X : Polynomial k) ^ 2)
  Ideal.span
    { MvPolynomial.X (0 : Fin 5) * MvPolynomial.X 1 +
        MvPolynomial.C ε * (MvPolynomial.X 0 * MvPolynomial.X 4),
      MvPolynomial.X 0 * MvPolynomial.X 2 +
        MvPolynomial.C ε * (MvPolynomial.X 2 * MvPolynomial.X 4),
      MvPolynomial.X 1 * MvPolynomial.X 2 +
        MvPolynomial.C ε * (MvPolynomial.X 1 * MvPolynomial.X 4),
      MvPolynomial.X 0 * MvPolynomial.X 3,
      MvPolynomial.X 1 * MvPolynomial.X 3,
      MvPolynomial.X 2 * MvPolynomial.X 3 }

/-- Over any field `k`, the structure sheaf `O_C` of the union `C = V(I_C) ⊂ P^4_k` of the four
coordinate lines through `(0 : 0 : 0 : 0 : 1)` is a simple coherent sheaf (`H^0(C, O_C) ≅ k`)
with Hilbert polynomial `4m + 1` and `24`-dimensional Quot tangent space, yet `[O_C]` is NOT a
smooth point of `Quot(O_{P^4_k}, 4m + 1)`: the explicit flat first-order deformation `J_1` over
`k[ε]/(ε^2)` admits no flat second-order lift `J_2` over `k[ε]/(ε^3)`. -/
theorem main : ∀ (k : Type*) [Field k],
    (fourLinesIdeal k).IsRadical ∧
    (∀ m : ℕ, Module.finrank k (gradedPart k m) = 4 * m + 1) ∧
    (∀ i : Fin 5, (MvPolynomial.X i : MvPolynomial (Fin 5) k) ^ 2 ∈
      Ideal.span
        { MvPolynomial.X (4 : Fin 5),
          MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 + MvPolynomial.X 3 } ⊔
        fourLinesIdeal k) ∧
    (∀ (z₁ : Localization.Away (wBar k)) (z₂ : Localization.Away (uBar k)),
      z₁ ∈ degZeroLoc k (wBar k) → z₂ ∈ degZeroLoc k (uBar k) →
      resW k z₁ = resU k z₂ →
      ∃ c : k,
        z₁ = algebraMap (FourLinesRing k) (Localization.Away (wBar k))
          (algebraMap k (FourLinesRing k) c) ∧
        z₂ = algebraMap (FourLinesRing k) (Localization.Away (uBar k))
          (algebraMap k (FourLinesRing k) c)) ∧
    Function.Injective
      ((algebraMap (FourLinesRing k) (Localization.Away (wBar k))).comp
        (algebraMap k (FourLinesRing k))) ∧
    Module.finrank k (QuotTangentSpace k) = 24 ∧
    Ideal.map (pi21 k) (obstructedFirstOrderIdeal k) = fourLinesIdeal k ∧
    Module.Flat (DualNumbers k)
      (MvPolynomial (Fin 5) (DualNumbers k) ⧸ obstructedFirstOrderIdeal k) ∧
    ¬ ∃ J₂ : Ideal (MvPolynomial (Fin 5) (SecondOrderRing k)),
      Ideal.map (pi32 k) J₂ = obstructedFirstOrderIdeal k ∧
      Module.Flat (SecondOrderRing k) (MvPolynomial (Fin 5) (SecondOrderRing k) ⧸ J₂) := by
  sorry

end OMA.S_mo_167606
