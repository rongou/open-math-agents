import OMAReductions.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R1_H2_R1
import Mathlib

/-!
# Injectivity over an algebraic closure suffices for the normalized plane Jacobian Conjecture

Reduces `JacobianConjecture.jacobian_conjecture_two_variables.R1.H1.R1.H2.R1.H2` (a map
`F : k² → k²` with `F(0) = 0`, `DF(0) = I₂`, `det DF = 1`, over a field of characteristic zero,
has a polynomial inverse) to two statements over algebraically closed fields:

* `H1`: such a normalized map is injective on points (the classical reformulation of the
  Jacobian Conjecture as an injectivity statement);
* `H2`: over an algebraically closed field of characteristic zero, a unit-Jacobian polynomial
  self-map of the plane that is injective on points has a polynomial inverse (this follows from
  the theorem of Białynicki-Birula and Rosenlicht together with Zariski's main theorem).

The proof of `main` is a descent argument. The hypotheses are preserved by base change to
`L = AlgebraicClosure k`, which produces an inverse `G_L` of `F_L`. A `k`-linear functional
`λ : L → k` with `λ ∘ algebraMap = id` is applied coefficientwise to `G_L`. Since the equation
`F ∘ G = id`, written as `bind₁ F (G i) = X i`, is `k`-linear in the coefficients of `G`,
the result `G` is a right inverse of `F` over `k`. Uniqueness of inverses over `L` then shows
that `G` base-changes to `G_L`, so `G` is a two-sided inverse.
-/

namespace OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R1_H2_R1_H2_R2

open MvPolynomial RegularFunction

/-- Over an algebraically closed field of characteristic zero, a regular self-map of the plane
with `F(0) = 0`, `DF(0) = I₂` and `det DF = 1` is injective on points. -/
def H1 : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] [IsAlgClosed K] (F : RegularFunction K (Fin 2) (Fin 2)),
    (∀ i : Fin 2, MvPolynomial.constantCoeff (F i) = 0) →
    F.Jacobian.det = 1 →
    (∀ i j : Fin 2, MvPolynomial.constantCoeff (F.Jacobian i j) = if i = j then 1 else 0) →
    Function.Injective (fun a : Fin 2 → K => F.aeval a)

/-- Over an algebraically closed field of characteristic zero, a regular self-map of the plane
with Jacobian determinant `1` which is injective on points has a regular inverse. -/
def H2 : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] [IsAlgClosed K] (F : RegularFunction K (Fin 2) (Fin 2)),
    F.Jacobian.det = 1 →
    Function.Injective (fun a : Fin 2 → K => F.aeval a) →
    ∃ G : RegularFunction K (Fin 2) (Fin 2),
      G.comp F = RegularFunction.id K (Fin 2) ∧ F.comp G = RegularFunction.id K (Fin 2)

section Descent

variable {k L : Type} [Field k] [Field L] [Algebra k L]

/-- A coefficientwise `k`-linear functional exists as a map of polynomial rings. -/
theorem exists_descend (l : L →ₗ[k] k) :
    ∃ d : MvPolynomial (Fin 2) L → MvPolynomial (Fin 2) k,
      ∀ (p : MvPolynomial (Fin 2) L) (n : Fin 2 →₀ ℕ), coeff n (d p) = l (coeff n p) := by
  refine ⟨fun p => ∑ m ∈ p.support, monomial m (l (coeff m p)), fun p n => ?_⟩
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, map_zero]

theorem descend_add (l : L →ₗ[k] k) (d : MvPolynomial (Fin 2) L → MvPolynomial (Fin 2) k)
    (hd : ∀ p n, coeff n (d p) = l (coeff n p)) (p q : MvPolynomial (Fin 2) L) :
    d (p + q) = d p + d q := by
  ext n
  simp only [hd, coeff_add, map_add]

/-- Coefficientwise descent commutes with substitution of polynomials defined over `k`. -/
theorem descend_bind₁ (l : L →ₗ[k] k) (d : MvPolynomial (Fin 2) L → MvPolynomial (Fin 2) k)
    (hd : ∀ p n, coeff n (d p) = l (coeff n p)) (f : Fin 2 → MvPolynomial (Fin 2) k)
    (p : MvPolynomial (Fin 2) L) :
    d (bind₁ (fun i => map (algebraMap k L) (f i)) p) = bind₁ f (d p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    have hm : d (monomial m c) = monomial m (l c) := by
      ext n
      rw [hd, coeff_monomial, coeff_monomial]
      split_ifs <;> simp
    rw [hm, bind₁_monomial, bind₁_monomial]
    ext n
    simp_rw [← map_pow, ← map_prod]
    rw [hd, coeff_C_mul, coeff_C_mul, coeff_map, mul_comm, ← Algebra.smul_def,
      map_smul, smul_eq_mul, mul_comm]
  | add p q hp hq =>
    rw [map_add, descend_add l d hd, descend_add l d hd, map_add, hp, hq]

theorem descend_X (l : L →ₗ[k] k) (hl : ∀ a : k, l (algebraMap k L a) = a)
    (d : MvPolynomial (Fin 2) L → MvPolynomial (Fin 2) k)
    (hd : ∀ p n, coeff n (d p) = l (coeff n p)) (i : Fin 2) :
    d (X i) = X i := by
  ext n
  rw [hd, coeff_X, coeff_X]
  split_ifs
  · simpa using hl 1
  · simp

theorem comp_assoc' {R : Type} [CommRing R] (A B C : RegularFunction R (Fin 2) (Fin 2)) :
    (A.comp B).comp C = A.comp (B.comp C) := by
  funext i
  show (bind₁ (fun j => bind₁ A (B j))) (C i) = bind₁ A (bind₁ B (C i))
  rw [bind₁_bind₁]

theorem comp_id' {R : Type} [CommRing R] (A : RegularFunction R (Fin 2) (Fin 2)) :
    A.comp (RegularFunction.id R (Fin 2)) = A := by
  funext i
  simp [RegularFunction.comp, RegularFunction.id]

theorem id_comp' {R : Type} [CommRing R] (A : RegularFunction R (Fin 2) (Fin 2)) :
    (RegularFunction.id R (Fin 2)).comp A = A := by
  funext i
  simp [RegularFunction.comp, RegularFunction.id]

theorem bc_comp (F G : RegularFunction k (Fin 2) (Fin 2)) :
    RegularFunction.comp (k := L) (fun i => map (algebraMap k L) (F i))
        (fun i => map (algebraMap k L) (G i)) =
      fun i => map (algebraMap k L) (F.comp G i) := by
  funext i
  show bind₁ (fun j => map (algebraMap k L) (F j)) (map (algebraMap k L) (G i)) =
    map (algebraMap k L) (bind₁ F (G i))
  rw [map_bind₁]

theorem bc_id :
    (fun i => map (algebraMap k L) (RegularFunction.id k (Fin 2) i) :
      RegularFunction L (Fin 2) (Fin 2)) = RegularFunction.id L (Fin 2) := by
  funext i
  simp [RegularFunction.id]

theorem bc_injective {F G : RegularFunction k (Fin 2) (Fin 2)}
    (h : (fun i => map (algebraMap k L) (F i) : RegularFunction L (Fin 2) (Fin 2)) =
      fun i => map (algebraMap k L) (G i)) : F = G := by
  funext i
  exact map_injective _ (algebraMap k L).injective (congrFun h i)

theorem bc_jacobian (F : RegularFunction k (Fin 2) (Fin 2)) (i j : Fin 2) :
    RegularFunction.Jacobian (k := L) (fun i => map (algebraMap k L) (F i)) i j =
      map (algebraMap k L) (F.Jacobian i j) := by
  simp [RegularFunction.Jacobian, pderiv_map]

theorem bc_det (F : RegularFunction k (Fin 2) (Fin 2)) :
    (RegularFunction.Jacobian (k := L) (fun i => map (algebraMap k L) (F i))).det =
      map (algebraMap k L) F.Jacobian.det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [bc_jacobian]

/-- Descent of a two-sided polynomial inverse along a field extension. -/
theorem descent (F : RegularFunction k (Fin 2) (Fin 2))
    (h : ∃ G : RegularFunction L (Fin 2) (Fin 2),
      G.comp (fun i => map (algebraMap k L) (F i)) = RegularFunction.id L (Fin 2) ∧
      RegularFunction.comp (k := L) (fun i => map (algebraMap k L) (F i)) G =
        RegularFunction.id L (Fin 2)) :
    ∃ G : RegularFunction k (Fin 2) (Fin 2),
      G.comp F = RegularFunction.id k (Fin 2) ∧ F.comp G = RegularFunction.id k (Fin 2) := by
  obtain ⟨GLL, hleft, hright⟩ := h
  have hker : (Algebra.linearMap k L).ker = ⊥ :=
    LinearMap.ker_eq_bot.mpr (algebraMap k L).injective
  obtain ⟨l, hl⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap k L) hker
  have hl' : ∀ a : k, l (algebraMap k L a) = a := fun a => LinearMap.congr_fun hl a
  obtain ⟨d, hd⟩ := exists_descend l
  let G : RegularFunction k (Fin 2) (Fin 2) := fun i => d (GLL i)
  have hFG : F.comp G = RegularFunction.id k (Fin 2) := by
    funext i
    have := congrArg d (congrFun hright i)
    have e : RegularFunction.comp (k := L) (fun i => map (algebraMap k L) (F i)) GLL i =
        bind₁ (fun j => map (algebraMap k L) (F j)) (GLL i) := rfl
    rw [e, descend_bind₁ l d hd] at this
    exact this.trans (descend_X l hl' d hd i)
  have hGLL : (fun i => map (algebraMap k L) (G i) : RegularFunction L (Fin 2) (Fin 2)) = GLL := by
    have h1 : GLL.comp (RegularFunction.comp (k := L) (fun i => map (algebraMap k L) (F i))
        (fun i => map (algebraMap k L) (G i))) = GLL := by
      rw [bc_comp, hFG, bc_id, comp_id']
    rw [← comp_assoc', hleft, id_comp'] at h1
    exact h1
  refine ⟨G, ?_, hFG⟩
  apply bc_injective (L := L)
  rw [← bc_comp, hGLL, hleft, bc_id]

end Descent

theorem main : H1 → H2 →
    OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R1_H2_R1.H2 := by
  intro hinj hinv k _ _ F h0 hdet hlin
  let L := AlgebraicClosure k
  have hdetL : (RegularFunction.Jacobian (k := L) (fun i => map (algebraMap k L) (F i))).det = 1 := by
    rw [bc_det, hdet, map_one]
  have h0L : ∀ i : Fin 2, MvPolynomial.constantCoeff (map (algebraMap k L) (F i)) = 0 := by
    intro i
    simp [constantCoeff_map, h0 i]
  have hlinL : ∀ i j : Fin 2, MvPolynomial.constantCoeff
      (RegularFunction.Jacobian (k := L) (fun i => map (algebraMap k L) (F i)) i j) =
      if i = j then 1 else 0 := by
    intro i j
    rw [bc_jacobian, constantCoeff_map, hlin i j]
    split_ifs <;> simp
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  exact descent F (hinv _ hdetL (hinj _ h0L hdetL hlinL))

end OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R1_H2_R1_H2_R2
