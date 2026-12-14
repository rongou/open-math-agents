import OMAStatements.S_mo_489081
import Mathlib

open Polynomial OMA.S_mo_489081

namespace OMA.Aux489081

variable {F : Type} [Field F]

/-- `1 / T` is not a `p`-th power in `F(T)` for `p ≥ 2`. -/
lemma inv_X_not_pow (p : ℕ) (hp : 2 ≤ p) (b : RatFunc F) :
    b ^ p ≠ (RatFunc.X : RatFunc F)⁻¹ := by
  intro hb
  have h1 : (b⁻¹) ^ p = algebraMap F[X] (RatFunc F) X := by
    rw [RatFunc.algebraMap_X, inv_pow, hb, inv_inv]
  have hint : IsIntegral F[X] (b⁻¹) := by
    apply IsIntegral.of_pow (n := p) (by omega)
    rw [h1]
    exact isIntegral_algebraMap
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have h2 : y ^ p = X := by
    apply IsFractionRing.injective F[X] (RatFunc F)
    rw [map_pow, hy, h1]
  have h3 := congrArg Polynomial.natDegree h2
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_X] at h3
  have h4 : p ∣ 1 := ⟨y.natDegree, h3.symm⟩
  have h5 := Nat.le_of_dvd one_pos h4
  omega

lemma prim_Q (p : ℕ) (hp : 0 < p) :
    (C (X : F[X]) * X ^ p - 1 : (F[X])[X]).IsPrimitive := by
  rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
  intro r hr
  have h0 := (Polynomial.C_dvd_iff_dvd_coeff r _).mp hr 0
  have hc : (C (X : F[X]) * X ^ p - 1 : (F[X])[X]).coeff 0 = -1 := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_one_zero,
      if_neg hp.ne, zero_sub]
  rw [hc] at h0
  exact isUnit_of_dvd_unit h0 isUnit_one.neg

lemma natDeg_Q (p : ℕ) :
    (C (X : F[X]) * X ^ p - 1 : (F[X])[X]).natDegree = p := by
  rw [show (1 : (F[X])[X]) = C 1 from C_1.symm, Polynomial.natDegree_sub_C,
    Polynomial.natDegree_C_mul_X_pow p _ X_ne_zero]

lemma coeff_Q_le (p j : ℕ) :
    ((C (X : F[X]) * X ^ p - 1 : (F[X])[X]).coeff j).natDegree ≤ 1 := by
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_one]
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · split_ifs
    · exact Polynomial.natDegree_X_le
    · simp
  · split_ifs <;> simp

lemma irred_Q (p : ℕ) (hp : p.Prime) :
    Irreducible (C (X : F[X]) * X ^ p - 1 : (F[X])[X]) := by
  rw [(prim_Q p hp.pos).irreducible_iff_irreducible_map_fraction_map (K := RatFunc F)]
  have hmap : (C (X : F[X]) * X ^ p - 1 : (F[X])[X]).map (algebraMap F[X] (RatFunc F))
      = C (RatFunc.X : RatFunc F) * (X ^ p - C ((RatFunc.X : RatFunc F)⁻¹)) := by
    rw [mul_sub, ← C_mul, mul_inv_cancel₀ RatFunc.X_ne_zero, C_1]
    simp [RatFunc.algebraMap_X]
  rw [hmap]
  exact (irreducible_isUnit_mul (Polynomial.isUnit_C.mpr (IsUnit.mk0 _ RatFunc.X_ne_zero))).mpr
    (X_pow_sub_C_irreducible_of_prime hp (fun b => inv_X_not_pow p hp.two_le b))

lemma weil_le (p : ℕ) (hp : p.Prime) (α : AlgebraicClosure (RatFunc F))
    (hα : α ^ p = (algebraMap (RatFunc F) (AlgebraicClosure (RatFunc F)) RatFunc.X)⁻¹) :
    weilHeight α ≤ 1 / (p : ℝ) := by
  have hne : algebraMap (RatFunc F) (AlgebraicClosure (RatFunc F)) RatFunc.X ≠ 0 :=
    (_root_.map_ne_zero _).mpr RatFunc.X_ne_zero
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  unfold weilHeight
  refine csInf_le_of_le ⟨0, ?_⟩
    ⟨C (X : F[X]) * X ^ p - 1, prim_Q p hp.pos, irred_Q p hp, ?_, rfl⟩ ?_
  · rintro h ⟨Q, -, -, -, rfl⟩
    positivity
  · simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_X, Polynomial.map_one, RatFunc.algebraMap_X, map_sub, map_mul, map_pow,
      aeval_C, aeval_X, map_one]
    rw [hα, mul_inv_cancel₀ hne, sub_self]
  · rw [natDeg_Q p]
    have hs : ((((Finset.range (p + 1)).sup
        (fun j => ((C (X : F[X]) * X ^ p - 1 : (F[X])[X]).coeff j).natDegree) : ℕ) : ℝ)) ≤ 1 := by
      exact_mod_cast Finset.sup_le (fun j _ => coeff_Q_le p j)
    exact div_le_div_of_nonneg_right hs hp0.le

lemma denom_ge (p : ℕ) (hp : 0 < p) (α : AlgebraicClosure (RatFunc F))
    (hα : α ^ p = (algebraMap (RatFunc F) (AlgebraicClosure (RatFunc F)) RatFunc.X)⁻¹) :
    1 ≤ denomDeg α := by
  have hne : algebraMap (RatFunc F) (AlgebraicClosure (RatFunc F)) RatFunc.X ≠ 0 :=
    (_root_.map_ne_zero _).mpr RatFunc.X_ne_zero
  have hX : algebraMap F[X] (AlgebraicClosure (RatFunc F)) X
      = algebraMap (RatFunc F) (AlgebraicClosure (RatFunc F)) RatFunc.X := by
    rw [IsScalarTower.algebraMap_apply F[X] (RatFunc F) (AlgebraicClosure (RatFunc F)),
      RatFunc.algebraMap_X]
  unfold denomDeg
  have hnonempty : {n : ℕ | ∃ δ : F[X], δ.Monic ∧ δ.natDegree = n ∧
      IsIntegral F[X] (algebraMap F[X] (AlgebraicClosure (RatFunc F)) δ * α)}.Nonempty := by
    refine ⟨1, X, monic_X, natDegree_X, ?_⟩
    apply IsIntegral.of_pow (n := p) hp
    have hpow : (algebraMap F[X] (AlgebraicClosure (RatFunc F)) X * α) ^ p
        = algebraMap F[X] (AlgebraicClosure (RatFunc F)) (X ^ (p - 1)) := by
      rw [mul_pow, hα, map_pow, hX]
      obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
      rw [pow_succ, Nat.add_sub_cancel, mul_assoc, mul_inv_cancel₀ hne, mul_one]
    rw [hpow]
    exact isIntegral_algebraMap
  obtain ⟨δ, hmon, hdeg, hint⟩ := Nat.sInf_mem hnonempty
  by_contra hlt
  have h0 : δ.natDegree = 0 := by omega
  have hδ : δ = 1 := hmon.natDegree_eq_zero.mp h0
  rw [hδ, map_one, one_mul] at hint
  have h1 : IsIntegral F[X]
      (algebraMap (RatFunc F) (AlgebraicClosure (RatFunc F)) (RatFunc.X)⁻¹) := by
    rw [map_inv₀, ← hα]
    exact hint.pow p
  rw [isIntegral_algebraMap_iff
    (algebraMap (RatFunc F) (AlgebraicClosure (RatFunc F))).injective] at h1
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp h1
  have h2 : y * X = 1 := by
    apply IsFractionRing.injective F[X] (RatFunc F)
    rw [map_mul, hy, RatFunc.algebraMap_X, map_one, inv_mul_cancel₀ RatFunc.X_ne_zero]
  exact Polynomial.not_isUnit_X ⟨⟨X, y, (mul_comm X y).trans h2, h2⟩, rfl⟩

lemma size_ge (α : AlgebraicClosure (RatFunc F)) (h : 1 ≤ denomDeg α) :
    (1 : ℝ) ≤ size α := by
  unfold size
  have hfin : ({r : ℝ | ∃ β : Omega F, β ≠ 0 ∧
      Polynomial.aeval β (minpoly (RatFunc F) α) = 0 ∧ r = degOmega β}).Finite := by
    refine ((Polynomial.rootSet_finite (minpoly (RatFunc F) α) (Omega F)).image degOmega).subset ?_
    rintro r ⟨β, -, hβ, rfl⟩
    refine ⟨β, ?_, rfl⟩
    exact Polynomial.mem_rootSet'.mpr
      ⟨Polynomial.map_ne_zero (minpoly.ne_zero (Algebra.IsIntegral.isIntegral α)), hβ⟩
  refine le_trans ?_ (le_csSup (hfin.union (Set.finite_singleton _)).bddAbove
    (Set.mem_union_right _ rfl))
  exact_mod_cast h

end OMA.Aux489081

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_489081.main) := by
  intro hmain
  have hfact : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨c₁, c₂, hc₁, hc₂, h⟩ := hmain (ZMod 2)
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / c₁)
  obtain ⟨p, hpn, hp⟩ := Nat.exists_infinite_primes (n + 1)
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq
    ((algebraMap (RatFunc (ZMod 2)) (AlgebraicClosure (RatFunc (ZMod 2))) RatFunc.X)⁻¹) hp.pos
  have h1 := (h α).1
  have h2 := OMA.Aux489081.weil_le p hp α hα
  have h3 := OMA.Aux489081.size_ge α (OMA.Aux489081.denom_ge p hp.pos α hα)
  have hpn' : (n : ℝ) + 1 ≤ p := by exact_mod_cast hpn
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have h4 : c₁ ≤ 1 / (p : ℝ) := by
    have h5 := mul_le_mul_of_nonneg_left h3 hc₁.le
    linarith
  rw [le_div_iff₀ hp0] at h4
  rw [div_lt_iff₀ hc₁] at hn
  have h6 := mul_le_mul_of_nonneg_right hpn' hc₁.le
  linarith
