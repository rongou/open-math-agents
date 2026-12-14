import OMAStatements.S_mo_229807
import Mathlib

open Polynomial in
lemma OMA.mo229807_poly (p q : ℂ[X]) (hq : q ≠ 0)
    (h : q * derivative p - p * derivative q + p ^ 2 = X * q ^ 2) : False := by
  by_cases hp : p = 0
  · rw [hp] at h
    simp at h
    exact hq h
  have hXq : (X * q ^ 2).natDegree = 2 * q.natDegree + 1 := by
    rw [natDegree_mul X_ne_zero (pow_ne_zero _ hq), natDegree_pow, natDegree_X]; ring
  have hp2 : (p ^ 2).natDegree = 2 * p.natDegree := by rw [natDegree_pow]
  have b1 : (q * derivative p).natDegree ≤ q.natDegree + p.natDegree := by
    refine (natDegree_mul_le).trans ?_
    have := natDegree_derivative_le p; omega
  have b2 : (p * derivative q).natDegree ≤ p.natDegree + q.natDegree := by
    refine (natDegree_mul_le).trans ?_
    have := natDegree_derivative_le q; omega
  have b3 : (q * derivative p - p * derivative q).natDegree ≤ p.natDegree + q.natDegree :=
    (natDegree_sub_le _ _).trans (by omega)
  rcases le_or_gt p.natDegree q.natDegree with hle | hlt
  · have : (q * derivative p - p * derivative q + p ^ 2).natDegree ≤ 2 * q.natDegree :=
      (natDegree_add_le _ _).trans (by omega)
    rw [h, hXq] at this; omega
  · have e : p ^ 2 = X * q ^ 2 - (q * derivative p - p * derivative q) := by
      rw [← h]; ring
    have : (p ^ 2).natDegree ≤ 2 * p.natDegree - 1 := by
      rw [e]; exact (natDegree_sub_le _ _).trans (by omega)
    have hpos : 0 < p.natDegree := by omega
    omega

open Polynomial in
lemma OMA.mo229807_dpoly (d : Derivation ℂ (RatFunc ℂ) (RatFunc ℂ)) (hX : d RatFunc.X = 1)
    (p : ℂ[X]) : d (algebraMap ℂ[X] (RatFunc ℂ) p) =
      algebraMap ℂ[X] (RatFunc ℂ) (derivative p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, Derivation.leibniz, Derivation.leibniz_pow]
    have hC : d (algebraMap ℂ[X] (RatFunc ℂ) (C a)) = 0 := by
      have e : algebraMap ℂ[X] (RatFunc ℂ) (C a) = algebraMap ℂ (RatFunc ℂ) a := by
        rw [IsScalarTower.algebraMap_apply ℂ ℂ[X] (RatFunc ℂ)]; rfl
      rw [e]; exact d.map_algebraMap a
    rw [hC, RatFunc.algebraMap_X, hX]
    simp [derivative_mul, derivative_X_pow, map_mul, map_pow]

theorem OMA.solution : type_of% @OMA.S_mo_229807.main := by
  intro d hX ⟨u, v, w, z, h1, h2, h3⟩
  have hd : u * d w + w * d u = 0 := by
    have := congrArg d h1
    rw [Derivation.leibniz, Derivation.map_one_eq_zero] at this
    simpa [smul_eq_mul] using this
  set c : RatFunc ℂ := -(z * u) with hc
  have hdc : d c = -(u * d z + z * d u) := by
    rw [hc, map_neg, Derivation.leibniz]; simp [smul_eq_mul]; ring
  have hR : d c + c ^ 2 = RatFunc.X := by
    rw [hdc, hc]
    linear_combination (-1 : RatFunc ℂ) * h3 + z * u * h2 - z * u * hd - z * (v - d u) * h1
  set p := c.num
  set q := c.denom
  have hq : q ≠ 0 := c.denom_ne_zero
  have hinj : Function.Injective (algebraMap (Polynomial ℂ) (RatFunc ℂ)) :=
    IsFractionRing.injective _ _
  have hQ : algebraMap (Polynomial ℂ) (RatFunc ℂ) q ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr hq
  have hcQ : c * algebraMap (Polynomial ℂ) (RatFunc ℂ) q = algebraMap (Polynomial ℂ) (RatFunc ℂ) p := by
    have := RatFunc.num_div_denom c
    rw [div_eq_iff hQ] at this
    exact this.symm
  have hd2 := congrArg d hcQ
  rw [Derivation.leibniz, OMA.mo229807_dpoly d hX, OMA.mo229807_dpoly d hX] at hd2
  simp only [smul_eq_mul] at hd2
  have key : algebraMap (Polynomial ℂ) (RatFunc ℂ)
      (q * Polynomial.derivative p - p * Polynomial.derivative q + p ^ 2) =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X * q ^ 2) := by
    simp only [map_add, map_sub, map_mul, map_pow, RatFunc.algebraMap_X]
    rw [← hcQ, ← hd2, ← hR]
    ring
  exact OMA.mo229807_poly p q hq (hinj key)
