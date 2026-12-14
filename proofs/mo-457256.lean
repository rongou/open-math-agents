import OMAStatements.S_mo_457256
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_457256.Pf

variable {K : Type*} [Field K] (D : ConicDelPezzoData K)

lemma sP0 (c x y : K) : P0 D (c * x) (c * y) = c * P0 D x y := by unfold P0; ring
lemma sP1 (c x y : K) : P1 D (c * x) (c * y) = c * P1 D x y := by unfold P1; ring
lemma sP2 (c x y : K) : P2 D (c * x) (c * y) = c * P2 D x y := by unfold P2; ring
lemma sR0 (c x y : K) : R0 D (c * x) (c * y) = c ^ 2 * R0 D x y := by unfold R0; ring
lemma sR1 (c x y : K) : R1 D (c * x) (c * y) = c ^ 2 * R1 D x y := by unfold R1; ring
lemma sR2 (c x y : K) : R2 D (c * x) (c * y) = c ^ 2 * R2 D x y := by unfold R2; ring
lemma sR3 (c x y : K) : R3 D (c * x) (c * y) = c ^ 2 * R3 D x y := by unfold R3; ring

lemma sa2 (c x y : K) : a2Poly D (c * x) (c * y) = c ^ 2 * a2Poly D x y := by
  unfold a2Poly; rw [sP0, sP1, sP2, sR1]; ring
lemma sa4 (c x y : K) : a4Poly D (c * x) (c * y) = c ^ 4 * a4Poly D x y := by
  unfold a4Poly; rw [sP0, sP1, sP2, sR0, sR1, sR2, sR3]; ring
lemma sa6 (c x y : K) : a6Poly D (c * x) (c * y) = c ^ 6 * a6Poly D x y := by
  unfold a6Poly; rw [sP0, sP1, sP2, sR0, sR1, sR2, sR3]; ring


end OMA.S_mo_457256.Pf

open OMA.S_mo_457256 OMA.S_mo_457256.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_457256.main := by
  intro K _ h2 h3 D
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have h27 : (27 : K) ≠ 0 := by
    have : (27 : K) = 3 * 3 * 3 := by norm_num
    rw [this]; exact mul_ne_zero (mul_ne_zero h3 h3) h3
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro s t x0 x y lam mu hl
    unfold conicEq
    rw [sP0, sP1, sP2, sR0, sR1, sR2, sR3]
    field_simp
  · intro s t x0 hx0
    have e : conicEq D s t x0 0 0 = t * x0 ^ 2 := by
      simp [conicEq, P0, P1, P2, R0, R1, R2, R3]
    rw [e]
    simp [hx0]
  · intro s t x0 x y lam mu hl ht
    constructor
    · unfold zSec z0Sec
      rw [sP0, sR0, sa2]
      field_simp
    · unfold wSec wNum z0Sec
      rw [sP0, sP1, sP2, sR0, sR1, sR2]
      field_simp
  · intro x y c
    constructor
    · unfold gPoly; rw [sa2, sa4]; ring
    · unfold hPoly; rw [sa2, sa4, sa6]; ring
  · intro s t x0 x y ht hc
    have e : wSec D s t x0 x y ^ 2 - (zSec D s t x0 x y ^ 3 + gPoly D x y * zSec D s t x0 x y +
        hPoly D x y) = (P0 D x y ^ 3 * x0 + P0 D x y ^ 2 * R0 D x y * s + P0 D x y ^ 2 * R1 D x y * t -
          P0 D x y * P1 D x y * R0 D x y * t + R0 D x y ^ 2 * t) * conicEq D s t x0 x y / t ^ 4 := by
      unfold wSec zSec z0Sec wNum gPoly hPoly a2Poly a4Poly a6Poly conicEq
      field_simp
      ring
    rw [hc, mul_zero, zero_div, sub_eq_zero] at e
    exact e
  · intro x y z w hw
    dsimp only
    refine ⟨?_, fun hT => ?_⟩
    · have e : conicEq D (invMap D x y z w).1 (invMap D x y z w).2.1 (invMap D x y z w).2.2 x y =
          (4 * P0 D x y ^ 3 * P2 D x y - P0 D x y ^ 2 * P1 D x y ^ 2 - 8 * P0 D x y ^ 2 * R1 D x y +
            12 * P0 D x y ^ 2 * z + 12 * P0 D x y * P1 D x y * R0 D x y - 12 * R0 D x y ^ 2) ^ 2 *
            (w ^ 2 - (z ^ 3 + gPoly D x y * z + hPoly D x y)) / 18 := by
        have h18 : (18 : K) ≠ 0 := by
          have : (18 : K) = 2 * 3 * 3 := by norm_num
          rw [this]; exact mul_ne_zero (mul_ne_zero h2 h3) h3
        simp only [conicEq, invMap, alphaCoeff, betaCoeff, gPoly, hPoly, a2Poly, a4Poly, a6Poly]
        field_simp
        ring
      rw [e, hw, sub_self, mul_zero, zero_div]
    · have hp : invMap D x y z w = (P0 D x y * (2 * w) - betaCoeff D x y (-z + a2Poly D x y / 3),
          2 * alphaCoeff D x y (-z + a2Poly D x y / 3),
          P0 D x y * R0 D x y * R2 D x y + 2 * P0 D x y * R1 D x y * (-z + a2Poly D x y / 3) +
          2 * P0 D x y * (-z + a2Poly D x y / 3) ^ 2 - P1 D x y * R0 D x y * (-z + a2Poly D x y / 3) -
          P2 D x y * R0 D x y ^ 2 - R0 D x y * (2 * w)) := rfl
      rw [hp] at hT ⊢
      dsimp only at hT ⊢
      unfold zSec wSec
      have hz0 : z = -(-z + a2Poly D x y / 3) + a2Poly D x y / 3 := by ring
      generalize -z + a2Poly D x y / 3 = z0 at *
      have hz : z0Sec D (P0 D x y * (2 * w) - betaCoeff D x y z0) (2 * alphaCoeff D x y z0)
          (P0 D x y * R0 D x y * R2 D x y + 2 * P0 D x y * R1 D x y * z0 + 2 * P0 D x y * z0 ^ 2 -
            P1 D x y * R0 D x y * z0 - P2 D x y * R0 D x y ^ 2 - R0 D x y * (2 * w)) x y = z0 := by
        unfold z0Sec
        rw [div_eq_iff hT]
        unfold alphaCoeff betaCoeff
        ring
      rw [hz]
      refine ⟨hz0.symm, ?_⟩
      rw [div_eq_iff (mul_ne_zero h2 hT)]
      unfold wNum alphaCoeff betaCoeff
      ring
  · intro s t x0 x y ht hc
    dsimp only
    intro hα
    have hz : t * z0Sec D s t x0 x y = P0 D x y * x0 + R0 D x y * s := by
      unfold z0Sec; field_simp
    simp only [zSec, wSec, bertiniMap]
    generalize z0Sec D s t x0 x y = z0 at *
    have hz' : z0Sec D (-alphaCoeff D x y z0 * s - betaCoeff D x y z0 * t) (alphaCoeff D x y z0 * t)
        (alphaCoeff D x y z0 * x0 + R0 D x y * wNum D s t x0 x y z0) x y = z0 := by
      unfold z0Sec
      rw [div_eq_iff (mul_ne_zero hα ht)]
      unfold alphaCoeff betaCoeff wNum
      generalize P0 D x y = p0 at *
      generalize P1 D x y = p1 at *
      generalize P2 D x y = p2 at *
      generalize R0 D x y = r0 at *
      generalize R1 D x y = r1 at *
      generalize R2 D x y = r2 at *
      linear_combination (-p0 ^ 2 * r1 - p0 ^ 2 * z0 + r0 ^ 2) * hz
    have hw' : wNum D (-alphaCoeff D x y z0 * s - betaCoeff D x y z0 * t) (alphaCoeff D x y z0 * t)
        (alphaCoeff D x y z0 * x0 + R0 D x y * wNum D s t x0 x y z0) x y z0 =
        -alphaCoeff D x y z0 * wNum D s t x0 x y z0 := by
      unfold alphaCoeff betaCoeff wNum
      generalize P0 D x y = p0 at *
      generalize P1 D x y = p1 at *
      generalize P2 D x y = p2 at *
      generalize R0 D x y = r0 at *
      generalize R1 D x y = r1 at *
      generalize R2 D x y = r2 at *
      linear_combination (-(p0 * p1 - 2 * r0) * (2 * p0 * r1 + 2 * p0 * z0 - p1 * r0)) * hz
    rw [hz', hw']
    refine ⟨?_, rfl, ?_, ?_⟩
    · unfold conicEq at hc ⊢
      unfold alphaCoeff betaCoeff wNum
      generalize P0 D x y = p0 at *
      generalize P1 D x y = p1 at *
      generalize P2 D x y = p2 at *
      generalize R0 D x y = r0 at *
      generalize R1 D x y = r1 at *
      generalize R2 D x y = r2 at *
      generalize R3 D x y = r3 at *
      linear_combination (-2 * p0 ^ 6 * r1 ^ 2 * r2 * s * t - p0 ^ 6 * r1 * r2 ^ 2 * t ^ 2 - 4 * p0 ^ 6 * r1 * r2 * s * t * z0 - p0 ^ 6 * r2 ^ 2 * t ^ 2 * z0 - 2 * p0 ^ 6 * r2 * s * t * z0 ^ 2 - p0 ^ 5 * p1 * r0 * r1 ^ 2 * s ^ 2 + 2 * p0 ^ 5 * p1 * r0 * r1 * r2 * s * t - 2 * p0 ^ 5 * p1 * r0 * r1 * s ^ 2 * z0 + 2 * p0 ^ 5 * p1 * r0 * r2 * s * t * z0 - p0 ^ 5 * p1 * r0 * s ^ 2 * z0 ^ 2 + 2 * p0 ^ 5 * p1 * r1 ^ 3 * s * t + p0 ^ 5 * p1 * r1 ^ 2 * r2 * t ^ 2 + 4 * p0 ^ 5 * p1 * r1 ^ 2 * s * t * z0 + 2 * p0 ^ 5 * p1 * r1 * s * t * z0 ^ 2 - p0 ^ 5 * p1 * r2 * t ^ 2 * z0 ^ 2 + 2 * p0 ^ 5 * p2 * r0 * r1 ^ 2 * s * t + 2 * p0 ^ 5 * p2 * r0 * r1 * r2 * t ^ 2 + 4 * p0 ^ 5 * p2 * r0 * r1 * s * t * z0 + 2 * p0 ^ 5 * p2 * r0 * r2 * t ^ 2 * z0 + 2 * p0 ^ 5 * p2 * r0 * s * t * z0 ^ 2 + 2 * p0 ^ 4 * p1 ^ 2 * r0 ^ 2 * r1 * s ^ 2 + 2 * p0 ^ 4 * p1 ^ 2 * r0 ^ 2 * s ^ 2 * z0 - 5 * p0 ^ 4 * p1 ^ 2 * r0 * r1 ^ 2 * s * t - p0 ^ 4 * p1 ^ 2 * r0 * r1 * r2 * t ^ 2 - 8 * p0 ^ 4 * p1 ^ 2 * r0 * r1 * s * t * z0 - p0 ^ 4 * p1 ^ 2 * r0 * r2 * t ^ 2 * z0 - 3 * p0 ^ 4 * p1 ^ 2 * r0 * s * t * z0 ^ 2 + p0 ^ 4 * p1 ^ 2 * r1 ^ 2 * t ^ 2 * z0 + p0 ^ 4 * p1 ^ 2 * r1 * t ^ 2 * z0 ^ 2 - 2 * p0 ^ 4 * p1 * p2 * r0 ^ 2 * r1 * s * t - 2 * p0 ^ 4 * p1 * p2 * r0 ^ 2 * s * t * z0 - 2 * p0 ^ 4 * p1 * p2 * r0 * r1 ^ 2 * t ^ 2 - 2 * p0 ^ 4 * p1 * p2 * r0 * r1 * t ^ 2 * z0 - 2 * p0 ^ 4 * p1 * r0 * r1 ^ 2 * t * x0 - 4 * p0 ^ 4 * p1 * r0 * r1 * t * x0 * z0 - 2 * p0 ^ 4 * p1 * r0 * t * x0 * z0 ^ 2 - p0 ^ 4 * p2 ^ 2 * r0 ^ 2 * r1 * t ^ 2 - p0 ^ 4 * p2 ^ 2 * r0 ^ 2 * t ^ 2 * z0 + 2 * p0 ^ 4 * r0 ^ 2 * r1 ^ 2 * s ^ 2 + 4 * p0 ^ 4 * r0 ^ 2 * r1 * s ^ 2 * z0 + p0 ^ 4 * r0 ^ 2 * r2 ^ 2 * t ^ 2 + 2 * p0 ^ 4 * r0 ^ 2 * s ^ 2 * z0 ^ 2 - 4 * p0 ^ 4 * r0 * r1 ^ 3 * s * t - 2 * p0 ^ 4 * r0 * r1 ^ 2 * r2 * t ^ 2 - 8 * p0 ^ 4 * r0 * r1 ^ 2 * s * t * z0 - 4 * p0 ^ 4 * r0 * r1 * s * t * z0 ^ 2 + 2 * p0 ^ 4 * r0 * r2 * t ^ 2 * z0 ^ 2 - p0 ^ 3 * p1 ^ 3 * r0 ^ 3 * s ^ 2 + 4 * p0 ^ 3 * p1 ^ 3 * r0 ^ 2 * r1 * s * t + 4 * p0 ^ 3 * p1 ^ 3 * r0 ^ 2 * s * t * z0 - p0 ^ 3 * p1 ^ 3 * r0 * r1 * t ^ 2 * z0 - p0 ^ 3 * p1 ^ 3 * r0 * t ^ 2 * z0 ^ 2 + 3 * p0 ^ 3 * p1 ^ 2 * p2 * r0 ^ 2 * r1 * t ^ 2 + 3 * p0 ^ 3 * p1 ^ 2 * p2 * r0 ^ 2 * t ^ 2 * z0 + 3 * p0 ^ 3 * p1 ^ 2 * r0 ^ 2 * r1 * t * x0 + 3 * p0 ^ 3 * p1 ^ 2 * r0 ^ 2 * t * x0 * z0 - 6 * p0 ^ 3 * p1 * r0 ^ 3 * r1 * s ^ 2 - 2 * p0 ^ 3 * p1 * r0 ^ 3 * r2 * s * t - 6 * p0 ^ 3 * p1 * r0 ^ 3 * s ^ 2 * z0 + 12 * p0 ^ 3 * p1 * r0 ^ 2 * r1 ^ 2 * s * t + 2 * p0 ^ 3 * p1 * r0 ^ 2 * r1 * r2 * t ^ 2 + 20 * p0 ^ 3 * p1 * r0 ^ 2 * r1 * s * t * z0 + 4 * p0 ^ 3 * p1 * r0 ^ 2 * r2 * t ^ 2 * z0 + 8 * p0 ^ 3 * p1 * r0 ^ 2 * s * t * z0 ^ 2 - 4 * p0 ^ 3 * p1 * r0 * r1 ^ 2 * t ^ 2 * z0 - 4 * p0 ^ 3 * p1 * r0 * r1 * t ^ 2 * z0 ^ 2 - 2 * p0 ^ 3 * p2 * r0 ^ 3 * r2 * t ^ 2 + 4 * p0 ^ 3 * p2 * r0 ^ 2 * r1 ^ 2 * t ^ 2 + 4 * p0 ^ 3 * p2 * r0 ^ 2 * r1 * t ^ 2 * z0 + 4 * p0 ^ 3 * r0 ^ 2 * r1 ^ 2 * t * x0 + 8 * p0 ^ 3 * r0 ^ 2 * r1 * t * x0 * z0 + 4 * p0 ^ 3 * r0 ^ 2 * t * x0 * z0 ^ 2 - p0 ^ 2 * p1 ^ 4 * r0 ^ 3 * s * t - p0 ^ 2 * p1 ^ 3 * p2 * r0 ^ 3 * t ^ 2 - p0 ^ 2 * p1 ^ 3 * r0 ^ 3 * t * x0 + 4 * p0 ^ 2 * p1 ^ 2 * r0 ^ 4 * s ^ 2 - 11 * p0 ^ 2 * p1 ^ 2 * r0 ^ 3 * r1 * s * t + p0 ^ 2 * p1 ^ 2 * r0 ^ 3 * r2 * t ^ 2 - 13 * p0 ^ 2 * p1 ^ 2 * r0 ^ 3 * s * t * z0 + 5 * p0 ^ 2 * p1 ^ 2 * r0 ^ 2 * r1 * t ^ 2 * z0 + 6 * p0 ^ 2 * p1 ^ 2 * r0 ^ 2 * t ^ 2 * z0 ^ 2 + 2 * p0 ^ 2 * p1 * p2 * r0 ^ 4 * s * t - 8 * p0 ^ 2 * p1 * p2 * r0 ^ 3 * r1 * t ^ 2 - 10 * p0 ^ 2 * p1 * p2 * r0 ^ 3 * t ^ 2 * z0 - 8 * p0 ^ 2 * p1 * r0 ^ 3 * r1 * t * x0 - 8 * p0 ^ 2 * p1 * r0 ^ 3 * t * x0 * z0 + p0 ^ 2 * p2 ^ 2 * r0 ^ 4 * t ^ 2 + 4 * p0 ^ 2 * r0 ^ 4 * r1 * s ^ 2 + 2 * p0 ^ 2 * r0 ^ 4 * r2 * s * t + 4 * p0 ^ 2 * r0 ^ 4 * s ^ 2 * z0 - 4 * p0 ^ 2 * r0 ^ 3 * r1 ^ 2 * s * t - 8 * p0 ^ 2 * r0 ^ 3 * r1 * s * t * z0 - 4 * p0 ^ 2 * r0 ^ 3 * r2 * t ^ 2 * z0 - 4 * p0 ^ 2 * r0 ^ 3 * s * t * z0 ^ 2 + 4 * p0 ^ 2 * r0 ^ 2 * r1 ^ 2 * t ^ 2 * z0 + 4 * p0 ^ 2 * r0 ^ 2 * r1 * t ^ 2 * z0 ^ 2 + 3 * p0 * p1 ^ 3 * r0 ^ 4 * s * t + 3 * p0 * p1 ^ 2 * p2 * r0 ^ 4 * t ^ 2 + 3 * p0 * p1 ^ 2 * r0 ^ 4 * t * x0 - 5 * p0 * p1 * r0 ^ 5 * s ^ 2 + 6 * p0 * p1 * r0 ^ 4 * r1 * s * t - 3 * p0 * p1 * r0 ^ 4 * r2 * t ^ 2 + 12 * p0 * p1 * r0 ^ 4 * s * t * z0 - 8 * p0 * p1 * r0 ^ 3 * r1 * t ^ 2 * z0 - 12 * p0 * p1 * r0 ^ 3 * t ^ 2 * z0 ^ 2 - 2 * p0 * p2 * r0 ^ 5 * s * t + 4 * p0 * p2 * r0 ^ 4 * r1 * t ^ 2 + 8 * p0 * p2 * r0 ^ 4 * t ^ 2 * z0 + 4 * p0 * r0 ^ 4 * r1 * t * x0 + 4 * p0 * r0 ^ 4 * t * x0 * z0 - 2 * p1 ^ 2 * r0 ^ 5 * s * t - 2 * p1 * p2 * r0 ^ 5 * t ^ 2 - 2 * p1 * r0 ^ 5 * t * x0 + 2 * r0 ^ 6 * s ^ 2 + 2 * r0 ^ 5 * r2 * t ^ 2 - 4 * r0 ^ 5 * s * t * z0 + 4 * r0 ^ 4 * r1 * t ^ 2 * z0 + 8 * r0 ^ 4 * t ^ 2 * z0 ^ 2) * hz + (r0 ^ 2 - p0 * p1 * r0 + p0 ^ 2 * (z0 + r1)) ^ 3 * hc
    · field_simp
    · ext <;> simp only <;> ring
