import OMAReductions.R_oeis_a329478_R1_H3_R1_H2_R1_H3_R1

-- Step oeis-a329478.R1.H3.R1.H2.R1.H3.R1.H1: hypothesis H1 of reduction oeis-a329478.R1.H3.R1.H2.R1.H3.R1 (b12h_side3 with the lemmas it needs (parallelogram law, heights, chain lemma)),
-- from b12/glob3 (G3_full.lean; comments stripped, unused declarations dropped). Credit: @MK-Henry

universe u

namespace OMA.B12glob3

open Polynomial

section
open Finset
section
open Finset
open Polynomial
end
section
open Finset
end
section
open Finset
open Polynomial
end
section
open Finset
open Polynomial
end
section
open Finset
open Polynomial
end
section
open Finset
open Polynomial
theorem b12hG6_amC {K : Type*} [Field K] (a : K) :
    algebraMap K[X] (RatFunc K) (C a) = algebraMap K (RatFunc K) a := by
  rw [RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
theorem b12hG6_of {L : Type*} [CommRing L] {W : WeierstrassCurve.Affine L} (P : W.Point)
    {x y x' y' : L} (h : W.Nonsingular x y) (hP : P = WeierstrassCurve.Affine.Point.some x y h)
    (hx : x = x') (hy : y = y') : ∃ h', P = WeierstrassCurve.Affine.Point.some x' y' h' := by
  subst hx hy
  exact ⟨h, hP⟩
theorem b12hG6_tweq {K : Type*} [Field K] (a b : K) (F : RatFunc K) (hF0 : F ≠ 0)
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0) (P : W.Point) (x g : RatFunc K)
    (hP : ∃ h, P = WeierstrassCurve.Affine.Point.some (F * x) (F ^ 2 * g) h) :
    F * g ^ 2 = x ^ 3 + algebraMap K (RatFunc K) a * x ^ 2 + algebraMap K (RatFunc K) b * x := by
  obtain ⟨h, -⟩ := hP
  have h1 := h.1
  subst hW
  rw [WeierstrassCurve.Affine.equation_iff] at h1
  dsimp only at h1
  have h3 : F ^ 3 * (F * g ^ 2 - (x ^ 3 + algebraMap K (RatFunc K) a * x ^ 2 +
      algebraMap K (RatFunc K) b * x)) = 0 := by linear_combination h1
  exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left (pow_ne_zero 3 hF0))
theorem b12hG6_twneg {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0) (P : W.Point) (x g : RatFunc K)
    (hP : ∃ h, P = WeierstrassCurve.Affine.Point.some (F * x) (F ^ 2 * g) h) :
    ∃ h, -P = WeierstrassCurve.Affine.Point.some (F * x) (F ^ 2 * (-g)) h := by
  have ha1 : W.a₁ = 0 := by subst hW; rfl
  have ha3 : W.a₃ = 0 := by subst hW; rfl
  obtain ⟨h, rfl⟩ := hP
  rw [WeierstrassCurve.Affine.Point.neg_some]
  refine b12hG6_of _ _ rfl rfl ?_
  simp only [WeierstrassCurve.Affine.negY, ha1, ha3]
  ring
theorem b12hG6_twunique {K : Type*} [Field K] (F : RatFunc K) (hF0 : F ≠ 0)
    (W : WeierstrassCurve.Affine (RatFunc K)) (P : W.Point) (x g x' g' : RatFunc K)
    (hP : ∃ h, P = WeierstrassCurve.Affine.Point.some (F * x) (F ^ 2 * g) h)
    (hP' : ∃ h, P = WeierstrassCurve.Affine.Point.some (F * x') (F ^ 2 * g') h) :
    x = x' ∧ g = g' := by
  obtain ⟨h1, rfl⟩ := hP
  obtain ⟨h2, h⟩ := hP'
  rw [WeierstrassCurve.Affine.Point.some.injEq] at h
  obtain ⟨e1, e2⟩ := h
  exact ⟨mul_left_cancel₀ hF0 e1, mul_left_cancel₀ (pow_ne_zero 2 hF0) e2⟩
theorem b12hG6_const {K : Type*} [Field K] (a b : K) (x : RatFunc K)
    (hcub : x ^ 3 + algebraMap K (RatFunc K) a * x ^ 2 + algebraMap K (RatFunc K) b * x = 0) :
    ∃ c : K, x = algebraMap K (RatFunc K) c := by
  have hd0 : algebraMap K[X] (RatFunc K) (RatFunc.denom x) ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr (RatFunc.denom_ne_zero x)
  have hN : algebraMap K[X] (RatFunc K) (RatFunc.num x) =
      x * algebraMap K[X] (RatFunc K) (RatFunc.denom x) :=
    (div_eq_iff hd0).mp (RatFunc.num_div_denom x)
  have hP : RatFunc.num x ^ 3 + C a * RatFunc.num x ^ 2 * RatFunc.denom x +
      C b * RatFunc.num x * RatFunc.denom x ^ 2 = 0 := by
    apply RatFunc.algebraMap_injective K
    simp only [map_add, map_mul, map_pow, map_zero, b12hG6_amC]
    rw [hN]
    linear_combination (algebraMap K[X] (RatFunc K) (RatFunc.denom x)) ^ 3 * hcub
  have hdvd : RatFunc.denom x ∣ RatFunc.num x ^ 3 :=
    ⟨-(C a * RatFunc.num x ^ 2 + C b * RatFunc.num x * RatFunc.denom x), by linear_combination hP⟩
  have hu : IsUnit (RatFunc.denom x) :=
    ((RatFunc.isCoprime_num_denom x).pow_left (m := 3)).isUnit_of_dvd' hdvd dvd_rfl
  have hd1 : RatFunc.denom x = 1 := (RatFunc.monic_denom x).eq_one_of_isUnit hu
  rw [hd1] at hP hN
  rw [map_one, mul_one] at hN
  have key : ∃ c : K, RatFunc.num x = C c := by
    by_cases hn : RatFunc.num x = 0
    · exact ⟨0, by rw [hn, map_zero]⟩
    by_cases hna : RatFunc.num x + C a = 0
    · exact ⟨-a, by rw [eq_neg_of_add_eq_zero_left hna, map_neg]⟩
    have h2 : RatFunc.num x * (RatFunc.num x * (RatFunc.num x + C a) + C b) = 0 := by
      linear_combination hP
    have q := (mul_eq_zero.mp h2).resolve_left hn
    have hm : RatFunc.num x * (RatFunc.num x + C a) = -C b := by linear_combination q
    have hdeg := congrArg natDegree hm
    rw [natDegree_mul hn hna, natDegree_neg, natDegree_C] at hdeg
    exact ⟨_, eq_C_of_natDegree_eq_zero (by omega)⟩
  obtain ⟨c, hc⟩ := key
  exact ⟨c, by rw [← hN, hc, b12hG6_amC]⟩
theorem b12hG6_chord {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (hF : F ≠ 0)
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (P1 P2 : W.Point) (x1 g1 x2 g2 lam x3 g3 : RatFunc K)
    (hP1 : (∃ h, P1 = WeierstrassCurve.Affine.Point.some (F * (x1)) (F ^ 2 * (g1)) h)) (hP2 : (∃ h, P2 = WeierstrassCurve.Affine.Point.some (F * (x2)) (F ^ 2 * (g2)) h))
    (hx : x1 ≠ x2) (hlam : lam * (x2 - x1) = g2 - g1)
    (hx3 : x3 = F * lam ^ 2 - algebraMap K (RatFunc K) a - x1 - x2) (hg3 : g3 = -(lam * (x3 - x1) + g1)) :
    (∃ h, P1 + P2 = WeierstrassCurve.Affine.Point.some (F * (x3)) (F ^ 2 * (g3)) h) := by
  have hF0 : F ≠ 0 := hF
  have ha1 : W.a₁ = 0 := by subst hW; rfl
  have ha2 : W.a₂ = algebraMap K (RatFunc K) a * F := by subst hW; rfl
  have ha3 : W.a₃ = 0 := by subst hW; rfl
  obtain ⟨h1, rfl⟩ := hP1
  obtain ⟨h2, rfl⟩ := hP2
  have hFx : F * x1 ≠ F * x2 := fun e => hx (mul_left_cancel₀ hF0 e)
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hFx]
  have hdiv : (F ^ 2 * g1 - F ^ 2 * g2) / (F * x1 - F * x2) = F * lam := by
    rw [div_eq_iff (sub_ne_zero.mpr hFx)]
    linear_combination F ^ 2 * hlam
  refine b12hG6_of _ _ rfl ?_ ?_
  · rw [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_X_ne hFx, hdiv, ha1, ha2,
      hx3]
    ring
  · rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_X_ne hFx, hdiv]
    simp only [WeierstrassCurve.Affine.negY, ha1, ha2, ha3]
    rw [hg3, hx3]
    ring
theorem b12hG6_chord_sumprod {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (hF : F ≠ 0)
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (P1 P2 : W.Point) (x1 g1 x2 g2 x3 g3 x4 g4 : RatFunc K)
    (hP1 : (∃ h, P1 = WeierstrassCurve.Affine.Point.some (F * (x1)) (F ^ 2 * (g1)) h)) (hP2 : (∃ h, P2 = WeierstrassCurve.Affine.Point.some (F * (x2)) (F ^ 2 * (g2)) h)) (hx : x1 ≠ x2)
    (hP3 : (∃ h, P1 + P2 = WeierstrassCurve.Affine.Point.some (F * (x3)) (F ^ 2 * (g3)) h)) (hP4 : (∃ h, P1 - P2 = WeierstrassCurve.Affine.Point.some (F * (x4)) (F ^ 2 * (g4)) h)) :
    (x1 - x2) ^ 2 * (x3 + x4) = 2 * ((x1 * x2 + algebraMap K (RatFunc K) b) * (x1 + x2) +
        2 * algebraMap K (RatFunc K) a * x1 * x2) ∧
      (x1 - x2) ^ 2 * (x3 * x4) = (x1 * x2 - algebraMap K (RatFunc K) b) ^ 2 := by
  have hF0 : F ≠ 0 := hF
  have e1 := b12hG6_tweq a b F hF0 W hW P1 x1 g1 hP1
  have e2 := b12hG6_tweq a b F hF0 W hW P2 x2 g2 hP2
  have hd : x2 - x1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have hd' : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx
  have hS := b12hG6_chord a b F hF W hW P1 P2 x1 g1 x2 g2 ((g2 - g1) / (x2 - x1)) _ _ hP1 hP2 hx
    (div_mul_cancel₀ _ hd) rfl rfl
  have hD := b12hG6_chord a b F hF W hW P1 (-P2) x1 g1 x2 (-g2) ((-g2 - g1) / (x2 - x1)) _ _ hP1
    (b12hG6_twneg a b F W hW P2 x2 g2 hP2) hx (div_mul_cancel₀ _ hd) rfl rfl
  rw [← sub_eq_add_neg] at hD
  have u3 := (b12hG6_twunique F hF0 W (P1 + P2) x3 g3 _ _ hP3 hS).1
  have u4 := (b12hG6_twunique F hF0 W (P1 - P2) x4 g4 _ _ hP4 hD).1
  have k3 : (x1 - x2) ^ 2 * x3 = F * (g2 - g1) ^ 2 -
      (algebraMap K (RatFunc K) a + x1 + x2) * (x1 - x2) ^ 2 := by
    rw [u3]
    field_simp
    ring
  have k4 : (x1 - x2) ^ 2 * x4 = F * (g2 + g1) ^ 2 -
      (algebraMap K (RatFunc K) a + x1 + x2) * (x1 - x2) ^ 2 := by
    rw [u4]
    field_simp
    ring
  constructor
  · linear_combination k3 + k4 + 2 * e1 + 2 * e2
  · apply mul_left_cancel₀ (pow_ne_zero 2 hd')
    linear_combination ((x1 - x2) ^ 2 * x4) * k3 +
      (F * (g2 - g1) ^ 2 - (algebraMap K (RatFunc K) a + x1 + x2) * (x1 - x2) ^ 2) * k4 +
      (-(F * g2 ^ 2 - F * g1 ^ 2 +
        (x2 ^ 3 + algebraMap K (RatFunc K) a * x2 ^ 2 + algebraMap K (RatFunc K) b * x2) -
        (x1 ^ 3 + algebraMap K (RatFunc K) a * x1 ^ 2 + algebraMap K (RatFunc K) b * x1)) -
        2 * (algebraMap K (RatFunc K) a + x1 + x2) * (x1 - x2) ^ 2) * e1 +
      ((F * g2 ^ 2 - F * g1 ^ 2 +
        (x2 ^ 3 + algebraMap K (RatFunc K) a * x2 ^ 2 + algebraMap K (RatFunc K) b * x2) -
        (x1 ^ 3 + algebraMap K (RatFunc K) a * x1 ^ 2 + algebraMap K (RatFunc K) b * x1)) -
        2 * (algebraMap K (RatFunc K) a + x1 + x2) * (x1 - x2) ^ 2) * e2
theorem b12hG6_dbl {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (hF : F ≠ 0)
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (h2 : (2 : K) ≠ 0) (P : W.Point) (x g : RatFunc K) (hP : (∃ h, P = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h)) :
    (g = 0 → P + P = 0 ∧ ∃ c : K, x = algebraMap K (RatFunc K) c) ∧
    (g ≠ 0 → x ^ 3 + algebraMap K (RatFunc K) a * x ^ 2 + algebraMap K (RatFunc K) b * x ≠ 0 ∧
      ∃ g' : RatFunc K, (∃ h, P + P = WeierstrassCurve.Affine.Point.some (F * ((x ^ 2 - algebraMap K (RatFunc K) b) ^ 2 / (4 * (x ^ 3 + algebraMap K (RatFunc K) a * x ^ 2 + algebraMap K (RatFunc K) b * x)))) (F ^ 2 * (g')) h)) := by
  have hF0 : F ≠ 0 := hF
  have he := b12hG6_tweq a b F hF0 W hW P x g hP
  have ha1 : W.a₁ = 0 := by subst hW; rfl
  have ha2 : W.a₂ = algebraMap K (RatFunc K) a * F := by subst hW; rfl
  have ha3 : W.a₃ = 0 := by subst hW; rfl
  have ha4 : W.a₄ = algebraMap K (RatFunc K) b * F ^ 2 := by subst hW; rfl
  obtain ⟨h, rfl⟩ := hP
  refine ⟨fun hg => ?_, fun hg => ?_⟩
  · subst hg
    refine ⟨WeierstrassCurve.Affine.Point.add_self_of_Y_eq ?_, ?_⟩
    · simp only [WeierstrassCurve.Affine.negY, ha1, ha3]
      ring
    · refine b12hG6_const a b x ?_
      rw [← he]
      ring
  · have hc : x ^ 3 + algebraMap K (RatFunc K) a * x ^ 2 + algebraMap K (RatFunc K) b * x ≠ 0 := by
      rw [← he]
      exact mul_ne_zero hF0 (pow_ne_zero 2 hg)
    refine ⟨hc, ?_⟩
    have h2' : (2 : RatFunc K) ≠ 0 := by
      have := (map_ne_zero (algebraMap K (RatFunc K))).mpr h2
      rwa [map_ofNat] at this
    have h4 : (4 : RatFunc K) ≠ 0 := by
      rw [show (4 : RatFunc K) = 2 * 2 by norm_num]
      exact mul_ne_zero h2' h2'
    have hy : F ^ 2 * g ≠ W.negY (F * x) (F ^ 2 * g) := by
      intro e
      simp only [WeierstrassCurve.Affine.negY, ha1, ha3] at e
      have e' : (2 * F ^ 2) * g = 0 := by linear_combination e
      rcases mul_eq_zero.mp e' with e'' | e''
      · exact mul_ne_zero h2' (pow_ne_zero 2 hF0) e''
      · exact hg e''
    have hden : F ^ 2 * g - W.negY (F * x) (F ^ 2 * g) ≠ 0 := sub_ne_zero.mpr hy
    have hsl : W.slope (F * x) (F * x) (F ^ 2 * g) (F ^ 2 * g) =
        (3 * x ^ 2 + 2 * algebraMap K (RatFunc K) a * x + algebraMap K (RatFunc K) b) / (2 * g) := by
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy, div_eq_div_iff hden (mul_ne_zero h2' hg)]
      simp only [WeierstrassCurve.Affine.negY, ha1, ha2, ha3, ha4]
      ring
    have hl2 : ((3 * x ^ 2 + 2 * algebraMap K (RatFunc K) a * x + algebraMap K (RatFunc K) b) /
        (2 * g)) ^ 2 * (4 * (x ^ 3 + algebraMap K (RatFunc K) a * x ^ 2 +
          algebraMap K (RatFunc K) b * x)) =
        F * (3 * x ^ 2 + 2 * algebraMap K (RatFunc K) a * x + algebraMap K (RatFunc K) b) ^ 2 := by
      rw [← he, div_pow]
      field_simp
      ring
    rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy]
    refine ⟨W.addY (F * x) (F * x) (F ^ 2 * g) (W.slope (F * x) (F * x) (F ^ 2 * g) (F ^ 2 * g)) /
      F ^ 2, b12hG6_of _ _ rfl ?_ ?_⟩
    · rw [WeierstrassCurve.Affine.addX, hsl, ha1, ha2, zero_mul, add_zero, mul_div_assoc',
        eq_div_iff (mul_ne_zero h4 hc)]
      linear_combination hl2
    · field_simp
theorem b12hG6_numden {K : Type*} [Field K] (A B : K[X]) (hB : B ≠ 0) (hAB : IsCoprime A B) :
    (RatFunc.num (algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) B)).natDegree = A.natDegree ∧
    (RatFunc.denom (algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) B)).natDegree = B.natDegree := by
  set x := algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) B with hxdef
  have hx : x.num * B = A * x.denom := (RatFunc.num_mul_eq_mul_denom_iff hB).mpr rfl
  have hc := RatFunc.isCoprime_num_denom x
  have h1 : x.num ∣ A := hc.dvd_of_dvd_mul_right ⟨B, by rw [← hx]⟩
  have h2 : A ∣ x.num := hAB.dvd_of_dvd_mul_right ⟨x.denom, by rw [hx]⟩
  have h3 : x.denom ∣ B := hc.symm.dvd_of_dvd_mul_left ⟨A, by rw [hx, mul_comm]⟩
  have h4 : B ∣ x.denom := hAB.symm.dvd_of_dvd_mul_left ⟨x.num, by rw [← hx, mul_comm]⟩
  exact ⟨natDegree_eq_of_degree_eq (degree_eq_degree_of_associated (associated_of_dvd_dvd h1 h2)),
    natDegree_eq_of_degree_eq (degree_eq_degree_of_associated (associated_of_dvd_dvd h3 h4))⟩
theorem b12hG6_ht_coprime {K : Type*} [Field K] (A B : K[X]) (hB : B ≠ 0) (hAB : IsCoprime A B) :
    (max (RatFunc.num (algebraMap K[X] (RatFunc K) (A) / algebraMap K[X] (RatFunc K) (B))).natDegree (RatFunc.denom (algebraMap K[X] (RatFunc K) (A) / algebraMap K[X] (RatFunc K) (B))).natDegree) =
      max A.natDegree B.natDegree := by
  obtain ⟨h1, h2⟩ := b12hG6_numden A B hB hAB
  rw [h1, h2]
theorem b12hG6_le_mul {K : Type*} [Field K] (h T : K[X]) (hh : h ≠ 0) :
    T.natDegree ≤ (h * T).natDegree := by
  by_cases hT : T = 0
  · simp [hT]
  · rw [natDegree_mul hh hT]; omega
theorem b12hG6_cert {K : Type*} [Field K] (A1 B1 A2 B2 : K[X]) (h1 : IsCoprime A1 B1)
    (h2 : IsCoprime A2 B2) : ∃ e e' e'' : K[X],
      e * (A1 * A2) + e' * (B1 * B2) + e'' * (A1 * B2 + A2 * B1) = 1 := by
  obtain ⟨u, v, hu⟩ := h1
  obtain ⟨u', v', hu'⟩ := h2
  refine ⟨u * u' * ((u * u' * (A1 * A2) + v * v' * (B1 * B2)) + 2 * (u * v' * (A1 * B2) + v * u' * (A2 * B1)))
      + B1 * B2 * (2 * u * u' * v * v' - (u * v') ^ 2 - (v * u') ^ 2),
    v * v' * ((u * u' * (A1 * A2) + v * v' * (B1 * B2)) + 2 * (u * v' * (A1 * B2) + v * u' * (A2 * B1))),
    (u * v') ^ 2 * (A1 * B2) + (v * u') ^ 2 * (A2 * B1), ?_⟩
  linear_combination ((u * A1 + v * B1) * (u' * A2 + v' * B2) + 1) * (u' * A2 + v' * B2) * hu
    + ((u * A1 + v * B1) * (u' * A2 + v' * B2) + 1) * hu'
theorem b12hG6_unit_deg {K : Type*} [Field K] (B : K[X]) (h : IsCoprime 0 B) : B.natDegree = 0 :=
  natDegree_eq_zero_of_isUnit (isCoprime_zero_left.mp h)
theorem b12hG6_degkey {K : Type*} [Field K] (A1 B1 A2 B2 : K[X]) (h1 : IsCoprime A1 B1)
    (h2 : IsCoprime A2 B2) (hB1 : B1 ≠ 0) (hB2 : B2 ≠ 0) :
    max A1.natDegree B1.natDegree + max A2.natDegree B2.natDegree ≤ (A1 * A2).natDegree ∨
    max A1.natDegree B1.natDegree + max A2.natDegree B2.natDegree ≤ (B1 * B2).natDegree ∨
    max A1.natDegree B1.natDegree + max A2.natDegree B2.natDegree ≤ (A1 * B2 + A2 * B1).natDegree := by
  by_cases hA1 : A1 = 0
  · subst hA1
    have hb1 := b12hG6_unit_deg B1 h1
    simp only [zero_mul, zero_add]
    rcases le_or_gt B2.natDegree A2.natDegree with c2 | c2
    · right; right
      by_cases hA2 : A2 = 0
      · subst hA2; simp only [natDegree_zero] at c2 ⊢; omega
      · rw [natDegree_mul hA2 hB1]; simp only [natDegree_zero]; omega
    · right; left
      rw [natDegree_mul hB1 hB2]; simp only [natDegree_zero]; omega
  by_cases hA2 : A2 = 0
  · subst hA2
    have hb2 := b12hG6_unit_deg B2 h2
    simp only [zero_mul, mul_zero, add_zero]
    rcases le_or_gt B1.natDegree A1.natDegree with c1 | c1
    · right; right
      rw [natDegree_mul hA1 hB2]; simp only [natDegree_zero]; omega
    · right; left
      rw [natDegree_mul hB1 hB2]; simp only [natDegree_zero]; omega
  rcases le_or_gt B1.natDegree A1.natDegree with c1 | c1 <;>
    rcases le_or_gt B2.natDegree A2.natDegree with c2 | c2
  · left; rw [natDegree_mul hA1 hA2]; omega
  · right; right
    rw [natDegree_add_eq_left_of_natDegree_lt] <;> rw [natDegree_mul hA1 hB2]
    · omega
    · rw [natDegree_mul hA2 hB1]; omega
  · right; right
    rw [natDegree_add_eq_right_of_natDegree_lt] <;> rw [natDegree_mul hA2 hB1]
    · omega
    · rw [natDegree_mul hA1 hB2]; omega
  · right; left; rw [natDegree_mul hB1 hB2]; omega
theorem b12hG6_pair {K : Type*} [Field K] (z1 z2 : RatFunc K) (W0 W1 W2 : K[X]) (hW0 : W0 ≠ 0)
    (h1 : algebraMap K[X] (RatFunc K) W0 * (z1 + z2) = algebraMap K[X] (RatFunc K) W1)
    (h2 : algebraMap K[X] (RatFunc K) W0 * (z1 * z2) = algebraMap K[X] (RatFunc K) W2) (d : ℕ)
    (hd0 : W0.natDegree ≤ d) (hd1 : W1.natDegree ≤ d) (hd2 : W2.natDegree ≤ d) :
    (max (RatFunc.num (z1)).natDegree (RatFunc.denom (z1)).natDegree) + (max (RatFunc.num (z2)).natDegree (RatFunc.denom (z2)).natDegree) ≤ d := by
  set A1 := RatFunc.num z1
  set B1 := RatFunc.denom z1
  set A2 := RatFunc.num z2
  set B2 := RatFunc.denom z2
  have hB1 : B1 ≠ 0 := RatFunc.denom_ne_zero z1
  have hB2 : B2 ≠ 0 := RatFunc.denom_ne_zero z2
  have hc1 : IsCoprime A1 B1 := RatFunc.isCoprime_num_denom z1
  have hc2 : IsCoprime A2 B2 := RatFunc.isCoprime_num_denom z2
  have e1 : z1 = algebraMap K[X] (RatFunc K) A1 / algebraMap K[X] (RatFunc K) B1 :=
    (RatFunc.num_div_denom z1).symm
  have e2 : z2 = algebraMap K[X] (RatFunc K) A2 / algebraMap K[X] (RatFunc K) B2 :=
    (RatFunc.num_div_denom z2).symm
  have hb1 : algebraMap K[X] (RatFunc K) B1 ≠ 0 := RatFunc.algebraMap_ne_zero hB1
  have hb2 : algebraMap K[X] (RatFunc K) B2 ≠ 0 := RatFunc.algebraMap_ne_zero hB2
  have k1 : W0 * (A1 * B2 + A2 * B1) = W1 * (B1 * B2) := by
    apply RatFunc.algebraMap_injective K
    rw [e1, e2] at h1
    simp only [map_mul, map_add]
    rw [← h1]; field_simp
  have k2 : W0 * (A1 * A2) = W2 * (B1 * B2) := by
    apply RatFunc.algebraMap_injective K
    rw [e1, e2] at h2
    simp only [map_mul]
    rw [← h2]; field_simp
  obtain ⟨e, e', e'', he⟩ := b12hG6_cert A1 B1 A2 B2 hc1 hc2
  set h := e' * W0 + e * W2 + e'' * W1 with hh
  have hQ : B1 * B2 ≠ 0 := mul_ne_zero hB1 hB2
  have hW0' : W0 = B1 * B2 * h := by
    linear_combination (-W0) * he + e * k2 + e'' * k1
  have hh0 : h ≠ 0 := by rintro hz; rw [hz, mul_zero] at hW0'; exact hW0 hW0'
  have hW2' : W2 = h * (A1 * A2) := by
    apply mul_left_cancel₀ hQ
    linear_combination (-1 : K[X]) * k2 + (A1 * A2) * hW0'
  have hW1' : W1 = h * (A1 * B2 + A2 * B1) := by
    apply mul_left_cancel₀ hQ
    linear_combination (-1 : K[X]) * k1 + (A1 * B2 + A2 * B1) * hW0'
  rcases b12hG6_degkey A1 B1 A2 B2 hc1 hc2 hB1 hB2 with k | k | k
  · have := b12hG6_le_mul h (A1 * A2) hh0; rw [← hW2'] at this; omega
  · have := b12hG6_le_mul h (B1 * B2) hh0; rw [show h * (B1 * B2) = B1 * B2 * h by ring, ← hW0'] at this; omega
  · have := b12hG6_le_mul h (A1 * B2 + A2 * B1) hh0; rw [← hW1'] at this; omega
theorem b12hG6_hm {K : Type*} [Field K] (p q : K[X]) (m n : ℕ) (hp : p.natDegree ≤ m)
    (hq : q.natDegree ≤ n) :
    (p * q).natDegree ≤ m + n ∧ (p * q).coeff (m + n) = p.coeff m * q.coeff n :=
  ⟨natDegree_mul_le.trans (Nat.add_le_add hp hq), coeff_mul_add_eq_of_natDegree_le hp hq⟩
theorem b12hG6_Cm {K : Type*} [Field K] (c : K) (p : K[X]) (m : ℕ) (hp : p.natDegree ≤ m) :
    (C c * p).natDegree ≤ m ∧ (C c * p).coeff m = c * p.coeff m :=
  ⟨(natDegree_C_mul_le c p).trans hp, coeff_C_mul p⟩
theorem b12hG6_alg {K : Type*} [Field K] (a b α β : K) (h2 : (2 : K) ≠ 0) (hb : b ≠ 0)
    (hab : a ^ 2 - 4 * b ≠ 0) (hne : ¬(α = 0 ∧ β = 0))
    (e1 : (α * α - b * (β * β)) * (α * α - b * (β * β)) = 0)
    (e2 : 4 * α * β * (α * α + a * α * β + b * (β * β)) = 0) : False := by
  have f1 : α * α - b * (β * β) = 0 := mul_self_eq_zero.mp e1
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  by_cases hα : α = 0
  · have hβ : β ≠ 0 := fun h => hne ⟨hα, h⟩
    rw [hα] at f1
    have : b * (β * β) = 0 := by linear_combination -f1
    rcases mul_eq_zero.mp this with h | h
    · exact hb h
    · exact hβ (mul_self_eq_zero.mp h)
  by_cases hβ : β = 0
  · rw [hβ] at f1
    exact hα (mul_self_eq_zero.mp (by linear_combination f1))
  have f2 : α * α + a * α * β + b * (β * β) = 0 := by
    rcases mul_eq_zero.mp e2 with h | h
    · rcases mul_eq_zero.mp h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact absurd h h4
        · exact absurd h hα
      · exact absurd h hβ
    · exact h
  have f3 : β * (a * α + 2 * b * β) = 0 := by linear_combination f2 - f1
  have f4 : a * α + 2 * b * β = 0 := by
    rcases mul_eq_zero.mp f3 with h | h
    · exact absurd h hβ
    · exact h
  have f5 : (b * (β * β)) * (a ^ 2 - 4 * b) = 0 := by
    linear_combination (-a ^ 2) * f1 + (a * α - 2 * b * β) * f4
  rcases mul_eq_zero.mp f5 with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact hb h
    · exact hβ (mul_self_eq_zero.mp h)
  · exact hab h
theorem b12hG6_cop {K : Type*} [Field K] (a b : K) (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hab : a ^ 2 - 4 * b ≠ 0)
    (A B : K[X]) (hB : B ≠ 0) (hAB : IsCoprime A B) (hA : A ≠ 0)
    (hc : A ^ 2 + C a * A * B + C b * B ^ 2 ≠ 0) :
    IsCoprime ((A ^ 2 - C b * B ^ 2) ^ 2) (C 4 * A * B * (A ^ 2 + C a * A * B + C b * B ^ 2)) := by
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have hC4 : IsUnit (C (4 : K)) := isUnit_C.mpr (Ne.isUnit h4)
  have hCb : IsUnit (C b) := isUnit_C.mpr (Ne.isUnit hb)
  have hCd : IsUnit (C (b * (4 * b - a ^ 2))) := by
    refine isUnit_C.mpr (Ne.isUnit (mul_ne_zero hb ?_))
    intro h; apply hab; linear_combination -h
  have hF2 : C 4 * A * B * (A ^ 2 + C a * A * B + C b * B ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hC4.ne_zero hA) hB) hc
  apply isCoprime_of_prime_dvd (fun h => hF2 h.2)
  intro z hz hz1 hz2
  have hE : z ∣ A ^ 2 - C b * B ^ 2 := hz.dvd_of_dvd_pow hz1
  have noB : ¬ z ∣ B := by
    intro hzB
    have : z ∣ A ^ 2 := by
      have := dvd_add hE (dvd_mul_of_dvd_right (dvd_pow hzB two_ne_zero) (C b))
      rwa [sub_add_cancel] at this
    exact hz.not_isUnit (hAB.isUnit_of_dvd' (hz.dvd_of_dvd_pow this) hzB)
  have noA : ¬ z ∣ A := by
    intro hzA
    have : z ∣ C b * B ^ 2 := by
      have := dvd_sub (dvd_pow hzA two_ne_zero) hE
      rwa [sub_sub_cancel] at this
    exact noB (hz.dvd_of_dvd_pow ((hCb.dvd_mul_left).mp this))
  rcases hz.dvd_or_dvd hz2 with h | h
  · rcases hz.dvd_or_dvd h with h | h
    · rcases hz.dvd_or_dvd h with h | h
      · exact hz.not_isUnit (isUnit_of_dvd_unit h hC4)
      · exact noA h
    · exact noB h
  · have hd : z ∣ B * (C a * A + 2 * C b * B) := by
      have := dvd_sub h hE
      rwa [show A ^ 2 + C a * A * B + C b * B ^ 2 - (A ^ 2 - C b * B ^ 2) =
        B * (C a * A + 2 * C b * B) by ring] at this
    rcases hz.dvd_or_dvd hd with h' | h'
    · exact noB h'
    · have := dvd_sub (dvd_mul_of_dvd_right hE (C a ^ 2)) (dvd_mul_of_dvd_right h' (C a * A - 2 * C b * B))
      rw [show C a ^ 2 * (A ^ 2 - C b * B ^ 2) - (C a * A - 2 * C b * B) * (C a * A + 2 * C b * B) =
        C (b * (4 * b - a ^ 2)) * B ^ 2 by
          simp only [map_mul, map_sub, map_pow, map_ofNat]; ring] at this
      exact noB (hz.dvd_of_dvd_pow ((hCd.dvd_mul_left).mp this))
theorem b12hG6_dbl_deg {K : Type*} [Field K] (a b : K) (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hab : a ^ 2 - 4 * b ≠ 0)
    (A B : K[X]) (hB : B ≠ 0) (hAB : IsCoprime A B) (hA : A ≠ 0)
    (hc : A ^ 2 + C a * A * B + C b * B ^ 2 ≠ 0) :
    (max (RatFunc.num (algebraMap K[X] (RatFunc K) ((A ^ 2 - C b * B ^ 2) ^ 2) / algebraMap K[X] (RatFunc K) (C 4 * A * B * (A ^ 2 + C a * A * B + C b * B ^ 2)))).natDegree (RatFunc.denom (algebraMap K[X] (RatFunc K) ((A ^ 2 - C b * B ^ 2) ^ 2) / algebraMap K[X] (RatFunc K) (C 4 * A * B * (A ^ 2 + C a * A * B + C b * B ^ 2)))).natDegree) =
      4 * max A.natDegree B.natDegree := by
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have hF2 : C 4 * A * B * (A ^ 2 + C a * A * B + C b * B ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by rwa [Ne, C_eq_zero]) hA) hB) hc
  rw [b12hG6_ht_coprime _ _ hF2 (b12hG6_cop a b h2 hb hab A B hB hAB hA hc)]
  set d := max A.natDegree B.natDegree with hd
  have hAd : A.natDegree ≤ d := le_max_left _ _
  have hBd : B.natDegree ≤ d := le_max_right _ _
  set α := A.coeff d
  set β := B.coeff d
  have hne : ¬(α = 0 ∧ β = 0) := by
    rintro ⟨h1, h1'⟩
    rcases le_total B.natDegree A.natDegree with c | c
    · have : d = A.natDegree := by omega
      have h1 : A.coeff d = 0 := h1
      rw [this] at h1; exact hA (leadingCoeff_eq_zero.mp h1)
    · have : d = B.natDegree := by omega
      have h1' : B.coeff d = 0 := h1'
      rw [this] at h1'; exact hB (leadingCoeff_eq_zero.mp h1')
  obtain ⟨dAA, cAA⟩ := b12hG6_hm A A d d hAd hAd
  obtain ⟨dBB, cBB⟩ := b12hG6_hm B B d d hBd hBd
  obtain ⟨dbBB, cbBB⟩ := b12hG6_Cm b (B * B) (d + d) dBB
  obtain ⟨daA, caA⟩ := b12hG6_Cm a A d hAd
  obtain ⟨daAB, caAB⟩ := b12hG6_hm (C a * A) B d d daA hBd
  obtain ⟨d4A, c4A⟩ := b12hG6_Cm 4 A d hAd
  obtain ⟨d4AB, c4AB⟩ := b12hG6_hm (C 4 * A) B d d d4A hBd
  have dE : (A * A - C b * (B * B)).natDegree ≤ d + d :=
    (natDegree_sub_le _ _).trans (max_le dAA dbBB)
  have cE : (A * A - C b * (B * B)).coeff (d + d) = α * α - b * (β * β) := by
    rw [coeff_sub, cAA, cbBB, cBB]
  have dG : (A * A + C a * A * B + C b * (B * B)).natDegree ≤ d + d :=
    (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le dAA daAB)) dbBB)
  have cG : (A * A + C a * A * B + C b * (B * B)).coeff (d + d) = α * α + a * α * β + b * (β * β) := by
    rw [coeff_add, coeff_add, cAA, caAB, caA, cbBB, cBB]
  obtain ⟨dF1, cF1⟩ := b12hG6_hm _ _ _ _ dE dE
  obtain ⟨dF2, cF2⟩ := b12hG6_hm _ _ _ _ d4AB dG
  rw [cE] at cF1
  rw [cG, c4AB, c4A] at cF2
  have e1 : (A ^ 2 - C b * B ^ 2) ^ 2 = (A * A - C b * (B * B)) * (A * A - C b * (B * B)) := by ring
  have e2 : C 4 * A * B * (A ^ 2 + C a * A * B + C b * B ^ 2) =
      C 4 * A * B * (A * A + C a * A * B + C b * (B * B)) := by ring
  have e4 : 4 * d = d + d + (d + d) := by omega
  rw [e1, e2, e4]
  apply le_antisymm (max_le dF1 dF2)
  by_contra hlt'
  have hlt := not_le.mp hlt'
  have z1 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (le_max_left _ _) hlt)
  have z2 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (le_max_right _ _) hlt)
  rw [cF1] at z1
  rw [cF2] at z2
  exact b12hG6_alg a b α β h2 hb hab hne z1 (by linear_combination z2)
theorem b12hG6_tw_exists {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (hF : F ≠ 0)
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (P : W.Point) (hP : P ≠ 0) : ∃ x g : RatFunc K, (∃ h, P = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h) := by
  have hF0 : F ≠ 0 := hF
  cases P with
  | zero => exact absurd rfl hP
  | some u v h =>
    refine ⟨u / F, v / F ^ 2, b12hG6_of _ h rfl ?_ ?_⟩
    · field_simp
    · field_simp
theorem b12hG6_tw_xeq {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (hF : F ≠ 0)
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (P1 P2 : W.Point) (x g1 g2 : RatFunc K) (hP1 : (∃ h, P1 = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g1)) h))
    (hP2 : (∃ h, P2 = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g2)) h)) : P1 = P2 ∨ P1 = -P2 := by
  obtain ⟨h1, rfl⟩ := hP1
  obtain ⟨h2, rfl⟩ := hP2
  exact WeierstrassCurve.Affine.Point.X_eq_iff.mp rfl
theorem b12hG6_Dtw {K : Type*} [Field K] (F : RatFunc K) (hF0 : F ≠ 0)
    (W : WeierstrassCurve.Affine (RatFunc K)) (Dp : W.Point → ℕ)
    (hDps : ∀ u v h, Dp (WeierstrassCurve.Affine.Point.some u v h) = (max (RatFunc.num (u / F)).natDegree (RatFunc.denom (u / F)).natDegree))
    (P : W.Point) (x g : RatFunc K)
    (hP : ∃ h, P = WeierstrassCurve.Affine.Point.some (F * x) (F ^ 2 * g) h) :
    Dp P = max (RatFunc.num x).natDegree (RatFunc.denom x).natDegree := by
  obtain ⟨h, rfl⟩ := hP
  rw [hDps, mul_div_cancel_left₀ x hF0]
theorem b12hG6_Dneg {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (hF : F ≠ 0)
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (Dp : W.Point → ℕ)
    (hDps : ∀ u v h, Dp (WeierstrassCurve.Affine.Point.some u v h) = (max (RatFunc.num (u / F)).natDegree (RatFunc.denom (u / F)).natDegree))
    (P : W.Point) : Dp (-P) = Dp P := by
  have hF0 : F ≠ 0 := hF
  by_cases hP : P = 0
  · rw [hP, neg_zero]
  obtain ⟨x, g, hxg⟩ := b12hG6_tw_exists a b F hF W hW P hP
  rw [b12hG6_Dtw F hF0 W Dp hDps _ x (-g) (b12hG6_twneg a b F W hW P x g hxg),
    b12hG6_Dtw F hF0 W Dp hDps _ x g hxg]
theorem b12hG6_Dconst {K : Type*} [Field K] (c : K) :
    max (RatFunc.num (algebraMap K (RatFunc K) c)).natDegree
      (RatFunc.denom (algebraMap K (RatFunc K) c)).natDegree = 0 := by
  have e : algebraMap K (RatFunc K) c =
      algebraMap K[X] (RatFunc K) (C c) / algebraMap K[X] (RatFunc K) 1 := by
    rw [map_one, div_one, b12hG6_amC]
  rw [e, b12hG6_ht_coprime _ _ one_ne_zero isCoprime_one_right]
  simp
theorem b12hG6_Ddbl {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (hF : F ≠ 0)
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hab : a ^ 2 - 4 * b ≠ 0)
    (Dp : W.Point → ℕ) (hDp0 : Dp 0 = 0)
    (hDps : ∀ u v h, Dp (WeierstrassCurve.Affine.Point.some u v h) = (max (RatFunc.num (u / F)).natDegree (RatFunc.denom (u / F)).natDegree))
    (P : W.Point) : Dp (P + P) = 4 * Dp P := by
  have hF0 : F ≠ 0 := hF
  by_cases hP : P = 0
  · rw [hP, add_zero, hDp0]
  obtain ⟨x, g, hxg⟩ := b12hG6_tw_exists a b F hF W hW P hP
  rw [b12hG6_Dtw F hF0 W Dp hDps P x g hxg]
  obtain ⟨hz, hnz⟩ := b12hG6_dbl a b F hF W hW h2 P x g hxg
  by_cases hg : g = 0
  · obtain ⟨h00, c, hc⟩ := hz hg
    rw [h00, hDp0, hc, b12hG6_Dconst]
  obtain ⟨hcx, g', hP2⟩ := hnz hg
  rw [b12hG6_Dtw F hF0 W Dp hDps _ _ g' hP2]
  have hB : RatFunc.denom x ≠ 0 := RatFunc.denom_ne_zero x
  have hAB : IsCoprime (RatFunc.num x) (RatFunc.denom x) := RatFunc.isCoprime_num_denom x
  have hβ : algebraMap K[X] (RatFunc K) (RatFunc.denom x) ≠ 0 := RatFunc.algebraMap_ne_zero hB
  have hx : x * algebraMap K[X] (RatFunc K) (RatFunc.denom x) =
      algebraMap K[X] (RatFunc K) (RatFunc.num x) :=
    (eq_div_iff hβ).mp (RatFunc.num_div_denom x).symm
  set A := RatFunc.num x with hAdef
  set B := RatFunc.denom x with hBdef
  have hcB : (x ^ 3 + algebraMap K (RatFunc K) a * x ^ 2 + algebraMap K (RatFunc K) b * x) *
      algebraMap K[X] (RatFunc K) B ^ 3 = algebraMap K[X] (RatFunc K) A *
      (algebraMap K[X] (RatFunc K) A ^ 2 + algebraMap K (RatFunc K) a * algebraMap K[X] (RatFunc K) A *
        algebraMap K[X] (RatFunc K) B + algebraMap K (RatFunc K) b * algebraMap K[X] (RatFunc K) B ^ 2) := by
    rw [← hx]; ring
  have hA : A ≠ 0 := by
    intro h0
    have h1 : algebraMap K[X] (RatFunc K) A = 0 := by rw [h0, map_zero]
    rw [h1, zero_mul] at hcB
    exact hcx ((mul_eq_zero.mp hcB).resolve_right (pow_ne_zero 3 hβ))
  have hq : A ^ 2 + C a * A * B + C b * B ^ 2 ≠ 0 := by
    intro h0
    have h1 : algebraMap K[X] (RatFunc K) A ^ 2 + algebraMap K (RatFunc K) a *
        algebraMap K[X] (RatFunc K) A * algebraMap K[X] (RatFunc K) B +
        algebraMap K (RatFunc K) b * algebraMap K[X] (RatFunc K) B ^ 2 = 0 := by
      have := congrArg (algebraMap K[X] (RatFunc K)) h0
      simpa only [map_add, map_mul, map_pow, map_zero, b12hG6_amC] using this
    rw [h1, mul_zero] at hcB
    exact hcx ((mul_eq_zero.mp hcB).resolve_right (pow_ne_zero 3 hβ))
  have h4K : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have h4 : (4 : RatFunc K) ≠ 0 := by
    have := (map_ne_zero (algebraMap K (RatFunc K))).mpr h4K
    rwa [map_ofNat] at this
  have hDn : algebraMap K[X] (RatFunc K) (C 4 * A * B * (A ^ 2 + C a * A * B + C b * B ^ 2)) ≠ 0 := by
    refine RatFunc.algebraMap_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ hA) hB) hq)
    rwa [Ne, C_eq_zero]
  have ex : (x ^ 2 - algebraMap K (RatFunc K) b) ^ 2 / (4 * (x ^ 3 + algebraMap K (RatFunc K) a * x ^ 2 +
      algebraMap K (RatFunc K) b * x)) = algebraMap K[X] (RatFunc K) ((A ^ 2 - C b * B ^ 2) ^ 2) /
      algebraMap K[X] (RatFunc K) (C 4 * A * B * (A ^ 2 + C a * A * B + C b * B ^ 2)) := by
    rw [div_eq_div_iff (mul_ne_zero h4 hcx) hDn]
    simp only [map_add, map_mul, map_pow, map_sub, b12hG6_amC, map_ofNat]
    rw [← hx]; ring
  rw [ex, b12hG6_dbl_deg a b h2 hb hab A B hB hAB hA hq]
theorem b12hG6_le {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (hF : F ≠ 0)
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hab : a ^ 2 - 4 * b ≠ 0)
    (Dp : W.Point → ℕ) (hDp0 : Dp 0 = 0)
    (hDps : ∀ u v h, Dp (WeierstrassCurve.Affine.Point.some u v h) = (max (RatFunc.num (u / F)).natDegree (RatFunc.denom (u / F)).natDegree))
    (P Q : W.Point) : Dp (P + Q) + Dp (P - Q) ≤ 2 * Dp P + 2 * Dp Q := by
  have hF0 : F ≠ 0 := hF
  have hneg := b12hG6_Dneg a b F hF W hW Dp hDps
  have hdbl := b12hG6_Ddbl a b F hF W hW h2 hb hab Dp hDp0 hDps
  by_cases hP : P = 0
  · rw [hP, zero_add, zero_sub, hneg]; omega
  by_cases hQ : Q = 0
  · rw [hQ, add_zero, sub_zero]; omega
  by_cases hPQ : P = Q
  · rw [hPQ, sub_self, hDp0, hdbl]; omega
  by_cases hPQ' : P = -Q
  · rw [hPQ', neg_add_cancel, hDp0, show -Q - Q = -(Q + Q) by abel]
    simp only [hneg, hdbl]; omega
  obtain ⟨x1, g1, h1⟩ := b12hG6_tw_exists a b F hF W hW P hP
  obtain ⟨x2, g2, h2'⟩ := b12hG6_tw_exists a b F hF W hW Q hQ
  have hx : x1 ≠ x2 := by
    rintro rfl
    rcases b12hG6_tw_xeq a b F hF W hW P Q x1 g1 g2 h1 h2' with e | e
    · exact hPQ e
    · exact hPQ' e
  have hS : P + Q ≠ 0 := fun e => hPQ' (eq_neg_of_add_eq_zero_left e)
  have hD : P - Q ≠ 0 := fun e => hPQ (sub_eq_zero.mp e)
  obtain ⟨x3, g3, h3⟩ := b12hG6_tw_exists a b F hF W hW _ hS
  obtain ⟨x4, g4, h4⟩ := b12hG6_tw_exists a b F hF W hW _ hD
  obtain ⟨r1, r2⟩ := b12hG6_chord_sumprod a b F hF W hW P Q x1 g1 x2 g2 x3 g3 x4 g4 h1 h2' hx h3 h4
  rw [b12hG6_Dtw F hF0 W Dp hDps _ _ _ h1, b12hG6_Dtw F hF0 W Dp hDps _ _ _ h2',
    b12hG6_Dtw F hF0 W Dp hDps _ _ _ h3, b12hG6_Dtw F hF0 W Dp hDps _ _ _ h4]
  have hB1 : RatFunc.denom x1 ≠ 0 := RatFunc.denom_ne_zero x1
  have hB2 : RatFunc.denom x2 ≠ 0 := RatFunc.denom_ne_zero x2
  have hβ1 : algebraMap K[X] (RatFunc K) (RatFunc.denom x1) ≠ 0 := RatFunc.algebraMap_ne_zero hB1
  have hβ2 : algebraMap K[X] (RatFunc K) (RatFunc.denom x2) ≠ 0 := RatFunc.algebraMap_ne_zero hB2
  have hx1 : x1 * algebraMap K[X] (RatFunc K) (RatFunc.denom x1) =
      algebraMap K[X] (RatFunc K) (RatFunc.num x1) :=
    (eq_div_iff hβ1).mp (RatFunc.num_div_denom x1).symm
  have hx2 : x2 * algebraMap K[X] (RatFunc K) (RatFunc.denom x2) =
      algebraMap K[X] (RatFunc K) (RatFunc.num x2) :=
    (eq_div_iff hβ2).mp (RatFunc.num_div_denom x2).symm
  set A1 := RatFunc.num x1 with hA1def
  set B1 := RatFunc.denom x1 with hB1def
  set A2 := RatFunc.num x2 with hA2def
  set B2 := RatFunc.denom x2 with hB2def
  set d1 := max A1.natDegree B1.natDegree with hd1
  set d2 := max A2.natDegree B2.natDegree with hd2
  have dA1 : A1.natDegree ≤ d1 := le_max_left _ _
  have dB1 : B1.natDegree ≤ d1 := le_max_right _ _
  have dA2 : A2.natDegree ≤ d2 := le_max_left _ _
  have dB2 : B2.natDegree ≤ d2 := le_max_right _ _
  have du : (A1 * B2).natDegree ≤ d1 + d2 := natDegree_mul_le_of_le dA1 dB2
  have dv : (A2 * B1).natDegree ≤ d1 + d2 := by
    have := natDegree_mul_le_of_le dA2 dB1; omega
  have dw : (A1 * A2).natDegree ≤ d1 + d2 := natDegree_mul_le_of_le dA1 dA2
  have dt : (B1 * B2).natDegree ≤ d1 + d2 := natDegree_mul_le_of_le dB1 dB2
  have dW0 : ((A1 * B2 - A2 * B1) ^ 2).natDegree ≤ 2 * (d1 + d2) := by
    have := natDegree_pow_le_of_le 2 (natDegree_sub_le_of_le du dv)
    rw [max_self] at this; exact this
  have dW2 : ((A1 * A2 - C b * (B1 * B2)) ^ 2).natDegree ≤ 2 * (d1 + d2) := by
    have := natDegree_pow_le_of_le 2 (natDegree_sub_le_of_le dw ((natDegree_C_mul_le b _).trans dt))
    rw [max_self] at this; exact this
  have dW1 : (C 2 * ((A1 * A2 + C b * (B1 * B2)) * (A1 * B2 + A2 * B1) +
      C (2 * a) * (A1 * A2) * (B1 * B2))).natDegree ≤ 2 * (d1 + d2) := by
    refine (natDegree_C_mul_le _ _).trans ?_
    have e1 : (A1 * A2 + C b * (B1 * B2)).natDegree ≤ d1 + d2 :=
      natDegree_add_le_of_degree_le dw ((natDegree_C_mul_le b _).trans dt)
    have e2 : (A1 * B2 + A2 * B1).natDegree ≤ d1 + d2 := natDegree_add_le_of_degree_le du dv
    have e3 := natDegree_mul_le_of_le e1 e2
    have e4 : (C (2 * a) * (A1 * A2) * (B1 * B2)).natDegree ≤ d1 + d2 + (d1 + d2) :=
      natDegree_mul_le_of_le ((natDegree_C_mul_le _ _).trans dw) dt
    have := natDegree_add_le_of_degree_le e3 e4
    omega
  have hW0 : (A1 * B2 - A2 * B1) ^ 2 ≠ 0 := by
    refine pow_ne_zero 2 (sub_ne_zero.mpr fun e => hx ?_)
    have e' := congrArg (algebraMap K[X] (RatFunc K)) e
    simp only [map_mul] at e'
    rw [← hx1, ← hx2] at e'
    have : (x1 - x2) * (algebraMap K[X] (RatFunc K) B1 * algebraMap K[X] (RatFunc K) B2) = 0 := by
      linear_combination e'
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (mul_ne_zero hβ1 hβ2))
  have k1 : algebraMap K[X] (RatFunc K) ((A1 * B2 - A2 * B1) ^ 2) * (x3 + x4) =
      algebraMap K[X] (RatFunc K) (C 2 * ((A1 * A2 + C b * (B1 * B2)) * (A1 * B2 + A2 * B1) +
        C (2 * a) * (A1 * A2) * (B1 * B2))) := by
    simp only [map_add, map_mul, map_pow, map_sub, b12hG6_amC, map_ofNat]
    rw [← hx1, ← hx2]
    linear_combination (algebraMap K[X] (RatFunc K) B1 ^ 2 * algebraMap K[X] (RatFunc K) B2 ^ 2) * r1
  have k2 : algebraMap K[X] (RatFunc K) ((A1 * B2 - A2 * B1) ^ 2) * (x3 * x4) =
      algebraMap K[X] (RatFunc K) ((A1 * A2 - C b * (B1 * B2)) ^ 2) := by
    simp only [map_add, map_mul, map_pow, map_sub, b12hG6_amC, map_ofNat]
    rw [← hx1, ← hx2]
    linear_combination (algebraMap K[X] (RatFunc K) B1 ^ 2 * algebraMap K[X] (RatFunc K) B2 ^ 2) * r2
  have := b12hG6_pair x3 x4 _ _ _ hW0 k1 k2 (2 * (d1 + d2)) dW0 dW1 dW2
  omega
theorem b12h_parallelogram3 {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (hF : F ≠ 0)
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hab : a ^ 2 - 4 * b ≠ 0)
    (Dp : W.Point → ℕ) (hDp0 : Dp 0 = 0)
    (hDps : ∀ u v h, Dp (WeierstrassCurve.Affine.Point.some u v h) = (max (RatFunc.num (u / F)).natDegree (RatFunc.denom (u / F)).natDegree)) :
    ∀ P Q : W.Point, Dp (P + Q) + Dp (P - Q) = 2 * Dp P + 2 * Dp Q := by
  intro P Q
  have hdbl := b12hG6_Ddbl a b F hF W hW h2 hb hab Dp hDp0 hDps
  have hle := b12hG6_le a b F hF W hW h2 hb hab Dp hDp0 hDps
  have k1 := hle P Q
  have k2 := hle (P + Q) (P - Q)
  rw [show P + Q + (P - Q) = P + P by abel, show P + Q - (P - Q) = Q + Q by abel, hdbl, hdbl] at k2
  omega
end
section
open Finset
open Polynomial
end
end
section
open Finset
end
section
open Finset
end
section
open Finset
end
section
open Finset
end
section
open Finset
end
section
open Finset
end
section
open Finset
end
section
open Finset
theorem b12hA3_lin (f : ℤ → ℤ) (hf : ∀ k, f (k + 1) + f (k - 1) = 2 * f k) (h0 : f 0 = 0)
    (h1 : f 1 = 0) : ∀ k, f k = 0 := by
  have key : ∀ k : ℤ, f k = 0 ∧ f (k + 1) = 0 := by
    intro k
    induction k using Int.induction_on with
    | zero => exact ⟨h0, by simpa using h1⟩
    | succ i ih =>
      refine ⟨ih.2, ?_⟩
      have := hf ((i : ℤ) + 1)
      simp only [add_sub_cancel_right] at this
      linarith [ih.1, ih.2]
    | pred i ih =>
      have := hf (-(i : ℤ))
      refine ⟨by linarith [ih.1, ih.2], ?_⟩
      simpa using ih.1
  exact fun k => (key k).1
theorem b12h_lattice3 (q : ℤ → ℤ → ℤ)
    (hq : ∀ m n m' n' : ℤ, q (m + m') (n + n') + q (m - m') (n - n') = 2 * q m n + 2 * q m' n')
    (h10 : q 1 0 = 2) (h01 : q 0 1 = 2) (h11 : q 1 1 ≤ 5) (h1m : q 1 (-1) ≤ 3) :
    ∀ m n : ℤ, q m n = 2 * m ^ 2 + m * n + 2 * n ^ 2 := by
  have h00 : q 0 0 = 0 := by have := hq 0 0 0 0; simp at this; linarith
  have hsum := hq 1 0 0 1
  simp only [add_zero, zero_add, sub_zero, zero_sub] at hsum
  have e11 : q 1 1 = 5 := by linarith
  have hm : ∀ n : ℤ, ∀ m : ℤ, (fun k => q k n - (2 * k ^ 2 + k * n + 2 * n ^ 2)) (m + 1) +
      (fun k => q k n - (2 * k ^ 2 + k * n + 2 * n ^ 2)) (m - 1) =
      2 * (fun k => q k n - (2 * k ^ 2 + k * n + 2 * n ^ 2)) m := by
    intro n m
    have := hq m n 1 0
    simp only [add_zero, sub_zero] at this
    simp only
    linear_combination this + 2 * h10
  have r0 := b12hA3_lin (fun k => q k 0 - (2 * k ^ 2 + k * 0 + 2 * (0:ℤ) ^ 2)) (hm 0)
    (by norm_num [h00]) (by norm_num [h10])
  have r1 := b12hA3_lin (fun k => q k 1 - (2 * k ^ 2 + k * 1 + 2 * (1:ℤ) ^ 2)) (hm 1)
    (by norm_num [h01]) (by norm_num [e11])
  intro m n
  have hn : ∀ k : ℤ, (fun k => q m k - (2 * m ^ 2 + m * k + 2 * k ^ 2)) (k + 1) +
      (fun k => q m k - (2 * m ^ 2 + m * k + 2 * k ^ 2)) (k - 1) =
      2 * (fun k => q m k - (2 * m ^ 2 + m * k + 2 * k ^ 2)) k := by
    intro k
    have := hq m k 0 1
    simp only [add_zero, sub_zero] at this
    simp only
    linear_combination this + 2 * h01
  have r := b12hA3_lin (fun k => q m k - (2 * m ^ 2 + m * k + 2 * k ^ 2)) hn
    (by simpa using r0 m) (by simpa using r1 m) n
  beta_reduce at r
  linarith
end
section
open Finset
end
section
open Finset
end
section
open Finset
end
section
open Finset
end
theorem b12h_lat_glue3 {G : Type*} [AddCommGroup G] (Dp : G → ℕ)
    (hpar : ∀ P Q : G, Dp (P + Q) + Dp (P - Q) = 2 * Dp P + 2 * Dp Q)
    (P1 P2 : G) (h1 : Dp P1 = 2) (h2 : Dp P2 = 2) (hpm : Dp (P1 + P2) ≤ 5)
    (hmm : Dp (P1 - P2) ≤ 3) :
    ∀ m n : ℤ, (Dp (m • P1 + n • P2) : ℤ) = 2 * m ^ 2 + m * n + 2 * n ^ 2 := by
  refine b12h_lattice3 (fun m n => (Dp (m • P1 + n • P2) : ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro m n m' n'
    have e1 : (m + m') • P1 + (n + n') • P2 = (m • P1 + n • P2) + (m' • P1 + n' • P2) := by
      rw [add_zsmul, add_zsmul]; abel
    have e2 : (m - m') • P1 + (n - n') • P2 = (m • P1 + n • P2) - (m' • P1 + n' • P2) := by
      rw [sub_zsmul, sub_zsmul]; abel
    simp only [e1, e2]
    have h := hpar (m • P1 + n • P2) (m' • P1 + n' • P2)
    exact_mod_cast h
  · simp [h1]
  · simp [h2]
  · show (Dp ((1 : ℤ) • P1 + (1 : ℤ) • P2) : ℤ) ≤ 5
    rw [one_zsmul, one_zsmul]
    exact_mod_cast hpm
  · show (Dp ((1 : ℤ) • P1 + (-1 : ℤ) • P2) : ℤ) ≤ 3
    rw [one_zsmul, neg_one_zsmul, ← sub_eq_add_neg]
    exact_mod_cast hmm
theorem b12h_side3 {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K) (hF : F ≠ 0)
    (W : WeierstrassCurve.Affine (RatFunc K)) (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hab : a ^ 2 - 4 * b ≠ 0)
    (Dp : W.Point → ℕ) (hDp0 : Dp 0 = 0)
    (hDps : ∀ u v h, Dp (WeierstrassCurve.Affine.Point.some u v h) = (max (RatFunc.num (u / F)).natDegree (RatFunc.denom (u / F)).natDegree))
    (P1 P2 : W.Point) (h1 : Dp P1 = 2) (h2' : Dp P2 = 2) (hpm : Dp (P1 + P2) ≤ 5)
    (hmm : Dp (P1 - P2) ≤ 3) :
    (∀ v w : ℤ × ℤ, (v.1 • P1 + v.2 • P2) = (w.1 • P1 + w.2 • P2) → v = w) ∧
    (∀ (v : ℤ × ℤ) (x g : RatFunc K), (∃ h, (v.1 • P1 + v.2 • P2) = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h) →
      (((max (RatFunc.num (x)).natDegree (RatFunc.denom (x)).natDegree) : ℕ) : ℤ) = 2 * v.1 ^ 2 + v.1 * v.2 + 2 * v.2 ^ 2) := by
  have hpar := b12h_parallelogram3 a b F hF W hW h2 hb hab Dp hDp0 hDps
  have hlat := b12h_lat_glue3 Dp hpar P1 P2 h1 h2' hpm hmm
  refine ⟨fun v w hvw => ?_, fun v x g hxg => ?_⟩
  · have hz : (v - w).1 • P1 + (v - w).2 • P2 = 0 := by
      have e : (v - w).1 • P1 + (v - w).2 • P2 = (v.1 • P1 + v.2 • P2) - (w.1 • P1 + w.2 • P2) := by
        rw [Prod.fst_sub, Prod.snd_sub, sub_zsmul, sub_zsmul]; abel
      rw [e, hvw, sub_self]
    have h := hlat (v - w).1 (v - w).2
    rw [hz, hDp0, Nat.cast_zero] at h
    have hb' : (v - w).2 ^ 2 = 0 := le_antisymm
      (by nlinarith [sq_nonneg (4 * (v - w).1 + (v - w).2), sq_nonneg (v - w).2]) (sq_nonneg _)
    have e2 : (v - w).2 = 0 := (pow_eq_zero_iff two_ne_zero).mp hb'
    have ha : (v - w).1 ^ 2 = 0 := by
      rw [e2] at h
      nlinarith [sq_nonneg (v - w).1]
    have e1 : (v - w).1 = 0 := (pow_eq_zero_iff two_ne_zero).mp ha
    exact sub_eq_zero.mp (Prod.ext e1 e2)
  · obtain ⟨h, hQ⟩ := hxg
    have h' := hlat v.1 v.2
    rw [hQ, hDps, mul_div_cancel_left₀ _ hF] at h'
    exact h'


end OMA.B12glob3

theorem OMA.solution : OMA.R_oeis_a329478_R1_H3_R1_H2_R1_H3_R1.H1 := fun K _ _ => @OMA.B12glob3.b12h_side3 K _ _
