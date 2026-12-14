import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R3_H1_R2
import Mathlib

/-!
# Quadratic Twisting of Rational Elliptic Curve L-Functions

This file proves `H2` of
`WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R3.H1.R2`:
for every elliptic Weierstrass curve `E : WeierstrassCurve ℚ` and negative squarefree
integer `d < 0` satisfying `p ^ 3 ∣ 1 - d` at every prime `p ∣ 2 * Δ(E).num * ∏ denom(a_i)`,
the L-function of the quadratic twist
`E_d = ⟨0, d * E.b₂ / 4, 0, d ^ 2 * E.b₄ / 2, d ^ 3 * E.b₆ / 4⟩`
satisfies `E_d.LFunction n = jacobiSym n d.natAbs * E.LFunction n` for all `n : ℕ`.

## Proof Architecture
1. **Variable-change invariance of `localEulerFactor`** (adapted from
   `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R3.H4.R3`, Apache-2.0).
2. **Completion arithmetic & Hensel/Newton square root:** Over `ℚ_v = v.adicCompletion ℚ` at a
   prime `p` with `p ^ 3 ∣ 1 - d`, Newton iteration `u_{n+1} = (u_n + d / u_n) / 2` converges
   to a square root `u² = d` uniformly for both `p = 2` and odd `p`.
3. **Quadratic reciprocity & Euler-product twisting:** Since `d < 0` and `8 ∣ 1 - d`, we have
   `d.natAbs ≡ 7 [MOD 8]`, so `jacobiSym 2 d.natAbs = 1` and `jacobiSym p d.natAbs = legendreSym p d`
   for all odd primes `p`. Completely multiplicative character twisting distributes over `eulerProduct`.
4. **3-case local Euler factor equality:**
   - Case 1 (`p ∣ 2 * Δ.num * ∏ denom(a_i)`): `E_d` and `E` are `VariableChange`-isomorphic over `ℚ_v`,
     and `jacobiSym p d.natAbs = 1`.
   - Case 2 (odd good prime `p ∤ d.natAbs`): Both `E` and `E_d` are minimal with good reduction;
     Legendre-symbol point counting gives `a_p(E_d) = legendreSym p d * a_p(E)`.
   - Case 3 (odd good prime `p ∣ d.natAbs`): `v_p(Δ(E_d)) = 6 < 12` forces `E_d` to be minimal
     with additive reduction (`v_p(c₄(E_d)) ≥ 2 > 0`), so `localEulerFactor = 1` matching `jacobiSym p d.natAbs = 0`.
-/

namespace QuadTwistLFunc

section
open WeierstrassCurve WeierstrassCurve.Affine
private theorem points_map_equiv {K F : Type*} [Field K] [Field F] [DecidableEq K] [DecidableEq F]
    (e : K ≃+* F) (E : Affine K) :
    Nonempty (E.Point ≃+ (E.map e.toRingHom).toAffine.Point) := by
  let : Algebra K F := e.toRingHom.toAlgebra
  let f := Point.map (W' := E) (Algebra.ofId K F)
  have hb : Function.Bijective f := by
    refine ⟨Point.map_injective _, ?_⟩
    rintro (_ | ⟨x, y, h⟩)
    · exact ⟨0, rfl⟩
    · obtain ⟨x, rfl⟩ := e.surjective x
      obtain ⟨y, rfl⟩ := e.surjective y
      exact ⟨.some x y ((E.baseChange_nonsingular (Algebra.ofId K F).injective ..).mp h), rfl⟩
  exact ⟨AddEquiv.ofBijective f hb⟩
end

section
open WeierstrassCurve IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum
open WithZero Multiplicative Polynomial

section

section DVRMinimal

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]


private lemma val_le_one_of_isIntegral (W : WeierstrassCurve K) [IsIntegral R W] :
    valuation K (maximalIdeal R) W.a₁ ≤ 1 ∧
    valuation K (maximalIdeal R) W.a₂ ≤ 1 ∧
    valuation K (maximalIdeal R) W.a₃ ≤ 1 ∧
    valuation K (maximalIdeal R) W.a₄ ≤ 1 ∧
    valuation K (maximalIdeal R) W.a₆ ≤ 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← integralModel_a₁_eq R W]; exact valuation_le_one _ _
  · rw [← integralModel_a₂_eq R W]; exact valuation_le_one _ _
  · rw [← integralModel_a₃_eq R W]; exact valuation_le_one _ _
  · rw [← integralModel_a₄_eq R W]; exact valuation_le_one _ _
  · rw [← integralModel_a₆_eq R W]; exact valuation_le_one _ _

private lemma withZero_mul_lt_mul_left {a b c : ℤᵐ⁰} (ha : 0 < a) (hbc : b < c) :
    a * b < a * c := by
  obtain ⟨ua, hua⟩ := WithZero.ne_zero_iff_exists.mp ha.ne'
  obtain ⟨uc, huc⟩ := WithZero.ne_zero_iff_exists.mp (lt_of_le_of_lt zero_le hbc).ne'
  rw [← hua, ← huc]
  rcases eq_or_ne b 0 with rfl | hb
  · rw [mul_zero, ← WithZero.coe_mul]; exact WithZero.zero_lt_coe _
  · obtain ⟨ub, hub⟩ := WithZero.ne_zero_iff_exists.mp hb
    rw [← huc, ← hub] at hbc
    rw [← hub]
    rw [← WithZero.coe_mul, ← WithZero.coe_mul]
    exact WithZero.coe_lt_coe.mpr (mul_lt_mul_right (WithZero.coe_lt_coe.mp hbc) ua)

private lemma withZero_mul_lt_mul_right {a b c : ℤᵐ⁰} (hc : 0 < c) (hab : a < b) :
    a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact withZero_mul_lt_mul_left hc hab

private lemma withZero_pow_lt_pow {a : ℤᵐ⁰} (ha : 1 < a) {m n : ℕ} (hmn : m < n) :
    a ^ m < a ^ n := by
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  induction n with
  | zero => omega
  | succ n ih =>
    have hstep : a ^ n < a ^ (n + 1) := by
      rw [pow_succ]
      simpa using withZero_mul_lt_mul_left (pow_pos ha0 n) ha
    rcases Nat.lt_succ_iff_lt_or_eq.mp hmn with h | rfl
    · exact lt_trans (ih h) hstep
    · exact hstep

private lemma val_add_eq_of_lt_left {v : Valuation K ℤᵐ⁰} {x y : K} (h : v x < v y) :
    v (x + y) = v y := by
  rw [add_comm]; exact v.map_add_eq_of_lt_left h

private lemma val_sub_eq_of_lt_left {v : Valuation K ℤᵐ⁰} {x y : K} (h : v x < v y) :
    v (x - y) = v y := by
  rw [sub_eq_add_neg, val_add_eq_of_lt_left (by simpa using h), v.map_neg]

private lemma val_sub_eq_of_lt_right {v : Valuation K ℤᵐ⁰} {x y : K} (h : v y < v x) :
    v (x - y) = v x := by
  rw [sub_eq_add_neg]; exact v.map_add_eq_of_lt_left (by simpa using h)

private lemma withZero_ofAdd_pow (z : ℤ) (n : ℕ) :
    (WithZero.coe (Multiplicative.ofAdd z) : ℤᵐ⁰) ^ n =
      WithZero.coe (Multiplicative.ofAdd ((n : ℤ) * z)) := by
  rw [← WithZero.coe_pow, ← ofAdd_nsmul, nsmul_eq_mul]

private lemma withZero_ofAdd_mul (a b : ℤ) :
    (WithZero.coe (Multiplicative.ofAdd a) : ℤᵐ⁰) * WithZero.coe (Multiplicative.ofAdd b) =
      WithZero.coe (Multiplicative.ofAdd (a + b)) := by
  rw [← WithZero.coe_mul, ← ofAdd_add]

/-- If `W` and `⟨1, r, s, t⟩ • W` are both integral over a DVR `R`, then `r, s, t` have
valuation `≤ 1` (Silverman VII.1.3(b), unit-scale part, valid in every residue characteristic). -/
private lemma val_rst_le_one {W : WeierstrassCurve K} [IsIntegral R W]
    {r s t : K} (hInt : IsIntegral R (VariableChange.mk 1 r s t • W)) :
    valuation K (maximalIdeal R) r ≤ 1 ∧
    valuation K (maximalIdeal R) s ≤ 1 ∧
    valuation K (maximalIdeal R) t ≤ 1 := by
  set v := valuation K (maximalIdeal R)
  obtain ⟨ha1, ha2, ha3, ha4, ha6⟩ := val_le_one_of_isIntegral (R := R) W
  obtain ⟨hb1, hb2, hb3, hb4, hb6⟩ := val_le_one_of_isIntegral (R := R) (VariableChange.mk 1 r s t • W)
  have hb2' : v (W.a₂ - s * W.a₁ + 3 * r - s ^ 2) ≤ 1 := by
    simpa [variableChange_a₂] using hb2
  have hb3' : v (W.a₃ + r * W.a₁ + 2 * t) ≤ 1 := by
    simpa [variableChange_a₃] using hb3
  have hb4' : v (W.a₄ - s * W.a₃ + 2 * r * W.a₂ - (t + r * s) * W.a₁ + 3 * r ^ 2 - 2 * s * t) ≤ 1 := by
    simpa [variableChange_a₄] using hb4
  have hb6' : v (W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 - t * W.a₃ - t ^ 2 - r * t * W.a₁) ≤ 1 := by
    simpa [variableChange_a₆] using hb6
  have hv2_le : v (2 : K) ≤ 1 := by
    have := valuation_le_one (K := K) (maximalIdeal R) (2 : R)
    simpa [map_ofNat] using this
  have hv3_le : v (3 : K) ≤ 1 := by
    have := valuation_le_one (K := K) (maximalIdeal R) (3 : R)
    simpa [map_ofNat] using this
  have hmul_le_left {x y : K} (hy : v y ≤ 1) : v (x * y) ≤ v x := by
    rw [map_mul]; exact mul_le_of_le_one_right' hy
  have hmul_le_right {x y : K} (hx : v x ≤ 1) : v (x * y) ≤ v y := by
    rw [map_mul]; exact mul_le_of_le_one_left' hx
  have hr : v r ≤ 1 := by
    by_contra hr_gt
    push Not at hr_gt
    set M := max (v r ^ 3) (v t ^ 2)
    have hM1 : (1 : ℤᵐ⁰) < M :=
      lt_of_lt_of_le (by simpa using withZero_pow_lt_pow hr_gt (by decide : 0 < 3)) (le_max_left _ _)
    have hr3_le : v r ^ 3 ≤ M := le_max_left _ _
    have ht2_le : v t ^ 2 ≤ M := le_max_right _ _
    have hr_lt_r3 : v r < v r ^ 3 := by simpa using withZero_pow_lt_pow hr_gt (by decide : 1 < 3)
    have hr2_lt_r3 : v r ^ 2 < v r ^ 3 := withZero_pow_lt_pow hr_gt (by decide : 2 < 3)
    have ht_lt_M : v t < M := by
      rcases le_or_gt (v t) 1 with ht1 | ht1
      · exact lt_of_le_of_lt ht1 hM1
      · exact lt_of_lt_of_le (by simpa using withZero_pow_lt_pow ht1 (by decide : 1 < 2)) ht2_le
    have hrt_lt_M : v r * v t < M := by
      by_contra hge
      push Not at hge
      have h6 : M ^ 6 ≤ (v r * v t) ^ 6 := pow_le_pow_left' hge 6
      have hpow : (v r * v t) ^ 6 = (v r ^ 3) ^ 2 * (v t ^ 2) ^ 3 := by
        rw [mul_pow, ← pow_mul, ← pow_mul]
      have h5 : (v r ^ 3) ^ 2 * (v t ^ 2) ^ 3 ≤ M ^ 5 := by
        calc (v r ^ 3) ^ 2 * (v t ^ 2) ^ 3
            ≤ M ^ 2 * M ^ 3 := mul_le_mul' (pow_le_pow_left' hr3_le 2) (pow_le_pow_left' ht2_le 3)
          _ = M ^ 5 := by rw [← pow_add]
      exact not_lt_of_ge (h6.trans (hpow ▸ h5)) (withZero_pow_lt_pow hM1 (by decide : 5 < 6))
    have hrest : v (W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ - t * W.a₃ - r * t * W.a₁) < M := by
      have t1 : v W.a₆ < M := lt_of_le_of_lt ha6 hM1
      have t2 : v (r * W.a₄) < M := lt_of_le_of_lt (hmul_le_left ha4) (lt_of_lt_of_le hr_lt_r3 hr3_le)
      have t3 : v (r ^ 2 * W.a₂) < M := by
        calc v (r ^ 2 * W.a₂) ≤ v (r ^ 2) := hmul_le_left ha2
          _ = v r ^ 2 := map_pow v r 2
          _ < M := lt_of_lt_of_le hr2_lt_r3 hr3_le
      have t4 : v (t * W.a₃) < M := lt_of_le_of_lt (hmul_le_left ha3) ht_lt_M
      have t5 : v (r * t * W.a₁) < M := by
        calc v (r * t * W.a₁) ≤ v (r * t) := hmul_le_left ha1
          _ = v r * v t := map_mul v r t
          _ < M := hrt_lt_M
      have h12 : v (W.a₆ + r * W.a₄) < M := lt_of_le_of_lt (v.map_add _ _) (max_lt t1 t2)
      have h123 : v (W.a₆ + r * W.a₄ + r ^ 2 * W.a₂) < M := lt_of_le_of_lt (v.map_add _ _) (max_lt h12 t3)
      have h1234 : v (W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ - t * W.a₃) < M :=
        lt_of_le_of_lt (v.map_sub _ _) (max_lt h123 t4)
      exact lt_of_le_of_lt (v.map_sub _ _) (max_lt h1234 t5)
    have hr3_eq_t2 : v r ^ 3 = v t ^ 2 := by
      by_contra hne
      have hdom : v (r ^ 3 - t ^ 2) = M := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · dsimp only [M]; rw [max_eq_right hlt.le]
          rw [← map_pow v t 2]
          exact val_sub_eq_of_lt_left (v := v) (x := r ^ 3) (y := t ^ 2) (by simpa [map_pow] using hlt)
        · dsimp only [M]; rw [max_eq_left hgt.le]
          rw [← map_pow v r 3]
          exact val_sub_eq_of_lt_right (v := v) (x := r ^ 3) (y := t ^ 2) (by simpa [map_pow] using hgt)
      have heq_a6 : W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 - t * W.a₃ - t ^ 2 - r * t * W.a₁ =
          (W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ - t * W.a₃ - r * t * W.a₁) + (r ^ 3 - t ^ 2) := by ring
      rw [heq_a6] at hb6'
      rw [val_add_eq_of_lt_left (hdom.symm ▸ hrest), hdom] at hb6'
      exact not_lt_of_ge hb6' hM1
    have hr_ne0 : v r ≠ 0 := (lt_trans zero_lt_one hr_gt).ne'
    have ht_ne0 : v t ≠ 0 := by
      intro ht0
      rw [ht0, zero_pow (by decide : 2 ≠ 0)] at hr3_eq_t2
      exact pow_ne_zero 3 hr_ne0 hr3_eq_t2
    obtain ⟨mr, hmr⟩ := WithZero.ne_zero_iff_exists.mp hr_ne0
    obtain ⟨mt, hmt⟩ := WithZero.ne_zero_iff_exists.mp ht_ne0
    set a : ℤ := Multiplicative.toAdd mr
    set b : ℤ := Multiplicative.toAdd mt
    have hvr : v r = WithZero.coe (Multiplicative.ofAdd a) := by simp [a, ← hmr]
    have hvt : v t = WithZero.coe (Multiplicative.ofAdd b) := by simp [b, ← hmt]
    have ha_pos : 0 < a := by
      have : (WithZero.coe (Multiplicative.ofAdd (0 : ℤ)) : ℤᵐ⁰) <
          WithZero.coe (Multiplicative.ofAdd a) := by simpa [← hvr] using hr_gt
      exact WithZero.coe_lt_coe.mp this
    have h3a2b : 3 * a = 2 * b := by
      rw [hvr, hvt, withZero_ofAdd_pow, withZero_ofAdd_pow] at hr3_eq_t2
      have h := Multiplicative.ofAdd.injective (WithZero.coe_inj.mp hr3_eq_t2)
      norm_num at h
      exact h
    set d : ℤ := b - a
    have hd_pos : 0 < d := by omega
    have ha_eq : a = 2 * d := by omega
    have hb_eq : b = 3 * d := by omega
    have hlt_ofAdd {x y : ℤ} (hxy : x < y) :
        (WithZero.coe (Multiplicative.ofAdd x) : ℤᵐ⁰) < WithZero.coe (Multiplicative.ofAdd y) :=
      WithZero.coe_lt_coe.mpr hxy
    have hs_le : v s ≤ WithZero.coe (Multiplicative.ofAdd d) := by
      by_contra hs_gt
      push Not at hs_gt
      have hs1 : (1 : ℤᵐ⁰) < v s := lt_trans (by simpa using hlt_ofAdd hd_pos) hs_gt
      have hs_lt_s2 : v s < v s ^ 2 := by simpa using withZero_pow_lt_pow hs1 (by decide : 1 < 2)
      have hr_lt_s2 : v r < v s ^ 2 := by
        have hpow_d : (WithZero.coe (Multiplicative.ofAdd d) : ℤᵐ⁰) ^ 2 =
            WithZero.coe (Multiplicative.ofAdd (2 * d)) := by
          rw [withZero_ofAdd_pow]; norm_num
        rw [hvr, ha_eq, ← hpow_d]
        exact pow_lt_pow_left₀ hs_gt zero_le (by decide : 2 ≠ 0)
      have h1_lt_s2 : (1 : ℤᵐ⁰) < v s ^ 2 := lt_trans hs1 hs_lt_s2
      have hrest2 : v (W.a₂ - s * W.a₁ + 3 * r) < v (s ^ 2) := by
        rw [map_pow]
        have c1 : v W.a₂ < v s ^ 2 := lt_of_le_of_lt ha2 h1_lt_s2
        have c2 : v (s * W.a₁) < v s ^ 2 := lt_of_le_of_lt (hmul_le_left ha1) hs_lt_s2
        have c3 : v (3 * r) < v s ^ 2 := lt_of_le_of_lt (hmul_le_right hv3_le) hr_lt_s2
        exact lt_of_le_of_lt (v.map_add _ _) (max_lt (lt_of_le_of_lt (v.map_sub _ _) (max_lt c1 c2)) c3)
      rw [val_sub_eq_of_lt_left hrest2, map_pow] at hb2'
      exact not_lt_of_ge hb2' h1_lt_s2
    rcases eq_or_lt_of_le hv2_le with hv2_eq | hv2_lt
    · have h2t : v (2 * t) = WithZero.coe (Multiplicative.ofAdd (3 * d)) := by
        rw [map_mul, hv2_eq, one_mul, hvt, hb_eq]
      have h1_lt_3d : (1 : ℤᵐ⁰) < WithZero.coe (Multiplicative.ofAdd (3 * d)) := by
        simpa using hlt_ofAdd (show (0 : ℤ) < 3 * d by omega)
      have hrest3 : v (W.a₃ + r * W.a₁) < v (2 * t) := by
        rw [h2t]
        refine lt_of_le_of_lt (v.map_add _ _) (max_lt (lt_of_le_of_lt ha3 h1_lt_3d) ?_)
        calc v (r * W.a₁) ≤ v r := hmul_le_left ha1
          _ = WithZero.coe (Multiplicative.ofAdd (2 * d)) := by rw [hvr, ha_eq]
          _ < WithZero.coe (Multiplicative.ofAdd (3 * d)) := hlt_ofAdd (by omega)
      rw [val_add_eq_of_lt_left hrest3, h2t] at hb3'
      exact not_lt_of_ge hb3' h1_lt_3d
    · have hv3_eq : v (3 : K) = 1 := by
        have h3 : (3 : K) = 2 + 1 := by norm_num
        rw [h3, val_add_eq_of_lt_left (by simpa using hv2_lt), map_one]
      have h3r2 : v (3 * r ^ 2) = WithZero.coe (Multiplicative.ofAdd (4 * d)) := by
        rw [map_mul, hv3_eq, one_mul, map_pow, hvr, ha_eq, withZero_ofAdd_pow]
        congr 2; ring
      have h1_lt_4d : (1 : ℤᵐ⁰) < WithZero.coe (Multiplicative.ofAdd (4 * d)) := by
        simpa using hlt_ofAdd (show (0 : ℤ) < 4 * d by omega)
      have h2st_lt : v (2 * s * t) < WithZero.coe (Multiplicative.ofAdd (4 * d)) := by
        rw [map_mul, map_mul]
        calc v 2 * v s * v t
            ≤ v 2 * WithZero.coe (Multiplicative.ofAdd d) * WithZero.coe (Multiplicative.ofAdd (3 * d)) := by
              rw [hvt, hb_eq]; exact mul_le_mul_left (mul_le_mul_right hs_le _) _
          _ = v 2 * WithZero.coe (Multiplicative.ofAdd (4 * d)) := by
              rw [mul_assoc, withZero_ofAdd_mul]; congr 3; ring
          _ < 1 * WithZero.coe (Multiplicative.ofAdd (4 * d)) :=
              withZero_mul_lt_mul_right (WithZero.zero_lt_coe _) hv2_lt
          _ = WithZero.coe (Multiplicative.ofAdd (4 * d)) := one_mul _
      have c1 : v W.a₄ < WithZero.coe (Multiplicative.ofAdd (4 * d)) := lt_of_le_of_lt ha4 h1_lt_4d
      have c2 : v (s * W.a₃) < WithZero.coe (Multiplicative.ofAdd (4 * d)) :=
        lt_of_le_of_lt (hmul_le_left ha3) (lt_of_le_of_lt hs_le (hlt_ofAdd (by omega)))
      have c3 : v (2 * r * W.a₂) < WithZero.coe (Multiplicative.ofAdd (4 * d)) := by
        calc v (2 * r * W.a₂) ≤ v (2 * r) := hmul_le_left ha2
          _ ≤ v r := hmul_le_right hv2_le
          _ = WithZero.coe (Multiplicative.ofAdd (2 * d)) := by rw [hvr, ha_eq]
          _ < _ := hlt_ofAdd (by omega)
      have c4 : v (t * W.a₁) < WithZero.coe (Multiplicative.ofAdd (4 * d)) := by
        calc v (t * W.a₁) ≤ v t := hmul_le_left ha1
          _ = WithZero.coe (Multiplicative.ofAdd (3 * d)) := by rw [hvt, hb_eq]
          _ < _ := hlt_ofAdd (by omega)
      have c5 : v (r * s * W.a₁) < WithZero.coe (Multiplicative.ofAdd (4 * d)) := by
        calc v (r * s * W.a₁) ≤ v (r * s) := hmul_le_left ha1
          _ = v r * v s := map_mul _ _ _
          _ ≤ WithZero.coe (Multiplicative.ofAdd (2 * d)) * WithZero.coe (Multiplicative.ofAdd d) := by
              rw [hvr, ha_eq]; exact mul_le_mul_right hs_le _
          _ = WithZero.coe (Multiplicative.ofAdd (3 * d)) := by
              rw [withZero_ofAdd_mul]; congr 2; ring
          _ < _ := hlt_ofAdd (by omega)
      have heq_a4 : W.a₄ - s * W.a₃ + 2 * r * W.a₂ - (t + r * s) * W.a₁ + 3 * r ^ 2 - 2 * s * t =
          (W.a₄ - s * W.a₃ + 2 * r * W.a₂ - t * W.a₁ - r * s * W.a₁ - 2 * s * t) + 3 * r ^ 2 := by ring
      rw [heq_a4] at hb4'
      have hrest4 : v (W.a₄ - s * W.a₃ + 2 * r * W.a₂ - t * W.a₁ - r * s * W.a₁ - 2 * s * t) < v (3 * r ^ 2) := by
        rw [h3r2]
        have u1 := lt_of_le_of_lt (v.map_sub _ _) (max_lt c1 c2)
        have u2 := lt_of_le_of_lt (v.map_add _ _) (max_lt u1 c3)
        have u3 := lt_of_le_of_lt (v.map_sub _ _) (max_lt u2 c4)
        have u4 := lt_of_le_of_lt (v.map_sub _ _) (max_lt u3 c5)
        exact lt_of_le_of_lt (v.map_sub _ _) (max_lt u4 h2st_lt)
      rw [val_add_eq_of_lt_left hrest4, h3r2] at hb4'
      exact not_lt_of_ge hb4' h1_lt_4d
  have ht : v t ≤ 1 := by
    by_contra ht_gt
    push Not at ht_gt
    have ht_lt_t2 : v t < v t ^ 2 := by simpa using withZero_pow_lt_pow ht_gt (by decide : 1 < 2)
    have h1_lt_t2 : (1 : ℤᵐ⁰) < v t ^ 2 := lt_trans ht_gt ht_lt_t2
    have hr2_le : v (r ^ 2) ≤ 1 := by rw [map_pow]; exact pow_le_one' hr 2
    have hr3_le : v (r ^ 3) ≤ 1 := by rw [map_pow]; exact pow_le_one' hr 3
    have hrest6 : v (W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 - t * W.a₃ - r * t * W.a₁) < v (t ^ 2) := by
      rw [map_pow]
      have c1 : v W.a₆ < v t ^ 2 := lt_of_le_of_lt ha6 h1_lt_t2
      have c2 : v (r * W.a₄) < v t ^ 2 := lt_of_le_of_lt ((hmul_le_left ha4).trans hr) h1_lt_t2
      have c3 : v (r ^ 2 * W.a₂) < v t ^ 2 := lt_of_le_of_lt ((hmul_le_left ha2).trans hr2_le) h1_lt_t2
      have c4 : v (r ^ 3) < v t ^ 2 := lt_of_le_of_lt hr3_le h1_lt_t2
      have c5 : v (t * W.a₃) < v t ^ 2 := lt_of_le_of_lt (hmul_le_left ha3) ht_lt_t2
      have c6 : v (r * t * W.a₁) < v t ^ 2 :=
        lt_of_le_of_lt ((hmul_le_left ha1).trans (hmul_le_right hr)) ht_lt_t2
      have u1 := lt_of_le_of_lt (v.map_add _ _) (max_lt c1 c2)
      have u2 := lt_of_le_of_lt (v.map_add _ _) (max_lt u1 c3)
      have u3 := lt_of_le_of_lt (v.map_add _ _) (max_lt u2 c4)
      have u4 := lt_of_le_of_lt (v.map_sub _ _) (max_lt u3 c5)
      exact lt_of_le_of_lt (v.map_sub _ _) (max_lt u4 c6)
    have heq6 : W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 - t * W.a₃ - t ^ 2 - r * t * W.a₁ =
        (W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 - t * W.a₃ - r * t * W.a₁) - t ^ 2 := by ring
    rw [heq6] at hb6'
    rw [val_sub_eq_of_lt_left hrest6, map_pow] at hb6'
    exact not_lt_of_ge hb6' h1_lt_t2
  have hs : v s ≤ 1 := by
    by_contra hs_gt
    push Not at hs_gt
    have hs_lt_s2 : v s < v s ^ 2 := by simpa using withZero_pow_lt_pow hs_gt (by decide : 1 < 2)
    have h1_lt_s2 : (1 : ℤᵐ⁰) < v s ^ 2 := lt_trans hs_gt hs_lt_s2
    have hrest2 : v (W.a₂ - s * W.a₁ + 3 * r) < v (s ^ 2) := by
      rw [map_pow]
      have c1 : v W.a₂ < v s ^ 2 := lt_of_le_of_lt ha2 h1_lt_s2
      have c2 : v (s * W.a₁) < v s ^ 2 := lt_of_le_of_lt (hmul_le_left ha1) hs_lt_s2
      have c3 : v (3 * r) < v s ^ 2 := lt_of_le_of_lt ((hmul_le_right hv3_le).trans hr) h1_lt_s2
      exact lt_of_le_of_lt (v.map_add _ _) (max_lt (lt_of_le_of_lt (v.map_sub _ _) (max_lt c1 c2)) c3)
    rw [val_sub_eq_of_lt_left hrest2, map_pow] at hb2'
    exact not_lt_of_ge hb2' h1_lt_s2
  exact ⟨hr, hs, ht⟩

end DVRMinimal
end
end

section
open WeierstrassCurve IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum
private lemma dominating_disc {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K) [IsMinimal R W]
    (C : VariableChange K) [IsIntegral R (C • W)] :
    valuation K (maximalIdeal R) (C • W).Δ ≤ valuation K (maximalIdeal R) W.Δ := by
  have h := (maximalFor_iff_forall_gt.mp (IsMinimal.val_Δ_maximal (R := R) (W := W))).2
  have hle : valuation_Δ_aux R (C • W) ≤ valuation_Δ_aux R ((1 : VariableChange K) • W) :=
    le_of_not_gt (fun hh ↦ h hh inferInstance)
  rw [one_smul] at hle
  change (valuation_Δ_aux R (C • W) : WithZero (Multiplicative ℤ)) ≤
    (valuation_Δ_aux R W : WithZero (Multiplicative ℤ)) at hle
  simpa only [valuation_Δ_aux_eq_of_isIntegral] using hle

private lemma minimal_of_dominating_disc {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K) [IsIntegral R W]
    (h : ∀ (C : VariableChange K) [IsIntegral R (C • W)],
      valuation K (maximalIdeal R) (C • W).Δ ≤ valuation K (maximalIdeal R) W.Δ) :
    IsMinimal R W := by
  constructor
  apply maximalFor_iff_forall_gt.mpr
  simp only [one_smul]
  refine ⟨inferInstance, fun C hc hi ↦ ?_⟩
  have := hi
  apply (h C).not_gt
  change (valuation_Δ_aux R W : WithZero (Multiplicative ℤ)) <
    (valuation_Δ_aux R (C • W) : WithZero (Multiplicative ℤ)) at hc
  simpa only [valuation_Δ_aux_eq_of_isIntegral] using hc

private lemma integral_map {R S K F : Type*} [CommRing R] [CommRing S] [Field K] [Field F]
    [Algebra R K] [Algebra S F] (d : R ≃+* S) (e : K ≃+* F)
    (hc : ∀ x, e (algebraMap R K x) = algebraMap S F (d x))
    (W : WeierstrassCurve K) [IsIntegral R W] : IsIntegral S (W.map e.toRingHom) := by
  obtain ⟨I, rfl⟩ := IsIntegral.integral (R := R) (W := W)
  refine ⟨I.map d.toRingHom, ?_⟩
  change I.map (e.toRingHom.comp (algebraMap R K)) = I.map ((algebraMap S F).comp d.toRingHom)
  congr 1
  exact RingHom.ext hc

private lemma minimal_map {R S K F : Type*} [CommRing R] [CommRing S] [Field K] [Field F]
    [IsDomain R] [IsDiscreteValuationRing R] [IsDomain S] [IsDiscreteValuationRing S]
    [Algebra R K] [IsFractionRing R K] [Algebra S F] [IsFractionRing S F]
    (d : R ≃+* S) (e : K ≃+* F)
    (hc : ∀ x, e (algebraMap R K x) = algebraMap S F (d x))
    (hv : ∀ x, valuation F (maximalIdeal S) (e x) = valuation K (maximalIdeal R) x)
    (W : WeierstrassCurve K) [IsMinimal R W] : IsMinimal S (W.map e.toRingHom) := by
  have := integral_map d e hc W
  apply minimal_of_dominating_disc
  intro C hI
  let B := C.map e.symm.toRingHom
  have hB : B.map e.toRingHom = C := by simp [B, VariableChange.map_map]
  have hh : (B • W).map e.toRingHom = C • W.map e.toRingHom := by
    rw [← map_variableChange, hB]
  have hci (x : S) : e.symm (algebraMap S F x) = algebraMap R K (d.symm x) :=
    e.injective (by simp [hc])
  have : IsIntegral R (B • W) := by
    have hh' := integral_map d.symm e.symm hci (C • W.map e.toRingHom)
    rw [← hh, WeierstrassCurve.map_map] at hh'
    simpa using hh'
  rw [← hh, map_Δ, map_Δ]
  exact (hv _).le.trans ((dominating_disc W B).trans (hv _).symm.le)
end

section
open WeierstrassCurve IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum WithZero
/-- Two minimal equations for an elliptic curve differ by an integral change of variables. -/
lemma lift_minimal_change {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K) [W.IsElliptic]
    [IsMinimal R W] (C : VariableChange K) [IsMinimal R (C • W)] :
    ∃ B : VariableChange R, B.map (algebraMap R K) = C := by
  let v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  have hle := dominating_disc (R := R) W C
  have : IsIntegral R (C⁻¹ • (C • W)) := by simpa using (inferInstance : IsIntegral R W)
  have hge := dominating_disc (R := R) (C • W) C⁻¹
  have he : v (C • W).Δ = v W.Δ := le_antisymm hle (by simpa using hge)
  have hz : v W.Δ ≠ 0 := (Valuation.ne_zero_iff _).mpr W.Δ'.ne_zero
  rw [variableChange_Δ, map_mul, map_pow] at he
  have hp : v (↑C.u⁻¹ : K) ^ 12 = 1 := mul_right_cancel₀ hz (he.trans (one_mul _).symm)
  have hu : v (↑C.u : K) = 1 := by
    have := (pow_eq_one_iff_of_nonneg zero_le (by decide : 12 ≠ 0)).mp hp
    simpa [Units.val_inv_eq_inv_val] using this
  have hu' : (↑C.u : K) ∈ MonoidHom.mker v := hu
  rw [show MonoidHom.mker v = _ from mker_valuation_eq_isUnitSubmonoid] at hu'
  obtain ⟨a, ha, h⟩ := hu'
  let b := (show IsUnit a from ha).unit
  have hb : Units.map (algebraMap R K).toMonoidHom b = C.u := Units.ext h
  have hbval : algebraMap R K (b : R) = (C.u : K) := h
  let B := VariableChange.mk b⁻¹ 0 0 0
  let C₀ := VariableChange.mk 1 C.r C.s C.t
  have hmul : B.map (algebraMap R K) * C = C₀ := by
    ext <;> simp [B, C₀, VariableChange.mul_def, hbval]
  have hI : IsIntegral R (C₀ • W) := by
    use B • (C • W).integralModel R
    rw [← hmul, mul_smul]
    exact (congrArg ((B.map (algebraMap R K)) • ·) (baseChange_integralModel_eq R (C • W)).symm).trans
      (map_variableChange _ _ _)
  obtain ⟨hr, hs, ht⟩ := val_rst_le_one hI
  obtain ⟨r, hr⟩ := exists_lift_of_le_one hr
  obtain ⟨s, hs⟩ := exists_lift_of_le_one hs
  obtain ⟨t, ht⟩ := exists_lift_of_le_one ht
  exact ⟨⟨b,r,s,t⟩, VariableChange.ext hb hr hs ht⟩
end

section
open WeierstrassCurve WeierstrassCurve.VariableChange
/-- The affine coordinate bijection, adapted from atlas-lean’s VariableChangePoint
(at commit 805f71dcbadd), preserves the point count in good reduction. -/
private lemma card_change {F : Type*} [Field F] (D : VariableChange F) (W : WeierstrassCurve F)
    [W.IsElliptic] : Nat.card (D • W).toAffine.Point = Nat.card W.toAffine.Point := by
  let f (C : VariableChange F) (p : F × F) : F × F :=
    (C.u ^ 2 * p.1 + C.r, C.u ^ 3 * p.2 + C.u ^ 2 * C.s * p.1 + C.t)
  have mul (A B : VariableChange F) (p) : f (A * B) p = f B (f A p) := by
    ext <;> simp only [f, mul_def, Units.val_mul] <;> ring
  have one (p) : f 1 p = p := by ext <;> simp [f, one_def]
  let g : F × F ≃ F × F := ⟨f D, f D⁻¹,
    fun p ↦ by rw [← mul, mul_inv_cancel, one],
    fun p ↦ by rw [← mul, inv_mul_cancel, one]⟩
  have he (p : F × F) : (D • W).toAffine.Equation p.1 p.2 ↔
      W.toAffine.Equation (g p).1 (g p).2 := by
    rcases p with ⟨x, y⟩
    change (D • W).toAffine.Equation x y ↔ W.toAffine.Equation
      (D.u ^ 2 * x + D.r) (D.u ^ 3 * y + D.u ^ 2 * D.s * x + D.t)
    rw [(D • W).toAffine.equation_iff_variableChange, W.toAffine.equation_iff_variableChange,
      ← mul_smul]
    simp only [Affine.equation_zero, variableChange_a₆, mul_def, one_mul, mul_zero, zero_add,
      Units.val_inv_eq_inv_val, inv_pow, mul_eq_zero, inv_eq_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, pow_eq_zero_iff, Units.ne_zero, false_or, inv_one, Units.val_one, one_pow]
    constructor <;> intro h <;> ring_nf at h ⊢ <;> exact h
  exact Nat.card_congr ((D • W).toAffine.pointEquiv.trans
    ((g.subtypeEquiv he).optionCongr.trans W.toAffine.pointEquiv.symm))
end

section
open WeierstrassCurve Polynomial
private lemma split_change {F : Type*} [Field F] (V : VariableChange F) (W : WeierstrassCurve F) :
    let Q := fun I : WeierstrassCurve F ↦ C I.c₄ * X ^ 2 + C (I.a₁ * I.c₄) * X -
      C (54 * I.b₆ - 3 * I.b₂ * I.b₄ + I.a₂ * I.c₄)
    (Q W).Splits → (Q (V • W)).Splits := by
  intro Q h
  let u : F := V.u
  let j : F := ↑V.u⁻¹
  have hju : j * u = 1 := V.u.inv_mul
  let T := C u * X + C V.s
  have ht : T.natDegree ≤ 1 := by
    dsimp [T]; compute_degree
  have hconst : 54 * (V • W).b₆ - 3 * (V • W).b₂ * (V • W).b₄ + (V • W).a₂ * (V • W).c₄ =
      j ^ 6 * (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄ - V.s * W.a₁ * W.c₄ - V.s ^ 2 * W.c₄) := by
    simp only [variableChange_b₆, variableChange_b₂, variableChange_b₄, variableChange_a₂,
      c₄, j]
    ring
  have hEq : Q (V • W) = C (j ^ 6) * (Q W).comp T := by
    dsimp only [Q]
    rw [hconst]
    simp only [ofNat_comp, map_ofNat, variableChange_c₄, variableChange_a₁, ← show j = (↑V.u⁻¹ : F) from rfl,
      add_comp, mul_comp, sub_comp, pow_comp, C_comp, X_comp, T, map_pow, map_sub, map_mul, map_add]
    have hj : (C j : F[X]) * C u = 1 := by rw [← map_mul, hju, map_one]
    linear_combination (norm := ring) -(C j ^ 4 * C W.c₄ * X ^ 2 *
      (C j * C u + 1) + C j ^ 5 * (C W.a₁ + 2 * C V.s) * C W.c₄ * X) * hj
  rw [hEq]
  exact (h.comp_of_natDegree_le_one ht).C_mul _
end

section
open WeierstrassCurve IsLocalRing Polynomial
section
variable {R S K F : Type*} [CommRing R] [CommRing S] [Field K] [Field F]
    [IsDomain R] [IsDiscreteValuationRing R] [IsDomain S] [IsDiscreteValuationRing S]
    [Algebra R K] [IsFractionRing R K] [Algebra S F] [IsFractionRing S F]
lemma reduction_eq_change (d : R ≃+* S) (e : K ≃+* F)
    (hc : ∀ x, e (algebraMap R K x) = algebraMap S F (d x))
    (A : WeierstrassCurve K) (T : WeierstrassCurve F) [IsMinimal R A] [IsMinimal S T]
    (B : VariableChange S) (hB : B.map (algebraMap S F) • A.map e.toRingHom = T) :
    T.reduction S = B.map (residue S) • (A.reduction R).map (ResidueField.mapEquiv d).toRingHom := by
  have hI : T.integralModel S = B • (A.integralModel R).map d.toRingHom := by
    apply WeierstrassCurve.map_injective (IsFractionRing.injective S F)
    change (T.integralModel S).baseChange F = (B • (A.integralModel R).map d.toRingHom).map (algebraMap S F)
    rw [baseChange_integralModel_eq, ← hB, ← map_variableChange]
    congr 1
    calc A.map e.toRingHom = ((A.integralModel R).baseChange K).map e.toRingHom := by
          rw [baseChange_integralModel_eq]
      _ = _ := congrArg (A.integralModel R).map
          (show e.toRingHom.comp (algebraMap R K) = (algebraMap S F).comp d.toRingHom from RingHom.ext hc)
  unfold reduction
  rw [hI, ← map_variableChange]
  rfl

private lemma mult_iff_red (A : WeierstrassCurve K) [IsMinimal R A] :
    HasMultiplicativeReduction R A ↔ (A.reduction R).Δ = 0 ∧ (A.reduction R).c₄ ≠ 0 := by
  rw [hasMultiplicativeReduction_iff]
  simp only [show IsMinimal R A from inferInstance, true_and, reduction, map_Δ, map_c₄,
    residue_eq_zero_iff, ← integralModel_Δ_eq R A, ← integralModel_c₄_eq R A,
    IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem,
    IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem]
  rw [ne_eq, residue_eq_zero_iff]
  rfl

private lemma split_iff_red (A : WeierstrassCurve K) [IsMinimal R A] :
    let I := A.reduction R
    HasSplitMultiplicativeReduction R A ↔ HasMultiplicativeReduction R A ∧
      (C I.c₄ * X ^ 2 + C (I.a₁ * I.c₄) * X - C (54 * I.b₆ - 3 * I.b₂ * I.b₄ + I.a₂ * I.c₄)).Splits := by
  dsimp only
  rw [hasSplitMultiplicativeReduction_iff]
  simp only [reduction, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X,
    Polynomial.map_pow, Polynomial.map_C, map_a₁, map_a₂, map_c₄, map_b₂, map_b₄,
    map_b₆, map_sub, map_mul, map_add, map_ofNat, Polynomial.map_ofNat]
  constructor <;> rintro ⟨h, hs⟩ <;> exact ⟨h, hs⟩
end
end

section
open WeierstrassCurve IsLocalRing Polynomial
private lemma split_map_forward {k l : Type*} [Field k] [Field l] (U : WeierstrassCurve k) (f : k ≃+* l) :
    let Qk (U : WeierstrassCurve k) := C U.c₄ * X ^ 2 + C (U.a₁ * U.c₄) * X -
      C (54 * U.b₆ - 3 * U.b₂ * U.b₄ + U.a₂ * U.c₄)
    let Ql (U : WeierstrassCurve l) := C U.c₄ * X ^ 2 + C (U.a₁ * U.c₄) * X -
      C (54 * U.b₆ - 3 * U.b₂ * U.b₄ + U.a₂ * U.c₄)
    (Qk U).Splits → (Ql (U.map f.toRingHom)).Splits := by
  intro Qk Ql h
  have hmap := h.map f.toRingHom
  simpa only [Qk, Ql, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, map_a₁, map_a₂, map_c₄, map_b₂,
    map_b₄, map_b₆, map_pow, map_add, map_mul, map_sub, map_ofNat, Polynomial.map_ofNat] using hmap

lemma factor_of_reduction {R S K F : Type*} [CommRing R] [CommRing S] [Field K] [Field F]
    [IsDomain R] [IsDiscreteValuationRing R] [IsDomain S] [IsDiscreteValuationRing S]
    [Algebra R K] [IsFractionRing R K] [Algebra S F] [IsFractionRing S F]
    (W : WeierstrassCurve K) (Y : WeierstrassCurve F)
    (d : ResidueField R ≃+* ResidueField S) (B : VariableChange (ResidueField S))
    (hred : (Y.minimal S).reduction S = B • ((W.minimal R).reduction R).map d.toRingHom) :
    Y.localEulerFactor S = W.localEulerFactor R := by
  classical
  let A := W.minimal R
  let T := Y.minimal S
  let I := A.reduction R
  let J := T.reduction S
  change J = B • I.map d.toRingHom at hred
  have hg : HasGoodReduction S T ↔ HasGoodReduction R A := by
    rw [hasGoodReduction_iff_isElliptic_reduction, hasGoodReduction_iff_isElliptic_reduction]
    change J.IsElliptic ↔ I.IsElliptic
    simp [hred, isElliptic_iff, variableChange_Δ]
  have hm : HasMultiplicativeReduction S T ↔ HasMultiplicativeReduction R A := by
    rw [mult_iff_red, mult_iff_red]
    change J.Δ = 0 ∧ J.c₄ ≠ 0 ↔ I.Δ = 0 ∧ I.c₄ ≠ 0
    simp [hred, variableChange_Δ, variableChange_c₄]
  let QI (U : WeierstrassCurve (ResidueField R)) := C U.c₄ * X ^ 2 + C (U.a₁ * U.c₄) * X -
      C (54 * U.b₆ - 3 * U.b₂ * U.b₄ + U.a₂ * U.c₄)
  let QJ (U : WeierstrassCurve (ResidueField S)) := C U.c₄ * X ^ 2 + C (U.a₁ * U.c₄) * X -
      C (54 * U.b₆ - 3 * U.b₂ * U.b₄ + U.a₂ * U.c₄)
  have hs : HasSplitMultiplicativeReduction S T ↔ HasSplitMultiplicativeReduction R A := by
    have ht : HasSplitMultiplicativeReduction S T ↔ HasMultiplicativeReduction S T ∧ (QJ J).Splits := split_iff_red T
    have ha : HasSplitMultiplicativeReduction R A ↔ HasMultiplicativeReduction R A ∧ (QI I).Splits := split_iff_red A
    rw [ht, ha, hm]
    apply and_congr_right
    intro _
    rw [hred]
    constructor
    · intro h
      have hh := split_change B⁻¹ (B • I.map d.toRingHom) h
      rw [inv_smul_smul] at hh
      have ht := split_map_forward _ d.symm hh
      simpa [WeierstrassCurve.map_map, QI] using ht
    · intro h
      exact split_change B _ (split_map_forward I d h)
  have hc (h : HasGoodReduction R A) : Nat.card J.toAffine.Point = Nat.card I.toAffine.Point := by
    have : I.IsElliptic := (hasGoodReduction_iff_isElliptic_reduction R).mp h
    obtain ⟨g⟩ := points_map_equiv d I.toAffine
    rw [hred, card_change]
    exact Nat.card_congr g.symm.toEquiv
  have hn : Nat.card (ResidueField S) = Nat.card (ResidueField R) := Nat.card_congr d.symm.toEquiv
  unfold localEulerFactor localPowerSeries localPolynomial
  by_cases h : HasGoodReduction R A
  · simp only [← show A = W.minimal R from rfl, ← show T = Y.minimal S from rfl,
      if_pos h, if_pos (hg.mpr h), hn]
    rw [show Nat.card (T.reduction S).toAffine.Point = Nat.card (A.reduction R).toAffine.Point from hc h]
  · simp only [← show A = W.minimal R from rfl, ← show T = Y.minimal S from rfl,
      if_neg h, if_neg (hg.not.mpr h), hn, hs, hm]
end

section
open WeierstrassCurve IsDiscreteValuationRing IsLocalRing

lemma localEulerFactor_variableChange {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [W.IsElliptic] (V : VariableChange K) :
    (V • W).localEulerFactor R = W.localEulerFactor R := by
  let A := W.minimal R
  let Y := V • W
  let T := Y.minimal R
  have : A.IsElliptic := by dsimp [A, minimal]; infer_instance
  let C_min : VariableChange K :=
    (Y.exists_isMinimal R).choose * V * (W.exists_isMinimal R).choose⁻¹
  have hC : C_min • A = T := by
    dsimp only [C_min, A, T, Y, minimal]
    rw [mul_smul, mul_smul, inv_smul_smul]
  have : IsMinimal R (C_min • A) := hC ▸ inferInstanceAs (IsMinimal R T)
  obtain ⟨B, hB⟩ := lift_minimal_change (R := R) A C_min
  apply factor_of_reduction W Y (ResidueField.mapEquiv (RingEquiv.refl R)) (B.map (residue R))
  apply reduction_eq_change (RingEquiv.refl R) (RingEquiv.refl K) (fun _ ↦ rfl) A T B
  have hmapA : A.map (RingEquiv.refl K).toRingHom = A := WeierstrassCurve.map_id A
  rw [hmapA, hB, hC]

end

section ResidueFieldAndPlaces

open NumberField IsDedekindDomain Polynomial

variable {K : Type*} [Field K] [NumberField K]

noncomputable def residueFieldEquiv (v : HeightOneSpectrum (𝓞 K)) :
    (𝓞 K ⧸ v.asIdeal) ≃+* IsLocalRing.ResidueField (v.adicCompletionIntegers K) := by
  let φ : 𝓞 K →+* IsLocalRing.ResidueField (v.adicCompletionIntegers K) :=
    (IsLocalRing.residue (v.adicCompletionIntegers K)).comp
      (algebraMap (𝓞 K) (v.adicCompletionIntegers K))
  have hmem_max : ∀ y : v.adicCompletionIntegers K,
      y ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ↔ Valued.v y.1 < 1 := by
    intro y
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
    have hle : Valued.v y.1 ≤ 1 := y.2
    exact ⟨fun hne => lt_of_le_of_ne hle hne, fun hlt => hlt.ne⟩
  have hker : RingHom.ker φ = v.asIdeal := by
    ext a
    simp only [φ, RingHom.mem_ker, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff, hmem_max]
    have hval : Valued.v (algebraMap (𝓞 K) (v.adicCompletionIntegers K) a : v.adicCompletion K) =
        v.intValuation a := by
      rw [HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply]
      calc Valued.v ((algebraMap (𝓞 K) K a : v.adicCompletion K))
          = v.valuation K (algebraMap (𝓞 K) K a) :=
            HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v (algebraMap (𝓞 K) K a)
        _ = v.intValuation a := HeightOneSpectrum.valuation_of_algebraMap v a
    rw [hval, HeightOneSpectrum.intValuation_lt_one_iff_mem]
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective y
    have hopen : IsOpen {w : v.adicCompletion K | Valued.v (w - z.1) < 1} := by
      have h1 : IsOpen {w : v.adicCompletion K | Valued.v w < 1} := by
        simpa using (Valued.isOpen_ball (v.adicCompletion K) 1)
      exact h1.preimage (continuous_id.sub continuous_const)
    have hz_mem : z.1 ∈ {w : v.adicCompletion K | Valued.v (w - z.1) < 1} := by simp
    obtain ⟨x, hx⟩ := (HeightOneSpectrum.denseRange_algebraMap (K := K) v).exists_mem_open
      hopen ⟨z.1, hz_mem⟩
    have hx_le : v.valuation K x ≤ 1 := by
      have h1 : Valued.v (algebraMap K (v.adicCompletion K) x - z.1) < 1 := hx
      have h2 : Valued.v z.1 ≤ 1 := z.2
      have h3 : Valued.v (x : v.adicCompletion K) ≤ 1 := by
        change Valued.v (algebraMap K (v.adicCompletion K) x) ≤ 1
        calc Valued.v (algebraMap K (v.adicCompletion K) x)
            = Valued.v ((algebraMap K (v.adicCompletion K) x - z.1) + z.1) := by ring_nf
          _ ≤ max (Valued.v (algebraMap K (v.adicCompletion K) x - z.1)) (Valued.v z.1) :=
              Valued.v.map_add _ _
          _ ≤ 1 := max_le h1.le h2
      rwa [HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at h3
    have hx_mem : x ∈ HeightOneSpectrum.valuationSubringAtPrime K v := by
      rw [HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
      exact hx_le
    obtain ⟨⟨a, s⟩, has⟩ :=
      IsLocalization.surj v.asIdeal.primeCompl
        (⟨x, hx_mem⟩ : HeightOneSpectrum.valuationSubringAtPrime K v)
    have hs_not_mem : (s : 𝓞 K) ∉ v.asIdeal := s.2
    have hmax : v.asIdeal.IsMaximal := v.isMaximal
    have hcop : Ideal.span {(s : 𝓞 K)} ⊔ v.asIdeal = ⊤ := by
      by_contra hne
      have heq : v.asIdeal = Ideal.span {(s : 𝓞 K)} ⊔ v.asIdeal := hmax.eq_of_le hne le_sup_right
      have hmem : (s : 𝓞 K) ∈ Ideal.span {(s : 𝓞 K)} ⊔ v.asIdeal :=
        (le_sup_left : Ideal.span {(s : 𝓞 K)} ≤ Ideal.span {(s : 𝓞 K)} ⊔ v.asIdeal)
          (Ideal.subset_span (Set.mem_singleton _))
      rw [← heq] at hmem
      exact hs_not_mem hmem
    have h1_mem : (1 : 𝓞 K) ∈ Ideal.span {(s : 𝓞 K)} ⊔ v.asIdeal := by rw [hcop]; trivial
    rw [Submodule.mem_sup] at h1_mem
    obtain ⟨u, hu, w, hw, huw⟩ := h1_mem
    rw [Ideal.mem_span_singleton] at hu
    obtain ⟨t, rfl⟩ := hu
    refine ⟨a * t, ?_⟩
    apply sub_eq_zero.mp
    dsimp only [φ]
    rw [RingHom.comp_apply, ← map_sub, IsLocalRing.residue_eq_zero_iff, hmem_max]
    have hsub_eq : (algebraMap (𝓞 K) (v.adicCompletionIntegers K) (a * t) - z : v.adicCompletion K) =
        ((algebraMap (𝓞 K) K (a * t) - x : K) : v.adicCompletion K) +
        (algebraMap K (v.adicCompletion K) x - z.1) := by
      change (algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K (a * t))) - z.1 =
        (algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K (a * t) - x)) +
        (algebraMap K (v.adicCompletion K) x - z.1)
      rw [map_sub]; ring
    change Valued.v ((algebraMap (𝓞 K) (v.adicCompletionIntegers K) (a * t) : v.adicCompletion K) - z.1) < 1
    rw [hsub_eq]
    refine lt_of_le_of_lt (Valued.v.map_add _ _) (max_lt ?_ hx)
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    have hxs : x * algebraMap (𝓞 K) K (s : 𝓞 K) = algebraMap (𝓞 K) K a := by
      have h := congr_arg Subtype.val has
      simpa [IsScalarTower.algebraMap_apply (𝓞 K) (HeightOneSpectrum.valuationSubringAtPrime K v) K] using h
    have hdiff : algebraMap (𝓞 K) K (a * t) - x = -(x * algebraMap (𝓞 K) K w) := by
      have hw' : (s : 𝓞 K) * t - 1 = -w := by
        have : (s : 𝓞 K) * t + w = 1 := huw
        linear_combination this
      have : algebraMap (𝓞 K) K (a * t) = x * algebraMap (𝓞 K) K ((s : 𝓞 K) * t) := by
        rw [map_mul, ← hxs, map_mul]; ring
      rw [this]
      calc x * algebraMap (𝓞 K) K ((s : 𝓞 K) * t) - x
          = x * (algebraMap (𝓞 K) K ((s : 𝓞 K) * t) - 1) := by ring
        _ = x * algebraMap (𝓞 K) K ((s : 𝓞 K) * t - 1) := by rw [map_sub, map_one]
        _ = x * algebraMap (𝓞 K) K (-w) := by rw [hw']
        _ = -(x * algebraMap (𝓞 K) K w) := by rw [map_neg]; ring
    rw [hdiff, Valuation.map_neg, map_mul]
    have hw_lt : v.valuation K (algebraMap (𝓞 K) K w) < 1 := by
      rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_lt_one_iff_mem]
      exact hw
    calc v.valuation K x * v.valuation K (algebraMap (𝓞 K) K w)
        ≤ 1 * v.valuation K (algebraMap (𝓞 K) K w) := mul_le_mul_of_nonneg_right hx_le zero_le
      _ = v.valuation K (algebraMap (𝓞 K) K w) := one_mul _
      _ < 1 := hw_lt
  exact (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)

theorem finite_residueField_adicCompletionIntegers (v : HeightOneSpectrum (𝓞 K)) :
    Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) := by
  have : Finite (𝓞 K ⧸ v.asIdeal) :=
    Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  exact Finite.of_equiv (𝓞 K ⧸ v.asIdeal) (residueFieldEquiv v).toEquiv

theorem card_residueField_adicCompletionIntegers (v : HeightOneSpectrum (𝓞 K)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) = Ideal.absNorm v.asIdeal := by
  rw [← Nat.card_congr (residueFieldEquiv v).toEquiv, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]

theorem one_lt_absNorm_heightOne (v : HeightOneSpectrum (𝓞 K)) :
    1 < Ideal.absNorm v.asIdeal := by
  have : v.asIdeal.IsMaximal := v.isMaximal
  obtain ⟨p, n, hn, _, hp, hnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
  rw [hnorm]
  exact one_lt_pow₀ hp.one_lt hn.ne'

end ResidueFieldAndPlaces

open NumberField IsDedekindDomain Polynomial in
private lemma charP_of_card_prime {F : Type*} [Field F] [Fintype F] {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hcard : Fintype.card F = ℓ) : CharP F ℓ := by
  have hadd : addOrderOf (1 : F) ∣ ℓ := hcard ▸ addOrderOf_dvd_card
  have hne1 : addOrderOf (1 : F) ≠ 1 := fun h => by
    have h0 := addOrderOf_nsmul_eq_zero (1 : F)
    rw [h, one_nsmul] at h0
    exact one_ne_zero h0
  have hord : addOrderOf (1 : F) = ℓ := (hℓ.eq_one_or_self_of_dvd _ hadd).resolve_left hne1
  exact ⟨fun n => by rw [← hord, addOrderOf_dvd_iff_nsmul_eq_zero, nsmul_eq_mul, mul_one]⟩

private noncomputable def ringEquivZMod {F : Type*} [Field F] [Fintype F] {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hcard : Fintype.card F = ℓ) : ZMod ℓ ≃+* F := by
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  haveI : CharP F ℓ := charP_of_card_prime hℓ hcard
  haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩
  refine RingEquiv.ofBijective (ZMod.castHom (dvd_refl ℓ) F) ?_
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨(ZMod.castHom (dvd_refl ℓ) F).injective, by rw [ZMod.card, hcard]⟩


-- Recurrence for coefficients of `PowerSeries.invOfUnit (1 - C a * X + C q * X ^ 2) 1`.
open Polynomial in
private lemma coeff_inv_quad_recurrence (a q : ℤ) :
    let P : PowerSeries ℤ := PowerSeries.invOfUnit ((1 - C a * X + C q * X ^ 2 : ℤ[X]) : PowerSeries ℤ) 1
    PowerSeries.coeff 0 P = 1 ∧
    PowerSeries.coeff 1 P = a ∧
    ∀ n : ℕ, PowerSeries.coeff (n + 2) P = a * PowerSeries.coeff (n + 1) P - q * PowerSeries.coeff n P := by
  intro P
  have hmul : ((1 - C a * X + C q * X ^ 2 : ℤ[X]) : PowerSeries ℤ) * P = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp)
  have hcoeff : ∀ k : ℕ, PowerSeries.coeff k (((1 - C a * X + C q * X ^ 2 : ℤ[X]) : PowerSeries ℤ) * P) =
      PowerSeries.coeff k (1 : PowerSeries ℤ) := fun k => congrArg (PowerSeries.coeff k) hmul
  have hexpand : ∀ k : ℕ, PowerSeries.coeff k (((1 - C a * X + C q * X ^ 2 : ℤ[X]) : PowerSeries ℤ) * P) =
      PowerSeries.coeff k P -
        (if k = 0 then 0 else a * PowerSeries.coeff (k - 1) P) +
        (if k < 2 then 0 else q * PowerSeries.coeff (k - 2) P) := by
    intro k
    have hsplit : ((1 - C a * X + C q * X ^ 2 : ℤ[X]) : PowerSeries ℤ) * P =
        P - PowerSeries.C a * (PowerSeries.X * P) + PowerSeries.C q * (PowerSeries.X ^ 2 * P) := by
      push_cast; ring
    rw [hsplit, map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
    congr 1
    · congr 1
      cases k with
      | zero => simp
      | succ k => simp
    · rcases k with _ | _ | k
      · simp
      · simp [sq, mul_assoc]
      · simp [sq, mul_assoc]
  refine ⟨?_, ?_, ?_⟩
  · have h := hcoeff 0; rw [hexpand 0] at h; simpa using h
  · have h0 := hcoeff 0; rw [hexpand 0] at h0; simp at h0
    have h1 := hcoeff 1; rw [hexpand 1] at h1; simp [h0] at h1
    linarith
  · intro n
    have h := hcoeff (n + 2); rw [hexpand (n + 2)] at h
    have h1 : (n + 2 : ℕ) ≠ 0 := by omega
    have h2 : ¬ (n + 2 < 2) := by omega
    simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel, show n + 2 - 1 = n + 1 by omega,
      PowerSeries.coeff_one] at h
    -- already simplified by h1
    linarith


-- Over `ℚ`, every height-one prime ideal `v` has prime absolute norm.
open NumberField IsDedekindDomain in
private lemma rat_absNorm_prime (v : HeightOneSpectrum (𝓞 ℚ)) :
    (Ideal.absNorm v.asIdeal).Prime := by
  have : v.asIdeal.IsMaximal := v.isMaximal
  obtain ⟨ℓ, f, hf_pos, hℓ_mem, hℓ_prime, hnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
  have hle : Ideal.span {(ℓ : 𝓞 ℚ)} ≤ v.asIdeal :=
    (Ideal.span_singleton_le_iff_mem v.asIdeal).mpr hℓ_mem
  have hdvd := Ideal.absNorm_dvd_absNorm_of_le hle
  rw [hnorm, Ideal.absNorm_span_natCast] at hdvd
  have hrank : Module.finrank ℤ (𝓞 ℚ) = 1 := by
    rw [NumberField.RingOfIntegers.rank ℚ, Module.finrank_self]
  have hf_le : f ≤ 1 := by
    have := (Nat.pow_le_pow_iff_right hℓ_prime.one_lt).mp (Nat.le_of_dvd (pow_pos hℓ_prime.pos _) hdvd)
    omega
  have hf1 : f = 1 := by omega
  rw [hnorm, hf1, pow_one]
  exact hℓ_prime



section TwistCore

open Polynomial WeierstrassCurve WeierstrassCurve.Affine NumberField IsDedekindDomain
  IsDiscreteValuationRing IsLocalRing Filter
open scoped Classical

private local instance instCharZeroAdicCompletion (v : HeightOneSpectrum (𝓞 ℚ)) :
    CharZero (v.adicCompletion ℚ) :=
  charZero_of_injective_algebraMap (algebraMap ℚ (v.adicCompletion ℚ)).injective

/- ### Part 2: Completion valuations, uniformizer at `p`, and Newton square root -/

/-- For `v : HeightOneSpectrum (𝓞 ℚ)` with `p = Ideal.absNorm v.asIdeal`, `v.asIdeal = span {(p : 𝓞 ℚ)}`. -/
private lemma rat_heightOne_asIdeal_eq_span (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.asIdeal = Ideal.span {((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 ℚ)} := by
  set p := Ideal.absNorm v.asIdeal
  have hp : p.Prime := rat_absNorm_prime v
  have : v.asIdeal.IsMaximal := v.isMaximal
  obtain ⟨q, f, hf_pos, hq_mem, hq_prime, hnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
  have hqp : q = p := by
    have hdvd : q ∣ p := by dsimp only [p]; rw [hnorm]; exact dvd_pow_self q hf_pos.ne'
    exact (Nat.prime_dvd_prime_iff_eq hq_prime hp).mp hdvd
  rw [hqp] at hq_mem
  have hle : Ideal.span {(p : 𝓞 ℚ)} ≤ v.asIdeal :=
    (Ideal.span_singleton_le_iff_mem v.asIdeal).mpr hq_mem
  have hspan_ne_bot : Ideal.span {(p : 𝓞 ℚ)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hp.ne_zero
  have hnorm_span : Ideal.absNorm (Ideal.span {(p : 𝓞 ℚ)}) = p := by
    rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank ℚ, Module.finrank_self, pow_one]
  -- Since `span {q} ≤ v.asIdeal` and both have the same finite nonzero index `q` in `𝓞 ℚ`, they are equal!
  have hcard_eq : Nat.card (𝓞 ℚ ⧸ Ideal.span {(p : 𝓞 ℚ)}) = Nat.card (𝓞 ℚ ⧸ v.asIdeal) := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, hnorm_span,
      ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
  let fquot : (𝓞 ℚ ⧸ Ideal.span {(p : 𝓞 ℚ)}) →+* (𝓞 ℚ ⧸ v.asIdeal) :=
    Ideal.quotientMap v.asIdeal (RingHom.id _) (by simpa using hle)
  have hsurj : Function.Surjective fquot := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk _ x, rfl⟩
  have hfin : Finite (𝓞 ℚ ⧸ Ideal.span {(p : 𝓞 ℚ)}) :=
    Ideal.finiteQuotientOfFreeOfNeBot _ hspan_ne_bot
  let : Fintype (𝓞 ℚ ⧸ Ideal.span {(p : 𝓞 ℚ)}) := Fintype.ofFinite _
  have hfin2 : Finite (𝓞 ℚ ⧸ v.asIdeal) :=
    Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
  let : Fintype (𝓞 ℚ ⧸ v.asIdeal) := Fintype.ofFinite _
  have hbij : Function.Bijective fquot := by
    rw [Fintype.bijective_iff_surjective_and_card]
    exact ⟨hsurj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_eq]⟩
  ext x
  constructor
  · intro hx
    have h0 : fquot (Ideal.Quotient.mk _ x) = 0 := by
      change Ideal.Quotient.mk v.asIdeal x = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
    have h1 : Ideal.Quotient.mk (Ideal.span {(p : 𝓞 ℚ)}) x = 0 :=
      hbij.1 (h0.trans (map_zero fquot).symm)
    exact Ideal.Quotient.eq_zero_iff_mem.mp h1
  · intro hx; exact hle hx

/-- For `v : HeightOneSpectrum (𝓞 ℚ)` with `p = Ideal.absNorm v.asIdeal`, `v.valuation ℚ (p : ℚ) = exp(-1)`. -/
private lemma rat_val_prime_eq (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.valuation ℚ (Ideal.absNorm v.asIdeal : ℚ) = WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) := by
  set p := Ideal.absNorm v.asIdeal
  have hp : p.Prime := rat_absNorm_prime v
  have hne : (p : 𝓞 ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hspan : Ideal.span {(p : 𝓞 ℚ)} = v.asIdeal := (rat_heightOne_asIdeal_eq_span v).symm
  have h1 : v.valuation ℚ (algebraMap (𝓞 ℚ) ℚ (p : 𝓞 ℚ)) = v.intValuation (p : 𝓞 ℚ) :=
    HeightOneSpectrum.valuation_of_algebraMap v (p : 𝓞 ℚ)
  have h2 : algebraMap (𝓞 ℚ) ℚ (p : 𝓞 ℚ) = (p : ℚ) := map_natCast _ p
  rw [← h2, h1, HeightOneSpectrum.intValuation_if_neg v hne]
  congr 1
  have hirr : Irreducible (Associates.mk v.asIdeal) :=
    Associates.irreducible_mk.mpr v.prime.irreducible
  have hcount : (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {(p : 𝓞 ℚ)})).factors = 1 := by
    rw [hspan]
    exact Associates.count_self hirr
  rw [hcount]
  rfl

/-- The two `Algebra ℚ (v.adicCompletion ℚ)` instances agree by uniqueness of ring homs from `ℚ`. -/
private lemma algebra_rat_adicCompletion_eq (v : HeightOneSpectrum (𝓞 ℚ)) :
    (DivisionRing.toRatAlgebra : Algebra ℚ (v.adicCompletion ℚ)) =
      HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v := by
  apply Algebra.algebra_ext
  intro q
  exact congrFun (congrArg DFunLike.coe (Subsingleton.elim
    (@algebraMap ℚ (v.adicCompletion ℚ) _ _ DivisionRing.toRatAlgebra)
    (@algebraMap ℚ (v.adicCompletion ℚ) _ _ (HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v)))) q

/-- For `v : HeightOneSpectrum (𝓞 ℚ)`, `Valued.v (algebraMap ℚ (v.adicCompletion ℚ) x) = v.valuation ℚ x`. -/
private lemma valued_algebraMap_eq (v : HeightOneSpectrum (𝓞 ℚ)) (x : ℚ) :
    Valued.v (algebraMap ℚ (v.adicCompletion ℚ) x) = v.valuation ℚ x := by
  have h : algebraMap ℚ (v.adicCompletion ℚ) x =
      @algebraMap ℚ (v.adicCompletion ℚ) _ _ (HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v) x :=
    congrFun (congrArg DFunLike.coe (Subsingleton.elim _ _)) x
  rw [h]
  exact HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v x

/-- For `v : HeightOneSpectrum (𝓞 ℚ)`, `Valued.v (x : v.adicCompletion ℚ) = v.valuation ℚ x` for `x : ℚ`. -/
private lemma valued_ratCast_eq (v : HeightOneSpectrum (𝓞 ℚ)) (x : ℚ) :
    Valued.v (x : v.adicCompletion ℚ) = v.valuation ℚ x := by
  have h1 : (x : v.adicCompletion ℚ) = algebraMap ℚ (v.adicCompletion ℚ) x :=
    (map_ratCast (algebraMap ℚ (v.adicCompletion ℚ)) x).symm
  rw [h1, valued_algebraMap_eq]

/-- In `R = v.adicCompletionIntegers ℚ`, `p = Ideal.absNorm v.asIdeal` has DVR valuation `exp(-1)`. -/
private lemma dvr_val_prime_eq (v : HeightOneSpectrum (𝓞 ℚ)) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ))
      (Ideal.absNorm v.asIdeal : v.adicCompletion ℚ) =
      WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) := by
  set R := v.adicCompletionIntegers ℚ
  set L := v.adicCompletion ℚ
  set p := Ideal.absNorm v.asIdeal
  have hp : p.Prime := rat_absNorm_prime v
  have hvp_val : Valued.v (p : L) = WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) := by
    have h1 : (p : L) = algebraMap ℚ L (p : ℚ) := by simp
    rw [h1, valued_algebraMap_eq v (p : ℚ), rat_val_prime_eq v]
  let pR : R := ⟨(p : L), by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, hvp_val]
    exact WithZero.coe_le_coe.mpr (by decide : (-1 : ℤ) ≤ 0)⟩
  have hpR_span : IsLocalRing.maximalIdeal R = Ideal.span {pR} := by
    apply le_antisymm
    · intro x hx
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
        HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one] at hx
      have hx_lt : Valued.v (x : L) < 1 := lt_of_le_of_ne x.2 hx
      have hdiv_le : Valued.v ((x : L) / (p : L)) ≤ 1 := by
        rw [map_div₀, hvp_val]
        by_cases hx0 : (x : L) = 0
        · simp [hx0]
        · have hvx_ne : Valued.v (x : L) ≠ 0 := (Valuation.ne_zero_iff _).mpr hx0
          obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp hvx_ne
          rw [← hk] at hx_lt ⊢
          have hk_lt : Multiplicative.toAdd k < 0 := WithZero.coe_lt_coe.mp hx_lt
          rw [← WithZero.coe_div]
          apply WithZero.coe_le_coe.mpr
          change Multiplicative.toAdd (k / Multiplicative.ofAdd (-1 : ℤ)) ≤ 0
          rw [toAdd_div, toAdd_ofAdd]; omega
      rw [Ideal.mem_span_singleton]
      refine ⟨⟨(x : L) / (p : L), hdiv_le⟩, ?_⟩
      apply Subtype.ext
      change (x : L) = (p : L) * ((x : L) / (p : L))
      exact (mul_div_cancel₀ _ (by exact_mod_cast hp.ne_zero)).symm
    · rw [Ideal.span_singleton_le_iff_mem, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
        HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
      change Valued.v (p : L) ≠ 1
      rw [hvp_val]; exact (WithZero.coe_lt_coe.mpr (by decide : (-1 : ℤ) < 0)).ne
  have hpR_ne : pR ≠ 0 := fun h0 => by
    have : (p : L) = 0 := congrArg Subtype.val h0
    exact (by exact_mod_cast hp.ne_zero : (p : L) ≠ 0) this
  have h1 : HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R L pR) =
      (IsDiscreteValuationRing.maximalIdeal R).intValuation pR :=
    HeightOneSpectrum.valuation_of_algebraMap (IsDiscreteValuationRing.maximalIdeal R) pR
  change HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R L pR) = _
  rw [h1, HeightOneSpectrum.intValuation_if_neg _ hpR_ne]
  congr 1
  have hspan_eq : Ideal.span {pR} = (IsDiscreteValuationRing.maximalIdeal R).asIdeal := hpR_span.symm
  have hirr : Irreducible (Associates.mk (IsDiscreteValuationRing.maximalIdeal R).asIdeal) :=
    Associates.irreducible_mk.mpr (IsDiscreteValuationRing.maximalIdeal R).prime.irreducible
  have hcount : (Associates.mk (IsDiscreteValuationRing.maximalIdeal R).asIdeal).count
      (Associates.mk (Ideal.span {pR})).factors = 1 := by
    rw [hspan_eq]; exact Associates.count_self hirr
  rw [hcount]; rfl

/-- Relating `HeightOneSpectrum.valuation L (maximalIdeal R)` to `Valued.v` on `L = v.adicCompletion ℚ`. -/
private lemma dvr_val_le_one_iff (v : HeightOneSpectrum (𝓞 ℚ)) (x : v.adicCompletion ℚ) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ)) x ≤ 1 ↔
      Valued.v x ≤ 1 := by
  constructor
  · intro h
    have hall : ∀ w : HeightOneSpectrum (v.adicCompletionIntegers ℚ),
        w.valuation (v.adicCompletion ℚ) x ≤ 1 := by
      intro w
      have hw : w = IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ) :=
        HeightOneSpectrum.ext (IsLocalRing.eq_maximalIdeal w.isMaximal)
      exact hw ▸ h
    obtain ⟨r, hr⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one
      (R := v.adicCompletionIntegers ℚ) (K := v.adicCompletion ℚ) x hall
    rw [← hr]; exact r.2
  · intro h
    have hx_mem : x ∈ v.adicCompletionIntegers ℚ :=
      (HeightOneSpectrum.mem_adicCompletionIntegers (K := ℚ) (v := v)).mpr h
    have hval : algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ) ⟨x, hx_mem⟩ = x := rfl
    rw [← hval]
    exact HeightOneSpectrum.valuation_le_one
      (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ)) ⟨x, hx_mem⟩

private lemma dvr_val_lt_one_iff (v : HeightOneSpectrum (𝓞 ℚ)) (x : v.adicCompletion ℚ) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ)) x < 1 ↔
      Valued.v x < 1 := by
  constructor
  · intro h
    have hle : Valued.v x ≤ 1 := (dvr_val_le_one_iff v x).mp h.le
    have hx_mem : x ∈ v.adicCompletionIntegers ℚ :=
      (HeightOneSpectrum.mem_adicCompletionIntegers (K := ℚ) (v := v)).mpr hle
    have hmem : (⟨x, hx_mem⟩ : v.adicCompletionIntegers ℚ) ∈
        IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) := by
      have h1 := HeightOneSpectrum.valuation_of_algebraMap (K := v.adicCompletion ℚ)
        (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ))
        (⟨x, hx_mem⟩ : v.adicCompletionIntegers ℚ)
      have h2 : (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ)).intValuation
          ⟨x, hx_mem⟩ < 1 := by
        rw [← h1]; exact h
      exact (HeightOneSpectrum.intValuation_lt_one_iff_mem
        (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ)) ⟨x, hx_mem⟩).mp h2
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one] at hmem
    exact lt_of_le_of_ne hle hmem
  · intro h
    have hx_mem : x ∈ v.adicCompletionIntegers ℚ :=
      (HeightOneSpectrum.mem_adicCompletionIntegers (K := ℚ) (v := v)).mpr h.le
    have hmem : (⟨x, hx_mem⟩ : v.adicCompletionIntegers ℚ) ∈
        IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
        HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
      exact h.ne
    have h2 := (HeightOneSpectrum.intValuation_lt_one_iff_mem
      (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ)) ⟨x, hx_mem⟩).mpr hmem
    have h1 := HeightOneSpectrum.valuation_of_algebraMap (K := v.adicCompletion ℚ)
      (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ))
      (⟨x, hx_mem⟩ : v.adicCompletionIntegers ℚ)
    exact h1 ▸ h2

private lemma dvr_val_eq_one_iff (v : HeightOneSpectrum (𝓞 ℚ)) (x : v.adicCompletion ℚ) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ)) x = 1 ↔
      Valued.v x = 1 := by
  constructor
  · intro h
    have h1 := (dvr_val_le_one_iff v x).mp h.le
    have h2 : ¬ Valued.v x < 1 := mt (dvr_val_lt_one_iff v x).mpr (by rw [h]; exact lt_irrefl 1)
    exact le_antisymm h1 (not_lt.mp h2)
  · intro h
    have h1 := (dvr_val_le_one_iff v x).mpr h.le
    have h2 : ¬ HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ)) x < 1 :=
      mt (dvr_val_lt_one_iff v x).mp (by rw [h]; exact lt_irrefl 1)
    exact le_antisymm h1 (not_lt.mp h2)

/-- For any integer `m : ℤ`, `Valued.v (m : v.adicCompletion ℚ) < 1 ↔ (Ideal.absNorm v.asIdeal : ℤ) ∣ m`. -/
private lemma valued_intCast_lt_one_iff (v : HeightOneSpectrum (𝓞 ℚ)) (m : ℤ) :
    Valued.v (m : v.adicCompletion ℚ) < 1 ↔ (Ideal.absNorm v.asIdeal : ℤ) ∣ m := by
  set p := Ideal.absNorm v.asIdeal
  have h1 : (m : v.adicCompletion ℚ) = algebraMap ℚ (v.adicCompletion ℚ) (m : ℚ) := by simp
  rw [h1, valued_algebraMap_eq v (m : ℚ)]
  have h2 : (m : ℚ) = algebraMap (𝓞 ℚ) ℚ (m : 𝓞 ℚ) := by simp
  rw [h2, HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_lt_one_iff_mem,
    rat_heightOne_asIdeal_eq_span v, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    have hcQ : (m : ℚ) = (p : ℚ) * (c : ℚ) := by
      have := congrArg (algebraMap (𝓞 ℚ) ℚ) hc
      simpa [p] using this
    have hcZ : ∃ k : ℤ, (c : ℚ) = (k : ℚ) := by
      have hint : IsIntegral ℤ (c : ℚ) := c.2
      exact ⟨(IsIntegrallyClosed.isIntegral_iff.mp hint).choose,
        (IsIntegrallyClosed.isIntegral_iff.mp hint).choose_spec.symm⟩
    obtain ⟨k, hk⟩ := hcZ
    refine ⟨k, ?_⟩
    have : (m : ℚ) = ((p : ℤ) * k : ℤ) := by
      rw [hcQ, hk]; push_cast; ring
    exact_mod_cast this
  · rintro ⟨k, hk⟩
    refine ⟨(k : 𝓞 ℚ), ?_⟩
    have : (m : 𝓞 ℚ) = (p : 𝓞 ℚ) * (k : 𝓞 ℚ) := by exact_mod_cast hk
    simpa [p] using this

/-- For any integer `m : ℤ`, `Valued.v (m : v.adicCompletion ℚ) ≤ 1`. -/
private lemma valued_intCast_le_one (v : HeightOneSpectrum (𝓞 ℚ)) (m : ℤ) :
    Valued.v (m : v.adicCompletion ℚ) ≤ 1 := by
  have h1 : (m : v.adicCompletion ℚ) = algebraMap ℚ (v.adicCompletion ℚ) (algebraMap (𝓞 ℚ) ℚ (m : 𝓞 ℚ)) := by simp
  rw [h1, valued_algebraMap_eq, HeightOneSpectrum.valuation_of_algebraMap]
  exact HeightOneSpectrum.intValuation_le_one v (m : 𝓞 ℚ)

/-- For any rational `q : ℚ` with `¬ p ∣ q.den`, `Valued.v (q : v.adicCompletion ℚ) ≤ 1`. -/
private lemma valued_ratCast_le_one_of_not_dvd_den (v : HeightOneSpectrum (𝓞 ℚ)) (q : ℚ)
    (hden : ¬ Ideal.absNorm v.asIdeal ∣ q.den) :
    Valued.v (q : v.adicCompletion ℚ) ≤ 1 := by
  have hq : (q : v.adicCompletion ℚ) = (q.num : v.adicCompletion ℚ) / (q.den : v.adicCompletion ℚ) := by
    rw [← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]
  rw [hq, map_div₀]
  have hden_val : Valued.v (q.den : v.adicCompletion ℚ) = 1 := by
    have hle := valued_intCast_le_one v (q.den : ℤ)
    have hnot : ¬ Valued.v ((q.den : ℤ) : v.adicCompletion ℚ) < 1 := by
      rw [valued_intCast_lt_one_iff]; exact_mod_cast hden
    exact le_antisymm (by simpa using hle) (not_lt.mp (by simpa using hnot))
  rw [hden_val, div_one]
  exact valued_intCast_le_one v q.num

/-- For any rational `q : ℚ` with `¬ p ∣ q.num.natAbs` and `¬ p ∣ q.den`, `Valued.v (q : v.adicCompletion ℚ) = 1`. -/
private lemma valued_ratCast_eq_one (v : HeightOneSpectrum (𝓞 ℚ)) (q : ℚ)
    (hnum : ¬ Ideal.absNorm v.asIdeal ∣ q.num.natAbs)
    (hden : ¬ Ideal.absNorm v.asIdeal ∣ q.den) :
    Valued.v (q : v.adicCompletion ℚ) = 1 := by
  have hq : (q : v.adicCompletion ℚ) = (q.num : v.adicCompletion ℚ) / (q.den : v.adicCompletion ℚ) := by
    rw [← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]
  rw [hq, map_div₀]
  have hnum_val : Valued.v (q.num : v.adicCompletion ℚ) = 1 := by
    have hle := valued_intCast_le_one v q.num
    have hnot : ¬ Valued.v (q.num : v.adicCompletion ℚ) < 1 := by
      rw [valued_intCast_lt_one_iff]
      intro hd; exact hnum (Int.natCast_dvd.mp hd)
    exact le_antisymm hle (not_lt.mp hnot)
  have hden_val : Valued.v (q.den : v.adicCompletion ℚ) = 1 := by
    have hle := valued_intCast_le_one v (q.den : ℤ)
    have hnot : ¬ Valued.v ((q.den : ℤ) : v.adicCompletion ℚ) < 1 := by
      rw [valued_intCast_lt_one_iff]; exact_mod_cast hden
    exact le_antisymm (by simpa using hle) (not_lt.mp (by simpa using hnot))
  rw [hnum_val, hden_val, div_one]

/-- Hensel/Newton square root in `L = v.adicCompletion ℚ`: if `p ^ 3 ∣ 1 - d`, then
`∃ u : Lˣ, (u : L) ^ 2 = (d : L)`. Works uniformly for `p = 2` and odd `p`! -/
private lemma exists_sq_eq_of_dvd_cube (v : HeightOneSpectrum (𝓞 ℚ)) {d : ℤ}
    (hd : d ≠ 0) (hcub : ((Ideal.absNorm v.asIdeal : ℤ) ^ 3) ∣ 1 - d) :
    ∃ u : (v.adicCompletion ℚ)ˣ, (u : v.adicCompletion ℚ) ^ 2 = (d : v.adicCompletion ℚ) := by
  set L := v.adicCompletion ℚ
  set p := Ideal.absNorm v.asIdeal
  have hp : p.Prime := rat_absNorm_prime v
  set π : WithZero (Multiplicative ℤ) := Valued.v (p : L)
  have hπ_lt : π < 1 := by
    have := (valued_intCast_lt_one_iff v (p : ℤ)).mpr (dvd_refl _)
    simpa [π] using this
  have hπ_pos : (0 : WithZero (Multiplicative ℤ)) < π := by
    rw [zero_lt_iff]
    exact (Valuation.ne_zero_iff _).mpr (by exact_mod_cast hp.ne_zero)
  have hv2_ge : π ≤ Valued.v (2 : L) := by
    by_cases hp2 : p = 2
    · dsimp only [π]; rw [hp2]; norm_cast
    · have h2_eq : Valued.v (2 : L) = 1 := by
        have hle := valued_intCast_le_one v 2
        have hnot : ¬ Valued.v ((2 : ℤ) : L) < 1 := by
          rw [valued_intCast_lt_one_iff]
          intro h
          have h2 : p ∣ 2 := by exact_mod_cast h
          have := Nat.le_of_dvd (by norm_num) h2
          have := hp.two_le; omega
        exact le_antisymm (by simpa using hle) (not_lt.mp (by simpa using hnot))
      rw [h2_eq]; exact hπ_lt.le
  have hv2_pos : (0 : WithZero (Multiplicative ℤ)) < Valued.v (2 : L) := lt_of_lt_of_le hπ_pos hv2_ge
  have hv4_eq : Valued.v (4 : L) = Valued.v (2 : L) ^ 2 := by
    have : (4 : L) = 2 ^ 2 := by norm_num
    rw [this, map_pow]
  have h1md : Valued.v (1 - (d : L)) ≤ π ^ 3 := by
    obtain ⟨k, hk⟩ := hcub
    have hkL : (1 - (d : L)) = (p : L) ^ 3 * (k : L) := by
      have h2 := congrArg (Int.cast (R := v.adicCompletion ℚ)) hk
      push_cast at h2
      exact h2
    rw [hkL, map_mul, map_pow]
    calc π ^ 3 * Valued.v (k : L) ≤ π ^ 3 * 1 := mul_le_mul_of_nonneg_left (valued_intCast_le_one v k) zero_le
      _ = π ^ 3 := mul_one _
  -- Define Newton sequence `u : ℕ → L`
  let a : L := (d : L)
  let u : ℕ → L := fun n => Nat.rec 1 (fun _ x => (x + a / x) / 2) n
  have hu_step : ∀ n : ℕ, u (n + 1) = (u n + a / u n) / 2 := fun _ => rfl
  -- Joint induction: `Valued.v (u n) = 1` and `Valued.v (u n ^ 2 - a) ≤ Valued.v (4 : L) * π ^ (n + 1)`
  have hinv : ∀ n : ℕ, Valued.v (u n) = 1 ∧ Valued.v (u n ^ 2 - a) ≤ Valued.v (4 : L) * π ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simp [u], ?_⟩
      change Valued.v (1 ^ 2 - (d : L)) ≤ Valued.v (4 : L) * π ^ 1
      rw [one_pow, pow_one, hv4_eq]
      calc Valued.v (1 - (d : L)) ≤ π ^ 3 := h1md
        _ = π ^ 2 * π := by rw [pow_succ]
        _ ≤ Valued.v (2 : L) ^ 2 * π := by gcongr
    | succ n ih =>
      obtain ⟨hun1, herr⟩ := ih
      have hun_ne : u n ≠ 0 := by
        intro h0; rw [h0, map_zero] at hun1; exact zero_ne_one hun1
      have h2_ne : (2 : L) ≠ 0 := by exact_mod_cast (by norm_num : (2 : ℚ) ≠ 0)
      have hdiff_eq : u (n + 1) - u n = -(u n ^ 2 - a) / (2 * u n) := by
        rw [hu_step n]; rw [eq_div_iff (mul_ne_zero h2_ne hun_ne)]; have h1 : ((u n + a / u n) / 2 - u n) * (2 * u n) = ((u n + a / u n) / 2 * 2) * u n - 2 * u n ^ 2 := by ring
        rw [h1, div_mul_cancel₀ _ h2_ne, add_mul, div_mul_cancel₀ _ hun_ne]; ring
      have hdiff_val : Valued.v (u (n + 1) - u n) ≤ Valued.v (2 : L) * π ^ (n + 1) := by
        rw [hdiff_eq, map_div₀, Valuation.map_neg, map_mul, hun1, mul_one]
        calc Valued.v (u n ^ 2 - a) / Valued.v (2 : L)
            ≤ (Valued.v (4 : L) * π ^ (n + 1)) / Valued.v (2 : L) :=
              by gcongr
          _ = (Valued.v (2 : L) ^ 2 * π ^ (n + 1)) / Valued.v (2 : L) := by rw [hv4_eq]
          _ = Valued.v (2 : L) * π ^ (n + 1) := by
              rw [sq, mul_assoc, mul_div_cancel_left₀ _ hv2_pos.ne']
      have hdiff_lt1 : Valued.v (u (n + 1) - u n) < 1 := by
        calc Valued.v (u (n + 1) - u n)
            ≤ Valued.v (2 : L) * π ^ (n + 1) := hdiff_val
          _ ≤ 1 * π ^ (n + 1) := mul_le_mul_of_nonneg_right (by simpa using valued_intCast_le_one v 2) zero_le
          _ = π ^ (n + 1) := one_mul _
          _ ≤ π := pow_le_of_le_one hπ_pos.le hπ_lt.le (Nat.succ_ne_zero n)
          _ < 1 := hπ_lt
      have hun1' : Valued.v (u (n + 1)) = 1 := by
        have h1 : u (n + 1) = u n + (u (n + 1) - u n) := by ring
        rw [h1, Valued.v.map_add_eq_of_lt_left (hdiff_lt1.trans_eq hun1.symm), hun1]
      have herr_eq : u (n + 1) ^ 2 - a = (u n ^ 2 - a) ^ 2 / (4 * u n ^ 2) := by
        rw [hu_step n]; have h4u : (4 : L) * u n ^ 2 = (2 * u n) ^ 2 := by ring
        have h4u_ne : (4 : L) * u n ^ 2 ≠ 0 := by rw [h4u]; exact pow_ne_zero 2 (mul_ne_zero h2_ne hun_ne)
        rw [eq_div_iff h4u_ne]
        have h1 : (((u n + a / u n) / 2) ^ 2 - a) * (4 * u n ^ 2) = (((u n + a / u n) / 2 * 2) * u n) ^ 2 - 4 * a * u n ^ 2 := by ring
        rw [h1, div_mul_cancel₀ _ h2_ne, add_mul, div_mul_cancel₀ _ hun_ne]; ring
      have herr' : Valued.v (u (n + 1) ^ 2 - a) ≤ Valued.v (4 : L) * π ^ (n + 2) := by
        rw [herr_eq, map_div₀, map_pow, map_mul, map_pow, hun1, one_pow, mul_one]
        have hv4_ne : Valued.v (4 : L) ≠ 0 := by rw [hv4_eq]; exact pow_ne_zero 2 hv2_pos.ne'
        calc Valued.v (u n ^ 2 - a) ^ 2 / Valued.v (4 : L)
            ≤ (Valued.v (4 : L) * π ^ (n + 1)) ^ 2 / Valued.v (4 : L) := by
              gcongr; exact zero_le
          _ = Valued.v (4 : L) * π ^ (2 * (n + 1)) := by
              rw [mul_pow, sq, mul_assoc, mul_div_cancel_left₀ _ hv4_ne, ← pow_mul, mul_comm (n + 1) 2]
          _ ≤ Valued.v (4 : L) * π ^ (n + 2) := by
              exact mul_le_mul_of_nonneg_left (pow_le_pow_right_of_le_one' hπ_lt.le (by omega)) zero_le
      exact ⟨hun1', herr'⟩
  -- Show `u` is Cauchy in `L` and converges to `x` with `x ^ 2 = a`.
  have hstep_val : ∀ n : ℕ, Valued.v (u (n + 1) - u n) ≤ π ^ (n + 1) := by
    intro n
    have hun1 := (hinv n).1
    have herr := (hinv n).2
    have hun_ne : u n ≠ 0 := fun h0 => by rw [h0, map_zero] at hun1; exact zero_ne_one hun1
    have h2_ne : (2 : L) ≠ 0 := by exact_mod_cast (by norm_num : (2 : ℚ) ≠ 0)
    have hdiff_eq : u (n + 1) - u n = -(u n ^ 2 - a) / (2 * u n) := by
      rw [hu_step n]; rw [eq_div_iff (mul_ne_zero h2_ne hun_ne)]; have h1 : ((u n + a / u n) / 2 - u n) * (2 * u n) = ((u n + a / u n) / 2 * 2) * u n - 2 * u n ^ 2 := by ring
      rw [h1, div_mul_cancel₀ _ h2_ne, add_mul, div_mul_cancel₀ _ hun_ne]; ring
    rw [hdiff_eq, map_div₀, Valuation.map_neg, map_mul, hun1, mul_one]
    calc Valued.v (u n ^ 2 - a) / Valued.v (2 : L)
        ≤ (Valued.v (4 : L) * π ^ (n + 1)) / Valued.v (2 : L) := by gcongr
      _ = Valued.v (2 : L) * π ^ (n + 1) := by
          rw [hv4_eq, sq, mul_assoc, mul_div_cancel_left₀ _ hv2_pos.ne']
      _ ≤ 1 * π ^ (n + 1) := mul_le_mul_of_nonneg_right (by simpa using valued_intCast_le_one v 2) zero_le
      _ = π ^ (n + 1) := one_mul _
  have hcauchy : CauchySeq u := by
    rw [(Valued.hasBasis_uniformity L (WithZero (Multiplicative ℤ))).cauchySeq_iff]
    intro γ _
    let valL : Valuation L (WithZero (Multiplicative ℤ)) := Valued.v
    obtain ⟨N, hN⟩ := exists_pow_lt₀ hπ_lt
      (Units.map (MonoidWithZeroHom.ValueGroup₀.embedding (f := (.ofClass valL))) γ)
    refine ⟨N, fun m hm n hn => ?_⟩
    change Valued.v.restrict (u n - u m) < γ.1
    rw [Valuation.restrict_lt_iff_lt_embedding]
    have hle_N : ∀ i j : ℕ, N ≤ i → i ≤ j → Valued.v (u j - u i) ≤ π ^ (N + 1) := by
      intro i j hi hij
      induction j with
      | zero =>
        have hi0 : i = 0 := by omega
        subst hi0; simp
      | succ j ih =>
        rcases eq_or_lt_of_le hij with rfl | hlt
        · simp
        · have hij' : i ≤ j := Nat.lt_succ_iff.mp hlt
          have h1 : u (j + 1) - u i = (u (j + 1) - u j) + (u j - u i) := by ring
          rw [h1]
          refine (Valued.v.map_add _ _).trans (max_le ?_ (ih hij'))
          exact (hstep_val j).trans (pow_le_pow_right_of_le_one' hπ_lt.le (by omega))
    have hbd : Valued.v (u n - u m) ≤ π ^ (N + 1) := by
      rcases le_total m n with hmn | hnm
      · exact hle_N m n hm hmn
      · rw [← Valuation.map_neg, neg_sub]; exact hle_N n m hn hnm
    exact lt_of_le_of_lt (hbd.trans (pow_le_pow_right_of_le_one' hπ_lt.le (by omega))) hN
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hx2 : x ^ 2 = a := by
    have ht1 : Tendsto (fun n => u n ^ 2 - a) atTop (nhds (x ^ 2 - a)) :=
      (hx.pow 2).sub tendsto_const_nhds
    have ht2 : Tendsto (fun n => u n ^ 2 - a) atTop (nhds 0) := by
      rw [(Valued.hasBasis_nhds_zero L (WithZero (Multiplicative ℤ))).tendsto_right_iff]
      intro γ _
      let valL : Valuation L (WithZero (Multiplicative ℤ)) := Valued.v
      obtain ⟨N, hN⟩ := exists_pow_lt₀ hπ_lt
        (Units.map (MonoidWithZeroHom.ValueGroup₀.embedding (f := (.ofClass valL))) γ)
      rw [Filter.eventually_atTop]
      refine ⟨N, fun n hn => ?_⟩
      change Valued.v.restrict (u n ^ 2 - a) < γ.1
      rw [Valuation.restrict_lt_iff_lt_embedding]
      calc Valued.v (u n ^ 2 - a)
          ≤ Valued.v (4 : L) * π ^ (n + 1) := (hinv n).2
        _ ≤ 1 * π ^ (n + 1) := mul_le_mul_of_nonneg_right (by simpa using valued_intCast_le_one v 4) zero_le
        _ = π ^ (n + 1) := one_mul _
        _ ≤ π ^ N := pow_le_pow_right_of_le_one' hπ_lt.le (by omega)
        _ < _ := hN
    exact sub_eq_zero.mp (tendsto_nhds_unique ht1 ht2)
  have hx_ne : x ≠ 0 := by
    intro h0
    have ha0 : a = 0 := by rw [← hx2, h0, zero_pow (by norm_num)]
    have hdQ : (d : ℚ) = 0 := (algebraMap ℚ L).injective (by simpa [a] using ha0)
    exact hd (by exact_mod_cast hdQ)
  exact ⟨Units.mk0 x hx_ne, hx2⟩

/- ### Part 3: Quadratic reciprocity & completely multiplicative twisting of Euler products -/

private lemma jacobiSym_prime_eq {d : ℤ} (hd : d < 0) (h8 : (8 : ℤ) ∣ 1 - d) :
    jacobiSym 2 d.natAbs = 1 ∧
    ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → jacobiSym (p : ℤ) d.natAbs = legendreSym p d := by
  have hd_abs : (d.natAbs : ℤ) = -d := Int.ofNat_natAbs_of_nonpos hd.le
  have hmod8 : d.natAbs % 8 = 7 := by omega
  have hmod4 : d.natAbs % 4 = 3 := by omega
  have hodd : d.natAbs % 2 = 1 := by omega
  constructor
  · rw [jacobiSym.at_two (Nat.odd_iff.mpr hodd)]
    have h7 : (d.natAbs : ZMod 8) = 7 := by
      rw [← Nat.mod_add_div d.natAbs 8, hmod8]
      push_cast
      simp [show (8 : ZMod 8) = 0 by decide]
    rw [h7]; decide
  · intro p _ hp2
    have hp : p.Prime := Fact.out
    have hp_odd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | h
      · exact absurd rfl hp2
      · exact h
    rw [jacobiSym.legendreSym.to_jacobiSym]
    have hd_eq : d = (-1 : ℤ) * (d.natAbs : ℤ) := by linarith
    conv_rhs => rw [hd_eq]
    rw [jacobiSym.mul_left, jacobiSym.at_neg_one (Nat.odd_iff.mpr hp_odd)]
    rw [jacobiSym.quadratic_reciprocity (Nat.odd_iff.mpr hp_odd) (Nat.odd_iff.mpr hodd)]
    -- Both sides have `(-1) ^ (p / 2)`!
    have h1 : ZMod.χ₄ (p : ZMod 4) = (-1 : ℤ) ^ (p / 2) := by
      have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases hp4 with h | h
      · have hz : (p : ZMod 4) = 1 := by
          rw [← Nat.mod_add_div p 4, h]; push_cast; simp [show (4 : ZMod 4) = 0 by decide]
        have heven : p / 2 % 2 = 0 := by omega
        rw [hz, neg_one_pow_eq_pow_mod_two, heven]; decide
      · have hz : (p : ZMod 4) = 3 := by
          rw [← Nat.mod_add_div p 4, h]; push_cast; simp [show (4 : ZMod 4) = 0 by decide]
        have hodd2 : p / 2 % 2 = 1 := by omega
        rw [hz, neg_one_pow_eq_pow_mod_two, hodd2]; decide
    have h2 : (-1 : ℤ) ^ (p / 2 * (d.natAbs / 2)) = (-1 : ℤ) ^ (p / 2) := by
      have hd2_odd : d.natAbs / 2 % 2 = 1 := by omega
      rw [mul_comm, pow_mul, neg_one_pow_eq_pow_mod_two, hd2_odd, pow_one]
    rw [h1, h2]

private lemma coeff_inv_quad_twist {a q χ : ℤ} (hχ : χ ^ 2 = 1) (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.invOfUnit ((1 - C (χ * a) * X + C q * X ^ 2 : ℤ[X]) : PowerSeries ℤ) 1) =
      χ ^ k * PowerSeries.coeff k (PowerSeries.invOfUnit ((1 - C a * X + C q * X ^ 2 : ℤ[X]) : PowerSeries ℤ) 1) := by
  obtain ⟨hc0, hc1, hrec⟩ := coeff_inv_quad_recurrence a q
  obtain ⟨hd0, hd1, hrec'⟩ := coeff_inv_quad_recurrence (χ * a) q
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases k with _ | _ | k
    · rw [hd0, hc0]; simp
    · rw [hd1, hc1]; simp
    · rw [hrec' k, hrec k, ih (k + 1) (by omega), ih k (by omega)]
      set c1 := PowerSeries.coeff (k + 1) (PowerSeries.invOfUnit ((1 - C a * X + C q * X ^ 2 : ℤ[X]) : PowerSeries ℤ) 1)
      set c0 := PowerSeries.coeff k (PowerSeries.invOfUnit ((1 - C a * X + C q * X ^ 2 : ℤ[X]) : PowerSeries ℤ) 1)
      have h1 : χ ^ (k + 2) = χ ^ 2 * χ ^ k := by ring
      have h2 : χ ^ (k + 2) = χ * χ ^ (k + 1) := by ring
      calc χ * a * (χ ^ (k + 1) * c1) - q * (χ ^ k * c0)
          = (χ * χ ^ (k + 1)) * (a * c1) - χ ^ k * (q * c0) := by ring
        _ = χ ^ (k + 2) * (a * c1) - χ ^ k * (q * c0) := by rw [← h2]
        _ = χ ^ k * (a * c1 - q * c0) := by rw [h1, hχ, one_mul]; ring
        _ = χ ^ (k + 2) * (a * c1 - q * c0) := by rw [h1, hχ, one_mul]

/-- Completely multiplicative pointwise multiplication distributes over Dirichlet convolution. -/
private lemma pmul_dirichlet_mul {χ : ArithmeticFunction ℤ}
    (_hχ1 : χ 1 = 1) (hχm : ∀ m n, χ (m * n) = χ m * χ n)
    (f g : ArithmeticFunction ℤ) (n : ℕ) :
    χ n * (f * g) n = (ArithmeticFunction.pmul χ f * ArithmeticFunction.pmul χ g) n := by
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hmul : x.1 * x.2 = n := (Nat.mem_divisorsAntidiagonal.mp hx).1
  simp only [ArithmeticFunction.pmul_apply]
  rw [← hmul, hχm x.1 x.2]
  ring

private lemma pmul_finset_prod {ι : Type*} (s : Finset ι) {χ : ArithmeticFunction ℤ}
    (hχ1 : χ 1 = 1) (hχm : ∀ m n, χ (m * n) = χ m * χ n)
    (f : ι → ArithmeticFunction ℤ) :
    ArithmeticFunction.pmul χ (∏ v ∈ s, f v) = ∏ v ∈ s, ArithmeticFunction.pmul χ (f v) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext n
    rcases eq_or_ne n 1 with rfl | hn1
    · simp [ArithmeticFunction.pmul_apply, hχ1]
    · simp [ArithmeticFunction.pmul_apply, ArithmeticFunction.one_apply_ne hn1]
  | insert v s hv ih =>
    rw [Finset.prod_insert hv, Finset.prod_insert hv, ← ih]
    ext n
    exact pmul_dirichlet_mul hχ1 hχm (f v) (∏ w ∈ s, f w) n

/- ### Part 4: Legendre point-count twist over `ZMod p` (odd prime `p`) -/

private lemma card_sq_eq_legendre {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (c : ZMod p) :
    ((Finset.univ.filter (fun y : ZMod p => y ^ 2 = c)).card : ℤ) = 1 + legendreSym p c.val := by
  have hp : p.Prime := Fact.out
  have h2ne : (2 : ZMod p) ≠ 0 := by
    rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num, Ne, ZMod.natCast_eq_zero_iff]
    intro h; have := Nat.le_of_dvd (by norm_num) h; have := hp.two_le; omega
  have hc_cast : ((c.val : ℤ) : ZMod p) = c := by simp
  by_cases hc0 : c = 0
  · subst hc0
    have hset : Finset.univ.filter (fun y : ZMod p => y ^ 2 = 0) = {0} := by ext y; simp
    rw [hset, Finset.card_singleton]
    simp
  · by_cases hsq : IsSquare c
    · obtain ⟨y, hy⟩ := hsq
      have hy2 : y ^ 2 = c := by rw [sq, hy]
      have hy_ne : y ≠ 0 := fun h0 => hc0 (by rw [← hy2, h0, zero_pow (by norm_num)])
      have hset : Finset.univ.filter (fun z : ZMod p => z ^ 2 = c) = {y, -y} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, ← hy2]
        exact sq_eq_sq_iff_eq_or_eq_neg
      rw [hset, Finset.card_pair]
      · have hleg : legendreSym p c.val = 1 :=
          (legendreSym.eq_one_iff p (by rwa [hc_cast])).mpr (by rw [hc_cast]; exact ⟨y, hy⟩)
        rw [hleg]; norm_num
      · intro heq
        have h2y : (2 : ZMod p) * y = 0 := by
          calc (2 : ZMod p) * y = y + y := by ring
            _ = y + -y := by conv_rhs => rw [← heq]
            _ = 0 := add_neg_cancel y
        exact (mul_eq_zero.mp h2y).elim h2ne hy_ne
    · have hset : Finset.univ.filter (fun z : ZMod p => z ^ 2 = c) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro z _ hz; exact hsq ⟨z, by rw [← sq, hz]⟩
      rw [hset, Finset.card_empty]
      have hleg : legendreSym p c.val = -1 :=
        (legendreSym.eq_neg_one_iff p).mpr (by rwa [hc_cast])
      rw [hleg]; norm_num

private lemma ap_twist_eq_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (W : WeierstrassCurve (ZMod p)) [W.IsElliptic] (d : ℤ) (hd_ne : (d : ZMod p) ≠ 0) :
    let Wd : WeierstrassCurve (ZMod p) :=
      ⟨0, (d : ZMod p) * W.b₂ / 4, 0, (d : ZMod p) ^ 2 * W.b₄ / 2, (d : ZMod p) ^ 3 * W.b₆ / 4⟩
    ((p : ℤ) + 1 - (Nat.card Wd.toAffine.Point : ℤ)) =
      legendreSym p d * ((p : ℤ) + 1 - (Nat.card W.toAffine.Point : ℤ)) := by
  intro Wd
  have hp : p.Prime := Fact.out
  have h2ne : (2 : ZMod p) ≠ 0 := by
    rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num, Ne, ZMod.natCast_eq_zero_iff]
    intro h; have := Nat.le_of_dvd (by norm_num) h; have := hp.two_le; omega
  have h4ne : (4 : ZMod p) ≠ 0 := by
    have : (4 : ZMod p) = 2 * 2 := by ring
    rw [this]; exact mul_ne_zero h2ne h2ne
  have hWd_ell : Wd.IsElliptic := by
    refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
    have hΔ : Wd.Δ = (d : ZMod p) ^ 6 * W.Δ := by
      simp only [Wd, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      field_simp [h2ne, h4ne]; ring
    rw [hΔ]
    exact mul_ne_zero (pow_ne_zero 6 hd_ne) (W.coe_Δ' ▸ W.Δ'.ne_zero)
  let g : ZMod p → ZMod p := fun x =>
    x ^ 3 + (W.b₂ / 4) * x ^ 2 + (W.b₄ / 2) * x + (W.b₆ / 4)
  -- Point count of `W`: `1 + ∑ x, (1 + legendreSym p (g x))`
  have hcard_W : (Nat.card W.toAffine.Point : ℤ) =
      (p : ℤ) + 1 + ∑ x : ZMod p, legendreSym p (g x).val := by
    let Sol : Finset (ZMod p × ZMod p) := Finset.univ.filter (fun q => q.2 ^ 2 = g q.1)
    have hbij : W.toAffine.Point ≃ Option {q : ZMod p × ZMod p // q ∈ Sol} :=
      { toFun := fun P => match P with
          | .zero => none
          | .some x y h => some ⟨(x, y + (W.a₁ * x + W.a₃) / 2), by
              simp only [Sol, Finset.mem_filter, Finset.mem_univ, true_and]
              have h1 := (Affine.equation_iff ..).mp h.left
              dsimp only [g, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
              have hid : (y + (W.a₁ * x + W.a₃) / 2) ^ 2 -
                  (x ^ 3 + (W.a₁ ^ 2 + 4 * W.a₂) / 4 * x ^ 2 + (2 * W.a₄ + W.a₁ * W.a₃) / 2 * x +
                    (W.a₃ ^ 2 + 4 * W.a₆) / 4) =
                  (y ^ 2 + W.a₁ * x * y + W.a₃ * y) - (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) := by
                field_simp [h2ne, h4ne]; ring
              exact sub_eq_zero.mp (hid.trans (sub_eq_zero.mpr h1))⟩
        invFun := fun o => match o with
          | none => .zero
          | some ⟨(x, y), hy⟩ => .some x (y - (W.a₁ * x + W.a₃) / 2)
              (W.toAffine.equation_iff_nonsingular.mp <| by
                rw [Affine.equation_iff]
                have hy' : y ^ 2 = g x := (Finset.mem_filter.mp hy).2
                dsimp only [g, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆] at hy'
                have hid : ((y - (W.a₁ * x + W.a₃) / 2) ^ 2 + W.a₁ * x * (y - (W.a₁ * x + W.a₃) / 2) +
                    W.a₃ * (y - (W.a₁ * x + W.a₃) / 2)) - (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) =
                    y ^ 2 - (x ^ 3 + (W.a₁ ^ 2 + 4 * W.a₂) / 4 * x ^ 2 + (2 * W.a₄ + W.a₁ * W.a₃) / 2 * x +
                      (W.a₃ ^ 2 + 4 * W.a₆) / 4) := by
                  field_simp [h2ne, h4ne]; ring
                exact sub_eq_zero.mp (hid.trans (sub_eq_zero.mpr hy')))
        left_inv := fun P => by cases P <;> simp
        right_inv := fun o => by rcases o with _ | ⟨⟨x, y⟩, hy⟩ <;> simp }
    have h1 : Nat.card W.toAffine.Point = 1 + Sol.card := by
      rw [Nat.card_congr hbij, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_coe]; omega
    have hfib := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := Sol)
      (t := (Finset.univ : Finset (ZMod p))) (fun _ _ => Finset.mem_univ _)
    have hfib_eq : ∀ x : ZMod p, (Sol.filter (fun q => q.1 = x)).card =
        (Finset.univ.filter (fun y : ZMod p => y ^ 2 = g x)).card := by
      intro x
      refine Finset.card_bij (fun q _ => q.2) ?_ ?_ ?_
      · intro q hq; simp only [Sol, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; rw [← hq.2]; exact hq.1
      · intro q₁ hq₁ q₂ hq₂ h2; simp only [Finset.mem_filter] at hq₁ hq₂; exact Prod.ext (hq₁.2.trans hq₂.2.symm) h2
      · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy; exact ⟨(x, y), by simp [Sol, hy], rfl⟩
    rw [h1, hfib, Finset.sum_congr rfl (fun x _ => hfib_eq x), Nat.cast_add, Nat.cast_one, Nat.cast_sum]
    have hsum : ∑ x : ZMod p, ((Finset.univ.filter (fun y : ZMod p => y ^ 2 = g x)).card : ℤ) =
        (p : ℤ) + ∑ x : ZMod p, legendreSym p (g x).val := by
      simp_rw [card_sq_eq_legendre hp2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        ZMod.card, nsmul_eq_mul, mul_one]
    rw [hsum]; ring
  -- Point count of `Wd`: via `(x, y) ↦ (x / d, y / d)`, `y^2 = d^3 g(x/d)` ↔ `y'^2 = d * g(x')`!
  have hcard_Wd : (Nat.card Wd.toAffine.Point : ℤ) =
      (p : ℤ) + 1 + ∑ x : ZMod p, legendreSym p ((d : ZMod p) * g x).val := by
    let Sol : Finset (ZMod p × ZMod p) := Finset.univ.filter (fun q => q.2 ^ 2 = (d : ZMod p) * g q.1)
    have hbij : Wd.toAffine.Point ≃ Option {q : ZMod p × ZMod p // q ∈ Sol} :=
      { toFun := fun P => match P with
          | .zero => none
          | .some x y h => some ⟨(x / (d : ZMod p), y / (d : ZMod p)), by
              simp only [Sol, Finset.mem_filter, Finset.mem_univ, true_and]
              have h1 := (Affine.equation_iff ..).mp h.left
              simp only [Wd] at h1
              dsimp only [g]
              field_simp [hd_ne, h2ne, h4ne] at h1 ⊢
              linear_combination h1⟩
        invFun := fun o => match o with
          | none => .zero
          | some ⟨(x, y), hy⟩ => .some ((d : ZMod p) * x) ((d : ZMod p) * y)
              (Wd.toAffine.equation_iff_nonsingular.mp <| by
                rw [Affine.equation_iff]
                have hy' : y ^ 2 = (d : ZMod p) * g x := (Finset.mem_filter.mp hy).2
                change ((d : ZMod p) * y) ^ 2 + 0 * ((d : ZMod p) * x) * ((d : ZMod p) * y) +
                    0 * ((d : ZMod p) * y) =
                  ((d : ZMod p) * x) ^ 3 + ((d : ZMod p) * W.b₂ / 4) * ((d : ZMod p) * x) ^ 2 +
                    ((d : ZMod p) ^ 2 * W.b₄ / 2) * ((d : ZMod p) * x) + (d : ZMod p) ^ 3 * W.b₆ / 4
                rw [mul_pow, hy']
                dsimp only [g]
                ring)
        left_inv := fun P => by
          cases P with
          | zero => rfl
          | some x y h => simp [mul_div_cancel₀ _ hd_ne]
        right_inv := fun o => by
          rcases o with _ | ⟨⟨x, y⟩, hy⟩
          · rfl
          · simp [mul_div_cancel_left₀ _ hd_ne] }
    have h1 : Nat.card Wd.toAffine.Point = 1 + Sol.card := by
      rw [Nat.card_congr hbij, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_coe]; omega
    have hfib := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := Sol)
      (t := (Finset.univ : Finset (ZMod p))) (fun _ _ => Finset.mem_univ _)
    have hfib_eq : ∀ x : ZMod p, (Sol.filter (fun q => q.1 = x)).card =
        (Finset.univ.filter (fun y : ZMod p => y ^ 2 = (d : ZMod p) * g x)).card := by
      intro x
      refine Finset.card_bij (fun q _ => q.2) ?_ ?_ ?_
      · intro q hq; simp only [Sol, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; rw [← hq.2]; exact hq.1
      · intro q₁ hq₁ q₂ hq₂ h2; simp only [Finset.mem_filter] at hq₁ hq₂; exact Prod.ext (hq₁.2.trans hq₂.2.symm) h2
      · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy; exact ⟨(x, y), by simp [Sol, hy], rfl⟩
    rw [h1, hfib, Finset.sum_congr rfl (fun x _ => hfib_eq x), Nat.cast_add, Nat.cast_one, Nat.cast_sum]
    have hsum : ∑ x : ZMod p, ((Finset.univ.filter (fun y : ZMod p => y ^ 2 = (d : ZMod p) * g x)).card : ℤ) =
        (p : ℤ) + ∑ x : ZMod p, legendreSym p ((d : ZMod p) * g x).val := by
      simp_rw [card_sq_eq_legendre hp2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        ZMod.card, nsmul_eq_mul, mul_one]
    rw [hsum]; ring
  rw [hcard_W, hcard_Wd]
  have hmul_sum : ∑ x : ZMod p, legendreSym p ((d : ZMod p) * g x).val =
      legendreSym p d * ∑ x : ZMod p, legendreSym p (g x).val := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hmod : (((((d : ZMod p) * g x).val : ℤ) : ZMod p)) = ((d * (g x).val : ℤ) : ZMod p) := by
      simp
    have hleg_eq : legendreSym p ((d : ZMod p) * g x).val = legendreSym p (d * (g x).val) := by
      rw [legendreSym.mod p (((d : ZMod p) * g x).val : ℤ),
        legendreSym.mod p (d * ((g x).val : ℤ))]
      congr 1
      exact (ZMod.intCast_eq_intCast_iff _ _ p).mp hmod
    rw [hleg_eq, legendreSym.mul]
  rw [hmul_sum]; ring

/- ### Part 5: 3-Case Local Euler Factor Identity & Main Theorem -/

/-- The quadratic twist `Ed` of `E` over `ℚ`. -/
private noncomputable def twistCurve (E : WeierstrassCurve ℚ) (d : ℤ) : WeierstrassCurve ℚ :=
  ⟨0, d * E.b₂ / 4, 0, d ^ 2 * E.b₄ / 2, d ^ 3 * E.b₆ / 4⟩

private lemma twistCurve_Δ (E : WeierstrassCurve ℚ) (d : ℤ) :
    (twistCurve E d).Δ = (d : ℚ) ^ 6 * E.Δ := by
  simp only [twistCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

private lemma twistCurve_c₄ (E : WeierstrassCurve ℚ) (d : ℤ) :
    (twistCurve E d).c₄ = (d : ℚ) ^ 2 * E.c₄ := by
  simp only [twistCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

-- Main theorem proving `H2` of `WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R3.H1.R2`.
set_option maxHeartbeats 800000 in
theorem quad_twist_lfunc :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R3_H1_R2.H2 := by
  intro E _ d hd hsq hcong
  let Ed := twistCurve E d
  have hd_ne : d ≠ 0 := hd.ne
  have h8 : (8 : ℤ) ∣ 1 - d := by
    have h2dvd : 2 ∣ 2 * E.Δ.num.natAbs * E.a₁.den * E.a₂.den * E.a₃.den * E.a₄.den * E.a₆.den := by
      refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_right 2 _) _) _) _) _) _
    simpa using hcong 2 Nat.prime_two h2dvd
  obtain ⟨hjac2, hjac_odd⟩ := jacobiSym_prime_eq hd h8
  let χ : ArithmeticFunction ℤ := ⟨fun n => if n = 0 then 0 else jacobiSym (n : ℤ) d.natAbs, rfl⟩
  have hχ1 : χ 1 = 1 := by simp [χ, jacobiSym.one_left]
  have hχm : ∀ m n : ℕ, χ (m * n) = χ m * χ n := by
    intro m n
    by_cases hm : m = 0
    · simp [χ, hm]
    · by_cases hn : n = 0
      · simp [χ, hn]
      · have hmn : m * n ≠ 0 := mul_ne_zero hm hn
        simp only [χ, ArithmeticFunction.coe_mk, hmn, hm, hn, ↓reduceIte, Nat.cast_mul]
        exact jacobiSym.mul_left (m : ℤ) (n : ℤ) d.natAbs
  -- Local Euler factor identity at every finite place `v` of `ℚ`
  let fE : HeightOneSpectrum (𝓞 ℚ) → ArithmeticFunction ℤ := fun v =>
    (E.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ)
  let fEd : HeightOneSpectrum (𝓞 ℚ) → ArithmeticFunction ℤ := fun v =>
    (Ed.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ)
  have hlocal : ∀ v : HeightOneSpectrum (𝓞 ℚ), fEd v = ArithmeticFunction.pmul χ (fE v) := by
    intro v
    set R := v.adicCompletionIntegers ℚ
    set L := v.adicCompletion ℚ
    set p := Ideal.absNorm v.asIdeal
    have hp : p.Prime := rat_absNorm_prime v
    have hp_gt1 : 1 < p := hp.one_lt
    have hfin : Finite (ResidueField R) := finite_residueField_adicCompletionIntegers v
    let : Fintype (ResidueField R) := Fintype.ofFinite _
    have hcard_eq : Nat.card (ResidueField R) = p := card_residueField_adicCompletionIntegers v
    have hfintype_card : Fintype.card (ResidueField R) = p := by
      rw [← Nat.card_eq_fintype_card, hcard_eq]
    have hEL_ell : (E.baseChange L).IsElliptic := by
      refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
      dsimp only [WeierstrassCurve.baseChange]; rw [WeierstrassCurve.map_Δ]
      exact (map_ne_zero_iff (algebraMap ℚ L) (algebraMap ℚ L).injective).mpr (E.coe_Δ' ▸ E.Δ'.ne_zero)
    have hEdL_ell : (Ed.baseChange L).IsElliptic := by
      refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
      dsimp only [WeierstrassCurve.baseChange]; rw [WeierstrassCurve.map_Δ, twistCurve_Δ]
      have hne : (d : ℚ) ^ 6 * E.Δ ≠ 0 :=
        mul_ne_zero (pow_ne_zero 6 (by exact_mod_cast hd_ne)) (E.coe_Δ' ▸ E.Δ'.ne_zero)
      exact (map_ne_zero_iff (algebraMap ℚ L) (algebraMap ℚ L).injective).mpr hne
    -- Split into the 3 cases!
    by_cases hbad : p ∣ 2 * E.Δ.num.natAbs * E.a₁.den * E.a₂.den * E.a₃.den * E.a₄.den * E.a₆.den
    · -- CASE 1: `p ^ 3 ∣ 1 - d`
      have hcub : (p : ℤ) ^ 3 ∣ 1 - d := hcong p hp hbad
      have hχp : χ p = 1 := by
        simp only [χ, ArithmeticFunction.coe_mk, hp.ne_zero, ↓reduceIte]
        by_cases hp2 : p = 2
        · rw [hp2]; exact hjac2
        · have : Fact p.Prime := ⟨hp⟩
          rw [hjac_odd p hp2]
          have hd1 : (d : ZMod p) = 1 := by
            have h1 : (p : ℤ) ∣ 1 - d := dvd_trans (dvd_pow_self _ (by norm_num)) hcub
            have h2 : ((1 - d : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h1
            push_cast at h2; linear_combination -h2
          rw [legendreSym.eq_one_iff p (by rw [hd1]; exact one_ne_zero)]
          rw [hd1]; exact IsSquare.one
      -- Show `fEd v = fE v` via `exists_sq_eq_of_dvd_cube` + `localEulerFactor_variableChange`
      obtain ⟨u, hu⟩ := exists_sq_eq_of_dvd_cube v hd_ne hcub
      let C1 : VariableChange L := ⟨1, 0, -(E.baseChange L).a₁ / 2, -(E.baseChange L).a₃ / 2⟩
      let C2 : VariableChange L := ⟨u⁻¹, 0, 0, 0⟩
      have h2L : (2 : L) ≠ 0 := by exact_mod_cast (by norm_num : (2 : ℚ) ≠ 0)
      have h4L : (4 : L) ≠ 0 := by exact_mod_cast (by norm_num : (4 : ℚ) ≠ 0)
      have hVC : (C2 * C1) • (E.baseChange L) = Ed.baseChange L := by
        rw [mul_smul]
        refine WeierstrassCurve.ext ?_ ?_ ?_ ?_ ?_ <;> simp only [C1, C2, Ed, twistCurve,
          WeierstrassCurve.baseChange, WeierstrassCurve.map, variableChange_a₁, variableChange_a₂,
          variableChange_a₃, variableChange_a₄, variableChange_a₆, WeierstrassCurve.b₂,
          WeierstrassCurve.b₄, WeierstrassCurve.b₆, Units.val_one, inv_one, one_pow, one_mul,
          mul_zero, add_zero, sub_zero, zero_mul, inv_inv, map_zero,
          map_div₀, map_mul, map_pow, map_add, map_intCast, map_ofNat]
        · ring
        · have hu2 : (u : L) ^ 2 = (d : L) := hu
          rw [← hu2]; try field_simp [h2L, h4L]
          ring
        · ring
        · have hu4 : (u : L) ^ 4 = (d : L) ^ 2 := by rw [← hu]; ring
          rw [← hu4]; try field_simp [h2L, h4L]
          ring
        · have hu6 : (u : L) ^ 6 = (d : L) ^ 3 := by rw [← hu]; ring
          rw [← hu6]; try field_simp [h2L, h4L]
          ring
      have hfeq : fEd v = fE v := by
        dsimp only [fEd, fE]
        rw [← hVC]
        exact localEulerFactor_variableChange (R := v.adicCompletionIntegers ℚ)
          (E.baseChange (v.adicCompletion ℚ)) (C2 * C1)
      rw [hfeq]
      ext n
      simp only [ArithmeticFunction.pmul_apply]
      by_cases hpow : ∃ k : ℕ, n = p ^ k
      · obtain ⟨k, rfl⟩ := hpow
        have hχpk : χ (p ^ k) = 1 := by
          induction k with
          | zero => simpa using hχ1
          | succ k ih => rw [pow_succ, hχm, ih, hχp, mul_one]
        rw [hχpk, one_mul]
      · have h0 : fE v n = 0 := by
          dsimp only [fE]
          rw [WeierstrassCurve.localEulerFactor, ArithmeticFunction.ofPowerSeries_apply (hcard_eq ▸ hp_gt1)]
          exact Function.extend_apply' _ _ _ (fun ⟨k, hk⟩ => hpow ⟨k, (hcard_eq ▸ hk).symm⟩)
        rw [h0, mul_zero]
    · -- `p` is odd, `p ∤ E.Δ.num.natAbs`, and `p ∤ E.a_i.den` for all `i`!
      have hp2 : p ≠ 2 := by
        intro h; apply hbad; rw [h]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 2 _) _) _) _) _) _
      have hΔnum : ¬ p ∣ E.Δ.num.natAbs := fun h => hbad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _) _) _)
      have ha1d : ¬ p ∣ E.a₁.den := fun h => hbad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _) _)
      have ha2d : ¬ p ∣ E.a₂.den := fun h => hbad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _)
      have ha3d : ¬ p ∣ E.a₃.den := fun h => hbad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right h _) _) _)
      have ha4d : ¬ p ∣ E.a₄.den := fun h => hbad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)
      have ha6d : ¬ p ∣ E.a₆.den := fun h => hbad (dvd_mul_of_dvd_right h _)
      -- All `E.a_i` are `R`-integral!
      have hva1 : Valued.v (algebraMap ℚ L E.a₁) ≤ 1 := valued_ratCast_le_one_of_not_dvd_den v E.a₁ ha1d
      have hva2 : Valued.v (algebraMap ℚ L E.a₂) ≤ 1 := valued_ratCast_le_one_of_not_dvd_den v E.a₂ ha2d
      have hva3 : Valued.v (algebraMap ℚ L E.a₃) ≤ 1 := valued_ratCast_le_one_of_not_dvd_den v E.a₃ ha3d
      have hva4 : Valued.v (algebraMap ℚ L E.a₄) ≤ 1 := valued_ratCast_le_one_of_not_dvd_den v E.a₄ ha4d
      have hva6 : Valued.v (algebraMap ℚ L E.a₆) ≤ 1 := valued_ratCast_le_one_of_not_dvd_den v E.a₆ ha6d
      have hEL_int : IsIntegral R (E.baseChange L) := by
        apply isIntegral_of_exists_lift R
        all_goals exact ⟨⟨_, by assumption⟩, rfl⟩
      have hΔ_val1 : Valued.v ((E.baseChange L).Δ) = 1 := by
        have hle : Valued.v ((E.baseChange L).Δ) ≤ 1 := by
          obtain ⟨r, hr⟩ := Δ_integral_of_isIntegral R (E.baseChange L)
          rw [← hr]; exact r.2
        have hden : ¬ p ∣ E.Δ.den := by
          intro hpd
          -- Since `E.baseChange L` is integral, `Valued.v E.Δ ≤ 1`, while `p ∤ E.Δ.num.natAbs` and `p ∣ E.Δ.den` gives `Valued.v E.Δ > 1`!
          have hq : (E.Δ : L) = (E.Δ.num : L) / (E.Δ.den : L) := by
            rw [← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]
          have hnum1 : Valued.v (E.Δ.num : L) = 1 := by
            have h1 := valued_intCast_le_one v E.Δ.num
            have h2 : ¬ Valued.v (E.Δ.num : L) < 1 := by
              rw [valued_intCast_lt_one_iff]; intro hd; exact hΔnum (Int.natCast_dvd.mp hd)
            exact le_antisymm h1 (not_lt.mp h2)
          have hden_lt : Valued.v (E.Δ.den : L) < 1 := by
            have := (valued_intCast_lt_one_iff v (E.Δ.den : ℤ)).mpr (by exact_mod_cast hpd)
            simpa using this
          have hden_pos : (0 : WithZero (Multiplicative ℤ)) < Valued.v (E.Δ.den : L) := by
            rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).mpr (by exact_mod_cast E.Δ.den_nz)
          have hΔeq : (E.baseChange L).Δ = (E.Δ : L) := by
            dsimp only [WeierstrassCurve.baseChange]; rw [WeierstrassCurve.map_Δ]; rfl
          rw [hΔeq, hq, map_div₀, hnum1, one_div] at hle
          have : (1 : WithZero (Multiplicative ℤ)) < (Valued.v (E.Δ.den : L))⁻¹ :=
            one_lt_inv₀ hden_pos |>.mpr hden_lt
          exact not_lt_of_ge hle this
        have hΔeq : (E.baseChange L).Δ = (E.Δ : L) := by
          dsimp only [WeierstrassCurve.baseChange]; rw [WeierstrassCurve.map_Δ]; rfl
        rw [hΔeq]; exact valued_ratCast_eq_one v E.Δ hΔnum hden
      have hEL_min : IsMinimal R (E.baseChange L) := by
        apply minimal_of_dominating_disc
        intro C hI
        rw [(dvr_val_eq_one_iff v _).mpr hΔ_val1]
        obtain ⟨r, hr⟩ := Δ_integral_of_isIntegral R (C • E.baseChange L)
        rw [← hr]; exact HeightOneSpectrum.valuation_le_one _ r
      have hEL_good : HasGoodReduction R (E.baseChange L) :=
        ⟨(dvr_val_eq_one_iff v _).mpr hΔ_val1⟩
      -- Also `Ed.baseChange L` is `R`-integral (since `p ≠ 2`, `Valued.v 2 = Valued.v 4 = 1`)
      have hv2_1 : Valued.v (2 : L) = 1 := by
        have h1 := valued_intCast_le_one v 2
        have h2 : ¬ Valued.v ((2 : ℤ) : L) < 1 := by
          rw [valued_intCast_lt_one_iff]; intro h
          have h2 : p ∣ 2 := by exact_mod_cast h
          have := Nat.le_of_dvd (by norm_num) h2
          have := hp.two_le; omega
        exact le_antisymm (by simpa using h1) (not_lt.mp (by simpa using h2))
      have hv4_1 : Valued.v (4 : L) = 1 := by
        have : (4 : L) = 2 ^ 2 := by norm_num
        rw [this, map_pow, hv2_1, one_pow]
      have hEdL_int : IsIntegral R (Ed.baseChange L) := by
        have hvb2 : Valued.v (algebraMap ℚ L E.b₂) ≤ 1 := by
          simp only [WeierstrassCurve.b₂, map_add, map_pow, map_mul, map_ofNat]
          exact (Valued.v.map_add _ _).trans (max_le (by rw [map_pow]; exact pow_le_one' hva1 2)
            (by rw [map_mul, hv4_1, one_mul]; exact hva2))
        have hvb4 : Valued.v (algebraMap ℚ L E.b₄) ≤ 1 := by
          simp only [WeierstrassCurve.b₄, map_add, map_mul, map_ofNat]
          exact (Valued.v.map_add _ _).trans (max_le
            (by rw [map_mul, hv2_1, one_mul]; exact hva4)
            (by rw [map_mul]; exact mul_le_one' hva1 hva3))
        have hvb6 : Valued.v (algebraMap ℚ L E.b₆) ≤ 1 := by
          simp only [WeierstrassCurve.b₆, map_add, map_pow, map_mul, map_ofNat]
          exact (Valued.v.map_add _ _).trans (max_le (by rw [map_pow]; exact pow_le_one' hva3 2)
            (by rw [map_mul, hv4_1, one_mul]; exact hva6))
        have hvd : Valued.v (d : L) ≤ 1 := valued_intCast_le_one v d
        apply isIntegral_of_exists_lift R
        · exact ⟨0, by simp [Ed, twistCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map]⟩
        · refine ⟨⟨(Ed.baseChange L).a₂, ?_⟩, rfl⟩
          rw [HeightOneSpectrum.mem_adicCompletionIntegers (K := ℚ) (v := v)]
          simp only [Ed, twistCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map,
            map_div₀, map_mul, map_intCast, map_ofNat, hv4_1, div_one]
          exact mul_le_one' hvd hvb2
        · exact ⟨0, by simp [Ed, twistCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map]⟩
        · refine ⟨⟨(Ed.baseChange L).a₄, ?_⟩, rfl⟩
          rw [HeightOneSpectrum.mem_adicCompletionIntegers (K := ℚ) (v := v)]
          simp only [Ed, twistCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map,
            map_div₀, map_mul, map_pow, map_intCast, map_ofNat, hv2_1, div_one]
          exact mul_le_one' (pow_le_one' hvd 2) hvb4
        · refine ⟨⟨(Ed.baseChange L).a₆, ?_⟩, rfl⟩
          rw [HeightOneSpectrum.mem_adicCompletionIntegers (K := ℚ) (v := v)]
          simp only [Ed, twistCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map,
            map_div₀, map_mul, map_pow, map_intCast, map_ofNat, hv4_1, div_one]
          exact mul_le_one' (pow_le_one' hvd 3) hvb6
      -- Now split on `p ∣ d.natAbs` (Case 3) vs `¬ p ∣ d.natAbs` (Case 2)!
      by_cases hpd : p ∣ d.natAbs
      · -- CASE 3: `p ∣ d.natAbs`, so `χ p = 0` and `Ed.baseChange L` has additive reduction!
        have hχp : χ p = 0 := by
          simp only [χ, ArithmeticFunction.coe_mk, hp.ne_zero, ↓reduceIte]
          rw [jacobiSym.eq_zero_iff]
          exact ⟨by omega, by
            have h1 : (p : ℤ).gcd (d.natAbs : ℤ) ≠ 1 := by
              intro h1
              have h2 : p ∣ Nat.gcd p d.natAbs := Nat.dvd_gcd (dvd_refl p) hpd
              have h3 : Nat.gcd p d.natAbs = 1 := by exact_mod_cast h1
              rw [h3] at h2; exact hp.not_dvd_one h2
            exact h1⟩
        -- Show `Ed.baseChange L` is minimal with additive reduction (`v_p(Δ) = 6 < 12`, `v_p(c₄) ≥ 2 > 0`)!
        have hpd2 : ¬ p ^ 2 ∣ d.natAbs := by
          intro h2
          exact hp.not_isUnit (hsq p (by simpa [sq] using h2))
        have hvd_val : HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R) (d : L) =
            WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) := by
          -- `d = ± p * m` with `p ∤ m`, so `Valued.v m = 1` and `v(p) = exp(-1)`!
          obtain ⟨m, hm⟩ := hpd
          have hpm : ¬ p ∣ m := fun h => hpd2 (by rw [hm, sq]; exact mul_dvd_mul_left p h)
          have hd_abs : (d.natAbs : ℤ) = -d := Int.ofNat_natAbs_of_nonpos hd.le
          have hd_eq : (d : L) = -((p : L) * (m : L)) := by
            have h1 : d = -((p : ℤ) * (m : ℤ)) := by omega
            have h2 := congrArg (Int.cast (R := v.adicCompletion ℚ)) h1
            push_cast at h2
            exact h2
          have hvm1 : HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R) (m : L) = 1 := by
            rw [dvr_val_eq_one_iff]
            have h1 := valued_intCast_le_one v (m : ℤ)
            have h2 : ¬ Valued.v ((m : ℤ) : L) < 1 := by
              rw [valued_intCast_lt_one_iff]; exact_mod_cast hpm
            exact le_antisymm (by simpa using h1) (not_lt.mp (by simpa using h2))
          rw [hd_eq, Valuation.map_neg, map_mul, hvm1, mul_one]
          exact dvr_val_prime_eq v
        have hEd_Δ_val : HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R) (Ed.baseChange L).Δ =
            WithZero.coe (Multiplicative.ofAdd (-6 : ℤ)) := by
          have h1 : (Ed.baseChange L).Δ = (d : L) ^ 6 * (E.baseChange L).Δ := by
            dsimp only [WeierstrassCurve.baseChange]
            rw [WeierstrassCurve.map_Δ, twistCurve_Δ, WeierstrassCurve.map_Δ, map_mul, map_pow, map_intCast]
          rw [h1, map_mul, map_pow, hvd_val, (dvr_val_eq_one_iff v _).mpr hΔ_val1, mul_one]
          rw [← WithZero.coe_pow]; congr 1
        have hEdL_min : IsMinimal R (Ed.baseChange L) := by
          apply minimal_of_dominating_disc
          intro C hI
          rw [variableChange_Δ, map_mul, map_pow, hEd_Δ_val]
          have hle1 : HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R) (C • Ed.baseChange L).Δ ≤ 1 := by
            obtain ⟨r, hr⟩ := Δ_integral_of_isIntegral R (C • Ed.baseChange L)
            rw [← hr]; exact HeightOneSpectrum.valuation_le_one _ r
          rw [variableChange_Δ, map_mul, map_pow, hEd_Δ_val] at hle1
          have hcu_ne : HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R) ((C.u⁻¹ : Lˣ) : L) ≠ 0 :=
            (Valuation.ne_zero_iff _).mpr C.u⁻¹.ne_zero
          obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp hcu_ne
          rw [← hk] at hle1 ⊢
          rw [← WithZero.coe_pow, ← WithZero.coe_mul] at hle1 ⊢
          have hk_le : Multiplicative.toAdd k ≤ 0 := by
            have hle' : Multiplicative.toAdd (k ^ 12 * Multiplicative.ofAdd (-6 : ℤ)) ≤ 0 :=
              WithZero.coe_le_coe.mp hle1
            rw [toAdd_mul, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hle'
            omega
          apply WithZero.coe_le_coe.mpr
          change Multiplicative.toAdd (k ^ 12 * Multiplicative.ofAdd (-6 : ℤ)) ≤ -6
          rw [toAdd_mul, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul]
          omega
        -- Minimal model of `Ed.baseChange L` has `v(Δ) < 1` and `v(c₄) < 1` (additive reduction!)
        set T := (Ed.baseChange L).minimal R
        let C_min := ((Ed.baseChange L).exists_isMinimal R).choose
        have hC_min : C_min • (Ed.baseChange L) = T := rfl
        have hT_min : IsMinimal R T := inferInstance
        have hC_min_min : IsMinimal R (C_min • Ed.baseChange L) := hC_min ▸ hT_min
        obtain ⟨B, hB⟩ := lift_minimal_change (R := R) (Ed.baseChange L) C_min
        have hCu_val : HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R) ((C_min.u⁻¹ : Lˣ) : L) = 1 := by
          have h1 : ((C_min.u⁻¹ : Lˣ) : L) = algebraMap R L ((B.u⁻¹ : Rˣ) : R) := by
            rw [← hB]; simp [VariableChange.map]
          have h2 : (C_min.u : L) = algebraMap R L (B.u : R) := by
            rw [← hB]; simp [VariableChange.map]
          have hle1 := HeightOneSpectrum.valuation_le_one (K := L) (IsDiscreteValuationRing.maximalIdeal R) ((B.u⁻¹ : Rˣ) : R)
          have hle2 := HeightOneSpectrum.valuation_le_one (K := L) (IsDiscreteValuationRing.maximalIdeal R) (B.u : R)
          change HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R L ((B.u⁻¹ : Rˣ) : R)) ≤ 1 at hle1
          change HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R L (B.u : R)) ≤ 1 at hle2
          rw [← h1] at hle1; rw [← h2] at hle2
          have hmul : HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R) ((C_min.u⁻¹ : Lˣ) : L) *
              HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R) (C_min.u : L) = 1 := by
            rw [← map_mul, Units.inv_mul, map_one]
          exact le_antisymm hle1 (by
            by_contra hlt; push Not at hlt
            have : HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R) ((C_min.u⁻¹ : Lˣ) : L) *
                HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R) (C_min.u : L) < 1 :=
              calc HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R) ((C_min.u⁻¹ : Lˣ) : L) *
                    HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R) (C_min.u : L)
                  ≤ HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R) ((C_min.u⁻¹ : Lˣ) : L) * 1 :=
                    mul_le_mul_of_nonneg_left hle2 zero_le
                _ = HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R) ((C_min.u⁻¹ : Lˣ) : L) :=
                    mul_one _
                _ < 1 := hlt
            exact this.ne hmul)
        have hT_Δ_lt : HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R) T.Δ < 1 := by
          rw [← hC_min, variableChange_Δ, map_mul, map_pow, hCu_val, one_pow, one_mul, hEd_Δ_val]
          exact WithZero.coe_lt_coe.mpr (by decide : (-6 : ℤ) < 0)
        have hT_c4_lt : HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R) T.c₄ < 1 := by
          rw [← hC_min, variableChange_c₄, map_mul, map_pow, hCu_val, one_pow, one_mul]
          have hc4_eq : (Ed.baseChange L).c₄ = (d : L) ^ 2 * (E.baseChange L).c₄ := by
            dsimp only [WeierstrassCurve.baseChange]
            rw [WeierstrassCurve.map_c₄, twistCurve_c₄, WeierstrassCurve.map_c₄, map_mul, map_pow, map_intCast]
          have hEc4_le : HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R) (E.baseChange L).c₄ ≤ 1 := by
            obtain ⟨I, hI⟩ := IsIntegral.integral (R := R) (W := E.baseChange L)
            rw [hI, WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄]
            exact HeightOneSpectrum.valuation_le_one _ I.c₄
          rw [hc4_eq, map_mul, map_pow, hvd_val]
          calc WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) ^ 2 *
                HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R) (E.baseChange L).c₄
              ≤ WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) ^ 2 * 1 := mul_le_mul_of_nonneg_left hEc4_le zero_le
            _ = WithZero.coe (Multiplicative.ofAdd (-2 : ℤ)) := by
                rw [mul_one, ← WithZero.coe_pow]; congr 1
            _ < 1 := WithZero.coe_lt_coe.mpr (by decide : (-2 : ℤ) < 0)
        have hnot_good : ¬ HasGoodReduction R T := fun h => hT_Δ_lt.ne h.goodReduction
        have hnot_mult : ¬ HasMultiplicativeReduction R T := fun h => hT_c4_lt.ne h.multiplicativeReduction
        have hnot_split : ¬ HasSplitMultiplicativeReduction R T := fun h => hnot_mult h.toHasMultiplicativeReduction
        have hpoly1 : (Ed.baseChange L).localPolynomial R = 1 := by
          unfold WeierstrassCurve.localPolynomial
          simp only [← show T = (Ed.baseChange L).minimal R from rfl,
            if_neg hnot_good, if_neg hnot_split, if_neg hnot_mult]
        have hfEd_one : fEd v = 1 := by
          dsimp only [fEd]
          unfold WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries
          rw [hpoly1]
          have hps : PowerSeries.invOfUnit ((1 : ℤ[X]) : PowerSeries ℤ) 1 = 1 := by
            have := PowerSeries.mul_invOfUnit ((1 : ℤ[X]) : PowerSeries ℤ) 1 (by simp)
            simpa using this
          rw [hps]
          ext n
          rcases eq_or_ne n 1 with rfl | hn1
          · rw [show (1 : ℕ) = Nat.card (ResidueField R) ^ 0 by simp,
              ArithmeticFunction.ofPowerSeries_apply_pow (hcard_eq ▸ hp_gt1)]
            simp
          · rw [ArithmeticFunction.one_apply_ne hn1,
              ArithmeticFunction.ofPowerSeries_apply (hcard_eq ▸ hp_gt1)]
            by_cases hpow : ∃ k : ℕ, n = Nat.card (ResidueField R) ^ k
            · obtain ⟨k, rfl⟩ := hpow
              have hk0 : k ≠ 0 := fun h => hn1 (by simp [h])
              rw [(Nat.pow_right_injective (hcard_eq ▸ hp.two_le)).extend_apply]
              simp [PowerSeries.coeff_one, hk0]
            · exact Function.extend_apply' _ _ _ (fun ⟨k, hk⟩ => hpow ⟨k, hk.symm⟩)
        rw [hfEd_one]
        ext n
        simp only [ArithmeticFunction.pmul_apply]
        rcases eq_or_ne n 1 with rfl | hn1
        · simp only [ArithmeticFunction.one_apply, ↓reduceIte, hχ1, one_mul]
          dsimp only [fE]
          rw [show (1 : ℕ) = Nat.card (ResidueField R) ^ 0 by simp,
            WeierstrassCurve.localEulerFactor,
            ArithmeticFunction.ofPowerSeries_apply_pow (hcard_eq ▸ hp_gt1)]
          simp [WeierstrassCurve.localPowerSeries, PowerSeries.coeff_zero_eq_constantCoeff]
        · rw [ArithmeticFunction.one_apply_ne hn1]
          by_cases hpow : ∃ k : ℕ, n = p ^ k
          · obtain ⟨k, rfl⟩ := hpow
            have hk0 : k ≠ 0 := fun h => hn1 (by simp [h])
            obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
            rw [pow_succ, hχm, hχp, mul_zero, zero_mul]
          · have h0 : fE v n = 0 := by
              dsimp only [fE]
              rw [WeierstrassCurve.localEulerFactor, ArithmeticFunction.ofPowerSeries_apply (hcard_eq ▸ hp_gt1)]
              exact Function.extend_apply' _ _ _ (fun ⟨k, hk⟩ => hpow ⟨k, (hcard_eq ▸ hk).symm⟩)
            rw [h0, mul_zero]
      · -- CASE 2: odd good prime `p ∤ d.natAbs`!
        have : Fact p.Prime := ⟨hp⟩
        have hvd_1 : Valued.v (d : L) = 1 := by
          have h1 := valued_intCast_le_one v d
          have h2 : ¬ Valued.v (d : L) < 1 := by
            rw [valued_intCast_lt_one_iff]; intro h; exact hpd (Int.natCast_dvd.mp h)
          exact le_antisymm h1 (not_lt.mp h2)
        have hEd_Δ_val1 : Valued.v ((Ed.baseChange L).Δ) = 1 := by
          have h1 : (Ed.baseChange L).Δ = (d : L) ^ 6 * (E.baseChange L).Δ := by
            dsimp only [WeierstrassCurve.baseChange]
            rw [WeierstrassCurve.map_Δ, twistCurve_Δ, WeierstrassCurve.map_Δ, map_mul, map_pow, map_intCast]
          rw [h1, map_mul, map_pow, hvd_1, one_pow, one_mul, hΔ_val1]
        have hEdL_min : IsMinimal R (Ed.baseChange L) := by
          apply minimal_of_dominating_disc
          intro C hI
          rw [(dvr_val_eq_one_iff v _).mpr hEd_Δ_val1]
          obtain ⟨r, hr⟩ := Δ_integral_of_isIntegral R (C • Ed.baseChange L)
          rw [← hr]; exact HeightOneSpectrum.valuation_le_one _ r
        have hEdL_good : HasGoodReduction R (Ed.baseChange L) :=
          ⟨(dvr_val_eq_one_iff v _).mpr hEd_Δ_val1⟩
        -- Both `(E.baseChange L).minimal R` and `(Ed.baseChange L).minimal R` have good reduction,
        -- and their reductions have the same point counts as `(E.baseChange L).reduction R` and `(Ed.baseChange L).reduction R`!
        have hcard_min_eq : ∀ (W : WeierstrassCurve L) [W.IsElliptic] [IsMinimal R W] [HasGoodReduction R W],
            Nat.card ((W.minimal R).reduction R).toAffine.Point =
              Nat.card (W.reduction R).toAffine.Point := by
          intro W _ _ hW_good
          have : (W.reduction R).IsElliptic :=
            (hasGoodReduction_iff_isElliptic_reduction (R := R)).mp hW_good
          let C_min := (W.exists_isMinimal R).choose
          have hC_min : C_min • W = W.minimal R := rfl
          have hC_min_min : IsMinimal R (C_min • W) := hC_min ▸ inferInstance
          obtain ⟨B, hB⟩ := lift_minimal_change (R := R) W C_min
          have hred : (W.minimal R).reduction R =
              (B.map (residue R)) • (W.reduction R).map (ResidueField.mapEquiv (RingEquiv.refl R)).toRingHom :=
            reduction_eq_change (RingEquiv.refl R) (RingEquiv.refl L) (fun _ => rfl) W (W.minimal R) B
              (by rw [show (RingEquiv.refl L).toRingHom = RingHom.id L from rfl, WeierstrassCurve.map_id, hB, hC_min])
          have hmap_id : (W.reduction R).map (ResidueField.mapEquiv (RingEquiv.refl R)).toRingHom =
              W.reduction R := by
            have : (ResidueField.mapEquiv (RingEquiv.refl R)).toRingHom = RingHom.id _ := by
              ext x; obtain ⟨r, rfl⟩ := residue_surjective x; rfl
            rw [this, WeierstrassCurve.map_id]
          rw [hred, hmap_id, card_change]
        have hE_min_good : HasGoodReduction R ((E.baseChange L).minimal R) := by
          let C_min := ((E.baseChange L).exists_isMinimal R).choose
          have hC_min : C_min • (E.baseChange L) = (E.baseChange L).minimal R := rfl
          have hC_min_min : IsMinimal R (C_min • E.baseChange L) := hC_min ▸ inferInstance
          obtain ⟨B, hB⟩ := lift_minimal_change (R := R) (E.baseChange L) C_min
          have hred := reduction_eq_change (RingEquiv.refl R) (RingEquiv.refl L) (fun _ => rfl)
            (E.baseChange L) ((E.baseChange L).minimal R) B
            (by rw [show (RingEquiv.refl L).toRingHom = RingHom.id L from rfl, WeierstrassCurve.map_id, hB, hC_min])
          rw [hasGoodReduction_iff_isElliptic_reduction] at hEL_good ⊢
          rw [hred]; simp [isElliptic_iff, variableChange_Δ] at hEL_good ⊢; exact hEL_good
        have hEd_min_good : HasGoodReduction R ((Ed.baseChange L).minimal R) := by
          let C_min := ((Ed.baseChange L).exists_isMinimal R).choose
          have hC_min : C_min • (Ed.baseChange L) = (Ed.baseChange L).minimal R := rfl
          have hC_min_min : IsMinimal R (C_min • Ed.baseChange L) := hC_min ▸ inferInstance
          obtain ⟨B, hB⟩ := lift_minimal_change (R := R) (Ed.baseChange L) C_min
          have hred := reduction_eq_change (RingEquiv.refl R) (RingEquiv.refl L) (fun _ => rfl)
            (Ed.baseChange L) ((Ed.baseChange L).minimal R) B
            (by rw [show (RingEquiv.refl L).toRingHom = RingHom.id L from rfl, WeierstrassCurve.map_id, hB, hC_min])
          rw [hasGoodReduction_iff_isElliptic_reduction] at hEdL_good ⊢
          rw [hred]; simp [isElliptic_iff, variableChange_Δ] at hEdL_good ⊢; exact hEdL_good
        -- Transport reductions from `ResidueField R` to `ZMod p` via `e := (ringEquivZMod hp hfintype_card).symm`
        let e : ResidueField R ≃+* ZMod p := (ringEquivZMod hp hfintype_card).symm
        let Wp : WeierstrassCurve (ZMod p) := ((E.baseChange L).reduction R).map e.toRingHom
        let Wdp : WeierstrassCurve (ZMod p) := ((Ed.baseChange L).reduction R).map e.toRingHom
        have hWp_ell : Wp.IsElliptic := by
          have : ((E.baseChange L).reduction R).IsElliptic :=
            (hasGoodReduction_iff_isElliptic_reduction (R := R)).mp hEL_good
          refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
          dsimp only [Wp]; rw [WeierstrassCurve.map_Δ]
          exact (map_ne_zero_iff e.toRingHom e.injective).mpr (this.isUnit.ne_zero)
        have hWdp_eq : Wdp = ⟨0, (d : ZMod p) * Wp.b₂ / 4, 0, (d : ZMod p) ^ 2 * Wp.b₄ / 2,
            (d : ZMod p) ^ 3 * Wp.b₆ / 4⟩ := by
          have hI_E := baseChange_integralModel_eq R (E.baseChange L)
          have hI_Ed := baseChange_integralModel_eq R (Ed.baseChange L)
          have h2L : (2 : ZMod p) ≠ 0 := by
            rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num, Ne, ZMod.natCast_eq_zero_iff]
            intro h; have := Nat.le_of_dvd (by norm_num) h; have := hp.two_le; omega
          have h4L : (4 : ZMod p) ≠ 0 := by
            have : (4 : ZMod p) = 2 * 2 := by ring
            rw [this]; exact mul_ne_zero h2L h2L
          have hEd1 : (integralModel R (Ed.baseChange L)).a₁ = 0 :=
            IsFractionRing.injective R L (by
              have := congrArg WeierstrassCurve.a₁ hI_Ed
              simpa [Ed, twistCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map] using this)
          have hEd3 : (integralModel R (Ed.baseChange L)).a₃ = 0 :=
            IsFractionRing.injective R L (by
              have := congrArg WeierstrassCurve.a₃ hI_Ed
              simpa [Ed, twistCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map] using this)
          have hEd2 : 4 * (integralModel R (Ed.baseChange L)).a₂ = (d : R) * (integralModel R (E.baseChange L)).b₂ :=
            IsFractionRing.injective R L (by
              have h1 : algebraMap R L (integralModel R (Ed.baseChange L)).a₂ = (Ed.baseChange L).a₂ :=
                congrArg WeierstrassCurve.a₂ hI_Ed
              have h2 : algebraMap R L (integralModel R (E.baseChange L)).b₂ = (E.baseChange L).b₂ := by
                have := congrArg WeierstrassCurve.b₂ hI_E
                rwa [WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂] at this
              rw [map_mul, map_ofNat, h1, map_mul, map_intCast, h2]
              simp only [Ed, twistCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map,
                WeierstrassCurve.b₂, map_div₀, map_mul, map_add, map_pow, map_intCast, map_ofNat]
              ring)
          have hEd4 : 2 * (integralModel R (Ed.baseChange L)).a₄ = (d : R) ^ 2 * (integralModel R (E.baseChange L)).b₄ :=
            IsFractionRing.injective R L (by
              have h1 : algebraMap R L (integralModel R (Ed.baseChange L)).a₄ = (Ed.baseChange L).a₄ :=
                congrArg WeierstrassCurve.a₄ hI_Ed
              have h2 : algebraMap R L (integralModel R (E.baseChange L)).b₄ = (E.baseChange L).b₄ := by
                have := congrArg WeierstrassCurve.b₄ hI_E
                rwa [WeierstrassCurve.baseChange, WeierstrassCurve.map_b₄] at this
              rw [map_mul, map_ofNat, h1, map_mul, map_pow, map_intCast, h2]
              simp only [Ed, twistCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map,
                WeierstrassCurve.b₄, map_div₀, map_mul, map_add, map_pow, map_intCast, map_ofNat]
              ring)
          have hEd6 : 4 * (integralModel R (Ed.baseChange L)).a₆ = (d : R) ^ 3 * (integralModel R (E.baseChange L)).b₆ :=
            IsFractionRing.injective R L (by
              have h1 : algebraMap R L (integralModel R (Ed.baseChange L)).a₆ = (Ed.baseChange L).a₆ :=
                congrArg WeierstrassCurve.a₆ hI_Ed
              have h2 : algebraMap R L (integralModel R (E.baseChange L)).b₆ = (E.baseChange L).b₆ := by
                have := congrArg WeierstrassCurve.b₆ hI_E
                rwa [WeierstrassCurve.baseChange, WeierstrassCurve.map_b₆] at this
              rw [map_mul, map_ofNat, h1, map_mul, map_pow, map_intCast, h2]
              simp only [Ed, twistCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map,
                WeierstrassCurve.b₆, map_div₀, map_mul, map_add, map_pow, map_intCast, map_ofNat]
              ring)
          ext
          · simp [Wdp, WeierstrassCurve.reduction, WeierstrassCurve.map, hEd1]
          · have h := congrArg (fun x => e (residue R x)) hEd2
            simp only [map_mul, map_ofNat, map_intCast] at h
            have hb2 : e (residue R (integralModel R (E.baseChange L)).b₂) = Wp.b₂ := by
              simp [Wp, WeierstrassCurve.reduction, WeierstrassCurve.map_b₂]
            rw [hb2] at h
            change e (residue R (integralModel R (Ed.baseChange L)).a₂) = (d : ZMod p) * Wp.b₂ / 4
            rw [eq_div_iff h4L, mul_comm]; exact h
          · simp [Wdp, WeierstrassCurve.reduction, WeierstrassCurve.map, hEd3]
          · have h := congrArg (fun x => e (residue R x)) hEd4
            simp only [map_mul, map_pow, map_ofNat, map_intCast] at h
            have hb4 : e (residue R (integralModel R (E.baseChange L)).b₄) = Wp.b₄ := by
              simp [Wp, WeierstrassCurve.reduction, WeierstrassCurve.map_b₄]
            rw [hb4] at h
            change e (residue R (integralModel R (Ed.baseChange L)).a₄) = (d : ZMod p) ^ 2 * Wp.b₄ / 2
            rw [eq_div_iff h2L, mul_comm]; exact h
          · have h := congrArg (fun x => e (residue R x)) hEd6
            simp only [map_mul, map_pow, map_ofNat, map_intCast] at h
            have hb6 : e (residue R (integralModel R (E.baseChange L)).b₆) = Wp.b₆ := by
              simp [Wp, WeierstrassCurve.reduction, WeierstrassCurve.map_b₆]
            rw [hb6] at h
            change e (residue R (integralModel R (Ed.baseChange L)).a₆) = (d : ZMod p) ^ 3 * Wp.b₆ / 4
            rw [eq_div_iff h4L, mul_comm]; exact h
        have hcard_E : Nat.card (((E.baseChange L).minimal R).reduction R).toAffine.Point =
            Nat.card Wp.toAffine.Point := by
          rw [hcard_min_eq (E.baseChange L)]
          have : ((E.baseChange L).reduction R).IsElliptic :=
            (hasGoodReduction_iff_isElliptic_reduction (R := R)).mp hEL_good
          obtain ⟨g⟩ := points_map_equiv e ((E.baseChange L).reduction R).toAffine
          exact Nat.card_congr g.toEquiv
        have hcard_Ed : Nat.card (((Ed.baseChange L).minimal R).reduction R).toAffine.Point =
            Nat.card Wdp.toAffine.Point := by
          rw [hcard_min_eq (Ed.baseChange L)]
          have : ((Ed.baseChange L).reduction R).IsElliptic :=
            (hasGoodReduction_iff_isElliptic_reduction (R := R)).mp hEdL_good
          obtain ⟨g⟩ := points_map_equiv e ((Ed.baseChange L).reduction R).toAffine
          exact Nat.card_congr g.toEquiv
        have hd_zmod_ne : (d : ZMod p) ≠ 0 := by
          rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
          intro h; exact hpd (Int.natCast_dvd.mp h)
        have hap_eq : ((p : ℤ) + 1 - (Nat.card (((Ed.baseChange L).minimal R).reduction R).toAffine.Point : ℤ)) =
            χ p * ((p : ℤ) + 1 - (Nat.card (((E.baseChange L).minimal R).reduction R).toAffine.Point : ℤ)) := by
          rw [hcard_Ed, hcard_E, hWdp_eq]
          have hχp : χ p = legendreSym p d := by
            simp only [χ, ArithmeticFunction.coe_mk, hp.ne_zero, ↓reduceIte]
            exact hjac_odd p hp2
          rw [hχp]
          exact ap_twist_eq_zmod hp2 Wp d hd_zmod_ne
        have hχp_sq : (χ p) ^ 2 = 1 := by
          have hχp : χ p = legendreSym p d := by
            simp only [χ, ArithmeticFunction.coe_mk, hp.ne_zero, ↓reduceIte]
            exact hjac_odd p hp2
          rw [hχp]
          exact legendreSym.sq_one p hd_zmod_ne
        -- Now match `fEd v n = χ n * fE v n` for every `n : ℕ`!
        ext n
        simp only [ArithmeticFunction.pmul_apply]
        by_cases hpow : ∃ k : ℕ, n = p ^ k
        · obtain ⟨k, rfl⟩ := hpow
          have hχpk : χ (p ^ k) = (χ p) ^ k := by
            induction k with
            | zero => simpa using hχ1
            | succ k ih => rw [pow_succ, hχm, ih, pow_succ]
          rw [hχpk]
          dsimp only [fEd, fE]
          rw [WeierstrassCurve.localEulerFactor, WeierstrassCurve.localEulerFactor,
            ← hcard_eq, ArithmeticFunction.ofPowerSeries_apply_pow (hcard_eq ▸ hp_gt1),
            ArithmeticFunction.ofPowerSeries_apply_pow (hcard_eq ▸ hp_gt1)]
          unfold WeierstrassCurve.localPowerSeries WeierstrassCurve.localPolynomial
          have hcard_eq' : Nat.card (ResidueField R) = p := hcard_eq
          dsimp only [R, L] at hEd_min_good hE_min_good hcard_eq hap_eq
          simp only [if_pos hEd_min_good, if_pos hE_min_good, hcard_eq, hcard_eq', hap_eq]
          exact coeff_inv_quad_twist hχp_sq k
        · have h0E : fE v n = 0 := by
            dsimp only [fE]
            rw [WeierstrassCurve.localEulerFactor, ArithmeticFunction.ofPowerSeries_apply (hcard_eq ▸ hp_gt1)]
            exact Function.extend_apply' _ _ _ (fun ⟨k, hk⟩ => hpow ⟨k, (hcard_eq ▸ hk).symm⟩)
          have h0Ed : fEd v n = 0 := by
            dsimp only [fEd]
            rw [WeierstrassCurve.localEulerFactor, ArithmeticFunction.ofPowerSeries_apply (hcard_eq ▸ hp_gt1)]
            exact Function.extend_apply' _ _ _ (fun ⟨k, hk⟩ => hpow ⟨k, (hcard_eq ▸ hk).symm⟩)
          rw [h0E, h0Ed, mul_zero]
  -- Step 3: Pass from local Euler factors to the global `eulerProduct`!
  have hfin_le : ∀ N : ℕ, {v : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm v.asIdeal ≤ N}.Finite := by
    intro N
    have hsub : {v : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm v.asIdeal ≤ N} ⊆
        (fun v : HeightOneSpectrum (𝓞 ℚ) => v.asIdeal) ⁻¹'
          (⋃ k ∈ Finset.range (N + 1), {I : Ideal (𝓞 ℚ) | Ideal.absNorm I = k}) := by
      intro v hv
      simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq]
      exact ⟨Ideal.absNorm v.asIdeal, Nat.lt_succ_of_le hv, rfl⟩
    refine Set.Finite.subset ?_ hsub
    refine Set.Finite.preimage (fun v₁ _ v₂ _ h => HeightOneSpectrum.ext h)
      ((Finset.finite_toSet _).biUnion fun k _ => Ideal.finite_setOfPred_absNorm_eq k)
  have htE : ∀ m : ℕ, ∀ᶠ v in cofinite, fE v m = (1 : ArithmeticFunction ℤ) m := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact Eventually.of_forall fun v => by simp [fE]
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hm1
      · refine Eventually.of_forall fun v => ?_
        change fE v 1 = (1 : ArithmeticFunction ℤ) 1
        have hfin := finite_residueField_adicCompletionIntegers v
        have hq : 1 < Nat.card (ResidueField (v.adicCompletionIntegers ℚ)) := by
          rw [card_residueField_adicCompletionIntegers v]; exact one_lt_absNorm_heightOne v
        dsimp only [fE]
        rw [show (1 : ℕ) = Nat.card (ResidueField (v.adicCompletionIntegers ℚ)) ^ 0 by simp,
          WeierstrassCurve.localEulerFactor, ArithmeticFunction.ofPowerSeries_apply_pow hq]
        simp [WeierstrassCurve.localPowerSeries, PowerSeries.coeff_zero_eq_constantCoeff]
      · refine Filter.mem_cofinite.mpr ((hfin_le m).subset fun v hv => ?_)
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hv
        rw [ArithmeticFunction.one_apply_ne hm1.ne'] at hv
        have hfin := finite_residueField_adicCompletionIntegers v
        have hcard_v := card_residueField_adicCompletionIntegers v
        have hq : 1 < Nat.card (ResidueField (v.adicCompletionIntegers ℚ)) :=
          hcard_v ▸ one_lt_absNorm_heightOne v
        by_contra hgt
        apply hv
        dsimp only [fE]
        rw [WeierstrassCurve.localEulerFactor, ArithmeticFunction.ofPowerSeries_apply hq]
        refine Function.extend_apply' _ _ _ (fun ⟨r, hr⟩ => ?_)
        rw [hcard_v] at hr
        have hr0 : r ≠ 0 := by rintro rfl; simp at hr; omega
        have hle : Ideal.absNorm v.asIdeal ≤ m := hr ▸ Nat.le_self_pow hr0 _
        exact hgt hle
  have htEd : ∀ m : ℕ, ∀ᶠ v in cofinite, fEd v m = (1 : ArithmeticFunction ℤ) m := by
    intro m
    filter_upwards [htE m] with v hv
    rw [hlocal v, ArithmeticFunction.pmul_apply, hv]
    rcases eq_or_ne m 1 with rfl | hm1
    · simp [hχ1]
    · simp [ArithmeticFunction.one_apply_ne hm1]
  have hL_eq : ∀ n : ℕ, Ed.LFunction n = χ n * E.LFunction n := by
    intro n
    have hevE := ArithmeticFunction.tendsTo_eulerProduct_of_tendsTo fE htE n
    have hevEd := ArithmeticFunction.tendsTo_eulerProduct_of_tendsTo fEd htEd n
    rw [Filter.eventually_atTop] at hevE hevEd
    obtain ⟨s₁, hs₁⟩ := hevE
    obtain ⟨s₂, hs₂⟩ := hevEd
    set s := s₁ ∪ s₂
    have hE_s : (∏ v ∈ s, fE v) n = E.LFunction n := by
      have h := hs₁ s Finset.subset_union_left
      rw [h, WeierstrassCurve.LFunction]
      congr 2; funext v
      dsimp only [fE]
      congr 1
      have halg := algebra_rat_adicCompletion_eq v
      exact congrArg (fun inst => @WeierstrassCurve.baseChange ℚ _ E (v.adicCompletion ℚ) _ inst) halg
    have hEd_s : (∏ v ∈ s, fEd v) n = Ed.LFunction n := by
      have h := hs₂ s Finset.subset_union_right
      rw [h, WeierstrassCurve.LFunction]
      congr 2; funext v
      dsimp only [fEd]
      congr 1
      have halg := algebra_rat_adicCompletion_eq v
      exact congrArg (fun inst => @WeierstrassCurve.baseChange ℚ _ Ed (v.adicCompletion ℚ) _ inst) halg
    rw [← hE_s, ← hEd_s]
    have hprod_eq : ∏ v ∈ s, fEd v = ArithmeticFunction.pmul χ (∏ v ∈ s, fE v) := by
      rw [pmul_finset_prod s hχ1 hχm fE]
      exact Finset.prod_congr rfl fun v _ => hlocal v
    rw [hprod_eq, ArithmeticFunction.pmul_apply]
  funext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [WeierstrassCurve.LFunction]
  · have h := hL_eq n
    simp only [χ, ArithmeticFunction.coe_mk, hn, ↓reduceIte] at h
    exact_mod_cast h

end TwistCore

end QuadTwistLFunc

/-- Final solution closing `WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R3.H1.R2.H2`. -/
theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R3_H1_R2.H2 :=
  QuadTwistLFunc.quad_twist_lfunc
