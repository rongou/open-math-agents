import OMAReductions.R_oeis_a022558_R1_H2_R1
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.Tactic
import Mathlib.RingTheory.PowerSeries.Evaluation
import Mathlib.RingTheory.MvPowerSeries.LinearTopology
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The recurrence for the hypothesized pattern-avoidance counts in A022558

Use a formal series in `X` whose coefficients are polynomials in the initial-run
parameter. The convolution laws give a quadratic equation for this series. Substituting the
rescaled Catalan series and its parameter derivative determines the series with parameter zero.
Its derivative in `X` gives the recurrence in H4.
-/

/-! The differential recurrence following from the catalytic generating function. -/

namespace A022558

private abbrev PS := PowerSeries ℚ
private abbrev PPS := PowerSeries (Polynomial ℚ)

open PowerSeries


private theorem catalanDifferential (T F : PS) (hT : T = 1 + 2 * X * T ^ 2)
    (hF : F * (T + 1) ^ 3 = 8 * T ^ 2) (hT₀ : constantCoeff T = 1) :
    (1 - 7 * X - 8 * X ^ 2) * derivative ℚ F = (-15 + 12 * X) * F + 16 := by
  let d := derivative ℚ
  have ht' : d T * (2 - T) = 2 * T ^ 3 := by
    have htD := congrArg d hT
    have dc : derivative ℚ (2 : PS) = 0 := (derivative ℚ).map_natCast 2
    simp [d, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, dc] at htD
    have heq : 2 * X * T ^ 2 = T - 1 := by linear_combination -hT
    linear_combination T * htD + 2 * d T * heq
  have hf' : d F * (T + 1) ^ 4 = 16 * T ^ 4 := by
    have hfD := congrArg d hF
    have dc : derivative ℚ (8 : PS) = 0 := (derivative ℚ).map_natCast 8
    simp [d, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, dc] at hfD
    linear_combination (T + 1) * hfD - 3 * d T * hF + 8 * T * ht'
  have hc : (1 - 7 * X - 8 * X ^ 2) * (16 * T ^ 4) -
      ((-15 + 12 * X) * (8 * T ^ 2) * (T + 1) + 16 * (T + 1) ^ 4) = 0 := by
    have ht : 2 * X * T ^ 2 = T - 1 := by linear_combination -hT
    calc
      _ = 16 * T ^ 4 - 56 * T ^ 2 * (2 * X * T ^ 2) - 32 * (2 * X * T ^ 2) ^ 2
          + 120 * T ^ 2 * (T + 1) - 48 * (2 * X * T ^ 2) * (T + 1) -
          16 * (T + 1) ^ 4 := by ring
      _ = 0 := by rw [ht]; ring
  have hn : (T + 1) ^ 4 ≠ 0 := by
    apply pow_ne_zero
    intro h
    have h0 := congrArg (constantCoeff (R := ℚ)) h
    simp [hT₀] at h0
  apply mul_right_cancel₀ hn
  change (1 - 7 * X - 8 * X ^ 2) * d F * (T + 1) ^ 4 = _
  linear_combination hc + (1 - 7 * X - 8 * X ^ 2) * hf' -
    (-15 + 12 * X) * (T + 1) * hF

noncomputable def T : PS := rescale (2 : ℚ) (PowerSeries.map (Nat.castRingHom ℚ) catalanSeries)

theorem T_zero : constantCoeff T = 1 := by
  simp [T, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale]

theorem T_eq : T = 1 + 2 * X * T ^ 2 := by
  let φ := (rescale (2 : ℚ)).comp (PowerSeries.map (Nat.castRingHom ℚ))
  have h := congrArg φ catalanSeries_sq_mul_X_add_one
  have rescaleX : rescale (2 : ℚ) X = 2 * X := by rw [rescale_X, map_ofNat]
  simp only [φ, RingHom.comp_apply, map_add, map_mul, map_pow, map_one,
    map_X, rescaleX] at h
  change T ^ 2 * (2 * X) + 1 = T at h
  linear_combination -h

theorem series_of_quadratic (Y DY F : PS)
    (hy₀ : constantCoeff Y = 1) (hdy₀ : constantCoeff DY = 0) (hf₀ : constantCoeff F = 1)
    (hquad : (1 - X * T) * Y * ((T + 1) * F - Y) = T * F)
    (hdiff : -X * Y * ((T + 1) * F - Y) + (1 - X * T) * (DY * ((T + 1) * F - 2 * Y) + Y * F) = F) :
    F * (T + 1) ^ 3 = 8 * T ^ 2 := by
  let E : PS := 1 - X * T
  let V : PS := T + 1
  have he : 2 * T * E = V := by dsimp [E, V]; linear_combination T_eq
  have product : E ^ 2 * (V * DY - Y) * (V * F - 2 * Y) = 0 := by
    change E * Y * (V * F - Y) = T * F at hquad
    change -X * Y * (V * F - Y) + E * (DY * (V * F - 2 * Y) + Y * F) = F at hdiff
    have he' : 2 * T * E = V := he
    dsimp [E, V] at hquad hdiff he' ⊢
    linear_combination (T + 1) * (1 - X * T) * hdiff +
      (X * (T + 1) - 2 * (1 - X * T)) * hquad - F * he'
  have hnE : E ^ 2 ≠ 0 := by
    apply pow_ne_zero
    intro he0
    have h := congrArg (constantCoeff (R := ℚ)) he0
    simp [E] at h
  have hnD : V * DY - Y ≠ 0 := by
    intro h0
    have h := congrArg (constantCoeff (R := ℚ)) h0
    simp [hdy₀, hy₀] at h
  have hcrit : V * F - 2 * Y = 0 := (mul_eq_zero.mp product).resolve_left (mul_ne_zero hnE hnD)
  have hnF : F ≠ 0 := by
    intro h0
    have h := congrArg (constantCoeff (R := ℚ)) h0
    simp [hf₀] at h
  have q : E * V ^ 2 * F = 4 * T := by
    apply mul_right_cancel₀ hnF
    linear_combination 4 * hquad + E * (V * F - 2 * Y) * hcrit
  change F * V ^ 3 = 8 * T ^ 2
  linear_combination 2 * T * q - V ^ 2 * F * he


theorem recurrence_of_series (a : ℕ → ℤ) (T : PS)
    (hT : T = 1 + 2 * X * T ^ 2) (hT₀ : constantCoeff T = 1)
    (hF : (PowerSeries.mk fun n => (a n : ℚ)) * (T + 1) ^ 3 = 8 * T ^ 2) (k : ℕ) :
    ((k : ℤ) + 4) * a (k + 4) = (7 * k + 6) * a (k + 3) + (8 * k + 28) * a (k + 2) := by
  let F : PS := PowerSeries.mk fun n => (a n : ℚ)
  let d := derivative ℚ F
  have heq : d - C 7 * (X * d) - C 8 * (X ^ 2 * d) = C (-15) * F + C 12 * (X * F) + C 16 := by
    simpa only [map_ofNat, map_neg, sub_mul, add_mul, one_mul, mul_assoc] using
      catalanDifferential T F hT hF hT₀
  have h7 : coeff (k + 3) (X * d) = coeff (k + 2) d := coeff_succ_X_mul (k + 2) d
  have h8 : coeff (k + 3) (X ^ 2 * d) = coeff (k + 1) d := coeff_X_pow_mul d 2 (k + 1)
  have h12 : coeff (k + 3) (X * F) = coeff (k + 2) F := coeff_succ_X_mul (k + 2) F
  have h := congrArg (coeff (R := ℚ) (k + 3)) heq
  simp only [map_add, map_sub, coeff_C_mul, h7, h8, h12,
    coeff_C_of_ne_zero (a := (16 : ℚ)) (by omega : k + 3 ≠ 0), add_zero,
    d, coeff_derivative, F, coeff_mk, Nat.cast_add, Nat.cast_ofNat] at h
  have hq : ((k : ℚ) + 4) * (a (k + 4) : ℚ) =
      (7 * k + 6) * (a (k + 3) : ℚ) + (8 * k + 28) * (a (k + 2) : ℚ) := by
    linear_combination h
  exact_mod_cast hq


end A022558

/-! Evaluating the polynomial coefficient variable in a formal series. -/

namespace A022558

open scoped PowerSeries.WithPiTopology MvPowerSeries.WithPiTopology
open PowerSeries


noncomputable def parameterEval (a : PS) : PPS →+* PS := by
  letI : UniformSpace ℚ := ⊥
  haveI : DiscreteTopology ℚ := discreteTopology_bot ℚ
  letI : UniformSpace (Polynomial ℚ) := ⊥
  haveI : DiscreteTopology (Polynomial ℚ) := discreteTopology_bot (Polynomial ℚ)
  exact eval₂Hom (φ := Polynomial.eval₂RingHom C a) continuous_of_discreteTopology HasEval.X

@[simp] theorem parameterEval_X (a : PS) : parameterEval a (X : PPS) = X := by
  letI : UniformSpace ℚ := ⊥
  haveI : DiscreteTopology ℚ := discreteTopology_bot ℚ
  letI : UniformSpace (Polynomial ℚ) := ⊥
  haveI : DiscreteTopology (Polynomial ℚ) := discreteTopology_bot (Polynomial ℚ)
  rw [parameterEval, coe_eval₂Hom, eval₂_X]

@[simp] theorem parameterEval_C (a : PS) (z : Polynomial ℚ) :
    parameterEval a (C z : PPS) = z.eval₂ C a := by
  letI : UniformSpace ℚ := ⊥
  haveI : DiscreteTopology ℚ := discreteTopology_bot ℚ
  letI : UniformSpace (Polynomial ℚ) := ⊥
  haveI : DiscreteTopology (Polynomial ℚ) := discreteTopology_bot (Polynomial ℚ)
  rw [parameterEval, coe_eval₂Hom, eval₂_C]
  rfl

theorem parameterEval_zeroCoeff (a : PS) (f : PPS) :
    constantCoeff (parameterEval a f) = (constantCoeff f).eval (constantCoeff a) := by
  letI : UniformSpace ℚ := ⊥
  haveI : DiscreteTopology ℚ := discreteTopology_bot ℚ
  letI : UniformSpace (Polynomial ℚ) := ⊥
  haveI : DiscreteTopology (Polynomial ℚ) := discreteTopology_bot (Polynomial ℚ)
  let ψ := Polynomial.eval₂RingHom (C (R := ℚ)) a
  have hψ : Continuous ψ := continuous_of_discreteTopology
  have hx : HasEval (X : PS) := HasEval.X
  have hcc : Continuous (constantCoeff (R := ℚ)) := WithPiTopology.continuous_constantCoeff ℚ
  have h := congrFun (comp_eval₂ hψ hx hcc) f
  rw [Function.comp_apply, constantCoeff_X] at h
  change constantCoeff (parameterEval a f) = _
  have hc : Continuous ((constantCoeff (R := ℚ)).comp ψ) := hcc.comp hψ
  rw [parameterEval, coe_eval₂Hom, h, eval₂_eq_tsum hc HasEval.zero]
  rw [tsum_eq_single 0]
  · simp [ψ, Polynomial.coe_eval₂RingHom, Polynomial.hom_eval₂, Polynomial.eval₂_id, constantCoeff_comp_C]
  · intro n hn
    simp [zero_pow hn]

theorem parameterEval_map (a : PS) (f : PS) : parameterEval a (PowerSeries.map Polynomial.C f) = f := by
  letI : UniformSpace ℚ := ⊥
  haveI : DiscreteTopology ℚ := discreteTopology_bot ℚ
  letI : UniformSpace (Polynomial ℚ) := ⊥
  haveI : DiscreteTopology (Polynomial ℚ) := discreteTopology_bot (Polynomial ℚ)
  let ψ := Polynomial.eval₂RingHom (C (R := ℚ)) a
  have hψ : Continuous ψ := continuous_of_discreteTopology
  have hx : HasEval (X : PS) := HasEval.X
  rw [parameterEval, coe_eval₂Hom]
  apply (hasSum_eval₂ hψ hx _).unique
  have hterm (n : ℕ) : C (coeff n f) * X ^ n = monomial n (coeff n f) := by
    apply PowerSeries.ext
    intro j
    simp only [coeff_C_mul, coeff_X_pow, coeff_monomial]
    split_ifs <;> simp
  simpa [ψ, Polynomial.coe_eval₂RingHom, coeff_map, Polynomial.eval₂_C, hterm]
    using hasSum_of_monomials_self f

noncomputable def parameterD (f : PPS) : PPS :=
  PowerSeries.mk fun n => Polynomial.derivative (coeff n f)

@[simp] theorem parameterD_add (f g : PPS) : parameterD (f + g) = parameterD f + parameterD g := by
  apply PowerSeries.ext
  intro n
  simp [parameterD]

@[simp] theorem parameterD_sub (f g : PPS) : parameterD (f - g) = parameterD f - parameterD g := by
  apply PowerSeries.ext
  intro n
  simp [parameterD]

@[simp] theorem parameterD_mul (f g : PPS) : parameterD (f * g) = parameterD f * g + f * parameterD g := by
  apply PowerSeries.ext
  intro n
  simp [parameterD, coeff_mul, Polynomial.derivative_mul, Finset.sum_add_distrib, add_comm]

@[simp] theorem parameterD_X : parameterD (X : PPS) = 0 := by
  apply PowerSeries.ext
  intro n
  simp only [parameterD, coeff_mk, coeff_X, map_zero]
  split_ifs <;> simp

@[simp] theorem parameterD_one : parameterD (1 : PPS) = 0 := by
  apply PowerSeries.ext
  intro n
  simp only [parameterD, coeff_mk, coeff_one, map_zero]
  split_ifs <;> simp

@[simp] theorem parameterD_parameter : parameterD (C (Polynomial.X : Polynomial ℚ)) = 1 := by
  apply PowerSeries.ext
  intro n
  simp only [parameterD, coeff_mk, coeff_C, coeff_one]
  split_ifs <;> simp

@[simp] theorem parameterD_map (f : PS) : parameterD (PowerSeries.map Polynomial.C f) = 0 := by
  apply PowerSeries.ext
  intro n
  simp [parameterD, coeff_map]


end A022558

/-! Polynomial calculations for the catalytic equation. -/

namespace A022558

variable {R : Type*} [CommRing R] [IsDomain R]

theorem specialize_aux {x f r s : R} (hx : x ≠ 0) (hf : f - 1 ≠ 0) (hr : r ≠ 0)
    (hr_def : (1 - x) * f - 1 = x * r * (f - 1))
    (h : -r * (f - 1 - x * f ^ 2) = ((1 - x) * f - 1) * (f - s)) : s = r := by
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hx hr) hf)
  linear_combination h + (r + f - s) * hr_def

theorem catalytic_quadratic {x y f h r : R} (ha : 1 - x * (r + 1) ≠ 0)
    (hr : (1 - x) * f - 1 = x * r * (f - 1))
    (hs : (y - r) * ((1 - x * y) * (h - 1 - x * h ^ 2) - x * y) =
      (1 - x * y) * ((1 - x - x * y) * h - 1) * (h - r)) :
    (1 - x * y) * h * ((y + 1) * f - h) = y * f := by
  have he : (1 - x * (r + 1)) * f = 1 - x * r := by linear_combination hr
  apply mul_left_cancel₀ ha
  linear_combination hs + ((1 - x * y) * (y + 1) * h - y) * he

def geom (a : R) : ℕ → R
  | 0 => 1
  | l + 1 => 1 + a * geom a l

/-- The shifted column sum can be eliminated without division in the coefficient ring. -/
theorem eliminate_prefix {t r a : R} {u q : ℕ → R}
    (hu : ∀ l, u (l + 1) - u 1 = r * (u l - u 0))
    (hq₀ : q 0 = u 0)
    (hq : ∀ l, q (l + 1) = u (l + 1) + t * q l + a * geom r l) (l : ℕ) :
    (t - r) * q l = (t - r) * u 0 * geom t l +
      (u 1 - u 0 + a) * (geom t l - geom r l) := by
  have hcolumn (j : ℕ) : u (j + 1) = u 0 + (u 1 - u 0) * geom r j := by
    induction j with
    | zero => simp [geom]
    | succ j ih =>
        simp only [geom]
        linear_combination hu (j + 1) + r * ih
  induction l with
  | zero => simp [geom, hq₀]
  | succ l ih =>
      rw [hq, hcolumn]
      simp only [geom]
      linear_combination t * ih


end A022558

/-! The convolution law in the algebraic counting step of A022558. -/

namespace A022558

open PowerSeries Finset


def tail (h : ℕ → ℕ → ℤ) : PS := PowerSeries.mk fun n => (h (n + 1) 0 : ℚ)

def nextDiff (h : ℕ → ℕ → ℤ) : PS := PowerSeries.mk fun n => (h (n + 2) 0 : ℚ) - h (n + 1) 0

def column (u : ℕ → ℕ → ℕ → ℤ) (l w : ℕ) : PS :=
  PowerSeries.mk fun n => (u l (n + 1) w : ℚ)

theorem column_mul (h : ℕ → ℕ → ℤ) (u : ℕ → ℕ → ℕ → ℤ)
    (he : ∀ l m w : ℕ,
      ∑ j ∈ range m, h (j + 1) 0 * (u (l + 1) (m - j) w - u 1 (m - j) w) =
        ∑ j ∈ range m, (h (j + 2) 0 - h (j + 1) 0) * (u l (m - j) w - u 0 (m - j) w))
    (l w : ℕ) :
    tail h * (column u (l + 1) w - column u 1 w) =
      nextDiff h * (column u l w - column u 0 w) := by
  apply PowerSeries.ext
  intro n
  simp only [coeff_mul, map_sub, tail, nextDiff, column, coeff_mk]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have main := congrArg (Int.castRingHom ℚ) (he l (n + 1) w)
  simp only [map_sum, map_sub, map_mul] at main
  convert main using 1 <;> refine sum_congr rfl fun j hj => ?_ <;>
    rw [show n - j + 1 = n + 1 - j by have := mem_range.mp hj; omega] <;> rfl

theorem column_linear (h : ℕ → ℕ → ℤ) (u : ℕ → ℕ → ℕ → ℤ) (r : PS)
    (ha : tail h ≠ 0) (hr : nextDiff h = tail h * r)
    (hm : ∀ l w : ℕ,
      tail h * (column u (l + 1) w - column u 1 w) = nextDiff h * (column u l w - column u 0 w))
    (l w : ℕ) : column u (l + 1) w - column u 1 w = r * (column u l w - column u 0 w) := by
  exact mul_left_cancel₀ ha (by simpa only [hr, mul_assoc] using hm l w)

theorem column_zero (h : ℕ → ℕ → ℤ) (u : ℕ → ℕ → ℕ → ℤ) (r : PS)
    (hr : nextDiff h = tail h * r)
    (hlin : ∀ l w : ℕ, column u (l + 1) w - column u 1 w = r * (column u l w - column u 0 w))
    (hinit : ∀ m w : ℕ, 1 ≤ m → u 0 m w = h m w ∧ u 1 m w = h (m + 1) w - h m (w - 1))
    (l : ℕ) : column u l 0 = tail h * r ^ l := by
  have h0 : column u 0 0 = tail h := by
    ext n
    simp [column, tail, (hinit (n + 1) 0 (by omega)).1]
  have h1 : column u 1 0 = nextDiff h := by
    ext n
    simp [column, nextDiff, (hinit (n + 1) 0 (by omega)).2]
  induction l with
  | zero => simpa using h0
  | succ l ih =>
      have hl := hlin l 0
      rw [h0, h1, hr, ih] at hl
      rw [pow_succ]
      linear_combination hl


end A022558

/-! Initial coefficients and the ratio of the shifted counting series. -/

namespace A022558
open Finset PowerSeries

def zeroth (h : ℕ → ℕ → ℤ) : PS := PowerSeries.mk fun n => (h n 0 : ℚ)

noncomputable def ratio (h : ℕ → ℕ → ℤ) : PS := (tail h)⁻¹ * nextDiff h

theorem initial_coefficients
    (h : ℕ → ℕ → ℤ) (u : ℕ → ℕ → ℕ → ℤ)
    (h0 : h 0 0 = 1) (hzero : ∀ n w : ℕ, n < w → h n w = 0)
    (hrec : ∀ n w : ℕ, h (n + 1) w = (if w = n + 1 then 1 else h n w) +
        ∑ k ∈ range n, ∑ l ∈ range (k + 1), (h k l - h k (l + 1)) *
          ∑ j ∈ range (l + 1), u (l - j) (n - k) (w - j))
    (hinit : ∀ m w : ℕ, 1 ≤ m → u 0 m w = h m w ∧ u 1 m w = h (m + 1) w - h m (w - 1)) :
    (∀ w, h 1 w = h 0 (w - 1)) ∧ h 2 0 = 2 := by
  have h10 : h 1 0 = 1 := by simpa [h0] using hrec 0 0
  have h01 : h 0 1 = 0 := hzero 0 1 (by decide)
  have hu : u 0 1 0 = 1 := (hinit 1 0 (by decide)).1.trans h10
  refine ⟨?_, ?_⟩
  · intro w
    have hw := hrec 0 w
    simp only [sum_range_zero, add_zero] at hw
    cases w with
    | zero => simp [h10, h0]
    | succ w =>
      cases w with
      | zero => simpa [h0] using hw
      | succ w => simpa [hzero 0 (w + 2) (by omega), hzero 0 (w + 1) (by omega)] using hw
  · simpa [h10, h0, h01, hu] using hrec 1 0

theorem ratio_properties (h : ℕ → ℕ → ℤ) (h0 : h 0 0 = 1) (h1 : h 1 0 = 1) (h2 : h 2 0 = 2) :
    constantCoeff (ratio h) = 1 ∧ nextDiff h = tail h * ratio h ∧
      (1 - X) * zeroth h - 1 = X * ratio h * (zeroth h - 1) := by
  have hA : constantCoeff (tail h) = 1 := by simp [tail, h1]
  have hB : constantCoeff (nextDiff h) = 1 := by norm_num [nextDiff, h2, h1]
  have hr : nextDiff h = tail h * ratio h := by
    simp only [ratio, ← mul_assoc, PowerSeries.mul_inv_cancel (tail h) (by simp [hA]), one_mul]
  refine ⟨by simp [ratio, hA, hB], hr, ?_⟩
  have hF : zeroth h - 1 = X * tail h := by
    apply PowerSeries.ext
    intro n
    cases n with
    | zero => simp [zeroth, h0]
    | succ n => simp [zeroth, tail, Nat.succ_ne_zero]
  have hAB : tail h = 1 + X * (tail h + nextDiff h) := by
    apply PowerSeries.ext
    intro n
    cases n with
    | zero => simp [tail, h1]
    | succ n => simp [tail, nextDiff, Nat.succ_ne_zero, Nat.succ_eq_add_one, Nat.add_assoc]
  linear_combination (1 - X - X * ratio h) * hF + X * hAB + X ^ 2 * hr


end A022558

/-! Polynomial series for arrays supported on and below the diagonal. -/

namespace A022558

open Finset PowerSeries


noncomputable def rows (h : ℕ → ℕ → ℤ) : PPS := PowerSeries.mk fun n =>
  ∑ j ∈ range (n + 1), Polynomial.monomial j (h n j : ℚ)

theorem rows_coeff (h : ℕ → ℕ → ℤ) (hzero : ∀ n w : ℕ, n < w → h n w = 0) (n w : ℕ) :
    ((coeff n (rows h)).coeff w) = (h n w : ℚ) := by
  classical
  simp only [rows, coeff_mk, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases hw : w ∈ range (n + 1)
  · rw [sum_eq_single_of_mem w hw]
    · simp
    · intro j _ hj
      simp [hj]
  · have hz : h n w = 0 := hzero n w (by simpa [mem_range] using hw)
    rw [hz, Int.cast_zero]
    refine sum_eq_zero fun j hj => if_neg ?_
    intro eq
    exact hw (eq ▸ hj)

theorem rows_zeroCoeff (h : ℕ → ℕ → ℤ) (h0 : h 0 0 = 1)
    (hzero : ∀ n w : ℕ, n < w → h n w = 0) : constantCoeff (rows h) = 1 := by
  apply Polynomial.ext
  intro w
  rw [← coeff_zero_eq_constantCoeff_apply, rows_coeff h hzero, Polynomial.coeff_one]
  cases w with
  | zero => simp [h0]
  | succ w => simp [hzero _ _ (Nat.zero_lt_succ w)]

noncomputable def extract (w : ℕ) : PPS →+ PS where
  toFun f := PowerSeries.mk fun n => ((coeff n f).coeff w)
  map_zero' := by
    apply PowerSeries.ext
    intro n
    simp
  map_add' _ _ := by
    apply PowerSeries.ext
    intro n
    simp

@[simp] theorem coeff_extract (w n : ℕ) (f : PPS) :
    coeff n (extract w f) = (coeff n f).coeff w := by simp [extract]

@[simp] theorem extract_map_mul (w : ℕ) (f : PS) (g : PPS) :
    extract w (PowerSeries.map Polynomial.C f * g) = f * extract w g := by
  apply PowerSeries.ext
  intro n
  simp only [coeff_mul, coeff_extract, coeff_map, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]

@[simp] theorem extract_parameter_zero (g : PPS) :
    extract 0 (C (Polynomial.X : Polynomial ℚ) * g) = 0 := by
  apply PowerSeries.ext
  intro n
  simp

@[simp] theorem extract_parameter_succ (w : ℕ) (g : PPS) :
    extract (w + 1) (C (Polynomial.X : Polynomial ℚ) * g) = extract w g := by
  apply PowerSeries.ext
  intro n
  simp [Polynomial.coeff_X_mul]


end A022558

/-! The polynomial-column construction for the counting identity. -/

namespace A022558
open PowerSeries

noncomputable abbrev liftSeries : PS →+* PPS := PowerSeries.map Polynomial.C
noncomputable abbrev parameter : PPS := C (Polynomial.X : Polynomial ℚ)

noncomputable def unshift (H : PPS) : PPS :=
  PowerSeries.mk fun n => coeff (n + 1) H

noncomputable def firstColumn (h : ℕ → ℕ → ℤ) : PPS := rows h - 1

noncomputable def secondColumn (h : ℕ → ℕ → ℤ) : PPS :=
  unshift (firstColumn h) - (parameter * rows h + liftSeries (zeroth h))

noncomputable def polynomialColumn (h : ℕ → ℕ → ℤ) : ℕ → PPS
  | 0 => firstColumn h
  | l + 1 => secondColumn h + liftSeries (ratio h) * (polynomialColumn h l - firstColumn h)

@[simp] theorem extract_lift (w : ℕ) (f : PS) : extract w (liftSeries f) = if w = 0 then f else 0 := by
  apply PowerSeries.ext
  intro n
  simp only [coeff_extract, coeff_map, Polynomial.coeff_C]
  split_ifs <;> simp

@[simp] theorem extract_one (w : ℕ) : extract w (1 : PPS) = if w = 0 then 1 else 0 := by
  rw [← map_one liftSeries, extract_lift]

theorem extract_polynomialColumn (h : ℕ → ℕ → ℤ) (u : ℕ → ℕ → ℕ → ℤ)
    (h0 : h 0 0 = 1) (hzero : ∀ n w, n < w → h n w = 0) (h1 : ∀ w, h 1 w = h 0 (w - 1))
    (hinit : ∀ m w : ℕ, 1 ≤ m → u 0 m w = h m w ∧ u 1 m w = h (m + 1) w - h m (w - 1))
    (hlin : ∀ l w : ℕ, column u (l + 1) w - column u 1 w = ratio h * (column u l w - column u 0 w))
    (l w : ℕ) : extract w (polynomialColumn h l) = X * column u l w := by
  have hu0 : extract w (firstColumn h) = X * column u 0 w := by
    apply PowerSeries.ext
    intro n
    cases n with
    | zero =>
      simp only [firstColumn, map_sub, coeff_extract, rows_coeff h hzero, extract_one, coeff_zero_X_mul]
      cases w with
      | zero => simp [h0]
      | succ w => simp [hzero 0 (w + 1) (by omega)]
    | succ n =>
      simp only [firstColumn, map_sub, coeff_extract, rows_coeff h hzero, extract_one,
        coeff_succ_X_mul, column, coeff_mk]
      split_ifs with hw <;> simp [coeff_one, (hinit (n + 1) w (by omega)).1]
  have prev (n : ℕ) : coeff n (extract w (parameter * rows h + liftSeries (zeroth h))) =
      (h n (w - 1) : ℚ) := by
    rw [map_add]
    cases w with
    | zero => simp [zeroth]
    | succ w => simp [rows_coeff h hzero]
  have us (n : ℕ) : coeff n (extract w (unshift (firstColumn h))) = (h (n + 1) w : ℚ) := by
    simp [coeff_extract, unshift, firstColumn, coeff_one, rows_coeff h hzero]
  have hu1 : extract w (secondColumn h) = X * column u 1 w := by
    apply PowerSeries.ext
    intro n
    simp only [secondColumn, map_sub, us, prev]
    cases n with
    | zero => simp [h1]
    | succ n => simp [column, (hinit (n + 1) w (by omega)).2]
  induction l with
  | zero => exact hu0
  | succ l ih =>
      simp only [polynomialColumn, map_add, extract_map_mul, map_sub, hu0, hu1, ih]
      linear_combination -X * (hlin l w)

theorem column_numerator (h : ℕ → ℕ → ℤ) (h0 : h 0 0 = 1)
    (hzero : ∀ n w : ℕ, n < w → h n w = 0) :
    X * (secondColumn h - firstColumn h + liftSeries (zeroth h - 1)) =
      (1 - X - X * parameter) * rows h - 1 := by
  have hs : X * unshift (firstColumn h) = firstColumn h := by
    apply PowerSeries.ext
    intro n
    cases n with
    | zero => simp [firstColumn, coeff_zero_eq_constantCoeff_apply, rows_zeroCoeff h h0 hzero]
    | succ n => simp [unshift]
  simp only [secondColumn, mul_add, mul_sub, map_sub, map_one]
  rw [hs]
  dsimp [firstColumn]
  ring

end A022558

/-! Sums of series whose first possible nonzero coefficients have growing degrees. -/

namespace A022558

open PowerSeries Finset
open scoped PowerSeries.WithPiTopology

def supportedFrom {R : Type*} [Semiring R] (f : ℕ → PowerSeries R) : Prop :=
  ∀ n l, n < l → coeff n (f l) = 0

noncomputable def collect {R : Type*} [Semiring R] (f : ℕ → PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n => ∑ l ∈ range (n + 1), coeff n (f l)

@[simp] theorem collect_coeff {R : Type*} [Semiring R] (f : ℕ → PowerSeries R) (n : ℕ) :
    coeff n (collect f) = ∑ l ∈ range (n + 1), coeff n (f l) := coeff_mk n _

theorem collect_hasSum {R : Type*} [Semiring R] [TopologicalSpace R]
    {f : ℕ → PowerSeries R} (hf : supportedFrom f) : HasSum f (collect f) := by
  apply (WithPiTopology.hasSum_iff_hasSum_coeff (R := R)).mpr
  intro n
  rw [collect_coeff]
  refine hasSum_sum_of_ne_finset_zero (fun l hl => hf n l ?_)
  have h : ¬l < n + 1 := fun h => hl (mem_range.mpr h)
  omega

theorem support_mul {R : Type*} [Semiring R] {f : ℕ → PowerSeries R}
    (hf : supportedFrom f) (g : ℕ → PowerSeries R) : supportedFrom (fun l => f l * g l) := by
  intro n l h
  rw [coeff_mul]
  refine sum_eq_zero fun ij hij => ?_
  have he : ij.1 + ij.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rw [hf ij.1 l (by omega), zero_mul]

theorem supported_mul_const {R : Type*} [CommSemiring R] {f : ℕ → PowerSeries R}
    (hf : supportedFrom f) (g : PowerSeries R) : supportedFrom (fun l => g * f l) := by
  simpa only [mul_comm] using support_mul hf (fun _ => g)

theorem collect_mul {R : Type*} [CommSemiring R] [TopologicalSpace R] [T2Space R]
    [IsTopologicalSemiring R] {f : ℕ → PowerSeries R} (hf : supportedFrom f) (g : PowerSeries R) :
    collect (fun l => g * f l) = g * collect f :=
  (collect_hasSum (supported_mul_const hf g)).unique ((collect_hasSum hf).mul_left g)

theorem collect_add {R : Type*} [Semiring R] (f g : ℕ → PowerSeries R) :
    collect (fun l => f l + g l) = collect f + collect g := by
  apply PowerSeries.ext
  intro n
  simp [sum_add_distrib]

theorem collect_sub {R : Type*} [Ring R] (f g : ℕ → PowerSeries R) :
    collect (fun l => f l - g l) = collect f - collect g := by
  apply PowerSeries.ext
  intro n
  simp [sum_sub_distrib]

theorem collect_map {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    (f : ℕ → PowerSeries R) : collect (fun l => PowerSeries.map φ (f l)) = PowerSeries.map φ (collect f) := by
  apply PowerSeries.ext
  intro n
  simp [coeff_map]

def differences (h : ℕ → ℕ → ℤ) (l : ℕ) : PS :=
  PowerSeries.mk fun n => (h n l : ℚ) - (h n (l + 1) : ℚ)

theorem differences_support (h : ℕ → ℕ → ℤ) (hzero : ∀ n w, n < w → h n w = 0) :
    supportedFrom (differences h) := by
  intro n l hl
  simp [differences, hzero n l hl, hzero n (l + 1) (by omega)]

theorem differences_lift_support (h : ℕ → ℕ → ℤ) (hzero : ∀ n w, n < w → h n w = 0) :
    supportedFrom (fun l => liftSeries (differences h l)) := by
  intro n l hl
  rw [coeff_map, differences_support h hzero n l hl, map_zero]

private theorem geom_coeff (l w : ℕ) : (geom (Polynomial.X : Polynomial ℚ) l).coeff w =
    if w ≤ l then 1 else 0 := by
  induction l generalizing w with
  | zero => cases w <;> simp [geom, Polynomial.coeff_one]
  | succ l ih =>
    cases w with
    | zero => simp [geom]
    | succ w => simp [geom, Polynomial.coeff_X_mul, Polynomial.coeff_one, ih]

theorem geom_parameter (l : ℕ) : geom parameter l = C (geom (Polynomial.X : Polynomial ℚ) l) := by
  induction l with
  | zero => simp [geom]
  | succ l ih => simp [geom, ih]

private theorem tail_sum (a : ℕ → ℚ) (n w : ℕ) :
    ∑ l ∈ range (n + 1), (if w ≤ l then a l - a (l + 1) else 0) =
      if w ≤ n then a w - a (n + 1) else 0 := by
  induction n with
  | zero =>
    cases w <;> simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    by_cases hw : w ≤ n
    · have hw' : w ≤ n + 1 := by omega
      simp [hw, hw']
    · by_cases hw' : w ≤ n + 1
      · have e : w = n + 1 := by omega
        simp [hw, hw', e]
      · simp [hw, hw']

theorem collect_geom_parameter (h : ℕ → ℕ → ℤ) (hzero : ∀ n w, n < w → h n w = 0) :
    collect (fun l => liftSeries (differences h l) * geom parameter l) = rows h := by
  apply PowerSeries.ext
  intro n
  apply Polynomial.ext
  intro w
  simp only [collect_coeff, rows_coeff h hzero, Polynomial.finsetSum_coeff, geom_parameter,
    coeff_mul_C, coeff_map, differences, coeff_mk, Polynomial.coeff_C_mul, geom_coeff]
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [tail_sum]
  have hend : h n (n + 1) = 0 := hzero n (n + 1) (by omega)
  split_ifs with hw
  · simp [hend]
  · simp [hzero n w (by omega : n < w)]

end A022558

/-! Summing the shifted columns in the bounded initial-run recurrence. -/

namespace A022558
open Finset PowerSeries

noncomputable def shiftedColumns (h : ℕ → ℕ → ℤ) : ℕ → PPS
  | 0 => firstColumn h
  | l + 1 => polynomialColumn h (l + 1) + parameter * shiftedColumns h l +
      liftSeries (zeroth h - 1) * geom (liftSeries (ratio h)) l

theorem geom_lift (r : PS) (l : ℕ) : geom (liftSeries r) l = liftSeries (geom r l) := by
  induction l with
  | zero => simp [geom]
  | succ l ih => simp [geom, ih]

theorem geom_sum {R : Type*} [CommRing R] (r : R) (l : ℕ) :
    geom r l = ∑ j ∈ range (l + 1), r ^ j := by
  induction l with
  | zero => simp [geom]
  | succ l ih =>
      rw [geom, ih, sum_range_succ' (fun j => r ^ j) (l + 1), pow_zero, add_comm 1]
      simp_rw [pow_succ', ← mul_sum]

theorem zeroth_shift (h : ℕ → ℕ → ℤ) (h0 : h 0 0 = 1) : zeroth h - 1 = X * tail h := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [zeroth, h0]
  | succ n => simp [zeroth, tail, Nat.succ_ne_zero]

theorem prefix_extract (h : ℕ → ℕ → ℤ) (u : ℕ → ℕ → ℕ → ℤ)
    (h0 : h 0 0 = 1) (hzero : ∀ n w, n < w → h n w = 0) (h1 : ∀ w, h 1 w = h 0 (w - 1))
    (hinit : ∀ m w : ℕ, 1 ≤ m → u 0 m w = h m w ∧ u 1 m w = h (m + 1) w - h m (w - 1))
    (hr : nextDiff h = tail h * ratio h)
    (hlin : ∀ l w : ℕ, column u (l + 1) w - column u 1 w = ratio h * (column u l w - column u 0 w))
    (l w : ℕ) : extract w (shiftedColumns h l) = ∑ j ∈ range (l + 1), X * column u (l - j) (w - j) := by
  have col := extract_polynomialColumn h u h0 hzero h1 hinit hlin
  have lower (l : ℕ) : (zeroth h - 1) * geom (ratio h) l = ∑ j ∈ range (l + 1), X * column u (l - j) 0 := by
    rw [zeroth_shift h h0, geom_sum, mul_sum]
    simp_rw [column_zero h u (ratio h) hr hlin hinit, ← mul_assoc]
    rw [← sum_range_reflect (fun j => X * tail h * ratio h ^ j) (l + 1)]
    apply sum_congr rfl
    intro j hj
    have e : l + 1 - 1 - j = l - j := by omega
    rw [e]
  induction l generalizing w with
  | zero => simpa [shiftedColumns, polynomialColumn] using col 0 w
  | succ l ih =>
    rw [shiftedColumns, map_add, map_add, col, geom_lift, ← map_mul, extract_lift, sum_range_succ']
    cases w with
    | zero =>
      simp only [extract_parameter_zero, if_true, add_zero, Nat.sub_zero, Nat.zero_sub, lower,
        Nat.succ_sub_succ_eq_sub, add_comm, zero_add]
    | succ w =>
      simp only [extract_parameter_succ, Nat.succ_ne_zero, if_false, add_zero, ih,
        Nat.sub_zero, Nat.succ_sub_succ_eq_sub, add_comm, zero_add]

end A022558

/-! Summing the given two-index recurrence as a polynomial series. -/

namespace A022558
open Finset PowerSeries

noncomputable def convolutionTerms (h : ℕ → ℕ → ℤ) : PPS :=
  collect fun l => liftSeries (differences h l) * shiftedColumns h l

private theorem coeff_column_mul_X (u : ℕ → ℕ → ℕ → ℤ) (n l w : ℕ) :
    coeff n (X * column u l w) = if n = 0 then 0 else (u l n w : ℚ) := by
  cases n <;> simp [column]

theorem convolutionTerms_coeff (h : ℕ → ℕ → ℤ) (u : ℕ → ℕ → ℕ → ℤ)
    (hzero : ∀ n w, n < w → h n w = 0)
    (hP : ∀ l w, extract w (shiftedColumns h l) = ∑ j ∈ range (l + 1), X * column u (l - j) (w - j))
    (n w : ℕ) : ((coeff n (convolutionTerms h)).coeff w) =
      ∑ k ∈ range n, ∑ l ∈ range (k + 1), ((h k l : ℚ) - h k (l + 1)) *
        ∑ j ∈ range (l + 1), (u (l - j) (n - k) (w - j) : ℚ) := by
  have row (l : ℕ) : ((coeff n (liftSeries (differences h l) * shiftedColumns h l)).coeff w) =
      ∑ k ∈ range (n + 1), ((h k l : ℚ) - h k (l + 1)) *
        ∑ j ∈ range (l + 1), (if n - k = 0 then 0 else (u (l - j) (n - k) (w - j) : ℚ)) := by
    rw [← coeff_extract, extract_map_mul, hP, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [differences, coeff_column_mul_X]
  simp only [convolutionTerms, collect_coeff, Polynomial.finsetSum_coeff, row]
  rw [sum_comm, sum_range_succ]
  simp only [Nat.sub_self, if_true, sum_const_zero, mul_zero, add_zero]
  apply sum_congr rfl
  intro k hk
  have hkn := mem_range.mp hk
  simp only [show n - k ≠ 0 by omega, if_false]
  symm
  refine sum_subset (range_mono (by omega)) fun l _ hl => ?_
  have hkl : k < l := by simpa [mem_range] using hl
  simp [hzero k l hkl, hzero k (l + 1) (by omega : k < l + 1)]

private noncomputable def diagonal : PPS := PowerSeries.mk fun n => Polynomial.X ^ n

private theorem diagonal_eq : (1 - X * parameter) * diagonal = 1 := by
  apply PowerSeries.ext
  intro n
  rw [sub_mul, one_mul, mul_assoc, map_sub]
  cases n with
  | zero => simp [diagonal, coeff_zero_X_mul]
  | succ n =>
      simp [diagonal, pow_succ', coeff_C_mul, coeff_one, Nat.succ_ne_zero]

theorem rows_main (h : ℕ → ℕ → ℤ) (u : ℕ → ℕ → ℕ → ℤ)
    (h0 : h 0 0 = 1) (hzero : ∀ n w, n < w → h n w = 0)
    (hrec : ∀ n w : ℕ, h (n + 1) w = (if w = n + 1 then 1 else h n w) +
        ∑ k ∈ range n, ∑ l ∈ range (k + 1), (h k l - h k (l + 1)) *
          ∑ j ∈ range (l + 1), u (l - j) (n - k) (w - j))
    (hP : ∀ l w, extract w (shiftedColumns h l) = ∑ j ∈ range (l + 1), X * column u (l - j) (w - j)) :
    (1 - X * parameter) * (rows h - 1 - X * rows h - X * convolutionTerms h) = X * parameter := by
  have hDiag : rows h - X * (rows h + convolutionTerms h) = diagonal := by
    apply PowerSeries.ext
    intro n
    cases n with
    | zero => simp [diagonal, coeff_zero_eq_constantCoeff_apply, rows_zeroCoeff h h0 hzero]
    | succ n =>
      apply Polynomial.ext
      intro w
      simp only [map_sub, coeff_succ_X_mul, map_add, Polynomial.coeff_sub, Polynomial.coeff_add,
        rows_coeff h hzero, convolutionTerms_coeff h u hzero hP, diagonal, coeff_mk, Polynomial.coeff_X_pow]
      have eq := congrArg (Int.castRingHom ℚ) (hrec n w)
      simp only [map_add, map_sum, map_sub, map_mul] at eq
      by_cases hw : w = n + 1
      · subst w
        simp only [if_true, map_one] at eq
        simp only [if_true, hzero n (n + 1) (by omega), Int.cast_zero, zero_add]
        linear_combination eq
      · simp only [if_neg hw] at eq ⊢
        linear_combination eq
  linear_combination (1 - X * parameter) * hDiag + diagonal_eq

end A022558

/-! From the equation for initial increasing runs to the target counting recurrence. -/

namespace A022558

open PowerSeries


theorem recurrence_of_parameter_quadratic (a : ℕ → ℤ) (h₀ : a 0 = 1) (H : PPS)
    (hH : constantCoeff H = 1)
    (hQ : let F := PowerSeries.map Polynomial.C (PowerSeries.mk fun n => (a n : ℚ))
          let y := C (Polynomial.X : Polynomial ℚ)
          (1 - X * y) * H * ((y + 1) * F - H) = y * F) (k : ℕ) :
    ((k : ℤ) + 4) * a (k + 4) = (7 * k + 6) * a (k + 3) + (8 * k + 28) * a (k + 2) := by
  let F : PowerSeries ℚ := PowerSeries.mk fun n => (a n : ℚ)
  let Y := parameterEval T H
  let DY := parameterEval T (parameterD H)
  have hQuad := congrArg (parameterEval T) hQ
  simp only [map_sub, map_mul, map_add, map_one, parameterEval_X, parameterEval_C,
    Polynomial.eval₂_X, parameterEval_map] at hQuad
  have hdQ := congrArg parameterD hQ
  simp only [parameterD_mul, parameterD_add, parameterD_sub, parameterD_X, parameterD_one,
    parameterD_map, parameterD_parameter, mul_one, zero_mul, mul_zero, zero_add, add_zero,
    zero_sub, one_mul] at hdQ
  have hdEval := congrArg (parameterEval T) hdQ
  simp only [map_sub, map_mul, map_add, map_one, map_neg, parameterEval_X, parameterEval_C,
    Polynomial.eval₂_X, parameterEval_map] at hdEval
  have hDiff : -X * Y * ((T + 1) * F - Y) + (1 - X * T) *
      (DY * ((T + 1) * F - 2 * Y) + Y * F) = F := by
    dsimp only [F, Y, DY]
    linear_combination hdEval
  have hy₀ : constantCoeff Y = 1 := by simp [Y, parameterEval_zeroCoeff, hH]
  have hdy₀ : constantCoeff DY = 0 := by
    have hh : constantCoeff (parameterD H) = Polynomial.derivative (constantCoeff H) := by
      rw [← coeff_zero_eq_constantCoeff_apply (parameterD H), parameterD, coeff_mk,
        coeff_zero_eq_constantCoeff_apply]
    simp [DY, parameterEval_zeroCoeff, hh, hH]
  have hf₀ : constantCoeff F = 1 := by simp [F, h₀]
  exact recurrence_of_series a T T_eq T_zero
    (series_of_quadratic Y DY F hy₀ hdy₀ hf₀ hQuad hDiff) k


end A022558

/-! Derive the counting recurrence by summing over the initial increasing run. -/

namespace A022558
open Finset PowerSeries
open scoped PowerSeries.WithPiTopology MvPowerSeries.WithPiTopology

private theorem parameterEval_at_zero (H : PPS) : parameterEval 0 H = extract 0 H := by
  letI : UniformSpace ℚ := ⊥
  haveI : DiscreteTopology ℚ := discreteTopology_bot ℚ
  letI : UniformSpace (Polynomial ℚ) := ⊥
  haveI : DiscreteTopology (Polynomial ℚ) := discreteTopology_bot (Polynomial ℚ)
  let φ := Polynomial.eval₂RingHom (C (R := ℚ)) (0 : PS)
  have hp : Continuous φ := continuous_of_discreteTopology
  have hx : HasEval (X : PS) := HasEval.X
  rw [parameterEval, coe_eval₂Hom]
  apply (hasSum_eval₂ hp hx H).unique
  have e (n : ℕ) : C ((coeff n H).coeff 0) * X ^ n = monomial n ((coeff n H).coeff 0) := by
    apply PowerSeries.ext
    intro j
    simp only [coeff_C_mul, coeff_X_pow, coeff_monomial]
    split_ifs <;> simp
  simpa [φ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_at_zero, e]
    using hasSum_of_monomials_self (extract 0 H)

noncomputable def atRatio (h : ℕ → ℕ → ℤ) : PS :=
  collect fun l => differences h l * geom (ratio h) l

theorem collect_eliminate (h : ℕ → ℕ → ℤ) (hzero : ∀ n w, n < w → h n w = 0) :
    (parameter - liftSeries (ratio h)) * convolutionTerms h =
      (parameter - liftSeries (ratio h)) * firstColumn h * rows h +
      (secondColumn h - firstColumn h + liftSeries (zeroth h - 1)) *
        (rows h - liftSeries (atRatio h)) := by
  letI : TopologicalSpace (Polynomial ℚ) := ⊥
  haveI : DiscreteTopology (Polynomial ℚ) := discreteTopology_bot (Polynomial ℚ)
  let r := liftSeries (ratio h)
  let b := secondColumn h - firstColumn h + liftSeries (zeroth h - 1)
  let d := fun l => liftSeries (differences h l)
  let t := parameter
  have hd : supportedFrom d := differences_lift_support h hzero
  have hp : supportedFrom (fun l => d l * shiftedColumns h l) := support_mul hd (shiftedColumns h)
  have ht : supportedFrom (fun l => d l * geom t l) := support_mul hd (geom t)
  have hr : supportedFrom (fun l => d l * geom r l) := support_mul hd (geom r)
  have htr : supportedFrom (fun l => d l * geom t l - d l * geom r l) := by
    intro n l hnl
    simp [ht n l hnl, hr n l hnl]
  have hu (l : ℕ) : polynomialColumn h (l + 1) - polynomialColumn h 1 =
      r * (polynomialColumn h l - polynomialColumn h 0) := by
    simp [polynomialColumn, r]
  have hq (l : ℕ) : shiftedColumns h (l + 1) = polynomialColumn h (l + 1) + t * shiftedColumns h l +
      liftSeries (zeroth h - 1) * geom r l := rfl
  have hb : polynomialColumn h 1 - polynomialColumn h 0 + liftSeries (zeroth h - 1) = b := by
    simp [polynomialColumn, b]
  have helim (l : ℕ) : (t - r) * (d l * shiftedColumns h l) =
      ((t - r) * firstColumn h) * (d l * geom t l) + b * (d l * geom t l - d l * geom r l) := by
    have he := eliminate_prefix hu (rfl : shiftedColumns h 0 = polynomialColumn h 0) hq l
    rw [hb, show polynomialColumn h 0 = firstColumn h from rfl] at he
    linear_combination d l * he
  have hrSum : collect (fun l => d l * geom r l) = liftSeries (atRatio h) := by
    simp only [d, r, geom_lift, ← map_mul]
    exact collect_map Polynomial.C _
  change (t - r) * collect (fun l => d l * shiftedColumns h l) = _
  rw [← collect_mul hp, show (fun l => (t - r) * (d l * shiftedColumns h l)) = _ from funext helim,
    collect_add, collect_mul ht, collect_mul htr, collect_sub, hrSum]
  rw [show collect (fun l => d l * geom t l) = rows h from collect_geom_parameter h hzero]

theorem officialStep : OMA.R_oeis_a022558_R1_H2_R1.H4 := by
  intro h u h0 hzero hrec hinit hconv k
  obtain ⟨h1, h2⟩ := initial_coefficients h u h0 hzero hrec hinit
  have h10 : h 1 0 = 1 := (h1 0).trans h0
  obtain ⟨hr0, hr, hr₁⟩ := ratio_properties h h0 h10 h2
  have ha : tail h ≠ 0 := by
    intro hh
    have e := congrArg (constantCoeff (R := ℚ)) hh
    simp [tail, h10] at e
  have hlin := column_linear h u (ratio h) ha hr (column_mul h u hconv)
  have hp := prefix_extract h u h0 hzero h1 hinit hr hlin
  have hRow := rows_main h u h0 hzero hrec hp
  have hC := collect_eliminate h hzero
  have hb := column_numerator h h0 hzero
  let f := zeroth h
  let r := ratio h
  let s := atRatio h
  let H := rows h
  let F := liftSeries f
  let R := liftSeries r
  let S := liftSeries s
  have hP : (parameter - R) * ((1 - X * parameter) * (H - 1 - X * H ^ 2) - X * parameter) =
      (1 - X * parameter) * ((1 - X - X * parameter) * H - 1) * (H - S) := by
    dsimp only [R, H, S, r, s]
    unfold firstColumn at hC hb
    linear_combination (parameter - liftSeries (ratio h)) * hRow + (1 - X * parameter) * X * hC +
      (1 - X * parameter) * (rows h - liftSeries (atRatio h)) * hb
  have hf0 : parameterEval 0 H = f := by
    rw [parameterEval_at_zero]
    apply PowerSeries.ext
    intro n
    simp [H, f, rows_coeff h hzero, zeroth]
  have ht0 : parameterEval 0 parameter = 0 := by simp
  have hP0 := congrArg (parameterEval 0) hP
  simp only [map_mul, map_sub, map_pow, map_one, parameterEval_X, hf0, ht0,
    R, S, parameterEval_map, mul_zero, sub_zero, zero_sub, one_mul] at hP0
  have hfne : f - 1 ≠ 0 := by
    intro hh
    have e := congrArg (coeff (R := ℚ) 1) hh
    simp [f, zeroth, h10, coeff_one] at e
  have hrne : r ≠ 0 := by
    intro hh
    have e := congrArg (constantCoeff (R := ℚ)) hh
    simp [r, hr0] at e
  have hs : s = r := specialize_aux X_ne_zero hfne hrne hr₁ hP0
  have hrP : (1 - X) * F - 1 = X * R * (F - 1) := by
    simpa only [map_mul, map_sub, map_one, map_X, F, R]
      using congrArg liftSeries hr₁
  have hn : 1 - X * (R + 1) ≠ 0 := by
    intro hh
    have e := congrArg (constantCoeff (R := Polynomial ℚ)) hh
    simp at e
  have hQ : (1 - X * parameter) * H * ((parameter + 1) * F - H) = parameter * F := by
    have hSR : S = R := congrArg liftSeries hs
    rw [hSR] at hP
    exact catalytic_quadratic hn hrP hP
  exact recurrence_of_parameter_quadratic (fun n => h n 0) h0 H (rows_zeroCoeff h h0 hzero) hQ k

end A022558

theorem OMA.solution : OMA.R_oeis_a022558_R1_H2_R1.H4 := A022558.officialStep
