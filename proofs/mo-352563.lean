/-
SPDX-License-Identifier: Apache-2.0
Formal statement by EHRobinson (upstream commit 77fbd9bbc02b0dae082637cfea40234ebc704c08).
Proof from @KenXiao1 (PR #252079, commit 31e397ac3dbbf7e3fceaea847d58055e0e60fd96).
Source: https://github.com/lefttosolve2/open-math-agents/blob/31e397ac3dbbf7e3fceaea847d58055e0e60fd96/proofs/mo-352563.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_352563

/-!
# No worst triangle: a disproof of MathOverflow 352563

Two congruent convex pieces, the second the image of the first under an isometry, are
packed in a triangle with disjoint interiors. The statement asks for a best packing in
every triangle together with a triangle whose best coverage is smallest. No such worst
triangle exists. With `d = (1 + 2 sqrt 2) / 7` and `cutoff = 2 / (1 + 2 d)`:

* every triangle has a packing covering strictly more than `cutoff` (`VibeMath.strict`):
  a reflection in a perpendicular of the longest side, a glide along an angle bisector
  at either end of the middle side, or a rotation by the angle at a vertex;
* thin triangles admit no packing covering more than `cutoff + ε` (`VibeMath.thin`).

So the infimum of the best coverage, `cutoff`, is not attained.
-/

-- From VibeMath/Lower.lean

/-!
Scalar inequalities used in the sharp lower bound for MO 352563.
The geometric realizations of the three scores are in the research note.
-/

namespace VibeMath
noncomputable section

def d : ℝ := (1 + 2 * Real.sqrt 2) / 7
def cutoff : ℝ := 2 / (1 + 2 * d)

lemma radical : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

lemma radical_bounds : 14142 / 10000 < Real.sqrt 2 ∧ Real.sqrt 2 < 14143 / 10000 := by
  constructor <;> nlinarith [radical, Real.sqrt_nonneg 2]

lemma d_bounds : 5469 / 10000 < d ∧ d < 547 / 1000 := by
  unfold d
  constructor <;> linarith [radical_bounds.1, radical_bounds.2]

lemma d_pos : 0 < d := by linarith [d_bounds.1]

lemma d_equation : 7 * d ^ 2 - 2 * d - 1 = 0 := by
  unfold d
  linear_combination (4 / 7) * radical

lemma cutoff_value : cutoff = (18 - 8 * Real.sqrt 2) / 7 := by
  unfold cutoff d
  field_simp
  nlinarith [radical]

/-- The polynomial comparison on the part of shape space next to the thin limit. -/
lemma small_side (b : ℝ) (lo : d < b) (hi : b ≤ 3 / 5) :
    (1 + b) ^ 4 < 16 * d ^ 2 * (b * (2 * d + 2 * b)) := by
  let u := b - d
  have hu : 0 < u := sub_pos.mpr lo
  have huv : u ≤ 3 / 50 := by unfold u; linarith [d_bounds.1]
  have hd := d_pos
  have hbound :
      u ^ 3 + (4 * d + 4) * u ^ 2 + (32 * d / 7 + 16 / 7) * u ≤
      (3 / 50 : ℝ) ^ 3 + (4 * (547 / 1000) + 4) * (3 / 50) ^ 2 +
        (32 * (547 / 1000) / 7 + 16 / 7) * (3 / 50) := by
    have := d_bounds.2.le
    gcongr
  have hpos :
      0 < 256 * d / 49 - 96 / 49 - (u ^ 3 + (4 * d + 4) * u ^ 2 + (32 * d / 7 + 16 / 7) * u) := by
    linarith [d_bounds.1]
  have h := mul_pos hu hpos
  have hb : b = d + u := by unfold u; ring
  rw [hb]
  linear_combination h -
    (9 * d ^ 2 + d * (92 * u / 7 + 2) + 26 * u ^ 2 / 7 + 100 * u / 49 + 1) * d_equation

/-- A secant plus a positive correction proves the large-side estimate. -/
lemma large_side (b : ℝ) (lo : 3 / 5 ≤ b) (hi : b ≤ 17 / 20) :
    21 * (1 + b) ^ 4 < 100 * (b * (1 + 2 * b + 7 / 25 * b ^ 2)) := by
  have hb : 0 < b := by linarith
  have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr lo))
    (show 0 ≤ (8400 * b ^ 2 + 34580 * b + 16257) / 400 by positivity)
  linarith

lemma comparison (a b : ℝ) (ha : 0 < a) (hb : d < b)
    (hgap : 2 * d - 1 ≤ b ^ 2 - a ^ 2) (hshort : a * (4 * d - 1) ≤ b)
    (hlong : b * (4 * d - 1) ≤ 1) :
    (1 + b) ^ 4 < 16 * d ^ 2 * (b * ((1 + b) ^ 2 - a ^ 2)) := by
  have hd := d_pos
  have hb0 : 0 < b := lt_trans hd hb
  by_cases h : b ≤ 3 / 5
  · apply lt_of_lt_of_le (small_side b hb h)
    have : 2 * d + 2 * b ≤ (1 + b) ^ 2 - a ^ 2 := by linarith
    gcongr
  · have hb' : b ≤ 17 / 20 := by nlinarith [d_bounds.1]
    have hratio : 1187 / 1000 * a ≤ b := by nlinarith [d_bounds.1]
    have ha2 : a ^ 2 ≤ 18 / 25 * b ^ 2 := by
      nlinarith [pow_le_pow_left₀ (by positivity) hratio 2, sq_nonneg a]
    have h1 : 1 + 2 * b + 7 / 25 * b ^ 2 ≤ (1 + b) ^ 2 - a ^ 2 := by linarith
    have h2 : 100 / 21 ≤ 16 * d ^ 2 := by nlinarith [d_bounds.1]
    calc
      (1 + b) ^ 4 < 100 / 21 * (b * (1 + 2 * b + 7 / 25 * b ^ 2)) := by
        linarith [large_side b (le_of_not_ge h) hb']
      _ ≤ _ := by gcongr

/-- A triangle with side lengths a,b,1, normalized apex (x,h), and
z = b * (2 cos (angle / 2)) / (1 + b) ^ 2. At least one score strictly beats the limit. -/
theorem strict_lower (a b x h z : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hx : x ≤ 1 / 2) (hh : 0 < h) (hA : a ^ 2 = x ^ 2 + h ^ 2)
    (hB : b ^ 2 = (1 - x) ^ 2 + h ^ 2) (hz : 0 ≤ z)
    (hz2 : z ^ 2 * (1 + b) ^ 4 = b * ((1 + b) ^ 2 - a ^ 2)) :
    cutoff < 2 / (3 - 2 * x) ∨ cutoff < 4 * b / (3 * b + 1) ∨
    cutoff < 4 * a / (3 * a + b) ∨ cutoff < 4 * z / (1 + 2 * z) := by
  have hd := d_pos
  have hb0 : 0 < b := lt_of_lt_of_le ha hab
  have hx' : 0 < 3 - 2 * x := by linarith
  unfold cutoff
  by_contra! hle
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hle
  rw [div_le_div_iff₀ hx' (by positivity)] at h₁
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at h₂ h₃ h₄
  have hbd : d < b := by
    have hu : 1 - x < b := by nlinarith [sq_pos_of_pos hh]
    linarith
  have hc := comparison a b ha hbd (by linarith) (by linarith) (by linarith)
  rw [← hz2] at hc
  have hz' : 4 * d * z ≤ 1 := by linarith
  have hm := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hz' 2)
    (show 0 ≤ (1 + b) ^ 4 by positivity)
  linarith

end
end VibeMath

-- From VibeMath/Upper.lean

/-!
# The five-line estimate for a thin triangle
The weights give a quadratic in the separator slope on each of three intervals.
Here r is the reciprocal of the left slope of the rescaled tent.
-/

namespace VibeMath
noncomputable section

def firstW (r p : ℝ) : ℝ :=
  (4 * p ^ 2 + 4 * p + 5 + r * (4 * p ^ 2 + 12 * p + 1) + 4 * r ^ 2 * p ^ 2) / 8

def middleW (r p : ℝ) : ℝ := firstW r p + (2 * p - 1) * (1 - r / 2)

def lastW (r p : ℝ) : ℝ := middleW r p + (p - 1) * (p - 1 / 2 + r / 2)

def thresholdW (r p : ℝ) : ℝ := (1 + r) * (p + 1 / 2) ^ 2 * (1 / 2 + d)

def leadCoeff (r : ℝ) : ℝ := (1 + r + r ^ 2) / 2 - (1 + r) * (1 / 2 + d)

def tailSlope (r : ℝ) : ℝ := 2 * (leadCoeff r + 1) + 1 + r - (1 + r) * (1 / 2 + d)

def tentRatio (r : ℝ) : Prop := r = 2 * Real.sqrt 2 - 2 ∨ r = (1 + Real.sqrt 2) / 2

lemma coefficient_bounds {r : ℝ} (hr : tentRatio r) :
    0 < r ∧ r ≤ 2 ∧ 0 ≤ leadCoeff r + 1 ∧ leadCoeff r ≤ 0 ∧ 0 ≤ tailSlope r ∧
    thresholdW r 0 ≤ firstW r 0 ∧ thresholdW r (1 / 2) ≤ firstW r (1 / 2) ∧
    thresholdW r 1 ≤ middleW r 1 := by
  rcases hr with rfl | rfl <;>
    unfold tailSlope leadCoeff thresholdW middleW firstW d <;>
    repeat' constructor
  all_goals nlinarith only [radical, radical_bounds.1, radical_bounds.2]

lemma shallow_bound (p : ℝ) (hp : p ≤ 1 / 4) : 2 / (3 - 2 * p) ≤ cutoff := by
  unfold cutoff
  have := d_pos
  rw [div_le_div_iff₀ (by linarith) (by positivity)]
  linarith [d_bounds.2]

/-- Interpolate the endpoint gaps and retain the nonnegative quadratic remainder. -/
theorem five_line_bound {r p : ℝ} (hr : tentRatio r) (hp : 1 / 4 ≤ p) :
    thresholdW r p ≤ if p ≤ 1 / 2 then firstW r p else
      if p ≤ 1 then middleW r p else lastW r p := by
  obtain ⟨_, _, ht, hc, hs, h₀, h₁, h₂⟩ := coefficient_bounds hr
  split
  · rename_i hlo
    have h := mul_nonneg_of_nonpos_of_nonpos hc
      (mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ p by linarith) (sub_nonpos.mpr hlo))
    have h0 := mul_le_mul_of_nonneg_left h₀ (show 0 ≤ 1 - 2 * p by linarith)
    have h1 := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2 * p by linarith)
    unfold leadCoeff firstW thresholdW at *
    linarith only [h, h0, h1]
  · rename_i hlo
    split
    · rename_i hhi
      have h := mul_nonneg_of_nonpos_of_nonpos hc
        (mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ p - 1 / 2 by linarith) (sub_nonpos.mpr hhi))
      have h1 := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2 - 2 * p by linarith)
      have h2 := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2 * p - 1 by linarith)
      unfold leadCoeff middleW firstW thresholdW at *
      linarith only [h, h1, h2]
    · rename_i hhi
      have h := mul_nonneg ht (sq_nonneg (p - 1))
      have h' := mul_nonneg hs (show 0 ≤ p - 1 by linarith)
      unfold tailSlope leadCoeff lastW middleW firstW thresholdW at *
      linarith only [h, h', h₂]

/-- Complete the square after integrating each affine bound on its assigned interval. -/
lemma integrated_bound (B W L area scale : ℝ) (hs : 0 < scale) (hw : 0 < W)
    (harea : area ≤ L * B - L ^ 2 * W)
    (hW : scale * B ^ 2 * (1 / 2 + d) ≤ W) :
    4 * scale * area ≤ cutoff := by
  have hd := d_pos
  unfold cutoff
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hw
  have h : 4 * area * W ≤ B ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right harea hw.le, sq_nonneg (2 * L * W - B)]
  linarith [mul_le_mul_of_nonneg_left h
    (show 0 ≤ scale * (1 + 2 * d) by positivity)]

/-- The abstract contradiction in the existential target, with geometry kept explicit
as two hypotheses. -/
theorem no_worst_of_bounds {T : Type*} {P : T → Type*} (coverage : {t : T} → P t → ℝ)
    (strict : ∀ t, ∃ q : P t, cutoff < coverage q)
    (thin : ∀ ε : ℝ, 0 < ε → ∃ t, ∀ q : P t, coverage q ≤ cutoff + ε) :
    ¬ ∃ (best : (t : T) → P t) (worst : T),
      (∀ (t : T) (q : P t), coverage q ≤ coverage (best t)) ∧
      (∀ t : T, coverage (best worst) ≤ coverage (best t)) := by
  rintro ⟨best, worst, hbest, hworst⟩
  obtain ⟨q, hq⟩ := strict worst
  obtain ⟨t, ht⟩ := thin ((coverage q - cutoff) / 2) (by linarith)
  linarith [hbest worst q, hworst t, ht (best t)]

end
end VibeMath

-- From VibeMath/Reflection.lean

/-!
# The reflected overlap of a triangle
At relative height v the interval of the triangle has length 1-v and doubled
midpoint 1-Xv. Integrating the overlap with its reflection gives Section 2.1.
-/

namespace VibeMath
noncomputable section
open Set MeasureTheory

def overlap (X c v : ℝ) : ℝ := max 0 (1 - v - |1 - c - X * v|)

lemma affine_integral (m c a b : ℝ) :
    (∫ v in a..b, m * v + c) = m * ((b ^ 2 - a ^ 2) / 2) + (b - a) * c := by
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    integral_id, intervalIntegral.integral_const, smul_eq_mul]

lemma reflected_identity {X c : ℝ} (hX : 0 < X) (h1 : X ≤ 1)
    (hlo : 1 - X ≤ c) (hhi : c ≤ 1) :
    2 / (2 + X) - 2 * (∫ v in (0 : ℝ)..1, overlap X c v) =
    (X * c + 2 * c - 2) ^ 2 / (X * (X + 1) * (X + 2)) := by
  let s := (1 - c) / X
  let t := (2 - c) / (1 + X)
  have hs : 0 ≤ s := div_nonneg (by linarith) hX.le
  have ht : t ≤ 1 := by
    unfold t
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hst : s ≤ t := by
    unfold s t
    rw [div_le_div_iff₀ hX (by positivity)]
    linarith
  have hi (a b : ℝ) : IntervalIntegrable (overlap X c) volume a b :=
    Continuous.intervalIntegrable (by unfold overlap; fun_prop) _ _
  have hleft : (∫ v in (0 : ℝ)..s, overlap X c v) = ∫ v in (0 : ℝ)..s, (X - 1) * v + c := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hs]
    intro v hv
    have hvs := (le_div_iff₀ hX).mp hv.2
    have hwidth := mul_le_mul_of_nonneg_left (hv.2.trans (hst.trans ht)) (sub_nonneg.mpr h1)
    unfold overlap
    rw [abs_of_nonneg (by linarith : 0 ≤ 1 - c - X * v), max_eq_right (by linarith)]
    ring
  have hmiddle : (∫ v in s..t, overlap X c v) = ∫ v in s..t, -(1 + X) * v + (2 - c) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hst]
    intro v hv
    have hvs := (div_le_iff₀ hX).mp hv.1
    have hvt := (le_div_iff₀ (by positivity : 0 < 1 + X)).mp hv.2
    unfold overlap
    rw [abs_of_nonpos (by linarith : 1 - c - X * v ≤ 0), max_eq_right (by linarith)]
    ring
  have hright : (∫ v in t..(1 : ℝ), overlap X c v) = 0 := by
    calc
      _ = ∫ _v in t..(1 : ℝ), (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le ht]
        intro v hv
        have hvt := (div_le_iff₀ (by positivity : 0 < 1 + X)).mp hv.1
        unfold overlap
        exact max_eq_left (by linarith [neg_le_abs (1 - c - X * v)])
      _ = 0 := by simp
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 t) (hi t 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 s) (hi s t),
    hleft, hmiddle, hright, affine_integral, affine_integral]
  unfold s t
  field_simp
  ring

theorem reflection_bound {X : ℝ} (hX : 0 < X) (h1 : X ≤ 1) (c : ℝ) :
    2 * (∫ v in (0 : ℝ)..1, overlap X c v) ≤ 2 / (2 + X) := by
  let k := min 1 (max (1 - X) c)
  have hlo : 1 - X ≤ k := le_min (by linarith) (le_max_left _ _)
  have hhi : k ≤ 1 := min_le_left _ _
  have hclamp : (∫ v in (0 : ℝ)..1, overlap X c v) ≤ ∫ v in (0 : ℝ)..1, overlap X k v := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      (Continuous.intervalIntegrable (by unfold overlap; fun_prop) _ _)
      (Continuous.intervalIntegrable (by unfold overlap; fun_prop) _ _)
    intro v hv
    have hv0 := mul_nonneg hX.le hv.1
    have hv1 := mul_le_mul_of_nonneg_left hv.2 hX.le
    apply max_le_max le_rfl
    apply sub_le_sub_left
    have hpos := le_abs_self (1 - c - X * v)
    have hneg := neg_le_abs (1 - c - X * v)
    apply abs_le.mpr
    unfold k
    constructor <;> simp only [min_def, max_def] <;> split_ifs <;> linarith
  have hs := reflected_identity hX h1 hlo hhi
  have hn : 0 ≤ (X * k + 2 * k - 2) ^ 2 / (X * (X + 1) * (X + 2)) := by positivity
  linarith

end
end VibeMath

-- From VibeMath/Fibers.lean

/-!
# Integrated thin-triangle bound
Every integrable fiber profile satisfying the five affine bounds in Section 4.2
has normalized coverage at most the proposed cutoff.
-/

namespace VibeMath
noncomputable section
open MeasureTheory Set

/-- Upper bound on a fiber length, with an assigned interval width. -/
structure Strip (f : ℝ → ℝ) (x y : ℝ) where
  m : ℝ
  c : ℝ
  w : ℝ
  nonneg : 0 ≤ w
  dominates : ∀ t ∈ Icc x y, f t ≤ m * t + c

variable {f : ℝ → ℝ} {x y : ℝ}

def Strip.cost (s : Strip f x y) (a : ℝ) : ℝ :=
  s.w * (s.m * (a + s.w / 2) + s.c)

lemma Strip.estimate (s : Strip f x y) (hf : ∀ a b, IntervalIntegrable f volume a b)
    {a : ℝ} (hx : x ≤ a) (hy : a + s.w ≤ y) :
    (∫ t in a..a + s.w, f t) ≤ s.cost a := by
  have hab := le_add_of_nonneg_right (a := a) s.nonneg
  calc
    _ ≤ ∫ t in a..a + s.w, s.m * t + s.c :=
      intervalIntegral.integral_mono_on hab (hf _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht =>
          s.dominates t ⟨hx.trans ht.1, ht.2.trans hy⟩
    _ = _ := by
      rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const,
        smul_eq_mul]
      unfold Strip.cost
      ring

def totalCost (a b c d e : Strip f x y) : ℝ :=
  a.cost x + b.cost (x + a.w) + c.cost (x + a.w + b.w) +
  d.cost (x + a.w + b.w + c.w) + e.cost (x + a.w + b.w + c.w + d.w)

lemma sum_estimates (a b c d e : Strip f x y) (hf : ∀ u v, IntervalIntegrable f volume u v)
    (he : x + a.w + b.w + c.w + d.w + e.w = y) :
    (∫ t in x..y, f t) ≤ totalCost a b c d e := by
  have ha := a.nonneg
  have hb := b.nonneg
  have hc := c.nonneg
  have hd := d.nonneg
  have he' := e.nonneg
  have h1 := a.estimate hf le_rfl (by linarith)
  have h2 := b.estimate hf (a := x + a.w) (by linarith) (by linarith)
  have h3 := c.estimate hf (a := x + a.w + b.w) (by linarith) (by linarith)
  have h4 := d.estimate hf (a := x + a.w + b.w + c.w) (by linarith) (by linarith)
  have h5 := e.estimate hf (a := x + a.w + b.w + c.w + d.w) (by linarith) he.le
  have h := add_le_add (add_le_add (add_le_add (add_le_add h1 h2) h3) h4) h5
  simp only [intervalIntegral.integral_add_adjacent_intervals (hf _ _) (hf _ _), he] at h
  exact h

/-- The five inequalities in the fiber table apply for any signed horizontal shift. -/
structure Roof (f : ℝ → ℝ) (x y r p a b : ℝ) : Prop where
  left : ∀ t ∈ Icc x y, f t ≤ (1 / r + p) * t + -b
  base : ∀ t ∈ Icc x y, f t ≤ 1 / r * t + -(a / r)
  right : ∀ t ∈ Icc x y, f t ≤ (p - 1) * t + (1 - b)
  line : ∀ t ∈ Icc x y, f t ≤ -p * t + (b + p * a)
  endSide : ∀ t ∈ Icc x y, f t ≤ -1 * t + 1

set_option maxHeartbeats 1600000 in
-- The four orders each expand five affine integrals and clear their denominators.
theorem fiber_bound {r p a b : ℝ} (hr : tentRatio r) (hp : 0 ≤ p) (hxy : x ≤ y)
    (hf : ∀ u v, IntervalIntegrable f volume u v) (H : Roof f x y r p a b) :
    4 * (1 + r) * (∫ t in x..y, f t) ≤ cutoff := by
  have hr0 := (coefficient_bounds hr).1
  have hr2 := (coefficient_bounds hr).2.1
  have hr1 : 1 / 2 < r := by
    rcases hr with rfl | rfl <;> linarith [radical_bounds.1]
  have hd := d_pos
  by_cases hsmall : p ≤ 1 / 4
  · let z := (1 - p) * r / (1 + r)
    let B := (1 - p) / (1 + r) + p
    let W := (1 + r) * B ^ 2 * ((3 - 2 * p) / 2)
    let L := (y - x) / (2 + p * r)
    have hl : 0 ≤ L := div_nonneg (sub_nonneg.mpr hxy) (by positivity)
    have h1 : 0 ≤ 1 - p := by linarith
    have hz : 0 ≤ z := by unfold z; positivity
    have hz1 : 0 ≤ 1 - z := by
      unfold z
      rw [sub_nonneg, div_le_iff₀ (by positivity)]
      nlinarith
    have hB : 0 < B := by
      have : 0 < 1 - p := by linarith
      unfold B
      positivity
    have hW : 0 < W := by
      have : 0 < 3 - 2 * p := by linarith
      unfold W
      positivity
    let u : Strip f x y := ⟨_, _, L * z, by positivity, H.left⟩
    let v : Strip f x y := ⟨_, _, L * (p * r), by positivity, H.base⟩
    let w : Strip f x y := ⟨_, _, L * (1 - z), by positivity, H.right⟩
    let j : Strip f x y := ⟨_, _, L, hl, H.line⟩
    let k : Strip f x y := ⟨_, _, 0, le_rfl, H.endSide⟩
    apply integrated_bound B W L _ _ (by positivity) hW
    · apply le_trans (sum_estimates u v j w k hf ?_) (le_of_eq ?_)
      · dsimp [u, v, j, w, k, L]
        field_simp
        ring
      · dsimp [totalCost, Strip.cost, u, v, j, w, k, W, B, z]
        field_simp
        ring
    · exact mul_le_mul_of_nonneg_left (by linarith [d_bounds.2]) (by positivity)
  · have hp' : 1 / 4 ≤ p := le_of_not_ge hsmall
    let z := r / 2
    let e := p + (r - 1) / 2
    let B := p + 1 / 2
    let L := (y - x) / (2 + p * r + e)
    have he : 0 ≤ e := by unfold e; linarith
    have hl : 0 ≤ L := div_nonneg (sub_nonneg.mpr hxy) (by positivity)
    have hz : 0 ≤ z := by unfold z; positivity
    have hz1 : 0 ≤ 1 - z := by unfold z; linarith
    let u : Strip f x y := ⟨_, _, L * z, by positivity, H.left⟩
    let v : Strip f x y := ⟨_, _, L * (p * r), by positivity, H.base⟩
    let w : Strip f x y := ⟨_, _, L * (1 - z), by positivity, H.right⟩
    let j : Strip f x y := ⟨_, _, L, hl, H.line⟩
    let k : Strip f x y := ⟨_, _, L * e, by positivity, H.endSide⟩
    have gap := five_line_bound hr hp'
    have hpos : 0 < thresholdW r p := by unfold thresholdW; positivity
    split at gap
    · apply integrated_bound B _ L _ _ (by positivity) (lt_of_lt_of_le hpos gap) _ gap
      apply le_trans (sum_estimates u v j w k hf ?_) (le_of_eq ?_)
      · dsimp [u, v, j, w, k, L]
        field_simp
        ring
      · dsimp [totalCost, Strip.cost, u, v, j, w, k, firstW, B, z, e]
        field_simp
        ring
    · split at gap
      · apply integrated_bound B _ L _ _ (by positivity) (lt_of_lt_of_le hpos gap) _ gap
        apply le_trans (sum_estimates u v w j k hf ?_) (le_of_eq ?_)
        · dsimp [u, v, j, w, k, L]
          field_simp
          ring
        · dsimp [totalCost, Strip.cost, u, v, j, w, k, middleW, firstW, B, z, e]
          field_simp
          ring
      · apply integrated_bound B _ L _ _ (by positivity) (lt_of_lt_of_le hpos gap) _ gap
        apply le_trans (sum_estimates u v w k j hf ?_) (le_of_eq ?_)
        · dsimp [u, v, j, w, k, L]
          field_simp
          ring
        · dsimp [totalCost, Strip.cost, u, v, j, w, k, lastW, middleW, firstW, B, z, e]
          field_simp
          ring

end
end VibeMath

-- From VibeMath/Packing.lean

/-!
Area and separation for the exact MathOverflow packing definition.
-/

namespace VibeMath
noncomputable section
open MeasureTheory Set OMA.S_mo_352563

variable {T : Triangle}

lemma motion_area (g : Plane ≃ᵢ Plane) (s : Set Plane) :
    volume.real (g '' s) = volume.real s := by
  unfold Measure.real
  rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume 2,
    g.isometry.euclideanHausdorffMeasure_image]

lemma mate_convex (p : Packing T) : Convex ℝ (p.motion '' p.piece) :=
  p.convex_piece.affine_image p.motion.toRealAffineIsometryEquiv.toAffineIsometry.toAffineMap

lemma mate_interior (p : Packing T) : (interior (p.motion '' p.piece)).Nonempty := by
  change (interior (p.motion.toHomeomorph '' p.piece)).Nonempty
  rw [← p.motion.toHomeomorph.image_interior p.piece]
  exact p.hasInterior.image _

lemma packing_ae_disjoint (p : Packing T) :
    AEDisjoint volume p.piece (p.motion '' p.piece) :=
  p.separate.aedisjoint.congr
    (interior_ae_eq_of_null_frontier (p.convex_piece.addHaar_frontier volume)).symm
    (interior_ae_eq_of_null_frontier ((mate_convex p).addHaar_frontier volume)).symm

/-- The common boundary costs no area, even if it contains a segment. -/
theorem coverage_eq (p : Packing T) :
    coverage p = 2 * volume.real p.piece / volume.real T.closedInterior := by
  change volume.real (p.piece ∪ p.motion '' p.piece) / _ = _
  rw [measureReal_union₀ ((mate_convex p).nullMeasurableSet volume) (packing_ae_disjoint p)
    p.compact_piece.measure_lt_top.ne
    (p.compact_piece.image p.motion.continuous).measure_lt_top.ne,
    motion_area, two_mul]
  rfl

/-- Separation for the two full closed pieces, including their boundary points. -/
theorem packing_separator (p : Packing T) :
    ∃ (f : StrongDual ℝ Plane) (b : ℝ), f ≠ 0 ∧
      (∀ x ∈ p.piece, f x ≤ b) ∧ ∀ x ∈ p.piece, b ≤ f (p.motion x) := by
  have hc := mate_convex p
  have hn := mate_interior p
  obtain ⟨f, b, hf, h₁, h₂⟩ := geometric_hahn_banach_of_nonempty_interior
    p.convex_piece hc.interior p.separate p.hasInterior hn
  refine ⟨f, b, hf, h₁, fun x hx ↦ ?_⟩
  have h : closure (interior (p.motion '' p.piece)) ⊆ {y | b ≤ f y} :=
    closure_minimal h₂ (isClosed_le continuous_const f.continuous)
  rw [hc.closure_interior_eq_closure_of_nonempty_interior hn] at h
  exact h (subset_closure (mem_image_of_mem p.motion hx))

end
end VibeMath

-- From VibeMath/Sections.lean

/-!
Fubini's theorem for compact pieces in product coordinates.
-/

namespace VibeMath
noncomputable section
open MeasureTheory Set OMA.S_mo_352563

abbrev XY := ℝ × ℝ

def sectionAt (s : Set XY) (x : ℝ) := {y : ℝ | (x, y) ∈ s}

def lengthAt (s : Set XY) (x : ℝ) := volume.real (sectionAt s x)

variable {s : Set XY}

lemma compact_section (hs : IsCompact s) (x : ℝ) : IsCompact (sectionAt s x) := by
  apply (hs.image continuous_snd).of_isClosed_subset
  · exact hs.isClosed.preimage (continuous_const.prodMk continuous_id)
  · exact fun y hy ↦ ⟨(x, y), hy, rfl⟩

lemma section_integral (hs : IsCompact s) :
    Integrable (lengthAt s) ∧ volume.real s = ∫ x, lengthAt s x := by
  have hi : Integrable (s.indicator (1 : XY → ℝ)) (volume.prod volume) := by
    apply (integrable_indicator_iff hs.measurableSet).mpr
    exact integrableOn_const (μ := volume) hs.measure_lt_top.ne
  have he : lengthAt s = fun x ↦ ∫ y : ℝ, s.indicator (1 : XY → ℝ) (x, y) := by
    funext x
    unfold lengthAt
    rw [← integral_indicator_one (compact_section hs x).measurableSet]
    apply integral_congr_ae
    filter_upwards with y
    by_cases h : (x, y) ∈ s <;> simp [sectionAt, h]
  rw [he]
  refine ⟨hi.integral_prod_left, ?_⟩
  rw [← integral_prod _ hi, integral_indicator_one hs.measurableSet]
  rfl

lemma section_interval {a b : ℝ} (hs : IsCompact s) (hab : a ≤ b)
    (h : ∀ u ∈ s, u.1 ∈ Icc a b) :
    volume.real s = ∫ x in a..b, lengthAt s x := by
  rw [(section_integral hs).2, intervalIntegral.integral_of_le hab,
    setIntegral_congr_set Ioc_ae_eq_Icc]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have he : sectionAt s x = ∅ := eq_empty_of_forall_notMem fun y hy ↦ hx (h (x, y) hy)
  simp [lengthAt, he]

lemma section_projection (hs : IsCompact s) (hc : Convex ℝ s) (hne : s.Nonempty) :
    ∃ a b : ℝ, a ≤ b ∧ Prod.fst '' s = Icc a b := by
  have hi := hs.image continuous_fst
  have hn := hne.image (@Prod.fst ℝ ℝ)
  obtain ⟨a, ha⟩ := hi.exists_isLeast hn
  obtain ⟨b, hb⟩ := hi.exists_isGreatest hn
  refine ⟨a, b, ha.2 hb.1, Subset.antisymm (fun x hx ↦ ⟨ha.2 hx, hb.2 hx⟩) ?_⟩
  exact (hc.isPreconnected.image _ continuous_fst.continuousOn).Icc_subset ha.1 hb.1

lemma length_le_of_diff (hs : IsCompact s) {x c : ℝ} (hx : x ∈ Prod.fst '' s)
    (hd : ∀ y ∈ sectionAt s x, ∀ z ∈ sectionAt s x, y - z ≤ c) : lengthAt s x ≤ c := by
  obtain ⟨⟨x, t⟩, ht, rfl⟩ := hx
  obtain ⟨u, hu⟩ := (compact_section hs x).exists_isLeast ⟨t, ht⟩
  have hc : 0 ≤ c := by simpa using hd u hu.1 u hu.1
  have sub : sectionAt s x ⊆ Icc u (u + c) := fun y hy ↦
    ⟨hu.2 hy, by linarith [hd y hy u hu.1]⟩
  apply (measureReal_mono sub isCompact_Icc.measure_lt_top.ne).trans_eq
  rw [Real.volume_real_Icc_of_le (by linarith)]
  ring

/-- Tent with left slope 1/r and right slope -1. -/
def inTent (r x y : ℝ) : Prop := 0 ≤ y ∧ y ≤ 1 / r * x ∧ y ≤ 1 - x

/-- The vertical coordinates of the lower piece may depend on x and reverse
orientation. Only preservation of distances along the fibers is used. -/
theorem translated_sections_bound {r p a b D : ℝ} (hr : tentRatio r) (hp : 0 ≤ p) (hD : 0 < D)
    (hs : IsCompact s) (hc : Convex ℝ s) (hne : s.Nonempty)
    (v : ℝ → ℝ → ℝ)
    (hv : ∀ x y z, |v x y - v x z| = |y - z|)
    (h : ∀ x y, (x, y) ∈ s → inTent r x (D * y) ∧ b - p * x ≤ D * y ∧
      inTent r (x - a) (D * v x y) ∧ D * v x y ≤ b - p * (x - a)) :
    4 * (1 + r) * (D * volume.real s) ≤ cutoff := by
  obtain ⟨l, u, hlu, he⟩ := section_projection hs hc hne
  rw [section_interval hs hlu (fun a ha ↦ he ▸ mem_image_of_mem Prod.fst ha)]
  rw [← intervalIntegral.integral_const_mul]
  apply fiber_bound (a := a) (b := b) hr hp hlu
    (fun _ _ ↦ ((section_integral hs).1.const_mul D).intervalIntegrable)
  have bound (x : ℝ) (hx : x ∈ Icc l u) {c : ℝ}
      (H : ∀ y z : ℝ, (x, y) ∈ s → (x, z) ∈ s → D * y - D * z ≤ c) : D * lengthAt s x ≤ c := by
    rw [mul_comm, ← le_div_iff₀ hD]
    apply length_le_of_diff hs (he.symm ▸ hx)
    intro y hy z hz
    rw [le_div_iff₀ hD]
    linarith [H y z hy hz]
  have other (x : ℝ) (hx : x ∈ Icc l u) {c : ℝ}
      (H : ∀ y z : ℝ, (x, y) ∈ s → (x, z) ∈ s → D * v x y - D * v x z ≤ c) :
      D * lengthAt s x ≤ c := by
    apply bound x hx
    intro y z hy hz
    rw [← mul_sub]
    apply (mul_le_mul_of_nonneg_left (le_abs_self _) hD.le).trans
    rw [← hv, ← abs_of_pos hD, ← abs_mul, mul_sub]
    exact abs_le.mpr ⟨by linarith [H z y hz hy], H y z hy hz⟩
  constructor
  · intro x hx
    apply bound x hx
    intro y z hy hz
    linarith [(h x y hy).1.2.1, (h x z hz).2.1]
  · intro x hx
    apply other x hx
    intro y z hy hz
    have heq : a / r = 1 / r * a := by ring
    linarith [(h x y hy).2.2.1.2.1, (h x z hz).2.2.1.1]
  · intro x hx
    apply bound x hx
    intro y z hy hz
    linarith [(h x y hy).1.2.2, (h x z hz).2.1]
  · intro x hx
    apply other x hx
    intro y z hy hz
    linarith [(h x y hy).2.2.2, (h x z hz).2.2.1.1]
  · intro x hx
    apply bound x hx
    intro y z hy hz
    linarith [(h x y hy).1.2.2, (h x z hz).1.1]

end
end VibeMath

-- From VibeMath/Tent.lean

/-!
Horizontal sections of the triangle and its reflected intersection.
-/

namespace VibeMath
noncomputable section
open MeasureTheory Set OMA.S_mo_352563

/-- An affine triangle of unit base and unit height. -/
def tent (t : ℝ) : Set XY :=
  {z | z.2 ∈ Icc (0 : ℝ) 1 ∧ t * z.2 ≤ z.1 ∧ z.1 ≤ 1 - (1 - t) * z.2}

def mirror (c : ℝ) (z : XY) : XY := (c - z.1, z.2)

def cap (t c : ℝ) := tent t ∩ mirror c ⁻¹' tent t

variable {t c : ℝ} {s : Set XY}

lemma compact_tent (ht : t ∈ Icc (0 : ℝ) 1) : IsCompact (tent t) := by
  apply (isCompact_Icc (a := (0 : XY)) (b := (1, 1))).of_isClosed_subset
  · exact (isClosed_Icc.preimage continuous_snd).inter
      ((isClosed_le (by fun_prop) continuous_fst).inter (isClosed_le continuous_fst (by fun_prop)))
  · rintro ⟨x, y⟩ ⟨⟨hy, hy'⟩, hl, hr⟩
    exact ⟨⟨(mul_nonneg ht.1 hy).trans hl, hy⟩, ⟨hr.trans
      (sub_le_self _ (mul_nonneg (sub_nonneg.mpr ht.2) hy)), hy'⟩⟩

lemma compact_cap (ht : t ∈ Icc (0 : ℝ) 1) (c : ℝ) : IsCompact (cap t c) :=
  (compact_tent ht).inter_right ((compact_tent ht).isClosed.preimage
    (show Continuous (mirror c) by unfold mirror; fun_prop))

lemma area_swap (hs : IsCompact s) : volume.real (Prod.swap ⁻¹' s) = volume.real s := by
  have h : MeasurePreserving (@Prod.swap ℝ ℝ) volume volume := Measure.measurePreserving_swap
  exact congrArg ENNReal.toReal (h.measure_preimage hs.measurableSet.nullMeasurableSet)

lemma horizontal_area {a b : ℝ} (hs : IsCompact s) (hab : a ≤ b)
    (h : ∀ u ∈ s, u.2 ∈ Icc a b) :
    volume.real s = ∫ y in a..b, lengthAt (Prod.swap ⁻¹' s) y := by
  rw [← area_swap hs]
  apply section_interval _ hab (fun u hu ↦ h u.swap hu)
  exact (Homeomorph.prodComm ℝ ℝ).isCompact_preimage.mpr hs

lemma area_tent (ht : t ∈ Icc (0 : ℝ) 1) : volume.real (tent t) = 1 / 2 := by
  rw [horizontal_area (compact_tent ht) zero_le_one (fun _ h ↦ h.1)]
  calc
    _ = ∫ y in (0 : ℝ)..1, -1 * y + 1 := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le zero_le_one]
      intro y hy
      have hi : sectionAt (Prod.swap ⁻¹' tent t) y = Icc (t * y) (1 - (1 - t) * y) := by
        ext x
        simp [sectionAt, tent, hy.1, hy.2]
      rw [lengthAt, hi, Real.volume_real_Icc_of_le (by linarith [hy.2])]
      ring
    _ = _ := by rw [affine_integral]; norm_num

lemma horizontal_cap {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    lengthAt (Prod.swap ⁻¹' cap t c) y = overlap (1 - 2 * t) c y := by
  let l := t * y
  let u := 1 - (1 - t) * y
  have hi : sectionAt (Prod.swap ⁻¹' cap t c) y = Icc (max l (c - u)) (min u (c - l)) := by
    ext x
    change (y ∈ Icc (0 : ℝ) 1 ∧ l ≤ x ∧ x ≤ u) ∧
      (y ∈ Icc (0 : ℝ) 1 ∧ l ≤ c - x ∧ c - x ≤ u) ↔ _
    simp only [mem_Icc, max_le_iff, le_min_iff, hy.1, hy.2, true_and]
    constructor <;> rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩ <;> constructor <;> constructor <;> linarith
  rw [lengthAt, hi, Real.volume_real_Icc, max_comm]
  unfold overlap
  congr 1
  dsimp [l, u]
  rw [abs_eq_max_neg]
  simp only [min_def, max_def]
  split_ifs <;> linarith

theorem area_cap (ht : t ∈ Icc (0 : ℝ) 1) (c : ℝ) :
    volume.real (cap t c) = ∫ y in (0 : ℝ)..1, overlap (1 - 2 * t) c y := by
  rw [horizontal_area (compact_cap ht c) zero_le_one (fun _ h ↦ h.1.1)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  exact fun _ hy ↦ horizontal_cap hy

lemma vertical_tent (ht : 0 < t) (ht' : t < 1) (x : ℝ) :
    sectionAt (tent t) x = Icc 0 (min 1 (min (x / t) ((1 - x) / (1 - t)))) := by
  ext y
  change (y ∈ Icc (0 : ℝ) 1 ∧ t * y ≤ x ∧ x ≤ 1 - (1 - t) * y) ↔ _
  simp only [mem_Icc, le_min_iff, le_div_iff₀ ht, le_div_iff₀ (sub_pos.mpr ht')]
  constructor <;> intro h <;> rcases h with ⟨_, _, _⟩ <;> grind

/-- A symmetric length profile fits below both roofs point by point. -/
theorem symmetric_area_le_cap (ht : 0 < t) (ht' : t < 1) (hs : IsCompact s)
    (sub : s ⊆ tent t) (sym : ∀ x, lengthAt s x = lengthAt s (c - x)) :
    volume.real s ≤ volume.real (cap t c) := by
  have hT := compact_tent (t := t) ⟨ht.le, ht'.le⟩
  have hC := compact_cap (t := t) ⟨ht.le, ht'.le⟩ c
  rw [(section_integral hs).2, (section_integral hC).2]
  apply integral_mono (section_integral hs).1 (section_integral hC).1
  intro x
  have hle (w : ℝ) : lengthAt s w ≤ lengthAt (tent t) w :=
    measureReal_mono (show sectionAt s w ⊆ sectionAt (tent t) w from fun _ hy ↦ sub hy)
      (compact_section hT w).measure_lt_top.ne
  have hi : sectionAt (cap t c) x = sectionAt (tent t) x ∩ sectionAt (tent t) (c - x) := rfl
  have htotal : sectionAt (tent t) x ⊆ sectionAt (tent t) (c - x) ∨
      sectionAt (tent t) (c - x) ⊆ sectionAt (tent t) x := by
    rw [vertical_tent ht ht', vertical_tent ht ht']
    exact (le_total _ _).imp (Icc_subset_Icc le_rfl) (Icc_subset_Icc le_rfl)
  rcases htotal with h | h
  · unfold lengthAt
    rw [hi, inter_eq_left.mpr h]
    exact hle x
  · rw [sym x]
    unfold lengthAt
    rw [hi, inter_eq_right.mpr h]
    exact hle (c - x)

lemma reflected_area_le (hs : IsCompact s) (sub : s ⊆ tent (1 - d))
    (sym : ∀ x, lengthAt s x = lengthAt s (c - x)) : 2 * volume.real s ≤ cutoff := by
  have ht : 0 < 1 - d := by linarith [d_bounds.2]
  have ht' : 1 - d < 1 := by linarith [d_pos]
  have hb := symmetric_area_le_cap ht ht' hs sub sym
  rw [area_cap ⟨ht.le, ht'.le⟩] at hb
  have h := reflection_bound (X := 1 - 2 * (1 - d)) (by linarith [d_bounds.1])
    (by linarith [d_bounds.2]) c
  unfold cutoff
  rw [show 1 + 2 * d = 2 + (1 - 2 * (1 - d)) by ring]
  linarith

lemma area_cap_swap (ht : t ∈ Icc (0 : ℝ) 1) (c : ℝ) :
    volume.real (cap t c) = volume.real (cap (1 - t) (2 - c)) := by
  have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [area_cap ht, area_cap ht']
  apply intervalIntegral.integral_congr
  intro y _
  unfold overlap
  rw [show 1 - (2 - c) - (1 - 2 * (1 - t)) * y = -(1 - c - (1 - 2 * t) * y) by ring, abs_neg]

lemma symmetric_bound (ht : t = 1 - d ∨ t = d) (hs : IsCompact s) (sub : s ⊆ tent t)
    (sym : ∀ x, lengthAt s x = lengthAt s (c - x)) : 2 * volume.real s ≤ cutoff := by
  rcases ht with rfl | rfl
  · exact reflected_area_le hs sub sym
  have ht : d < 1 := by linarith [d_bounds.2]
  have hb := symmetric_area_le_cap d_pos ht hs sub sym
  rw [area_cap_swap ⟨d_pos.le, ht.le⟩,
    area_cap ⟨by linarith, by linarith [d_pos]⟩] at hb
  have h := reflection_bound (X := 1 - 2 * (1 - d)) (by linarith [d_bounds.1])
    (by linarith [d_bounds.2]) (2 - c)
  unfold cutoff
  rw [show 1 + 2 * d = 2 + (1 - 2 * (1 - d)) by ring]
  linarith

lemma section_transport (v : ℝ → ℝ → ℝ)
    (hv : ∀ x y z, |v x y - v x z| = |y - z|) (x : ℝ) :
    lengthAt ((fun z : XY ↦ (c - z.1, v z.1 z.2)) '' s) x = lengthAt s (c - x) := by
  have he : sectionAt ((fun z : XY ↦ (c - z.1, v z.1 z.2)) '' s) x =
      v (c - x) '' sectionAt s (c - x) := by
    ext y
    constructor
    · rintro ⟨⟨u, w⟩, hw, eq⟩
      change (c - u, v u w) = (x, y) at eq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      rw [sub_sub_cancel]
      exact ⟨w, hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨(c - x, w), hw, by simp⟩
  have hi : Isometry (v (c - x)) := Isometry.of_dist_eq fun y z ↦ by
    rw [Real.dist_eq, Real.dist_eq, hv]
  unfold lengthAt Measure.real
  rw [he, ← InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := ℝ),
    hi.euclideanHausdorffMeasure_image]

/-- Horizontal reversal allows an arbitrary vertical displacement on each line. -/
theorem reversed_sections_bound (ht : t = 1 - d ∨ t = d) (hs : IsCompact s)
    (v : ℝ → ℝ → ℝ) (hv : ∀ x y z, |v x y - v x z| = |y - z|)
    (hc : Continuous fun z : XY ↦ v z.1 z.2)
    (sub : s ⊆ tent t) (img : (fun z : XY ↦ (c - z.1, v z.1 z.2)) '' s ⊆ tent t)
    (sep : Disjoint s ((fun z : XY ↦ (c - z.1, v z.1 z.2)) '' s)) :
    4 * volume.real s ≤ cutoff := by
  let u := (fun z : XY ↦ (c - z.1, v z.1 z.2)) '' s
  have hu : IsCompact u := hs.image ((continuous_const.sub continuous_fst).prodMk hc)
  have he (x : ℝ) : lengthAt u x = lengthAt s (c - x) := section_transport v hv x
  have hm : volume.real u = volume.real s := by
    rw [(section_integral hu).2, (section_integral hs).2]
    simp_rw [he]
    exact integral_sub_left_eq_self _ _ _
  have hadd (x : ℝ) : lengthAt (s ∪ u) x = lengthAt s x + lengthAt s (c - x) := by
    rw [← he]
    have hd : Disjoint (sectionAt s x) (sectionAt u x) :=
      disjoint_left.mpr fun _ hy hz ↦ disjoint_left.mp sep (show (_, _) ∈ s from hy) hz
    exact measureReal_union hd
      (compact_section hu x).measurableSet (compact_section hs x).measure_lt_top.ne
      (compact_section hu x).measure_lt_top.ne
  have hb := symmetric_bound (c := c) ht (hs.union hu) (union_subset sub img)
    (fun x ↦ by rw [hadd, hadd, sub_sub_cancel, add_comm])
  rw [measureReal_union sep hu.measurableSet hs.measure_lt_top.ne hu.measure_lt_top.ne, hm] at hb
  linarith

lemma tent_parameters (ht : t = 1 - d ∨ t = d) :
    0 < t ∧ t < 1 ∧ tentRatio (t / (1 - t)) := by
  have hd := d_bounds
  rcases ht with rfl | rfl
  · refine ⟨by linarith, by linarith, Or.inl ?_⟩
    rw [div_eq_iff (by linarith : 1 - (1 - d) ≠ 0)]
    unfold d
    nlinarith [radical]
  · refine ⟨d_pos, by linarith, Or.inr ?_⟩
    rw [div_eq_iff (by linarith : 1 - d ≠ 0)]
    unfold d
    nlinarith [radical]

lemma tent_scale (ht : 0 < t) (ht' : t < 1) {x y : ℝ} (h : (x, y) ∈ tent t) :
    inTent (t / (1 - t)) x ((1 - t) * y) := by
  obtain ⟨hy, hl, hr⟩ := h
  change t * y ≤ x at hl
  change x ≤ 1 - (1 - t) * y at hr
  refine ⟨mul_nonneg (sub_nonneg.mpr ht'.le) hy.1, ?_, by linarith⟩
  have h1 := sub_pos.mpr ht'
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hl h1.le]

/-- Both signs of horizontal motion, with any vertical shear or reversal.
The sets in the proof are strictly separated to allow a small perturbation. -/
theorem triangular_bound {e u α β b : ℝ} (ht : t = 1 - d ∨ t = d)
    (hs : IsCompact s) (hconv : Convex ℝ s) (hne : s.Nonempty)
    (he : e = 1 ∨ e = -1) (v : ℝ → ℝ → ℝ)
    (hv : ∀ x y z, |v x y - v x z| = |y - z|)
    (hc : Continuous fun z : XY ↦ v z.1 z.2)
    (ha : 0 ≤ α) (hb : 0 < β)
    (fit : ∀ x y, (x, y) ∈ s → (x, y) ∈ tent t ∧ (e * x + u, v x y) ∈ tent t ∧
      b ≤ α*x+β*y ∧ α*(e * x + u)+β*v x y < b) :
    4 * volume.real s ≤ cutoff := by
  rcases he with rfl | rfl
  · obtain ⟨ht₀, ht₁, hr⟩ := tent_parameters ht
    have hD := sub_pos.mpr ht₁
    have hscale : 1 + t / (1 - t) = 1 / (1 - t) := by field_simp; ring
    have hh := translated_sections_bound (a := -u) (b := (1 - t) * b/β)
      (p := (1 - t)*α/β) hr (by positivity) hD hs hconv hne v hv
    rw [hscale, show 4 * (1 / (1 - t)) * ((1 - t) * volume.real s) = 4 * volume.real s by
      field_simp] at hh
    apply hh
    intro x y hy
    obtain ⟨h1, h2, h3, h4⟩ := fit x y hy
    simp only [one_mul] at h2 h4
    rw [sub_neg_eq_add]
    refine ⟨tent_scale ht₀ ht₁ h1, ?_, tent_scale ht₀ ht₁ h2, ?_⟩
    · field_simp
      linarith [mul_le_mul_of_nonneg_left h3 hD.le]
    · field_simp
      linarith [mul_le_mul_of_nonneg_left h4.le hD.le]
  · simp only [neg_one_mul, neg_add_eq_sub] at fit
    apply reversed_sections_bound (c := u) ht hs v hv hc
    · exact fun ⟨x, y⟩ h ↦ (fit x y h).1
    · rintro _ ⟨⟨x, y⟩, h, rfl⟩
      exact (fit x y h).2.1
    · apply disjoint_left.mpr
      rintro _ h₁ ⟨⟨x, y⟩, h₂, rfl⟩
      exact (fit x y h₂).2.2.2.not_ge (fit _ _ h₁).2.2.1

end
end VibeMath

-- From VibeMath/Frame.lean

/-!
Euclidean frames and the change of variables from product coordinates.
-/

namespace VibeMath
noncomputable section
open MeasureTheory Set OMA.S_mo_352563

def vec (x y : ℝ) : Plane := !₂[x, y]

lemma vec_ext {v w : Plane} (hx : v 0 = w 0) (hy : v 1 = w 1) : v = w := by
  ext i
  fin_cases i
  · exact hx
  · exact hy

lemma vec_eta (v : Plane) : vec (v 0) (v 1) = v := vec_ext rfl rfl

lemma plane_dist_sq (p q : Plane) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rfl

def frame (o X Y : Plane) (z : XY) := z.1 • X + z.2 • Y + o

lemma frame_continuous (o X Y : Plane) : Continuous (frame o X Y) := by
  unfold frame
  fun_prop

lemma frame_combo (o X Y : Plane) (z w : XY) (a b : ℝ) (h : a + b = 1) :
    frame o X Y (a • z + b • w) = a • frame o X Y z + b • frame o X Y w := by
  ext i
  simp [frame]
  linear_combination -(o i) * h

lemma frame_convex (o X Y : Plane) {s : Set XY} (hs : Convex ℝ s) :
    Convex ℝ (frame o X Y '' s) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  exact ⟨_, hs hx hy ha hb hab, frame_combo _ _ _ _ _ _ _ hab⟩

lemma frame_preimage_convex (o X Y : Plane) {s : Set Plane} (hs : Convex ℝ s) :
    Convex ℝ (frame o X Y ⁻¹' s) := by
  intro x hx y hy a b ha hb hab
  rw [mem_preimage, frame_combo _ _ _ _ _ _ _ hab]
  exact hs hx hy ha hb hab

def axes (X Y : Plane) : Plane →ₗ[ℝ] Plane where
  toFun z := z 0 • X + z 1 • Y
  map_add' x y := by simp [add_smul]; abel
  map_smul' a x := by simp [smul_add, mul_smul]

def jac (X Y : Plane) := |LinearMap.det (axes X Y)|

/-- The determinant of the coordinate vectors, so `jac X Y = |cross X Y|`. -/
def cross (X Y : Plane) : ℝ := X 0 * Y 1 - X 1 * Y 0

lemma det_axes (X Y : Plane) : LinearMap.det (axes X Y) = cross X Y := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, axes, cross]
  ring

lemma jac_eq (X Y : Plane) : jac X Y = |cross X Y| := by rw [jac, det_axes]

lemma coordinate_area (s : Set XY) :
    volume ((fun z : XY ↦ vec z.1 z.2) '' s) = volume s := by
  have he : (fun z : XY ↦ vec z.1 z.2) '' s = (fun v : Plane ↦ (v 0, v 1)) ⁻¹' s := by
    ext v
    constructor
    · rintro ⟨⟨x, y⟩, h, rfl⟩
      exact h
    · exact fun hv ↦ ⟨(v 0, v 1), hv, vec_eta v⟩
  rw [he]
  let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have hp : MeasurePreserving e volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  exact hp.measure_preimage_emb e.measurableEmbedding s

/-- The same determinant occurs in the numerator and denominator of coverage. -/
theorem frame_area (o X Y : Plane) (s : Set XY) :
    volume.real (frame o X Y '' s) = jac X Y * volume.real s := by
  have he : frame o X Y '' s =
      (fun v ↦ v + o) '' (axes X Y '' ((fun z : XY ↦ vec z.1 z.2) '' s)) := by
    rw [image_image, image_image]
    rfl
  rw [he]
  have htrans (u : Set Plane) : volume.real ((fun v ↦ v + o) '' u) = volume.real u :=
    motion_area (IsometryEquiv.addRight o) u
  rw [htrans]
  unfold Measure.real jac
  rw [Measure.addHaar_image_linearMap, coordinate_area, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)]

lemma frame_bijective {X Y : Plane} (o : Plane) (h : 0 < jac X Y) :
    Function.Bijective (frame o X Y) := by
  have hd := abs_pos.mp h
  let e := (axes X Y).equivOfDetNeZero hd
  constructor
  · intro x y he
    have hh : e (vec x.1 x.2) = e (vec y.1 y.2) := by
      apply add_right_cancel (b := o)
      exact he
    have hv := e.injective hh
    exact Prod.ext (congrArg (fun v : Plane ↦ v 0) hv) (congrArg (fun v : Plane ↦ v 1) hv)
  · intro v
    obtain ⟨w, hw⟩ := e.surjective (v - o)
    refine ⟨(w 0, w 1), ?_⟩
    change e w + o = v
    rw [hw, sub_add_cancel]

def wedge := {z : XY | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1}

/-- Barycentric coordinates of a point of the closed affine simplex. -/
theorem triangle_image (T : Triangle) :
    T.closedInterior =
      frame (T.points 0) (T.points 1 - T.points 0) (T.points 2 - T.points 0) '' wedge := by
  ext v
  constructor
  · rintro ⟨w, hw, hb, rfl⟩
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw]
    rw [Fin.sum_univ_three] at hw ⊢
    refine ⟨(w 1, w 2), ⟨(hb 1).1, (hb 2).1, ?_⟩, ?_⟩
    · dsimp
      linarith [(hb 0).1]
    · ext i
      simp [frame]
      linear_combination -(T.points 0 i) * hw
  · rintro ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, rfl⟩
    let w : Fin 3 → ℝ := ![1 - x - y, x, y]
    have hw : ∑ i, w i = 1 := by simp [w, Fin.sum_univ_three]; ring
    refine ⟨w, hw, ?_, ?_⟩
    · change 0 ≤ x at hx
      change 0 ≤ y at hy
      change x + y ≤ 1 at hxy
      intro i
      fin_cases i <;> simp [w] <;> constructor <;> linarith
    · rw [Finset.affineCombination_eq_linear_combination _ _ _ hw, Fin.sum_univ_three]
      ext i
      simp [frame, w]
      ring

lemma wedge_eq_tent : wedge = tent 0 := by
  ext ⟨x, y⟩
  simp only [wedge, tent, mem_ofPred_eq, mem_Icc, zero_mul, sub_zero, one_mul]
  constructor
  · rintro ⟨hx, hy, hxy⟩
    exact ⟨⟨hy, by linarith⟩, hx, by linarith⟩
  · rintro ⟨⟨hy, -⟩, hx, hxy⟩
    exact ⟨hx, hy, by linarith⟩

lemma wedge_area : volume.real wedge = 1 / 2 := by
  rw [wedge_eq_tent]
  exact area_tent ⟨le_rfl, zero_le_one⟩

/-- Affine independence of the vertices: the two edge vectors at the first vertex
are linearly independent. -/
lemma triangle_cross_ne (T : Triangle) :
    cross (T.points 1 - T.points 0) (T.points 2 - T.points 0) ≠ 0 := by
  have hind := T.independent
  rw [affineIndependent_iff_of_fintype] at hind
  set X := T.points 1 - T.points 0 with hX
  set Y := T.points 2 - T.points 0 with hY
  have key : ∀ a b : ℝ, a • X + b • Y = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    have hw : ∑ i, (![-(a + b), a, b] : Fin 3 → ℝ) i = 0 := by
      simp [Fin.sum_univ_three]
    have h := hind ![-(a + b), a, b] hw (by
      rw [Finset.weightedVSub_eq_linear_combination _ hw, Fin.sum_univ_three]
      rw [← hab, hX, hY]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, smul_sub]
      module)
    exact ⟨by simpa using h 1, by simpa using h 2⟩
  intro hdet
  unfold cross at hdet
  have h1 := key (Y 1) (-(X 1)) (by
    ext i
    fin_cases i <;> simp <;> linarith)
  have h2 := key (Y 0) (-(X 0)) (by
    ext i
    fin_cases i <;> simp <;> linarith)
  have h3 := key 1 0 (by
    ext i
    fin_cases i <;> simp <;> linarith [neg_eq_zero.mp h1.2, neg_eq_zero.mp h2.2])
  exact one_ne_zero h3.1

lemma triangle_area_pos (T : Triangle) : 0 < volume.real T.closedInterior := by
  rw [triangle_image, frame_area, wedge_area, jac_eq]
  exact mul_pos (abs_pos.mpr (triangle_cross_ne T)) (by norm_num)

lemma jac_pos_of_image {T : Triangle} {o X Y : Plane} {s : Set XY}
    (he : T.closedInterior = frame o X Y '' s) : 0 < jac X Y := by
  have hp := triangle_area_pos T
  rw [he, frame_area] at hp
  exact pos_of_mul_pos_left hp measureReal_nonneg

/-- Frame changes cancel in all ratios once the triangle has positive area. -/
theorem coverage_frame {T : Triangle} (p : Packing T) {o X Y : Plane} {s q : Set XY}
    (he : T.closedInterior = frame o X Y '' s) (hq : p.piece = frame o X Y '' q) :
    coverage p = 2 * volume.real q / volume.real s := by
  have hj := jac_pos_of_image he
  rw [coverage_eq, hq, he, frame_area, frame_area, mul_left_comm 2, mul_div_mul_left _ _ hj.ne']

end
end VibeMath

-- From VibeMath/Shrink.lean

/-!
Enlargement and renormalization for the finite - altitude estimate.
-/

namespace VibeMath
noncomputable section
open MeasureTheory Set OMA.S_mo_352563

open scoped Pointwise

def squeeze (m : ℝ) (z : XY) : XY :=
  ((z.1 + 3 * m) / (1 + 6 * m), (z.2 + m) / (1 + 6 * m))

lemma squeeze_continuous (m : ℝ) : Continuous (squeeze m) := by unfold squeeze; fun_prop

lemma squeeze_convex {s : Set XY} (hs : Convex ℝ s) (m : ℝ) :
    Convex ℝ (squeeze m '' s) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  refine ⟨_, hs hx hy ha hb hab, ?_⟩
  have h : 1 = a + b := hab.symm
  apply Prod.ext <;> simp [squeeze, div_eq_mul_inv] <;>
    first | linear_combination -3 * m * (1 + 6 * m)⁻¹ * hab | linear_combination -m * (1 + 6 * m)⁻¹ * hab

lemma squeeze_area (s : Set XY) {m : ℝ} (hm : 0 ≤ m) :
    volume.real (squeeze m '' s) = volume.real s / (1 + 6 * m) ^ 2 := by
  let a : XY := (3 * m, m)
  have he : squeeze m '' s = (1 / (1 + 6 * m)) • ((fun z ↦ z + a) '' s) := by
    change _ = (fun z : XY ↦ (1 / (1 + 6 * m)) • z) '' _
    rw [image_image]
    apply congrArg (fun f : XY → XY ↦ f '' s)
    funext z
    apply Prod.ext <;> simp [squeeze, a] <;> ring
  have htr : volume ((fun z ↦ z + a) '' s) = volume s := by
    rw [show (fun z ↦ z + a) '' s = (fun z ↦ z + (-a)) ⁻¹' s by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        simpa
      · intro hz
        exact ⟨_, hz, by simp⟩]
    exact measure_preimage_add_right volume (-a) s
  unfold Measure.real
  rw [he, Measure.addHaar_smul_of_nonneg _ (by positivity), htr,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  simp [XY, Module.finrank_prod]
  ring

lemma squeeze_mem {x y u v t m : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hm : 0 ≤ m)
    (hz : (x, y) ∈ tent t) (hu : |u - x| ≤ m) (hv : |v - y| ≤ m) :
    squeeze m (u, v) ∈ tent t := by
  obtain ⟨⟨hy, hy'⟩, hl, hr⟩ := hz
  obtain ⟨hu, hu'⟩ := abs_le.mp hu
  obtain ⟨hv, hv'⟩ := abs_le.mp hv
  have hd : 0 < 1 + 6 * m := by positivity
  have h₁ := mul_le_mul_of_nonneg_left hv' ht.1
  have h₂ := mul_le_mul_of_nonneg_left hv' (sub_nonneg.mpr ht.2)
  have h₃ := mul_le_mul_of_nonneg_right ht.2 hm
  have h₄ := mul_nonneg ht.1 hm
  simp only [tent, squeeze, mem_ofPred_eq, mem_Icc] at *
  refine ⟨⟨by exact div_nonneg (by linarith) hd.le, ?_⟩, ?_, ?_⟩ <;> field_simp <;> linarith

/-- A uniform enlargement preserves separation after rounding the two diagonal
entries to signs. The auxiliary motion may shear or reverse the verticals. -/
theorem squeeze_bound {s : Set XY} {t e u m α β b : ℝ}
    (ht : t = 1 - d ∨ t = d) (hm : 0 ≤ m)
    (hs : IsCompact s) (hc : Convex ℝ s) (hn : s.Nonempty)
    (he : e = 1 ∨ e = -1) (v : ℝ → ℝ → ℝ)
    (hv : ∀ x y z, |v x y - v x z| = |y - z|)
    (hcont : Continuous fun z : XY ↦ v z.1 z.2)
    (ha : 0 ≤ α) (hb : 0 < β)
    (h : ∀ x y, (x, y) ∈ s → (x, y) ∈ tent t ∧ squeeze m (e * x + u, v x y) ∈ tent t ∧
      b ≤ α*x+β*y ∧ α*(e * x + u)+β*v x y < b) :
    4 * volume.real s ≤ cutoff * (1 + 6 * m) ^ 2 := by
  let D := 1 + 6 * m
  have hd : 0 < D := by unfold D; positivity
  let w := fun x y : ℝ ↦ (v (x * D - 3 * m) (y * D - m) + m) / D
  have hw (x y z : ℝ) : |w x y - w x z| = |y - z| := by
    unfold w
    rw [← sub_div, add_sub_add_right_eq_sub, abs_div, hv, sub_sub_sub_cancel_right,
      ← sub_mul, abs_mul, mul_div_cancel_right₀ _ (abs_ne_zero.mpr hd.ne')]
  have ht' := tent_parameters ht
  have hfit : ∀ x y, (x, y) ∈ squeeze m '' s → (x, y) ∈ tent t ∧
      (e * x + (u + 3 * m - e * (3 * m)) / D, w x y) ∈ tent t ∧
      (b+α*(3 * m)+β*m) / D ≤ α*x+β*y ∧
      α*(e * x + (u + 3 * m - e * (3 * m)) / D)+β*w x y < (b+α*(3 * m)+β*m) / D := by
    rintro _ _ ⟨⟨x, y⟩, hz, heq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    obtain ⟨h1, h2, h3, h4⟩ := h x y hz
    change ((x + 3 * m) / D, (y + m) / D) ∈ tent t ∧ _
    have hw' : w ((x + 3 * m) / D) ((y + m) / D) = (v x y + m) / D := by
      unfold w
      rw [div_mul_cancel₀ _ hd.ne', div_mul_cancel₀ _ hd.ne', add_sub_cancel_right, add_sub_cancel_right]
    have hx' : e * ((x + 3 * m) / D) + (u + 3 * m - e * (3 * m)) / D = (e * x + u + 3 * m) / D := by ring
    change _ ∧ (e * ((x + 3 * m) / D)+_, w ((x + 3 * m) / D) ((y + m) / D)) ∈ tent t ∧
      _ ≤ α*((x + 3 * m) / D)+β*((y + m) / D) ∧
      α*(e * ((x + 3 * m) / D)+_)+β*w ((x + 3 * m) / D) ((y + m) / D) < _
    rw [hw', hx']
    refine ⟨squeeze_mem ⟨ht'.1.le, ht'.2.1.le⟩ hm h1 (by simpa) (by simpa), h2, ?_, ?_⟩ <;>
      field_simp <;> linarith
  have hh := triangular_bound ht (hs.image (squeeze_continuous m)) (squeeze_convex hc m)
    (hn.image _) he w hw (by
      have hf : Continuous fun z : XY ↦ (z.1 * D - 3 * m, z.2 * D - m) := by fun_prop
      exact ((hcont.comp hf).add continuous_const).div_const D) ha hb hfit
  rw [squeeze_area s hm, ← mul_div_assoc] at hh
  exact (div_le_iff₀ (by positivity)).mp hh

end
end VibeMath

-- From VibeMath/ThinMotion.lean

/-!
Uniform approximation of a rescaled Euclidean motion on the unit square.
-/

namespace VibeMath
noncomputable section
open MeasureTheory Set OMA.S_mo_352563

variable {a b c e h t u v : ℝ} {s : Set XY}

lemma tent_unit (ht : t ∈ Icc (0 : ℝ) 1) {x y : ℝ} (hp : (x, y) ∈ tent t) :
    x ∈ Icc (0 : ℝ) 1 ∧ y ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hy, hl, hr⟩ := hp
  exact ⟨⟨(mul_nonneg ht.1 hy.1).trans hl,
    hr.trans (sub_le_self _ (mul_nonneg (sub_nonneg.mpr ht.2) hy.1))⟩, hy⟩

lemma span_controls_shear (hs : IsCompact s) (hc : Convex ℝ s) (hn : s.Nonempty)
    (hbig : 1 / 8 < volume.real s) (he : |e| ≤ 1)
    (hy : ∀ x y, (x, y) ∈ s → y ∈ Icc (0 : ℝ) 1 ∧ c * x + e * y + v ∈ Icc (0 : ℝ) 1) :
    |c| ≤ 16 := by
  obtain ⟨l, r, hlr, hpi⟩ := section_projection hs hc hn
  have hw : 1 / 8 < r - l := by
    have sub : s ⊆ Icc l r ×ˢ Icc (0 : ℝ) 1 := fun ⟨x, y⟩ hz ↦
      ⟨hpi ▸ mem_image_of_mem Prod.fst hz, (hy x y hz).1⟩
    have h := measureReal_mono (μ := volume.prod volume) sub
      (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
    rw [measureReal_prod_prod, Real.volume_real_Icc_of_le hlr,
      Real.volume_real_Icc_of_le zero_le_one, sub_zero, mul_one] at h
    exact hbig.trans_le h
  obtain ⟨⟨l, y⟩, hyl, rfl⟩ := (show l ∈ Prod.fst '' s by rw [hpi]; exact left_mem_Icc.mpr hlr)
  obtain ⟨⟨r, z⟩, hzr, rfl⟩ := (show r ∈ Prod.fst '' s by rw [hpi]; exact right_mem_Icc.mpr hlr)
  obtain ⟨⟨hy₁, hy₂⟩, hy₃, hy₄⟩ := hy l y hyl
  obtain ⟨⟨hz₁, hz₂⟩, hz₃, hz₄⟩ := hy r z hzr
  have hdy : |z - y| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hm : |e * (z - y)| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ he (abs_nonneg _) hdy
  have hh : |c| * (r - l) ≤ 2 := by
    rw [← abs_of_nonneg (sub_nonneg.mpr (show l ≤ r from hlr)), ← abs_mul]
    obtain ⟨h₁, h₂⟩ := abs_le.mp hm
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  change 1 / 8 < r - l at hw
  nlinarith [abs_nonneg c]

lemma sign_approx {x y : ℝ} (hu : x ^ 2 + y ^ 2 = 1) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ |σ-x| ≤ |y| := by
  have h : |x| + |y| ≥ 1 := by
    nlinarith [sq_abs x, sq_abs y, mul_nonneg (abs_nonneg x) (abs_nonneg y),
      abs_nonneg x, abs_nonneg y]
  have hx : |x| ≤ 1 := by nlinarith [sq_abs x, sq_nonneg y]
  rcases le_total 0 x with h₀ | h₀
  · rw [abs_of_nonneg h₀] at h hx
    exact ⟨1, Or.inl rfl, by rw [abs_of_nonneg (by linarith : 0 ≤ 1 - x)]; linarith⟩
  · rw [abs_of_nonpos h₀] at h hx
    exact ⟨-1, Or.inr rfl, by rw [abs_of_nonpos (by linarith : -1 - x ≤ 0)]; linarith⟩

/-- Orthogonality in the metric dx² + h² dy². -/
structure FlatOrthogonal (h a b c e : ℝ) : Prop where
  col₁ : a ^ 2 + h ^ 2 * c ^ 2 = 1
  col₂ : b ^ 2 + h ^ 2 * e ^ 2 = h ^ 2
  cross : a * b + h ^ 2 * c * e = 0

lemma FlatOrthogonal.diag (ho : FlatOrthogonal h a b c e) (hh : 0 < h) : e ^ 2 = a ^ 2 := by
  apply mul_left_cancel₀ (pow_ne_zero 2 hh.ne')
  linear_combination a ^ 2 * ho.col₂ - h ^ 2 * e ^ 2 * ho.col₁ - (a * b - h ^ 2 * c * e) * ho.cross

lemma FlatOrthogonal.approx (ho : FlatOrthogonal h a b c e) (hh : 0 < h) (hC : |c| ≤ 16) :
    ∃ σ τ : ℝ, (σ = 1 ∨ σ = -1) ∧ (τ = 1 ∨ τ = -1) ∧
      |σ-a| ≤ 16 * h ∧ |τ-e| ≤ 16 * h ∧ |b| ≤ h := by
  have hbound : |h * c| ≤ 16 * h := by rw [abs_mul, abs_of_pos hh]; nlinarith
  obtain ⟨σ, hσ, ha⟩ := sign_approx (x := a) (y := h * c) (by rw [mul_pow]; exact ho.col₁)
  obtain ⟨τ, hτ, he⟩ := sign_approx (x := e) (y := h * c)
    (by rw [ho.diag hh, mul_pow]; exact ho.col₁)
  exact ⟨σ, τ, hσ, hτ, ha.trans hbound, he.trans hbound, by nlinarith [ho.col₂, sq_abs b, sq_nonneg (h * e)]⟩

lemma rounded_coordinate {σ x y r : ℝ} (hh : 0 < h) (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) (ha : |σ-a| ≤ 16 * h) (hb : |b| ≤ h) :
    |(σ*x + (r - 20 * h)) - (a * x + b * y + r)| ≤ 40 * h ∧
    (σ*x + (r - 20 * h)) ≤ a * x + b * y + r - 2 * h := by
  have h₁ : |(σ-a) * x| ≤ 16 * h := by
    rw [abs_mul, abs_of_nonneg hx.1]
    exact (mul_le_mul_of_nonneg_right ha hx.1).trans (mul_le_of_le_one_right (by positivity) hx.2)
  have h₂ : |b * y| ≤ h := by
    rw [abs_mul, abs_of_nonneg hy.1]
    exact (mul_le_mul_of_nonneg_right hb hy.1).trans (mul_le_of_le_one_right hh.le hy.2)
  obtain ⟨h₃, h₄⟩ := abs_le.mp h₁
  obtain ⟨h₅, h₆⟩ := abs_le.mp h₂
  rw [abs_le]
  exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

lemma strict_shift {α β k x y X Y X' Y' : ℝ}
    (hh : 0 < h) (ha : 0 ≤ α) (hb : 0 ≤ β) (hn : 0 < α+β)
    (hy : 0 ≤ y) (hY : Y ≤ 1)
    (h1 : k ≤ α*x+β*y) (h2 : α*X+β*Y ≤ k)
    (hdx : X' ≤ X - 2 * h) (hdy : Y' ≤ Y - 2 * h) :
    k ≤ α*x + (β+h * (α+β)) * y ∧ α*X'+(β+h * (α+β)) * Y' < k := by
  have hp := mul_pos hh hn
  constructor
  · linarith [mul_nonneg hp.le hy]
  · have hu : Y' ≤ 1 := by linarith
    linarith [mul_le_mul_of_nonneg_left hdx ha, mul_le_mul_of_nonneg_left hdy hb,
      mul_le_of_le_one_right hp.le hu]

theorem flat_bound {α β k : ℝ} (ht : t = 1 - d ∨ t = d) (hh : 0 < h)
    (hs : IsCompact s) (hc : Convex ℝ s) (hn : s.Nonempty)
    (ho : FlatOrthogonal h a b c e)
    (ha : 0 ≤ α) (hb : 0 ≤ β) (hnorm : 0 < α+β)
    (fit : ∀ x y, (x, y) ∈ s → (x, y) ∈ tent t ∧
      (a * x + b * y + u, c * x + e * y + v) ∈ tent t ∧
      k ≤ α*x+β*y ∧ α*(a * x + b * y + u)+β*(c * x + e * y + v) ≤ k) :
    4 * volume.real s ≤ cutoff * (1 + 240 * h) ^ 2 := by
  by_cases hbig : 1 / 8 < volume.real s
  case neg =>
    have hk : 1 / 2 ≤ cutoff := by linarith [shallow_bound 0 (by norm_num)]
    have hpos : 0 < cutoff := by linarith
    exact (show 4 * volume.real s ≤ cutoff by linarith).trans
      (le_mul_of_one_le_right hpos.le (by nlinarith))
  obtain ⟨ht₁, ht₂, _⟩ := tent_parameters ht
  have hti : t ∈ Icc (0 : ℝ) 1 := ⟨ht₁.le, ht₂.le⟩
  have he : |e| ≤ 1 := by nlinarith [sq_abs e, ho.diag hh, ho.col₁, sq_nonneg (h * c)]
  have hC := span_controls_shear (v := v) (c := c) hs hc hn hbig he
    (fun x y hz ↦ ⟨(fit x y hz).1.1, (fit x y hz).2.1.1⟩)
  obtain ⟨σ, τ, hσ, hτ, hsa, hte, hb'⟩ := ho.approx hh hC
  let w := fun x y : ℝ ↦ c * x+τ*y + v - 20 * h
  have hw (x y z : ℝ) : |w x y - w x z| = |y - z| := by
    unfold w
    rw [sub_sub_sub_cancel_right, add_sub_add_right_eq_sub, add_sub_add_left_eq_sub,
      ← mul_sub, abs_mul]
    rcases hτ with rfl | rfl <;> simp
  rw [show (240 : ℝ) * h = 6 * (40 * h) by ring]
  apply squeeze_bound (u := u - 20 * h) (b := k) ht (by positivity) hs hc hn hσ w hw
    (by unfold w; fun_prop) ha (show 0 < β+h * (α+β) by positivity)
  intro x y hz
  obtain ⟨h1, h2, h3, h4⟩ := fit x y hz
  obtain ⟨hx, hy⟩ := tent_unit hti h1
  have dx := rounded_coordinate (r := u) hh hx hy hsa hb'
  have dy : |w x y - (c * x + e * y + v)| ≤ 40 * h ∧ w x y ≤ c * x + e * y + v - 2 * h := by
    have aux := rounded_coordinate (r := c * x + v) (b := 0) hh hy hx hte (by simpa using hh.le)
    unfold w
    rw [abs_le] at aux ⊢
    rcases aux with ⟨⟨_, _⟩, _⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  exact ⟨h1, squeeze_mem hti (by positivity) h2 dx.1 dy.1,
    strict_shift hh ha hb hnorm hy.1 h2.1.2 h3 h4 dx.2 dy.2⟩

end
end VibeMath

-- From VibeMath/ThinTriangle.lean

/-!
A genuine nondegenerate Euclidean triangle and the exact rescaled motion of each packing.
-/

namespace VibeMath
noncomputable section
open MeasureTheory Set OMA.S_mo_352563

variable {o X Y : Plane} {h t : ℝ} {T : Triangle}

theorem tent_frame (o X Y : Plane) (t : ℝ) :
    frame o X (t • X + Y) '' wedge = frame o X Y '' tent t := by
  ext p
  constructor
  · rintro ⟨⟨x,y⟩,⟨h₁,h₂,h₃⟩,rfl⟩
    change 0 ≤ x at h₁
    change 0 ≤ y at h₂
    change x+y ≤ 1 at h₃
    refine ⟨(x+t*y,y), ?_, ?_⟩
    · simp only [tent, mem_ofPred_eq, mem_Icc]
      exact ⟨⟨h₂, by linarith⟩, by linarith, by linarith⟩
    · ext i
      simp [frame]
      ring
  · rintro ⟨⟨x,y⟩,⟨⟨hy,_⟩,hl,hr⟩,rfl⟩
    refine ⟨(x-t*y,y), ⟨sub_nonneg.mpr hl, hy, ?_⟩, ?_⟩
    · change x ≤ 1-(1-t)*y at hr
      dsimp
      linarith
    · ext i
      simp [frame]
      ring

def skinny (hh : 0 < h) : Triangle where
  points := ![0, vec 1 0, vec (1-d) h]
  independent := by
    rw [affineIndependent_iff_of_fintype]
    intro w hw hs
    rw [Finset.weightedVSub_eq_linear_combination _ hw,Fin.sum_univ_three] at hs
    have hx := congrArg (fun z : Plane ↦ z 0) hs
    have hy := congrArg (fun z : Plane ↦ z 1) hs
    simp [vec] at hx hy
    have hz : w 2 = 0 := by simpa [hh.ne'] using hy
    simp [hz] at hx
    rw [Fin.sum_univ_three] at hw
    intro i
    fin_cases i <;> simp <;> linarith

lemma skinny_image (hh : 0 < h) :
    (skinny hh).closedInterior = frame 0 (vec 1 0) (vec 0 h) '' tent (1-d) := by
  rw [triangle_image, ← tent_frame]
  have he : vec (1-d) h = (1-d) • vec 1 0 + vec 0 h := by
    apply vec_ext <;> simp [vec]
  change frame 0 (vec 1 0 - 0) (vec (1-d) h - 0) '' wedge = _
  rw [sub_zero,sub_zero,he]

lemma skinny_image_rev (hh : 0 < h) :
    (skinny hh).closedInterior = frame (vec 1 0) (-(vec 1 0)) (vec 0 h) '' tent d := by
  rw [skinny_image]
  have he (x y : ℝ) :
      frame (vec 1 0) (-(vec 1 0)) (vec 0 h) (1-x,y) =
        frame 0 (vec 1 0) (vec 0 h) (x,y) := by
    ext i
    simp [frame]
    ring
  ext p
  constructor
  · rintro ⟨⟨x,y⟩,hz,rfl⟩
    refine ⟨(1-x,y),?_,he _ _⟩
    simp only [tent,mem_ofPred_eq] at hz ⊢
    exact ⟨hz.1,by linarith [hz.2.2],by linarith [hz.2.1]⟩
  · rintro ⟨⟨x,y⟩,hz,rfl⟩
    refine ⟨(1-x,y),?_,by rw [← he, sub_sub_cancel]⟩
    simp only [tent,mem_ofPred_eq] at hz ⊢
    exact ⟨hz.1,by linarith [hz.2.2],by linarith [hz.2.1]⟩

lemma frame_motion (o X Y : Plane) (g : Plane ≃ᵢ Plane) (hj : 0 < jac X Y) :
    ∃ a b c e u v : ℝ, ∀ x y : ℝ, g (frame o X Y (x,y)) =
      frame o X Y (a*x+b*y+u,c*x+e*y+v) := by
  have surj := (frame_bijective o hj).2
  obtain ⟨⟨u,v⟩,h₀⟩ := surj (g o)
  obtain ⟨⟨a,c⟩,h₁⟩ := surj (g (X+o))
  obtain ⟨⟨b,e⟩,h₂⟩ := surj (g (Y+o))
  refine ⟨a-u,b-u,c-v,e-v,u,v,fun x y ↦ ?_⟩
  have hg (p : Plane) : g p = g.toRealLinearIsometryEquiv p + g 0 := by simp
  have aff : g (frame o X Y (x,y)) =
      x • (g (X+o) - g o) + y • (g (Y+o) - g o) + g o := by
    rw [hg (frame _ _ _ _), hg (X+o), hg (Y+o), hg o]
    simp only [frame, map_add, map_smul, add_sub_add_right_eq_sub, add_sub_cancel_right]
    abel
  rw [aff,← h₀,← h₁,← h₂]
  ext i
  simp [frame]
  ring

def flatMetric (o X Y : Plane) (h : ℝ) : Prop :=
  ∀ x y z w : ℝ, dist (frame o X Y (x,y)) (frame o X Y (z,w)) ^ 2 =
    (x-z)^2 + h^2*(y-w)^2

lemma flat_motion {a b c e u v : ℝ} (g : Plane ≃ᵢ Plane) (hd : flatMetric o X Y h)
    (hg : ∀ x y, g (frame o X Y (x,y)) = frame o X Y (a*x+b*y+u,c*x+e*y+v)) :
    FlatOrthogonal h a b c e := by
  have q (x y : ℝ) : (a*x+b*y)^2 + h^2*(c*x+e*y)^2 = x^2 + h^2*y^2 := by
    have hq : dist (g (frame o X Y (x,y))) (g (frame o X Y (0,0))) ^ 2 =
        dist (frame o X Y (x,y)) (frame o X Y (0,0)) ^ 2 := by
      rw [g.dist_eq]
    rw [hg,hg,hd,hd] at hq
    simpa using hq
  have h₁ := q 1 0
  have h₂ := q 0 1
  have h₃ := q 1 1
  simp at h₁ h₂ h₃
  exact ⟨h₁,h₂,by linarith⟩

end
end VibeMath

-- From VibeMath/Thin.lean

/-!
# Every packing of a thin triangle

Every packing of the triangle with vertices `(0,0)`, `(1,0)`, `(1-d,h)` covers at most
`cutoff * (1 + 240 h)^2` of it. The separator from Hahn–Banach is written in one of two
frames, after exchanging the copies if necessary, so that both coefficients are nonnegative.
-/

namespace VibeMath
noncomputable section
open MeasureTheory Set OMA.S_mo_352563

variable {h : ℝ}

lemma flat_frame (o X : Plane) (h : ℝ) (hX : X 0 ^ 2 = 1) (hX' : X 1 = 0) :
    flatMetric o X (vec 0 h) h := by
  intro x y z w
  rw [plane_dist_sq]
  simp [frame, vec, hX']
  linear_combination (x - z) ^ 2 * hX

lemma functional_frame (f : StrongDual ℝ Plane) (o X Y : Plane) (z : XY) :
    f (frame o X Y z) = z.1 * f X + z.2 * f Y + f o := by
  simp [frame, map_add, map_smul, smul_eq_mul]

/-- One sign pattern of the separator, written in a frame where the triangle is a tent. -/
lemma thin_side {o X Y : Plane} {t : ℝ} (ht : t = 1 - d ∨ t = d) (hh : 0 < h)
    (hm : flatMetric o X Y h) (hj : 0 < jac X Y)
    {P : Set Plane} (g : Plane ≃ᵢ Plane) (hP : IsCompact P) (hc : Convex ℝ P)
    (hn : P.Nonempty)
    (hsub : P ⊆ frame o X Y '' tent t) (himg : g '' P ⊆ frame o X Y '' tent t)
    {α β k : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β) (hab : 0 < α + β)
    (hlo : ∀ z : XY, frame o X Y z ∈ P → k ≤ α * z.1 + β * z.2)
    (hhi : ∀ z w : XY, frame o X Y z ∈ P → g (frame o X Y z) = frame o X Y w →
      α * w.1 + β * w.2 ≤ k) :
    4 * volume.real P ≤ jac X Y * (cutoff * (1 + 240 * h) ^ 2) := by
  have hbij := frame_bijective o hj
  obtain ⟨ht₁, ht₂, -⟩ := tent_parameters ht
  have hti : t ∈ Icc (0 : ℝ) 1 := ⟨ht₁.le, ht₂.le⟩
  have hin (z : XY) (hz : frame o X Y z ∈ frame o X Y '' tent t) : z ∈ tent t := by
    obtain ⟨w, hw, he⟩ := hz
    rwa [← hbij.1 he]
  have hs_tent : frame o X Y ⁻¹' P ⊆ tent t := fun z hz ↦ hin z (hsub hz)
  have hs : IsCompact (frame o X Y ⁻¹' P) :=
    (compact_tent hti).of_isClosed_subset (hP.isClosed.preimage (frame_continuous o X Y))
      hs_tent
  have hcs : Convex ℝ (frame o X Y ⁻¹' P) := frame_preimage_convex o X Y hc
  have hns : (frame o X Y ⁻¹' P).Nonempty := by
    obtain ⟨p, hp⟩ := hn
    obtain ⟨z, rfl⟩ := hbij.2 p
    exact ⟨z, hp⟩
  obtain ⟨a, b, c, e, u, v, hg⟩ := frame_motion o X Y g hj
  have ho := flat_motion g hm hg
  have hb' := flat_bound (u := u) (v := v) (k := k) ht hh hs hcs hns ho ha hb hab
    (fun x y hxy ↦ ⟨hs_tent hxy, hin _ (by
      rw [← hg]
      exact himg (mem_image_of_mem g hxy)), hlo (x, y) hxy, hhi (x, y) _ hxy (hg x y)⟩)
  have harea : volume.real P = jac X Y * volume.real (frame o X Y ⁻¹' P) := by
    rw [← frame_area, image_preimage_eq P hbij.2]
  rw [harea]
  nlinarith [mul_le_mul_of_nonneg_left hb' hj.le]

lemma skinny_jac (hh : 0 < h) : jac (vec 1 0) (vec 0 h) = h := by
  rw [jac_eq, cross]
  simp [vec, hh.le]

lemma skinny_jac_rev (hh : 0 < h) : jac (-(vec 1 0)) (vec 0 h) = h := by
  rw [jac_eq, cross]
  simp [vec, hh.le]

lemma skinny_area (hh : 0 < h) : volume.real (skinny hh).closedInterior = h / 2 := by
  rw [skinny_image hh, frame_area, skinny_jac hh,
    area_tent ⟨by linarith [d_bounds.2], by linarith [d_pos]⟩]
  ring

/-- The thin-triangle estimate for every packing in the sense of the statement. -/
theorem thin_packing (hh : 0 < h) (p : Packing (skinny hh)) :
    coverage p ≤ cutoff * (1 + 240 * h) ^ 2 := by
  have hT : (skinny hh).closedInterior = frame 0 (vec 1 0) (vec 0 h) '' tent (1 - d) :=
    skinny_image hh
  have hT' : (skinny hh).closedInterior =
      frame (vec 1 0) (-(vec 1 0)) (vec 0 h) '' tent d := skinny_image_rev hh
  have hj : 0 < jac (vec 1 0) (vec 0 h) := by rw [skinny_jac hh]; exact hh
  have hj' : 0 < jac (-(vec 1 0)) (vec 0 h) := by rw [skinny_jac_rev hh]; exact hh
  have hm : flatMetric 0 (vec 1 0) (vec 0 h) h :=
    flat_frame 0 _ h (by simp [vec]) (by simp [vec])
  have hm' : flatMetric (vec 1 0) (-(vec 1 0)) (vec 0 h) h :=
    flat_frame _ _ h (by simp [vec]) (by simp [vec])
  obtain ⟨f, β₀, hf, hlo, hhi⟩ := packing_separator p
  have hPn : p.piece.Nonempty := p.hasInterior.mono interior_subset
  have hgP : volume.real (p.motion '' p.piece) = volume.real p.piece :=
    motion_area p.motion p.piece
  have hgc : IsCompact (p.motion '' p.piece) := p.compact_piece.image p.motion.continuous
  have hgn : (p.motion '' p.piece).Nonempty := hPn.image p.motion
  have hsub : p.piece ⊆ (skinny hh).closedInterior := p.first_inside
  have himg : p.motion '' p.piece ⊆ (skinny hh).closedInterior := p.second_inside
  have hback : p.motion.symm '' (p.motion '' p.piece) = p.piece := by
    rw [image_image]
    simp
  have hF (z : XY) : f (frame 0 (vec 1 0) (vec 0 h) z) =
      z.1 * f (vec 1 0) + z.2 * f (vec 0 h) := by
    rw [functional_frame, map_zero, add_zero]
  have hF' (z : XY) : f (frame (vec 1 0) (-(vec 1 0)) (vec 0 h) z) =
      f (vec 1 0) - z.1 * f (vec 1 0) + z.2 * f (vec 0 h) := by
    rw [functional_frame, map_neg]
    ring
  have hAB : 0 < |f (vec 1 0)| + |f (vec 0 h)| := by
    by_contra hz
    have hA0 := abs_nonneg (f (vec 1 0))
    have hB0 := abs_nonneg (f (vec 0 h))
    have h₁ : f (vec 1 0) = 0 := abs_eq_zero.mp (by linarith)
    have h₂ : f (vec 0 h) = 0 := abs_eq_zero.mp (by linarith)
    apply hf
    ext v
    have hv : v = frame 0 (vec 1 0) (vec 0 h) (v 0, v 1 / h) := by
      apply vec_ext
      all_goals simp [frame, vec]
      all_goals field_simp
    rw [hv, hF, h₁, h₂]
    simp
  have hcov : coverage p = 4 * volume.real p.piece / h := by
    rw [coverage_eq, skinny_area hh]
    field_simp
    ring
  rw [hcov, div_le_iff₀ hh]
  rcases le_total (f (vec 1 0)) 0 with hA | hA <;>
    rcases le_total (f (vec 0 h)) 0 with hB | hB
  · -- the first copy lies on the upper side in the standard frame
    rw [abs_of_nonpos hA, abs_of_nonpos hB] at hAB
    have := thin_side (Or.inl rfl) hh hm hj p.motion p.compact_piece p.convex_piece hPn
      (by rw [← hT]; exact hsub) (by rw [← hT]; exact himg)
      (α := -f (vec 1 0)) (β := -f (vec 0 h)) (k := -β₀) (by linarith) (by linarith)
      (by linarith)
      (fun z hz ↦ by have := hlo _ hz; rw [hF] at this; linarith)
      (fun z w hz hw ↦ by have := hhi _ hz; rw [hw, hF] at this; linarith)
    rw [skinny_jac hh] at this
    linarith
  · -- exchanged copies in the reversed frame
    rw [abs_of_nonpos hA, abs_of_nonneg hB] at hAB
    have := thin_side (Or.inr rfl) hh hm' hj' p.motion.symm hgc (mate_convex p) hgn
      (by rw [← hT']; exact himg) (by rw [hback, ← hT']; exact hsub)
      (α := -f (vec 1 0)) (β := f (vec 0 h)) (k := β₀ - f (vec 1 0)) (by linarith)
      (by linarith) (by linarith)
      (fun z hz ↦ by
        obtain ⟨x, hx, hxz⟩ := hz
        have := hhi x hx
        rw [hxz, hF'] at this
        linarith)
      (fun z w hz hw ↦ by
        obtain ⟨x, hx, hxz⟩ := hz
        rw [← hxz, IsometryEquiv.symm_apply_apply] at hw
        have := hlo x hx
        rw [hw, hF'] at this
        linarith)
    rw [skinny_jac_rev hh, hgP] at this
    linarith
  · -- original copies in the reversed frame
    rw [abs_of_nonneg hA, abs_of_nonpos hB] at hAB
    have := thin_side (Or.inr rfl) hh hm' hj' p.motion p.compact_piece p.convex_piece hPn
      (by rw [← hT']; exact hsub) (by rw [← hT']; exact himg)
      (α := f (vec 1 0)) (β := -f (vec 0 h)) (k := f (vec 1 0) - β₀) (by linarith)
      (by linarith) (by linarith)
      (fun z hz ↦ by have := hlo _ hz; rw [hF'] at this; linarith)
      (fun z w hz hw ↦ by have := hhi _ hz; rw [hw, hF'] at this; linarith)
    rw [skinny_jac_rev hh] at this
    linarith
  · -- exchanged copies in the standard frame
    rw [abs_of_nonneg hA, abs_of_nonneg hB] at hAB
    have := thin_side (Or.inl rfl) hh hm hj p.motion.symm hgc (mate_convex p) hgn
      (by rw [← hT]; exact himg) (by rw [hback, ← hT]; exact hsub)
      (α := f (vec 1 0)) (β := f (vec 0 h)) (k := β₀) (by linarith) (by linarith)
      (by linarith)
      (fun z hz ↦ by
        obtain ⟨x, hx, hxz⟩ := hz
        have := hhi x hx
        rw [hxz, hF] at this
        linarith)
      (fun z w hz hw ↦ by
        obtain ⟨x, hx, hxz⟩ := hz
        rw [← hxz, IsometryEquiv.symm_apply_apply] at hw
        have := hlo x hx
        rw [hw, hF] at this
        linarith)
    rw [skinny_jac hh, hgP] at this
    linarith

/-- Thin triangles come arbitrarily close to the cutoff from above. -/
theorem thin (ε : ℝ) (hε : 0 < ε) :
    ∃ T : Triangle, ∀ p : Packing T, coverage p ≤ cutoff + ε := by
  set h := min (1 / 240) (ε / 720) with hh_def
  have hh : 0 < h := lt_min (by norm_num) (by positivity)
  have h1 : h ≤ 1 / 240 := min_le_left _ _
  have h2 : h ≤ ε / 720 := min_le_right _ _
  refine ⟨skinny hh, fun p ↦ (thin_packing hh p).trans ?_⟩
  have hc : cutoff ≤ 1 := by
    unfold cutoff
    rw [div_le_one (by linarith [d_pos])]
    linarith [d_bounds.1]
  have hc0 : 0 ≤ cutoff := by
    have := d_pos
    unfold cutoff
    positivity
  have hsq : (1 + 240 * h) ^ 2 ≤ 1 + 720 * h := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hsq hc0]

end
end VibeMath

-- From VibeMath/Construct.lean

/-!
# Packings from polygons in triangle coordinates

A compact convex set `q` of positive area in the coordinates of a frame, a coordinate map
that preserves the distances of the frame, and a separating line give a packing in the
exact sense of the statement. Its coverage is the coordinate ratio `2 |q| / |s|`.
-/

namespace VibeMath
noncomputable section
open MeasureTheory Set OMA.S_mo_352563 Metric

/-- A convex set of positive area has interior points. -/
lemma convex_interior_nonempty {S : Set Plane} (hc : Convex ℝ S)
    (hpos : 0 < volume.real S) : (interior S).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  have hsub : S ⊆ frontier S := by
    intro x hx
    have hx' := subset_closure hx
    rwa [closure_eq_interior_union_frontier, h, empty_union] at hx'
  have hzero : volume S = 0 := measure_mono_null hsub (hc.addHaar_frontier volume)
  rw [Measure.real, hzero] at hpos
  simp at hpos

lemma frame_add (o X Y : Plane) (z w : XY) (t : ℝ) :
    frame o X Y (z + t • w) = frame o X Y z + t • (w.1 • X + w.2 • Y) := by
  simp only [frame, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    add_smul, mul_smul, smul_add]
  abel

/-- The frame as an equivalence of coordinates and points. -/
def frameEquiv (o X Y : Plane) (hj : 0 < jac X Y) : XY ≃ Plane :=
  Equiv.ofBijective _ (frame_bijective o hj)

lemma frameEquiv_apply (o X Y : Plane) (hj : 0 < jac X Y) (z : XY) :
    frameEquiv o X Y hj z = frame o X Y z := rfl

/-- The Euclidean motion induced by a coordinate map preserving the frame distances. -/
def frameMotion (o X Y : Plane) (hj : 0 < jac X Y) (φ ψ : XY → XY)
    (hφψ : ∀ z, φ (ψ z) = z) (hψφ : ∀ z, ψ (φ z) = z)
    (hiso : ∀ z w, dist (frame o X Y (φ z)) (frame o X Y (φ w)) =
      dist (frame o X Y z) (frame o X Y w)) : Plane ≃ᵢ Plane where
  toFun p := frameEquiv o X Y hj (φ ((frameEquiv o X Y hj).symm p))
  invFun p := frameEquiv o X Y hj (ψ ((frameEquiv o X Y hj).symm p))
  left_inv p := by
    simp only [Equiv.symm_apply_apply, hψφ, Equiv.apply_symm_apply]
  right_inv p := by
    simp only [Equiv.symm_apply_apply, hφψ, Equiv.apply_symm_apply]
  isometry_toFun := Isometry.of_dist_eq fun p p' ↦ by
    change dist (frameEquiv o X Y hj (φ ((frameEquiv o X Y hj).symm p)))
      (frameEquiv o X Y hj (φ ((frameEquiv o X Y hj).symm p'))) = dist p p'
    rw [frameEquiv_apply, frameEquiv_apply, hiso, ← frameEquiv_apply o X Y hj,
      ← frameEquiv_apply o X Y hj, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

lemma frameMotion_frame (o X Y : Plane) (hj : 0 < jac X Y) (φ ψ : XY → XY)
    (hφψ : ∀ z, φ (ψ z) = z) (hψφ : ∀ z, ψ (φ z) = z)
    (hiso : ∀ z w, dist (frame o X Y (φ z)) (frame o X Y (φ w)) =
      dist (frame o X Y z) (frame o X Y w)) (z : XY) :
    frameMotion o X Y hj φ ψ hφψ hψφ hiso (frame o X Y z) = frame o X Y (φ z) := by
  change frameEquiv o X Y hj (φ ((frameEquiv o X Y hj).symm (frameEquiv o X Y hj z))) = _
  rw [Equiv.symm_apply_apply, frameEquiv_apply]

/-- A packing from a convex polygon in frame coordinates. -/
theorem frame_packing {T : Triangle} {o X Y : Plane} {s q : Set XY}
    (hT : T.closedInterior = frame o X Y '' s)
    (hq : IsCompact q) (hc : Convex ℝ q) (hpos : 0 < volume.real q)
    (φ ψ : XY → XY) (hφψ : ∀ z, φ (ψ z) = z) (hψφ : ∀ z, ψ (φ z) = z)
    (hiso : ∀ z w, dist (frame o X Y (φ z)) (frame o X Y (φ w)) =
      dist (frame o X Y z) (frame o X Y w))
    (hsub : q ⊆ s) (himg : ∀ z ∈ q, φ z ∈ s)
    {α β κ : ℝ} (hαβ : 0 < α ^ 2 + β ^ 2)
    (hlo : ∀ z ∈ q, α * z.1 + β * z.2 ≤ κ)
    (hhi : ∀ z ∈ q, κ ≤ α * (φ z).1 + β * (φ z).2) :
    ∃ p : Packing T, coverage p = 2 * volume.real q / volume.real s := by
  have hj := jac_pos_of_image hT
  have hbij := frame_bijective o hj
  have hg := frameMotion_frame o X Y hj φ ψ hφψ hψφ hiso
  have himage : frameMotion o X Y hj φ ψ hφψ hψφ hiso '' (frame o X Y '' q) =
      frame o X Y '' (φ '' q) := by
    rw [image_image, image_image]
    simp only [hg]
  refine ⟨⟨frame o X Y '' q, frameMotion o X Y hj φ ψ hφψ hψφ hiso,
    hq.image (frame_continuous o X Y), frame_convex o X Y hc, ?_, ?_, ?_, ?_⟩, ?_⟩
  · apply convex_interior_nonempty (frame_convex o X Y hc)
    rw [frame_area]
    exact mul_pos hj hpos
  · rw [hT]
    exact image_mono hsub
  · rw [himage, hT]
    exact image_mono (by rintro _ ⟨z, hz, rfl⟩; exact himg z hz)
  · rw [himage, Set.disjoint_left]
    intro p hp1 hp2
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hp1 hp2
    obtain ⟨ε₁, hε₁, hb₁⟩ := hp1
    obtain ⟨ε₂, hε₂, hb₂⟩ := hp2
    obtain ⟨z, rfl⟩ := hbij.2 p
    set W : Plane := α • X + β • Y
    set ε := min ε₁ ε₂
    have hε : 0 < ε := lt_min hε₁ hε₂
    set t := ε / (2 * (‖W‖ + 1))
    have ht : 0 < t := by positivity
    have hsmall : ‖t • W‖ < ε := by
      rw [norm_smul, Real.norm_of_nonneg ht.le]
      have hW := norm_nonneg W
      calc t * ‖W‖ ≤ ε / 2 := by
            unfold t
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
        _ < ε := by linarith
    have hn₁ : frame o X Y (z + t • (α, β)) ∈ frame o X Y '' q := by
      apply hb₁
      rw [frame_add, mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hsmall.trans_le (min_le_left _ _)
    have hn₂ : frame o X Y (z + (-t) • (α, β)) ∈ frame o X Y '' (φ '' q) := by
      apply hb₂
      rw [frame_add, mem_ball, dist_eq_norm, add_sub_cancel_left, neg_smul, norm_neg]
      exact hsmall.trans_le (min_le_right _ _)
    obtain ⟨z₁, hz₁, he₁⟩ := hn₁
    obtain ⟨z₂, ⟨z₃, hz₃, rfl⟩, he₂⟩ := hn₂
    have e₁ := hbij.1 he₁
    have e₂ := hbij.1 he₂
    have h₁ := hlo z₁ hz₁
    have h₂ := hhi z₃ hz₃
    rw [e₁] at h₁
    rw [e₂] at h₂
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h₁ h₂
    nlinarith [mul_pos ht hαβ]
  · exact coverage_frame _ hT rfl

end
end VibeMath

-- From VibeMath/Polygon.lean

/-!
# Polygons in coordinates

Closed half-planes, relabelled frames, frame distances, and areas of polygons whose
horizontal sections are intervals with affine endpoints on consecutive height ranges.
-/

namespace VibeMath
noncomputable section
open MeasureTheory Set OMA.S_mo_352563

/-- The closed half-plane `α x + β y ≤ c`. -/
def hp (α β c : ℝ) : Set XY := {z | α * z.1 + β * z.2 ≤ c}

lemma mem_hp {α β c : ℝ} {z : XY} : z ∈ hp α β c ↔ α * z.1 + β * z.2 ≤ c := Iff.rfl

lemma hp_convex (α β c : ℝ) : Convex ℝ (hp α β c) :=
  convex_halfSpace_le (f := fun z : XY ↦ α * z.1 + β * z.2)
    ⟨fun x y ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring,
      fun a x ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring⟩ c

lemma hp_closed (α β c : ℝ) : IsClosed (hp α β c) :=
  isClosed_le (by fun_prop) continuous_const

lemma compact_of_box {q : Set XY} (hq : IsClosed q) {a b c e : ℝ}
    (h : ∀ z ∈ q, z.1 ∈ Icc a b ∧ z.2 ∈ Icc c e) : IsCompact q :=
  (isCompact_Icc (a := ((a, c) : XY)) (b := (b, e))).of_isClosed_subset hq fun z hz ↦
    ⟨⟨(h z hz).1.1, (h z hz).2.1⟩, ⟨(h z hz).1.2, (h z hz).2.2⟩⟩

/-- Squared inner products in coordinates. -/
def gram (U V : Plane) : ℝ := U 0 * V 0 + U 1 * V 1

lemma frame_dist_sq (o X Y : Plane) (z w : XY) :
    dist (frame o X Y z) (frame o X Y w) ^ 2 =
      (z.1 - w.1) ^ 2 * gram X X + 2 * (z.1 - w.1) * (z.2 - w.2) * gram X Y +
        (z.2 - w.2) ^ 2 * gram Y Y := by
  rw [plane_dist_sq]
  simp only [frame, gram, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma dist_eq_of_sq {a b c e : Plane} (h : dist a b ^ 2 = dist c e ^ 2) :
    dist a b = dist c e :=
  (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).mp h

/-- Two frames describing the same set, related by an explicit change of coordinates. -/
lemma frame_image_eq {o X Y o' X' Y' : Plane} {S S' : Set XY} (f g : XY → XY)
    (hf : ∀ z, frame o' X' Y' (f z) = frame o X Y z) (hfg : ∀ w, f (g w) = w)
    (hS : ∀ z, z ∈ S ↔ f z ∈ S') :
    frame o X Y '' S = frame o' X' Y' '' S' := by
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨f z, (hS z).1 hz, hf z⟩
  · rintro ⟨w, hw, rfl⟩
    refine ⟨g w, (hS (g w)).2 (by rwa [hfg]), ?_⟩
    rw [← hf, hfg]

lemma wedge_cycle (A B C : Plane) :
    frame A (B - A) (C - A) '' wedge = frame B (C - B) (A - B) '' wedge := by
  apply frame_image_eq (fun z ↦ (z.2, 1 - z.1 - z.2)) (fun w ↦ (1 - w.1 - w.2, w.1))
  · intro z
    ext i
    simp only [frame, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  · intro w
    ext; simp only []; ring
  · intro z
    simp only [wedge, mem_ofPred_eq]
    constructor
    · rintro ⟨h₁, h₂, h₃⟩
      exact ⟨h₂, by linarith, by linarith⟩
    · rintro ⟨h₁, h₂, h₃⟩
      exact ⟨by linarith, h₁, by linarith⟩

lemma wedge_swap (A B C : Plane) :
    frame A (B - A) (C - A) '' wedge = frame A (C - A) (B - A) '' wedge := by
  apply frame_image_eq (fun z ↦ (z.2, z.1)) (fun w ↦ (w.2, w.1))
  · intro z
    simp only [frame]
    abel
  · intro w
    rfl
  · intro z
    simp only [wedge, mem_ofPred_eq]
    constructor
    · rintro ⟨h₁, h₂, h₃⟩
      exact ⟨h₂, h₁, by linarith⟩
    · rintro ⟨h₁, h₂, h₃⟩
      exact ⟨h₂, h₁, by linarith⟩

/-- An affine function nonpositive at both ends of an interval is nonpositive on it. -/
lemma affine_le {A B a b y : ℝ} (hy : y ∈ Icc a b) (ha : A * a + B ≤ 0)
    (hb : A * b + B ≤ 0) : A * y + B ≤ 0 := by
  rcases le_total 0 A with h | h
  · nlinarith [mul_le_mul_of_nonneg_left hy.2 h]
  · nlinarith [mul_le_mul_of_nonpos_left hy.1 h]

lemma length_eq {q : Set XY} {y lo hi : ℝ} (hle : lo ≤ hi)
    (h : ∀ x, (x, y) ∈ q ↔ lo ≤ x ∧ x ≤ hi) : lengthAt (Prod.swap ⁻¹' q) y = hi - lo := by
  have he : sectionAt (Prod.swap ⁻¹' q) y = Icc lo hi := by
    ext x
    exact h x
  rw [lengthAt, he, Real.volume_real_Icc_of_le hle]

lemma piece_integral {f : ℝ → ℝ} {a b m c : ℝ} (hab : a ≤ b)
    (hs : ∀ y ∈ Icc a b, f y = m * y + c) :
    ∫ y in a..b, f y = m * ((b ^ 2 - a ^ 2) / 2) + (b - a) * c := by
  rw [intervalIntegral.integral_congr (g := fun y ↦ m * y + c)
    (fun y hy ↦ hs y (by rwa [uIcc_of_le hab] at hy)), affine_integral]

lemma swap_compact {q : Set XY} (hq : IsCompact q) : IsCompact (Prod.swap ⁻¹' q) :=
  (Homeomorph.prodComm ℝ ℝ).isCompact_preimage.mpr hq

/-- Area of a region with an affine section length. -/
lemma area_one {q : Set XY} (hq : IsCompact q) {y₀ y₁ : ℝ} (h₀ : y₀ ≤ y₁)
    (hy : ∀ z ∈ q, z.2 ∈ Icc y₀ y₁) {m₁ c₁ : ℝ}
    (s₁ : ∀ y ∈ Icc y₀ y₁, lengthAt (Prod.swap ⁻¹' q) y = m₁ * y + c₁) :
    volume.real q = m₁ * ((y₁ ^ 2 - y₀ ^ 2) / 2) + (y₁ - y₀) * c₁ := by
  rw [horizontal_area hq h₀ hy, piece_integral h₀ s₁]

/-- Area of a region whose section length is affine on three consecutive ranges. -/
lemma area_three {q : Set XY} (hq : IsCompact q) {y₀ y₁ y₂ y₃ : ℝ}
    (h₀ : y₀ ≤ y₁) (h₁ : y₁ ≤ y₂) (h₂ : y₂ ≤ y₃) (hy : ∀ z ∈ q, z.2 ∈ Icc y₀ y₃)
    {m₁ c₁ m₂ c₂ m₃ c₃ : ℝ}
    (s₁ : ∀ y ∈ Icc y₀ y₁, lengthAt (Prod.swap ⁻¹' q) y = m₁ * y + c₁)
    (s₂ : ∀ y ∈ Icc y₁ y₂, lengthAt (Prod.swap ⁻¹' q) y = m₂ * y + c₂)
    (s₃ : ∀ y ∈ Icc y₂ y₃, lengthAt (Prod.swap ⁻¹' q) y = m₃ * y + c₃) :
    volume.real q = (m₁ * ((y₁ ^ 2 - y₀ ^ 2) / 2) + (y₁ - y₀) * c₁) +
      (m₂ * ((y₂ ^ 2 - y₁ ^ 2) / 2) + (y₂ - y₁) * c₂) +
      (m₃ * ((y₃ ^ 2 - y₂ ^ 2) / 2) + (y₃ - y₂) * c₃) := by
  rw [horizontal_area hq (h₀.trans (h₁.trans h₂)) hy]
  have hint := (section_integral (swap_compact hq)).1
  have hi (a b : ℝ) : IntervalIntegrable (lengthAt (Prod.swap ⁻¹' q)) volume a b :=
    hint.intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi y₀ y₁) (hi y₁ y₃),
    ← intervalIntegral.integral_add_adjacent_intervals (hi y₁ y₂) (hi y₂ y₃),
    piece_integral h₀ s₁, piece_integral h₁ s₂, piece_integral h₂ s₃]
  ring

end
end VibeMath

-- From VibeMath/Glide.lean

/-!
# The angle-bisector glide (Section 2.2)

In oblique coordinates along the two sides at a vertex, scaled to equal length, the
triangle is `u, v ≥ 0, u + v / r ≤ 1`. The pentagon below and its image under
`(u, v) ↦ (v, u + 2k)` are separated by `v - u = k` and cover `4 / (3 + r)` of the triangle.
-/

namespace VibeMath
noncomputable section
open MeasureTheory Set OMA.S_mo_352563

/-- The triangle `u, v ≥ 0, u + v / r ≤ 1`. -/
def glideTri (r : ℝ) : Set XY := hp (-1) 0 0 ∩ hp 0 (-1) 0 ∩ hp 1 (1 / r) 1

def glideK (r : ℝ) : ℝ := (r - 1) / (r + 3)
def glideM (r : ℝ) : ℝ := (r ^ 2 + r + 2) / (r + 3)
def glideV (r : ℝ) : ℝ := (r + 1) / (r + 3)

/-- The pentagon of the glide, with the redundant bound `v ≤ glideV r`. -/
def gliPiece (r : ℝ) : Set XY :=
  glideTri r ∩ hp 1 r (glideM r) ∩ hp (-1) 1 (glideK r) ∩ hp 0 1 (glideV r)

lemma mem_glideTri {r : ℝ} {z : XY} :
    z ∈ glideTri r ↔ 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 / r ≤ 1 := by
  have e : 1 / r * z.2 = z.2 / r := by ring
  simp only [glideTri, mem_inter_iff, mem_hp, e]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

lemma mem_gliPiece {r : ℝ} {z : XY} :
    z ∈ gliPiece r ↔ (0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 / r ≤ 1) ∧
      z.1 + r * z.2 ≤ glideM r ∧ z.2 - z.1 ≤ glideK r ∧ z.2 ≤ glideV r := by
  simp only [gliPiece, mem_inter_iff, mem_hp, mem_glideTri]
  constructor
  · rintro ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩
    exact ⟨h₁, by linarith, by linarith, by linarith⟩
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨⟨⟨h₁, by linarith⟩, by linarith⟩, by linarith⟩

lemma glideTri_closed (r : ℝ) : IsClosed (glideTri r) :=
  ((hp_closed _ _ _).inter (hp_closed _ _ _)).inter (hp_closed _ _ _)

lemma glideTri_convex (r : ℝ) : Convex ℝ (glideTri r) :=
  ((hp_convex _ _ _).inter (hp_convex _ _ _)).inter (hp_convex _ _ _)

lemma gliPiece_closed (r : ℝ) : IsClosed (gliPiece r) :=
  (((glideTri_closed r).inter (hp_closed _ _ _)).inter (hp_closed _ _ _)).inter
    (hp_closed _ _ _)

lemma gliPiece_convex (r : ℝ) : Convex ℝ (gliPiece r) :=
  (((glideTri_convex r).inter (hp_convex _ _ _)).inter (hp_convex _ _ _)).inter
    (hp_convex _ _ _)

lemma glideTri_area {r : ℝ} (hr : 0 < r) : volume.real (glideTri r) = r / 2 := by
  have hbox : ∀ z ∈ glideTri r, z.1 ∈ Icc (0 : ℝ) 1 ∧ z.2 ∈ Icc 0 r := by
    intro z hz
    obtain ⟨h₁, h₂, h₃⟩ := mem_glideTri.mp hz
    have h₄ : 0 ≤ z.2 / r := div_nonneg h₂ hr.le
    have h₅ : z.2 / r ≤ 1 := by linarith
    exact ⟨⟨h₁, by linarith⟩, h₂, (div_le_one hr).mp h₅⟩
  have hc := compact_of_box (glideTri_closed r) hbox
  rw [area_one hc hr.le (fun z hz ↦ (hbox z hz).2) (m₁ := -(1 / r)) (c₁ := 1)]
  · field_simp
    ring
  · intro y hy
    have hyr : y / r ≤ 1 := (div_le_one hr).mpr hy.2
    rw [length_eq (lo := 0) (hi := 1 - y / r) (by linarith)]
    · ring
    · intro x
      rw [mem_glideTri]
      simp only
      constructor
      · rintro ⟨h₁, -, h₃⟩
        exact ⟨h₁, by linarith⟩
      · rintro ⟨h₁, h₂⟩
        exact ⟨h₁, hy.1, by linarith⟩

section facts

variable {r : ℝ}

lemma glide_facts (hr : 1 ≤ r) :
    0 ≤ glideK r ∧ glideK r ≤ r / (r + 3) ∧ r / (r + 3) ≤ glideV r ∧
    (r - 1 / r) * (r / (r + 3)) = glideM r - 1 ∧ glideM r + glideK r = (1 + r) * glideV r ∧
    (1 + 1 / r) * (r / (r + 3)) = glideV r ∧ glideV r ≤ 1 + glideK r ∧
    glideM r + 2 * glideK r = r ∧ 0 ≤ r - 1 / r ∧ r / (r + 3) ≤ r := by
  have h3 : 0 < r + 3 := by linarith
  have hr0 : 0 < r := by linarith
  unfold glideK glideM glideV
  refine ⟨div_nonneg (by linarith) h3.le, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact div_le_div_of_nonneg_right (by linarith) h3.le
  · exact div_le_div_of_nonneg_right (by linarith) h3.le
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
  · rw [div_le_iff₀ h3]
    field_simp
    nlinarith
  · field_simp
    ring
  · rw [sub_nonneg, div_le_iff₀ hr0]
    nlinarith
  · rw [div_le_iff₀ h3]
    nlinarith

end facts

lemma gliPiece_box {r : ℝ} (hr : 1 ≤ r) :
    ∀ z ∈ gliPiece r, z.1 ∈ Icc (0 : ℝ) 1 ∧ z.2 ∈ Icc 0 (glideV r) := by
  intro z hz
  obtain ⟨⟨h₁, h₂, h₃⟩, -, -, h₆⟩ := mem_gliPiece.mp hz
  have : 0 ≤ z.2 / r := div_nonneg h₂ (by linarith)
  exact ⟨⟨h₁, by linarith⟩, h₂, h₆⟩

lemma gliPiece_compact {r : ℝ} (hr : 1 ≤ r) : IsCompact (gliPiece r) :=
  compact_of_box (gliPiece_closed r) (gliPiece_box hr)

lemma gliPiece_area {r : ℝ} (hr : 1 ≤ r) : volume.real (gliPiece r) = r / (r + 3) := by
  have hr0 : 0 < r := by linarith
  obtain ⟨hk0, hkm, hmV, hM1, hMk, h1k, hV1, -, hrr, hmr⟩ := glide_facts hr
  set k := glideK r
  set M := glideM r
  set V := glideV r
  set m := r / (r + 3)
  have hbox : ∀ z ∈ gliPiece r, z.1 ∈ Icc (0 : ℝ) 1 ∧ z.2 ∈ Icc 0 V := by
    intro z hz
    obtain ⟨⟨h₁, h₂, h₃⟩, -, -, h₆⟩ := mem_gliPiece.mp hz
    exact ⟨⟨h₁, by linarith [div_nonneg h₂ hr0.le]⟩, h₂, h₆⟩
  have hc := compact_of_box (gliPiece_closed r) hbox
  rw [area_three hc hk0 hkm hmV (fun z hz ↦ (hbox z hz).2) (m₁ := -(1 / r)) (c₁ := 1)
    (m₂ := -(1 + 1 / r)) (c₂ := 1 + k) (m₃ := -(1 + r)) (c₃ := M + k)]
  · unfold k M V m glideK glideM glideV
    field_simp
    ring
  · intro y hy
    have hyr : y / r ≤ 1 := (div_le_one hr0).mpr (by linarith [hy.2])
    have hprod := mul_le_mul_of_nonneg_left (hy.2.trans hkm) hrr
    rw [length_eq (lo := 0) (hi := 1 - y / r) (by linarith)]
    · ring
    · intro x
      rw [mem_gliPiece]
      simp only
      constructor
      · rintro ⟨⟨h₁, -, h₃⟩, -⟩
        exact ⟨h₁, by linarith⟩
      · rintro ⟨h₁, h₂⟩
        refine ⟨⟨h₁, hy.1, by linarith⟩, ?_, by linarith [hy.2], by linarith [hy.2]⟩
        have e : x + r * y = x + y / r + (r - 1 / r) * y := by field_simp; ring
        rw [e]
        linarith
  · intro y hy
    have hprod := mul_le_mul_of_nonneg_left hy.2 hrr
    have hprod' := mul_le_mul_of_nonneg_left hy.2 (show 0 ≤ 1 + 1 / r by positivity)
    have e₁ : y / r = (1 / r) * y := by ring
    rw [length_eq (lo := y - k) (hi := 1 - y / r) (by linarith)]
    · ring
    · intro x
      rw [mem_gliPiece]
      simp only
      constructor
      · rintro ⟨⟨-, -, h₃⟩, -, h₅, -⟩
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨h₁, h₂⟩
        refine ⟨⟨by linarith [hy.1], by linarith [hy.1], by linarith⟩, ?_, by linarith,
          by linarith [hy.2]⟩
        have e : x + r * y = x + y / r + (r - 1 / r) * y := by field_simp; ring
        rw [e]
        linarith
  · intro y hy
    have hprod := mul_le_mul_of_nonneg_left hy.1 hrr
    have hprod' := mul_le_mul_of_nonneg_left hy.2 (show 0 ≤ 1 + r by positivity)
    rw [length_eq (lo := y - k) (hi := M - r * y) (by nlinarith)]
    · ring
    · intro x
      rw [mem_gliPiece]
      simp only
      constructor
      · rintro ⟨-, h₄, h₅, -⟩
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨h₁, h₂⟩
        refine ⟨⟨by linarith [hy.1], by linarith [hy.1], ?_⟩, by linarith, by linarith,
          hy.2⟩
        have e : x + y / r = x + r * y - (r - 1 / r) * y := by field_simp; ring
        rw [e]
        linarith

/-- The glide motion in coordinates. -/
def glideMap (r : ℝ) (z : XY) : XY := (z.2, z.1 + 2 * glideK r)

def glideInv (r : ℝ) (z : XY) : XY := (z.2 - 2 * glideK r, z.1)

/-- The angle-bisector glide at a vertex `V` whose sides to `P` and `Q` have ratio `r ≥ 1`. -/
theorem glide_packing {T : Triangle} {V P Q : Plane} {r : ℝ} (hr : 1 ≤ r)
    (hT : T.closedInterior = frame V (P - V) (Q - V) '' wedge)
    (hlen : gram (Q - V) (Q - V) = r ^ 2 * gram (P - V) (P - V)) :
    ∃ p : Packing T, coverage p = 4 / (3 + r) := by
  have hr0 : 0 < r := by linarith
  obtain ⟨hk0, -, -, -, -, -, -, hM2, -, -⟩ := glide_facts hr
  set X := P - V
  set Y := r⁻¹ • (Q - V) with hY
  have hT' : T.closedInterior = frame V X Y '' glideTri r := by
    rw [hT]
    apply frame_image_eq (fun z ↦ (z.1, r * z.2)) (fun w ↦ (w.1, w.2 / r))
    · intro z
      have e : r * z.2 * r⁻¹ = z.2 := by field_simp
      simp only [frame, hY, smul_smul, e]
    · intro w
      ext
      · rfl
      · simp only
        field_simp
    · intro z
      rw [mem_glideTri]
      simp only [wedge, mem_ofPred_eq]
      have e : r * z.2 / r = z.2 := by field_simp
      rw [e]
      constructor
      · rintro ⟨h₁, h₂, h₃⟩
        exact ⟨h₁, mul_nonneg hr0.le h₂, h₃⟩
      · rintro ⟨h₁, h₂, h₃⟩
        exact ⟨h₁, nonneg_of_mul_nonneg_right (by linarith) hr0, h₃⟩
  have hgram : gram Y Y = gram X X := by
    simp only [hY, gram, PiLp.smul_apply, smul_eq_mul] at hlen ⊢
    field_simp
    linear_combination hlen
  have hiso : ∀ z w, dist (frame V X Y (glideMap r z)) (frame V X Y (glideMap r w)) =
      dist (frame V X Y z) (frame V X Y w) := by
    intro z w
    apply dist_eq_of_sq
    rw [frame_dist_sq, frame_dist_sq]
    simp only [glideMap]
    rw [hgram]
    ring
  have hpos : 0 < volume.real (gliPiece r) := by
    rw [gliPiece_area hr]
    positivity
  obtain ⟨p, hp⟩ := frame_packing hT' (gliPiece_compact hr) (gliPiece_convex r) hpos
    (glideMap r) (glideInv r)
    (fun z ↦ by simp [glideMap, glideInv]) (fun z ↦ by simp [glideMap, glideInv]) hiso
    (fun z hz ↦ (mem_gliPiece.mp hz).1 |> mem_glideTri.mpr)
    (fun z hz ↦ by
      obtain ⟨⟨h₁, h₂, -⟩, h₄, -, -⟩ := mem_gliPiece.mp hz
      rw [mem_glideTri]
      simp only [glideMap]
      refine ⟨h₂, by linarith, ?_⟩
      have e : z.2 + (z.1 + 2 * glideK r) / r = (z.1 + r * z.2 + 2 * glideK r) / r := by
        field_simp
        ring
      rw [e, div_le_one hr0]
      linarith)
    (α := -1) (β := 1) (κ := glideK r) (by norm_num)
    (fun z hz ↦ by
      obtain ⟨-, -, h₅, -⟩ := mem_gliPiece.mp hz
      linarith)
    (fun z hz ↦ by
      obtain ⟨-, -, h₅, -⟩ := mem_gliPiece.mp hz
      simp only [glideMap]
      linarith)
  refine ⟨p, ?_⟩
  rw [hp, gliPiece_area hr, glideTri_area hr0]
  field_simp
  ring

end
end VibeMath

-- From VibeMath/Rotate.lean

/-!
# The half-angle rotation (Section 2.3)

At a vertex with sides `1` and `b ≤ 1` and angle `θ`, take coordinates along the longer side
and along the bisector, both of the longer side's length. With `D = 2 cos (θ / 2)` the triangle
is `D x + y ≥ 0, y ≥ 0, x + p y ≤ 1` where `p = (1 + b) / (D b)`, and the rotation about the
vertex by `θ` composed with a translation, `(x, y) ↦ (k - y, x + D y - (1 + D) k)`, carries the
pentagon below to a copy on the other side of the line `x = k`.
-/

namespace VibeMath
noncomputable section
open MeasureTheory Set OMA.S_mo_352563

lemma gram_comm (U V : Plane) : gram U V = gram V U := by
  unfold gram
  ring

lemma gram_smul_left (c : ℝ) (U V : Plane) : gram (c • U) V = c * gram U V := by
  simp only [gram, PiLp.smul_apply, smul_eq_mul]
  ring

lemma gram_smul_right (c : ℝ) (U V : Plane) : gram U (c • V) = c * gram U V := by
  simp only [gram, PiLp.smul_apply, smul_eq_mul]
  ring

lemma gram_add_left (U V W : Plane) : gram (U + V) W = gram U W + gram V W := by
  simp only [gram, PiLp.add_apply]
  ring

lemma gram_add_right (U V W : Plane) : gram U (V + W) = gram U V + gram U W := by
  simp only [gram, PiLp.add_apply]
  ring

lemma gram_sub_left (U V W : Plane) : gram (U - V) W = gram U W - gram V W := by
  simp only [gram, PiLp.sub_apply]
  ring

lemma gram_sub_right (U V W : Plane) : gram U (V - W) = gram U V - gram U W := by
  simp only [gram, PiLp.sub_apply]
  ring

def rotN (D b : ℝ) : ℝ := (1 + b) ^ 2 + 2 * D * b
def rotK (D b : ℝ) : ℝ := D * b * (1 - b) / rotN D b
def rotP (D b : ℝ) : ℝ := (1 + b) / (D * b)
def rotM (D b : ℝ) : ℝ := D / (1 + b)
def rotL (D b : ℝ) : ℝ := 1 / rotP D b + (1 + rotM D b) * rotK D b
def rotZ (D b : ℝ) : ℝ := D * b * (1 + b) / rotN D b
def rotTop (D b : ℝ) : ℝ := D * b * (1 + b + D * b) / rotN D b

/-- The triangle `D x + y ≥ 0, y ≥ 0, x + p y ≤ 1`. -/
def rotTri (D b : ℝ) : Set XY := hp (-D) (-1) 0 ∩ hp 0 (-1) 0 ∩ hp 1 (rotP D b) 1

/-- The pentagon of the rotation, with the redundant bound `y ≤ rotTop D b`. -/
def rotPiece (D b : ℝ) : Set XY :=
  rotTri D b ∩ hp (-1) 0 (-rotK D b) ∩ hp (-1) (-D) (-((D + 1) * rotK D b)) ∩
    hp 1 (rotM D b) (rotL D b) ∩ hp 0 1 (rotTop D b)

lemma mem_rotTri {D b : ℝ} {z : XY} :
    z ∈ rotTri D b ↔ 0 ≤ D * z.1 + z.2 ∧ 0 ≤ z.2 ∧ z.1 + rotP D b * z.2 ≤ 1 := by
  simp only [rotTri, mem_inter_iff, mem_hp]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

lemma mem_rotPiece {D b : ℝ} {z : XY} :
    z ∈ rotPiece D b ↔ (0 ≤ D * z.1 + z.2 ∧ 0 ≤ z.2 ∧ z.1 + rotP D b * z.2 ≤ 1) ∧
      rotK D b ≤ z.1 ∧ (D + 1) * rotK D b ≤ z.1 + D * z.2 ∧
      z.1 + rotM D b * z.2 ≤ rotL D b ∧ z.2 ≤ rotTop D b := by
  simp only [rotPiece, mem_inter_iff, mem_hp, mem_rotTri]
  constructor
  · rintro ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩
    exact ⟨h₁, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h₁, h₂, h₃, h₄, h₅⟩
    exact ⟨⟨⟨⟨h₁, by linarith⟩, by linarith⟩, by linarith⟩, by linarith⟩

lemma rotTri_closed (D b : ℝ) : IsClosed (rotTri D b) :=
  ((hp_closed _ _ _).inter (hp_closed _ _ _)).inter (hp_closed _ _ _)

lemma rotTri_convex (D b : ℝ) : Convex ℝ (rotTri D b) :=
  ((hp_convex _ _ _).inter (hp_convex _ _ _)).inter (hp_convex _ _ _)

lemma rotPiece_closed (D b : ℝ) : IsClosed (rotPiece D b) :=
  ((((rotTri_closed D b).inter (hp_closed _ _ _)).inter (hp_closed _ _ _)).inter
    (hp_closed _ _ _)).inter (hp_closed _ _ _)

lemma rotPiece_convex (D b : ℝ) : Convex ℝ (rotPiece D b) :=
  ((((rotTri_convex D b).inter (hp_convex _ _ _)).inter (hp_convex _ _ _)).inter
    (hp_convex _ _ _)).inter (hp_convex _ _ _)

section facts

variable {D b : ℝ}

lemma rot_facts (hb0 : 0 < b) (hb1 : b ≤ 1) (hD : 0 < D) (ha : D ^ 2 * b < (1 + b) ^ 2) :
    0 ≤ rotK D b ∧ rotK D b ≤ rotZ D b ∧ rotZ D b ≤ rotTop D b ∧ 0 < rotP D b ∧
    0 ≤ rotM D b ∧ rotM D b < rotP D b ∧
    (rotP D b - rotM D b) * rotZ D b = 1 - rotL D b ∧
    rotP D b * rotTop D b = 1 - rotK D b ∧
    rotL D b - (D + 1) * rotK D b = rotTop D b ∧
    rotP D b * D = 1 + rotP D b * rotM D b ∧
    rotP D b * rotL D b = 1 + rotP D b * rotK D b + rotP D b * rotM D b * rotK D b ∧
    rotM D b < D := by
  have hb' : 0 < 1 + b := by linarith
  have hN : 0 < (1 + b) ^ 2 + 2 * D * b := by positivity
  have hDb : 0 < D * b := by positivity
  unfold rotL rotK rotZ rotTop rotP rotM rotN
  refine ⟨?_, ?_, ?_, by positivity, by positivity, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact div_nonneg (mul_nonneg hDb.le (by linarith)) hN.le
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hDb.le) hN.le
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hDb.le) hN.le
  · rw [div_lt_div_iff₀ hb' hDb]
    nlinarith
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
    ring
  · exact div_lt_self hD (by linarith)

end facts

section areas

variable {D b : ℝ}

lemma rotTri_box (hb0 : 0 < b) (hD : 0 < D) :
    ∀ z ∈ rotTri D b, z.1 ∈ Icc (-b) 1 ∧ z.2 ∈ Icc 0 (D * b) := by
  intro z hz
  obtain ⟨h₁, h₂, h₃⟩ := mem_rotTri.mp hz
  have hp0 : 0 < rotP D b := by unfold rotP; positivity
  have e : b * D * (z.1 + rotP D b * z.2) = b * D * z.1 + (1 + b) * z.2 := by
    unfold rotP
    field_simp
  have h₄ := mul_le_mul_of_nonneg_left h₃ (by positivity : (0 : ℝ) ≤ b * D)
  have h₅ := mul_nonneg hb0.le h₁
  have hy : z.2 ≤ D * b := by linarith
  have h₆ := mul_nonneg hp0.le h₂
  refine ⟨⟨?_, by linarith⟩, h₂, hy⟩
  have h₇ : 0 ≤ D * (z.1 + b) := by linarith
  linarith [nonneg_of_mul_nonneg_right h₇ hD]

lemma rotTri_area (hb0 : 0 < b) (hD : 0 < D) : volume.real (rotTri D b) = D * b / 2 := by
  have hc := compact_of_box (rotTri_closed D b) (rotTri_box hb0 hD)
  have hDb : 0 < D * b := by positivity
  rw [area_one hc hDb.le (fun z hz ↦ (rotTri_box hb0 hD z hz).2) (m₁ := -(1 / (D * b)))
    (c₁ := 1)]
  · field_simp
    ring
  · intro y hy
    have key : ∀ x, -(y / D) ≤ x ↔ 0 ≤ D * x + y := by
      intro x
      have e : D * x + y = D * (x + y / D) := by
        field_simp
      rw [e, mul_nonneg_iff_of_pos_left hD]
      constructor <;> intro h <;> linarith
    have hle : -(y / D) ≤ 1 - rotP D b * y := by
      rw [key]
      have e : b * (D * (1 - rotP D b * y) + y) = D * b - y := by
        unfold rotP
        field_simp
        ring
      exact nonneg_of_mul_nonneg_right (by rw [e]; linarith [hy.2]) hb0
    rw [length_eq hle]
    · unfold rotP
      field_simp
      ring
    · intro x
      rw [mem_rotTri, key]
      simp only
      constructor
      · rintro ⟨h₁, -, h₃⟩
        exact ⟨h₁, by linarith⟩
      · rintro ⟨h₁, h₂⟩
        exact ⟨h₁, hy.1, by linarith⟩

lemma rotPiece_box (hb0 : 0 < b) (hb1 : b ≤ 1) (hD : 0 < D) (ha : D ^ 2 * b < (1 + b) ^ 2) :
    ∀ z ∈ rotPiece D b, z.1 ∈ Icc (rotK D b) 1 ∧ z.2 ∈ Icc 0 (rotTop D b) := by
  obtain ⟨-, -, -, hp0, -⟩ := rot_facts hb0 hb1 hD ha
  intro z hz
  obtain ⟨⟨-, h₂, h₃⟩, h₄, -, -, h₇⟩ := mem_rotPiece.mp hz
  have := mul_nonneg hp0.le h₂
  exact ⟨⟨h₄, by linarith⟩, h₂, h₇⟩

lemma rotPiece_compact (hb0 : 0 < b) (hb1 : b ≤ 1) (hD : 0 < D)
    (ha : D ^ 2 * b < (1 + b) ^ 2) : IsCompact (rotPiece D b) :=
  compact_of_box (rotPiece_closed D b) (rotPiece_box hb0 hb1 hD ha)

lemma rotPiece_area (hb0 : 0 < b) (hb1 : b ≤ 1) (hD : 0 < D) (ha : D ^ 2 * b < (1 + b) ^ 2) :
    volume.real (rotPiece D b) = D ^ 2 * b ^ 2 / rotN D b := by
  obtain ⟨hk0, hkZ, hZT, hp0, hm0, hmp, hF8, hF9, hF10, -, -, hmD⟩ := rot_facts hb0 hb1 hD ha
  have hpm : 0 ≤ rotP D b - rotM D b := by linarith
  rw [area_three (rotPiece_compact hb0 hb1 hD ha) hk0 hkZ hZT
    (fun z hz ↦ (rotPiece_box hb0 hb1 hD ha z hz).2)
    (m₁ := D - rotM D b) (c₁ := rotL D b - (D + 1) * rotK D b)
    (m₂ := -rotM D b) (c₂ := rotL D b - rotK D b) (m₃ := -rotP D b) (c₃ := 1 - rotK D b)]
  · have hb' : 0 < 1 + b := by linarith
    have hN : 0 < (1 + b) ^ 2 + 2 * D * b := by positivity
    unfold rotL rotK rotZ rotTop rotP rotM rotN
    field_simp
    ring
  · intro y hy
    have h₁ := mul_nonneg (sub_nonneg.mpr hmD.le) hy.1
    have h₂ := mul_nonneg hD.le (sub_nonneg.mpr hy.2)
    have h₃ := mul_le_mul_of_nonneg_left (hy.2.trans hkZ) hpm
    rw [length_eq (lo := (D + 1) * rotK D b - D * y) (hi := rotL D b - rotM D b * y)
      (by linarith)]
    · ring
    · intro x
      rw [mem_rotPiece]
      simp only
      constructor
      · rintro ⟨-, -, h₅, h₆, -⟩
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨h₅, h₆⟩
        have hxk : rotK D b ≤ x := by linarith
        have h₇ := mul_nonneg hD.le (hk0.trans hxk)
        exact ⟨⟨by linarith [hy.1], hy.1, by linarith⟩, hxk, by linarith, by linarith,
          hy.2.trans (hkZ.trans hZT)⟩
  · intro y hy
    have h₁ := mul_le_mul_of_nonneg_left hy.2 hm0
    have h₂ := mul_le_mul_of_nonneg_left hZT hp0.le
    have h₃ := mul_le_mul_of_nonneg_left hy.2 hpm
    have h₄ := mul_le_mul_of_nonneg_left hy.1 hD.le
    have hy0 : 0 ≤ y := hk0.trans hy.1
    rw [length_eq (lo := rotK D b) (hi := rotL D b - rotM D b * y) (by linarith)]
    · ring
    · intro x
      rw [mem_rotPiece]
      simp only
      constructor
      · rintro ⟨-, h₅, -, h₆, -⟩
        exact ⟨h₅, by linarith⟩
      · rintro ⟨h₅, h₆⟩
        have h₇ := mul_nonneg hD.le (hk0.trans h₅)
        exact ⟨⟨by linarith, hy0, by linarith⟩, h₅, by linarith, by linarith, hy.2.trans hZT⟩
  · intro y hy
    have h₁ := mul_le_mul_of_nonneg_left hy.2 hp0.le
    have h₂ := mul_le_mul_of_nonneg_left hy.1 hpm
    have h₄ := mul_le_mul_of_nonneg_left (hkZ.trans hy.1) hD.le
    have hy0 : 0 ≤ y := hk0.trans (hkZ.trans hy.1)
    rw [length_eq (lo := rotK D b) (hi := 1 - rotP D b * y) (by linarith)]
    · ring
    · intro x
      rw [mem_rotPiece]
      simp only
      constructor
      · rintro ⟨⟨-, -, h₃⟩, h₅, -⟩
        exact ⟨h₅, by linarith⟩
      · rintro ⟨h₅, h₆⟩
        have h₇ := mul_nonneg hD.le (hk0.trans h₅)
        exact ⟨⟨by linarith, hy0, by linarith⟩, h₅, by linarith, by linarith, hy.2⟩

end areas

/-- The rotation in coordinates. -/
def rotMap (D b : ℝ) (z : XY) : XY := (rotK D b - z.2, z.1 + D * z.2 - (1 + D) * rotK D b)

def rotInv (D b : ℝ) (z : XY) : XY := (z.2 + D * z.1 + rotK D b, rotK D b - z.1)

/-- The half-angle rotation at a vertex `V` with sides `X` and `b • W`, where `|W| = |X|`,
`b ≤ 1` and `D |X| = |X + W|`. -/
theorem rotation_packing {T : Triangle} {V X W : Plane} {D b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hD : 0 < D) (ha : D ^ 2 * b < (1 + b) ^ 2)
    (hT : T.closedInterior = frame V X (b • W) '' wedge)
    (hWW : gram W W = gram X X) (hDX : D ^ 2 * gram X X = gram (X + W) (X + W)) :
    ∃ p : Packing T, coverage p = 4 * D * b / ((1 + b) ^ 2 + 2 * D * b) := by
  obtain ⟨hk0, -, -, hp0, -, -, -, -, -, hF12, hF13, -⟩ := rot_facts hb0 hb1 hD ha
  have hDb : 0 < D * b := by positivity
  set Y : Plane := D⁻¹ • (X + W) with hY
  have hT' : T.closedInterior = frame V X Y '' rotTri D b := by
    rw [hT]
    apply frame_image_eq (fun z ↦ (z.1 - b * z.2, D * b * z.2))
      (fun w ↦ (w.1 + w.2 / D, w.2 / (D * b)))
    · intro z
      ext i
      simp only [frame, hY, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp
      ring
    · intro w
      ext
      · simp only
        field_simp
        ring
      · simp only
        field_simp
    · intro z
      rw [mem_rotTri]
      simp only [wedge, mem_ofPred_eq]
      have e₁ : D * (z.1 - b * z.2) + D * b * z.2 = D * z.1 := by ring
      have e₂ : z.1 - b * z.2 + rotP D b * (D * b * z.2) = z.1 + z.2 := by
        unfold rotP
        field_simp
        ring
      rw [e₁, e₂]
      constructor
      · rintro ⟨h₁, h₂, h₃⟩
        exact ⟨mul_nonneg hD.le h₁, mul_nonneg hDb.le h₂, h₃⟩
      · rintro ⟨h₁, h₂, h₃⟩
        exact ⟨nonneg_of_mul_nonneg_right h₁ hD, nonneg_of_mul_nonneg_right h₂ hDb, h₃⟩
  have hYY : gram Y Y = gram X X := by
    rw [hY, gram_smul_left, gram_smul_right, ← hDX]
    field_simp
  have hXW : 2 * gram X W = (D ^ 2 - 2) * gram X X := by
    rw [gram_add_left, gram_add_right, gram_add_right, gram_comm W X, hWW] at hDX
    linarith
  have hXY : gram X Y = D * gram X X / 2 := by
    rw [hY, gram_smul_right, gram_add_right]
    have e : gram X W = (D ^ 2 - 2) * gram X X / 2 := by linarith
    rw [e]
    field_simp
    ring
  have hiso : ∀ z w, dist (frame V X Y (rotMap D b z)) (frame V X Y (rotMap D b w)) =
      dist (frame V X Y z) (frame V X Y w) := by
    intro z w
    apply dist_eq_of_sq
    rw [frame_dist_sq, frame_dist_sq, hYY, hXY]
    simp only [rotMap]
    ring
  have hpos : 0 < volume.real (rotPiece D b) := by
    rw [rotPiece_area hb0 hb1 hD ha]
    unfold rotN
    positivity
  obtain ⟨p, hp⟩ := frame_packing hT' (rotPiece_compact hb0 hb1 hD ha) (rotPiece_convex D b)
    hpos (rotMap D b) (rotInv D b)
    (fun z ↦ by ext <;> simp only [rotMap, rotInv] <;> ring)
    (fun z ↦ by ext <;> simp only [rotMap, rotInv] <;> ring)
    hiso
    (fun z hz ↦ mem_rotTri.mpr (mem_rotPiece.mp hz).1)
    (fun z hz ↦ by
      obtain ⟨⟨-, h₂, -⟩, h₄, h₅, h₆, -⟩ := mem_rotPiece.mp hz
      rw [mem_rotTri]
      simp only [rotMap]
      refine ⟨by linarith, by linarith, ?_⟩
      have e : rotK D b - z.2 + rotP D b * (z.1 + D * z.2 - (1 + D) * rotK D b) =
          1 - rotP D b * (rotL D b - rotM D b * z.2 - z.1) := by
        linear_combination (z.2 - rotK D b) * hF12 + hF13
      rw [e]
      have := mul_nonneg hp0.le (show 0 ≤ rotL D b - rotM D b * z.2 - z.1 by linarith)
      linarith)
    (α := -1) (β := 0) (κ := -rotK D b) (by norm_num)
    (fun z hz ↦ by
      obtain ⟨-, h₄, -⟩ := mem_rotPiece.mp hz
      linarith)
    (fun z hz ↦ by
      obtain ⟨⟨-, h₂, -⟩, -⟩ := mem_rotPiece.mp hz
      simp only [rotMap]
      linarith)
  refine ⟨p, ?_⟩
  rw [hp, rotPiece_area hb0 hb1 hD ha, rotTri_area hb0 hD]
  unfold rotN
  field_simp
  ring

end
end VibeMath

-- From VibeMath/Reflect.lean

/-!
# The perpendicular reflection (Section 2.1)

In coordinates along the longest side and the altitude, the triangle is the tent
`0 ≤ y ≤ 1, t y ≤ x ≤ 1 - (1 - t) y` with `0 ≤ t ≤ 1 / 2`. With `c = 2 / (3 - 2 t)` the
quadrilateral `y ≥ 0, x ≥ t y, x ≥ c - 1 + (1 - t) y, x ≤ c / 2` has area `c / 4`, and it and
its mirror image in the line `x = c / 2` lie in the triangle. Together they cover the
fraction `c` of it.
-/

namespace VibeMath
noncomputable section
open MeasureTheory Set OMA.S_mo_352563

/-- Area of a region whose section length is affine on two consecutive ranges. -/
lemma area_two {q : Set XY} (hq : IsCompact q) {y₀ y₁ y₂ : ℝ}
    (h₀ : y₀ ≤ y₁) (h₁ : y₁ ≤ y₂) (hy : ∀ z ∈ q, z.2 ∈ Icc y₀ y₂)
    {m₁ c₁ m₂ c₂ : ℝ}
    (s₁ : ∀ y ∈ Icc y₀ y₁, lengthAt (Prod.swap ⁻¹' q) y = m₁ * y + c₁)
    (s₂ : ∀ y ∈ Icc y₁ y₂, lengthAt (Prod.swap ⁻¹' q) y = m₂ * y + c₂) :
    volume.real q = (m₁ * ((y₁ ^ 2 - y₀ ^ 2) / 2) + (y₁ - y₀) * c₁) +
      (m₂ * ((y₂ ^ 2 - y₁ ^ 2) / 2) + (y₂ - y₁) * c₂) := by
  rw [horizontal_area hq (h₀.trans h₁) hy]
  have hint := (section_integral (swap_compact hq)).1
  have hi (a b : ℝ) : IntervalIntegrable (lengthAt (Prod.swap ⁻¹' q)) volume a b :=
    hint.intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi y₀ y₁) (hi y₁ y₂),
    piece_integral h₀ s₁, piece_integral h₁ s₂]

lemma mem_tent {t : ℝ} {z : XY} :
    z ∈ tent t ↔ (0 ≤ z.2 ∧ z.2 ≤ 1) ∧ t * z.2 ≤ z.1 ∧ z.1 ≤ 1 - (1 - t) * z.2 :=
  Iff.rfl

def refC (t : ℝ) : ℝ := 2 / (3 - 2 * t)

/-- The quadrilateral of the reflection, with the redundant bound `y ≤ refC t`. -/
def refPiece (t : ℝ) : Set XY :=
  hp 0 (-1) 0 ∩ hp (-1) t 0 ∩ hp (-1) (1 - t) (1 - refC t) ∩ hp 1 0 (refC t / 2) ∩
    hp 0 1 (refC t)

lemma mem_refPiece {t : ℝ} {z : XY} :
    z ∈ refPiece t ↔ 0 ≤ z.2 ∧ t * z.2 ≤ z.1 ∧ refC t - 1 + (1 - t) * z.2 ≤ z.1 ∧
      z.1 ≤ refC t / 2 ∧ z.2 ≤ refC t := by
  simp only [refPiece, mem_inter_iff, mem_hp]
  constructor
  · rintro ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h₁, h₂, h₃, h₄, h₅⟩
    exact ⟨⟨⟨⟨by linarith, by linarith⟩, by linarith⟩, by linarith⟩, by linarith⟩

lemma refPiece_closed (t : ℝ) : IsClosed (refPiece t) :=
  ((((hp_closed _ _ _).inter (hp_closed _ _ _)).inter (hp_closed _ _ _)).inter
    (hp_closed _ _ _)).inter (hp_closed _ _ _)

lemma refPiece_convex (t : ℝ) : Convex ℝ (refPiece t) :=
  ((((hp_convex _ _ _).inter (hp_convex _ _ _)).inter (hp_convex _ _ _)).inter
    (hp_convex _ _ _)).inter (hp_convex _ _ _)

section facts

variable {t : ℝ}

lemma ref_facts (_ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) :
    0 < refC t ∧ refC t ≤ 1 ∧ refC t * (3 - 2 * t) = 2 := by
  have h3 : 0 < 3 - 2 * t := by linarith
  unfold refC
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_one h3]
    linarith
  · field_simp

lemma refPiece_box (ht0 : 0 ≤ t) (_ht : t ≤ 1 / 2) :
    ∀ z ∈ refPiece t, z.1 ∈ Icc (0 : ℝ) (refC t / 2) ∧ z.2 ∈ Icc 0 (refC t) := by
  intro z hz
  obtain ⟨h₁, h₂, -, h₄, h₅⟩ := mem_refPiece.mp hz
  have := mul_nonneg ht0 h₁
  exact ⟨⟨by linarith, h₄⟩, h₁, h₅⟩

lemma refPiece_compact (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) : IsCompact (refPiece t) :=
  compact_of_box (refPiece_closed t) (refPiece_box ht0 ht)

lemma refPiece_area (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) :
    volume.real (refPiece t) = refC t / 4 := by
  obtain ⟨hc0, hc1, hc⟩ := ref_facts ht0 ht
  have h2t : 0 ≤ 1 - 2 * t := by linarith
  have h1t : 0 ≤ 1 - t := by linarith
  rw [area_two (refPiece_compact ht0 ht) (by linarith : (0 : ℝ) ≤ refC t / 2)
    (by linarith : refC t / 2 ≤ refC t) (fun z hz ↦ (refPiece_box ht0 ht z hz).2)
    (m₁ := -t) (c₁ := refC t / 2) (m₂ := -(1 - t)) (c₂ := 1 - refC t / 2)]
  · linear_combination (-(refC t) / 8) * hc
  · intro y hy
    have h₁ := mul_le_mul_of_nonneg_left hy.2 h2t
    have h₂ := mul_le_mul_of_nonneg_left hy.2 ht0
    have h₃ := mul_le_mul_of_nonneg_right ht (by linarith : (0 : ℝ) ≤ refC t / 2)
    rw [length_eq (lo := t * y) (hi := refC t / 2) (by linarith)]
    · ring
    · intro x
      rw [mem_refPiece]
      simp only
      constructor
      · rintro ⟨-, h₅, -, h₇, -⟩
        exact ⟨h₅, h₇⟩
      · rintro ⟨h₅, h₆⟩
        exact ⟨hy.1, h₅, by linarith, h₆, by linarith [hy.2]⟩
  · intro y hy
    have h₁ := mul_le_mul_of_nonneg_left hy.1 h2t
    have h₂ := mul_le_mul_of_nonneg_left hy.2 h1t
    rw [length_eq (lo := refC t - 1 + (1 - t) * y) (hi := refC t / 2) (by linarith)]
    · ring
    · intro x
      rw [mem_refPiece]
      simp only
      constructor
      · rintro ⟨-, -, h₅, h₆, -⟩
        exact ⟨h₅, h₆⟩
      · rintro ⟨h₅, h₆⟩
        exact ⟨by linarith [hy.1], by linarith, h₅, h₆, hy.2⟩

end facts

/-- The reflection in the perpendicular `x = c / 2` of the longest side, in a frame whose
axes are orthogonal. -/
theorem reflection_packing {T : Triangle} {o X Y : Plane} {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ 1 / 2) (hT : T.closedInterior = frame o X Y '' tent t) (hXY : gram X Y = 0) :
    ∃ p : Packing T, coverage p = 2 / (3 - 2 * t) := by
  obtain ⟨hc0, hc1, hc⟩ := ref_facts ht0 ht
  have h3 : 0 < 3 - 2 * t := by linarith
  have hiso : ∀ z w, dist (frame o X Y (mirror (refC t) z))
      (frame o X Y (mirror (refC t) w)) = dist (frame o X Y z) (frame o X Y w) := by
    intro z w
    apply dist_eq_of_sq
    rw [frame_dist_sq, frame_dist_sq, hXY]
    simp only [mirror]
    ring
  have hpos : 0 < volume.real (refPiece t) := by
    rw [refPiece_area ht0 ht]
    positivity
  obtain ⟨p, hp⟩ := frame_packing hT (refPiece_compact ht0 ht) (refPiece_convex t) hpos
    (mirror (refC t)) (mirror (refC t))
    (fun z ↦ by simp [mirror]) (fun z ↦ by simp [mirror]) hiso
    (fun z hz ↦ by
      obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := mem_refPiece.mp hz
      rw [mem_tent]
      exact ⟨⟨h₁, by linarith⟩, h₂, by linarith⟩)
    (fun z hz ↦ by
      obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := mem_refPiece.mp hz
      rw [mem_tent]
      simp only [mirror]
      exact ⟨⟨h₁, by linarith⟩, by linarith, by linarith⟩)
    (α := 1) (β := 0) (κ := refC t / 2) (by norm_num)
    (fun z hz ↦ by
      obtain ⟨-, -, -, h₄, -⟩ := mem_refPiece.mp hz
      linarith)
    (fun z hz ↦ by
      obtain ⟨-, -, -, h₄, -⟩ := mem_refPiece.mp hz
      simp only [mirror]
      linarith)
  refine ⟨p, ?_⟩
  rw [hp, refPiece_area ht0 ht, area_tent ⟨ht0, by linarith⟩]
  unfold refC
  field_simp
  ring

end
end VibeMath

-- From VibeMath/Strict.lean

/-!
# Every triangle beats the cutoff, and the disproof

Label the triangle so that `|CA| ≤ |CB| ≤ |AB|`, scale `|AB|` to `1`, and put `C = (x, h)`
over the base. Theorem `strict_lower` says one of the four packings (the reflection, the
glides at `B` and `C`, and the rotation at `B`) beats `cutoff`. With the thin-triangle bound
this rules out a worst triangle.
-/

namespace VibeMath
noncomputable section
open MeasureTheory Set OMA.S_mo_352563

lemma gram_dist (U V : Plane) : gram (U - V) (U - V) = dist U V ^ 2 := by
  rw [plane_dist_sq]
  simp only [gram, PiLp.sub_apply]
  ring

lemma gram_self_nonneg (U : Plane) : 0 ≤ gram U U := by
  unfold gram
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

lemma lagrange (U V : Plane) : gram U U * gram V V = gram U V ^ 2 + cross U V ^ 2 := by
  unfold gram cross
  ring

/-- Relabel the vertices so that `|CA| ≤ |CB| ≤ |AB|`. -/
lemma normalize (T : Triangle) : ∃ A B C : Plane,
    T.closedInterior = frame A (B - A) (C - A) '' wedge ∧
    dist C A ≤ dist C B ∧ dist C B ≤ dist B A := by
  have r₀ : T.closedInterior =
      frame (T.points 0) (T.points 1 - T.points 0) (T.points 2 - T.points 0) '' wedge :=
    triangle_image T
  have r₁ := r₀.trans (wedge_cycle _ _ _)
  have r₂ := r₁.trans (wedge_cycle _ _ _)
  have r₃ := r₀.trans (wedge_swap _ _ _)
  have r₄ := r₁.trans (wedge_swap _ _ _)
  have r₅ := r₂.trans (wedge_swap _ _ _)
  have e₁ := dist_comm (T.points 0) (T.points 1)
  have e₂ := dist_comm (T.points 0) (T.points 2)
  have e₃ := dist_comm (T.points 1) (T.points 2)
  rcases le_total (dist (T.points 0) (T.points 1)) (dist (T.points 0) (T.points 2))
    with h1 | h1 <;>
  rcases le_total (dist (T.points 0) (T.points 2)) (dist (T.points 1) (T.points 2))
    with h2 | h2 <;>
  rcases le_total (dist (T.points 0) (T.points 1)) (dist (T.points 1) (T.points 2))
    with h3 | h3
  · exact ⟨_, _, _, r₁, by linarith, by linarith⟩
  · exact ⟨_, _, _, r₁, by linarith, by linarith⟩
  · exact ⟨_, _, _, r₃, by linarith, by linarith⟩
  · exact ⟨_, _, _, r₂, by linarith, by linarith⟩
  · exact ⟨_, _, _, r₅, by linarith, by linarith⟩
  · exact ⟨_, _, _, r₀, by linarith, by linarith⟩
  · exact ⟨_, _, _, r₄, by linarith, by linarith⟩
  · exact ⟨_, _, _, r₄, by linarith, by linarith⟩

/-- Every triangle has a packing covering more than `cutoff`. -/
theorem strict (T : Triangle) : ∃ p : Packing T, cutoff < coverage p := by
  obtain ⟨A, B, C, hT, hCA, hCB⟩ := normalize T
  have hq : cross (B - A) (C - A) ≠ 0 := by
    have h := jac_pos_of_image hT
    rw [jac_eq] at h
    exact abs_pos.mp h
  obtain ⟨G, hG⟩ : ∃ g, gram (B - A) (B - A) = g := ⟨_, rfl⟩
  obtain ⟨gA, hgA⟩ : ∃ g, gram (C - A) (C - A) = g := ⟨_, rfl⟩
  obtain ⟨gB, hgB⟩ : ∃ g, gram (C - B) (C - B) = g := ⟨_, rfl⟩
  obtain ⟨pr, hpr⟩ : ∃ g, gram (C - A) (B - A) = g := ⟨_, rfl⟩
  obtain ⟨q, hq'⟩ : ∃ g, cross (B - A) (C - A) = g := ⟨_, rfl⟩
  rw [hq'] at hq
  have hL : G * gA = pr ^ 2 + q ^ 2 := by
    rw [← hG, ← hgA, ← hpr, ← hq', lagrange, gram_comm (B - A) (C - A)]
  have hBA : gB = gA - 2 * pr + G := by
    rw [← hG, ← hgA, ← hgB, ← hpr]
    simp only [gram, PiLp.sub_apply]
    ring
  have hGG : gram (A - B) (A - B) = G := by
    rw [← hG]
    simp only [gram, PiLp.sub_apply]
    ring
  have hAB : gram (A - B) (C - B) = G - pr := by
    rw [← hG, ← hpr]
    simp only [gram, PiLp.sub_apply]
    ring
  have hBC : gram (B - C) (B - C) = gB := by
    rw [← hgB]
    simp only [gram, PiLp.sub_apply]
    ring
  have hAC : gram (A - C) (A - C) = gA := by
    rw [← hgA]
    simp only [gram, PiLp.sub_apply]
    ring
  have hG0 : 0 ≤ G := hG ▸ gram_self_nonneg _
  have hgA0 : 0 ≤ gA := hgA ▸ gram_self_nonneg _
  have hq2 : 0 < q ^ 2 := lt_of_le_of_ne (sq_nonneg q) (Ne.symm (pow_ne_zero 2 hq))
  have hpos : 0 < G * gA := by
    rw [hL]
    linarith [sq_nonneg pr]
  have hGp : 0 < G := pos_of_mul_pos_left hpos hgA0
  have hgAp : 0 < gA := pos_of_mul_pos_right hpos hG0
  have hAB' : gA ≤ gB := by
    rw [← hgA, ← hgB, gram_dist, gram_dist]
    exact pow_le_pow_left₀ dist_nonneg hCA 2
  have hBB' : gB ≤ G := by
    rw [← hG, ← hgB, gram_dist, gram_dist]
    exact pow_le_pow_left₀ dist_nonneg hCB 2
  -- the shape parameters
  obtain ⟨x, hx⟩ : ∃ x, x = pr / G := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = |q| / G := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = Real.sqrt (gA / G) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = Real.sqrt (gB / G) := ⟨_, rfl⟩
  have ha2 : a ^ 2 = gA / G := by
    rw [ha]
    exact Real.sq_sqrt (div_nonneg hgA0 hG0)
  have hb2 : b ^ 2 = gB / G := by
    rw [hb]
    exact Real.sq_sqrt (div_nonneg (hgA0.trans hAB') hG0)
  have ha0 : 0 < a := by
    rw [ha]
    exact Real.sqrt_pos.mpr (div_pos hgAp hGp)
  have hab : a ≤ b := by
    rw [ha, hb]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hAB' hG0)
  have hb1 : b ≤ 1 := by
    rw [hb, ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt ((div_le_one hGp).mpr hBB')
  have hb0 : 0 < b := ha0.trans_le hab
  have hgA' : gA = a ^ 2 * G := by
    rw [ha2]
    field_simp
  have hgB' : gB = b ^ 2 * G := by
    rw [hb2]
    field_simp
  have hxh : x ^ 2 + h ^ 2 = gA / G := by
    rw [hx, hh, div_pow, div_pow, sq_abs, ← add_div, ← hL,
      div_eq_div_iff (by positivity) hGp.ne']
    ring
  have hA : a ^ 2 = x ^ 2 + h ^ 2 := ha2.trans hxh.symm
  have hB : b ^ 2 = (1 - x) ^ 2 + h ^ 2 := by
    have e : (1 - x) ^ 2 + h ^ 2 = 1 - 2 * x + (x ^ 2 + h ^ 2) := by ring
    rw [e, hxh, hb2, hx, hBA]
    field_simp
    ring
  have hx' : x ≤ 1 / 2 := by
    rw [hx, div_le_iff₀ hGp]
    linarith
  have hx0 : 0 ≤ x := by
    rw [hx]
    exact div_nonneg (by linarith) hG0
  have hh0 : 0 < h := by
    rw [hh]
    exact div_pos (abs_pos.mpr hq) hGp
  -- the rotation parameter `D = 2 cos (B / 2)`
  have hDb : 0 < (1 + b) ^ 2 - a ^ 2 := by
    have e : (1 + b) ^ 2 - a ^ 2 = (1 + b - a) * (1 + b + a) := by ring
    rw [e]
    exact mul_pos (by linarith) (by linarith)
  obtain ⟨D, hD⟩ : ∃ D, D = Real.sqrt (((1 + b) ^ 2 - a ^ 2) / b) := ⟨_, rfl⟩
  have hD2 : D ^ 2 = ((1 + b) ^ 2 - a ^ 2) / b := by
    rw [hD]
    exact Real.sq_sqrt (div_nonneg hDb.le hb0.le)
  have hD0 : 0 < D := by
    rw [hD]
    exact Real.sqrt_pos.mpr (div_pos hDb hb0)
  obtain ⟨z, hz⟩ : ∃ z, z = D * b / (1 + b) ^ 2 := ⟨_, rfl⟩
  have hz0 : 0 ≤ z := by
    rw [hz]
    positivity
  have hz2 : z ^ 2 * (1 + b) ^ 4 = b * ((1 + b) ^ 2 - a ^ 2) := by
    rw [hz, div_pow, mul_pow, hD2]
    field_simp
  rcases strict_lower a b x h z ha0 hab hx' hh0 hA hB hz0 hz2 with h1 | h1 | h1 | h1
  · -- the reflection in a perpendicular of `AB`
    have e : x • (B - A) + ((C - A) - x • (B - A)) = C - A := by abel
    obtain ⟨p, hp⟩ := reflection_packing (o := A) (X := B - A) (Y := (C - A) - x • (B - A))
      hx0 hx' (by rw [hT, ← tent_frame, e]) (by
        rw [gram_sub_right, gram_smul_right, gram_comm (B - A) (C - A), hpr, hG, hx,
          div_mul_cancel₀ pr hGp.ne', sub_self])
    exact ⟨p, by rw [hp]; exact h1⟩
  · -- the glide at `B`
    obtain ⟨p, hp⟩ := glide_packing (V := B) (P := C) (Q := A) (r := 1 / b)
      (one_le_one_div hb0 hb1) (hT.trans (wedge_cycle A B C)) (by
        rw [hGG, hgB, hgB']
        field_simp)
    refine ⟨p, ?_⟩
    rw [hp]
    convert h1 using 1
    field_simp
  · -- the glide at `C`
    obtain ⟨p, hp⟩ := glide_packing (V := C) (P := A) (Q := B) (r := b / a)
      ((one_le_div ha0).mpr hab) (hT.trans ((wedge_cycle A B C).trans (wedge_cycle B C A)))
      (by
        rw [hBC, hAC, hgB', hgA']
        field_simp)
    refine ⟨p, ?_⟩
    rw [hp]
    convert h1 using 1
    field_simp
  · -- the rotation at `B`
    obtain ⟨W, hW⟩ : ∃ W : Plane, W = b⁻¹ • (C - B) := ⟨_, rfl⟩
    have hbW : b • W = C - B := by
      rw [hW, smul_inv_smul₀ hb0.ne']
    have hWW : gram W W = gram (A - B) (A - B) := by
      rw [hW, gram_smul_left, gram_smul_right, hGG, hgB, hgB']
      field_simp
    have key : (1 + b) ^ 2 * G - a ^ 2 * G = 2 * b * G + 2 * (G - pr) := by
      linear_combination hBA - hgB' + hgA'
    have hDX : D ^ 2 * gram (A - B) (A - B) = gram ((A - B) + W) ((A - B) + W) := by
      rw [gram_add_left, gram_add_right, gram_add_right, gram_comm W (A - B), hWW, hGG, hW,
        gram_smul_right, hAB, hD2]
      field_simp
      linear_combination key
    have ha4 : D ^ 2 * b < (1 + b) ^ 2 := by
      rw [hD2, div_mul_cancel₀ _ hb0.ne']
      have := pow_pos ha0 2
      linarith
    obtain ⟨p, hp⟩ := rotation_packing (V := B) (X := A - B) (W := W) hb0 hb1 hD0 ha4
      (by rw [hbW]; exact hT.trans ((wedge_cycle A B C).trans (wedge_swap B C A))) hWW hDX
    refine ⟨p, ?_⟩
    rw [hp]
    convert h1 using 1
    rw [hz]
    field_simp

/-- There is no worst triangle. -/
theorem disproof : ¬ ∃ (best : (T : Triangle) → Packing T) (worst : Triangle),
    (∀ (T : Triangle) (p : Packing T), coverage p ≤ coverage (best T)) ∧
    (∀ T : Triangle, coverage (best worst) ≤ coverage (best T)) :=
  no_worst_of_bounds (fun p ↦ coverage p) strict thin

end
end VibeMath

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_352563.main) :=
  VibeMath.disproof
