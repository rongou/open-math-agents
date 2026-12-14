-- Proof adapted from reductions/mse-4781942.R1.lean (lefttosolve main); our change is total-mass H3 and its use in main.
-- Credit: @MBimrose
import OMAStatements.S_mse_4781942

namespace OMA.R_mse_4781942_R2

open OMA.S_mse_4781942 Real Filter Topology Finset

def H1 : Prop :=
  let visits (seed : ℤ) (band size : ℕ) :=
    (∑ index ∈ range size, if abs (abs (a seed (index + 1)) - (band : ℝ) * (2 * π)) < π / 2
      then (1 : ℝ) else 0) / size
  ∀ (seed : ℤ) (band : ℕ), Tendsto (visits seed band) atTop (𝓝 (limsup (visits 0 band) atTop))

def H2 : Prop :=
  ∀ (seed : ℤ) (eps : ℝ), 0 < eps → ∀ᶠ cutoff : ℕ in atTop, ∀ᶠ size : ℕ in atTop,
    (∑ index ∈ range size, if 0 < abs (cos (a seed index)) ∧
      abs (cos (a seed index)) < 1 / ((cutoff : ℝ) * (2 * π) + 3 * π / 2)
      then (1 : ℝ) else 0) / size < eps

/-- `H3` of this reduction: only the TOTAL seed-0 band mass is calibrated, not each band.

The merged reduction `mse-4781942.R1` asks the strictly stronger per-band statement
`∑_{band < cutoff+1} (weight band - width band) → 1/√(2π) - 1/2`; since its widths telescope to `1/2`
(`uniform_width_limit` in `mse-4781942.R1`), that statement implies this one, but not conversely:
only the total mass is pinned here, so a compensation between different bands is allowed.  The
band weights `weight band` are the limsup visit frequencies of the seed-0 orbit defined below. -/
def H3 : Prop :=
  let weight (band : ℕ) := limsup (fun size : ℕ =>
    (∑ index ∈ range size, if abs (abs (a 0 (index + 1)) - (band : ℝ) * (2 * π)) < π / 2
      then (1 : ℝ) else 0) / size) atTop
  Tendsto (fun cutoff : ℕ => ∑ band ∈ range (cutoff + 1), weight band)
    atTop (𝓝 (1 / sqrt (2 * π)))

lemma positive_in_band {angle : ℝ} {band : ℕ}
    (member : abs (angle - (band : ℝ) * (2 * π)) < π / 2) : 0 < cos angle := by
  rw [← cos_sub_nat_mul_two_pi angle band]
  exact cos_pos_of_mem_Ioo (abs_lt.mp member)

lemma band_unique {angle : ℝ} {first second : ℕ}
    (left : abs (angle - (first : ℝ) * (2 * π)) < π / 2)
    (right : abs (angle - (second : ℝ) * (2 * π)) < π / 2) : first = second := by
  obtain ⟨leftLo, leftHi⟩ := abs_lt.mp left
  obtain ⟨rightLo, rightHi⟩ := abs_lt.mp right
  by_contra distinct
  rcases lt_or_gt_of_ne distinct with less | more
  · have sep : (first : ℝ) + 1 ≤ (second : ℝ) := by exact_mod_cast less
    nlinarith only [leftHi, rightLo, mul_nonneg (sub_nonneg.mpr sep) pi_pos.le, pi_pos]
  · have sep : (second : ℝ) + 1 ≤ (first : ℝ) := by exact_mod_cast more
    nlinarith only [rightHi, leftLo, mul_nonneg (sub_nonneg.mpr sep) pi_pos.le, pi_pos]

lemma positive_cover {angle : ℝ} (nonneg : 0 ≤ angle) (positive : 0 < cos angle) (cutoff : ℕ)
    (near : angle ≤ (cutoff : ℝ) * (2 * π) + 3 * π / 2) :
    ∃ band ∈ range (cutoff + 1), abs (angle - (band : ℝ) * (2 * π)) < π / 2 := by
  induction cutoff with
  | zero =>
    refine ⟨0, by simp, ?_⟩
    simp only [Nat.cast_zero, zero_mul, sub_zero, abs_of_nonneg nonneg]
    by_contra! outside
    exact positive.not_ge (cos_nonpos_of_pi_div_two_le_of_le outside (by norm_num at near; linarith))
  | succ cutoff prev =>
    by_cases old : angle ≤ (cutoff : ℝ) * (2 * π) + 3 * π / 2
    · obtain ⟨band, hb, member⟩ := prev old
      exact ⟨band, mem_range.mpr (by have := mem_range.mp hb; omega), member⟩
    · refine ⟨cutoff + 1, mem_range.mpr (by omega), abs_lt.mpr ⟨?_, ?_⟩⟩
      · push_cast; linarith
      · by_contra! outside
        have upper : angle - ((cutoff + 1 : ℕ) : ℝ) * (2 * π) ≤ π + π / 2 := by linarith
        have impossible := cos_nonpos_of_pi_div_two_le_of_le outside upper
        rw [cos_sub_nat_mul_two_pi] at impossible
        exact positive.not_ge impossible

lemma reciprocal_tail {value edge : ℝ} (nonneg : 0 ≤ value) (edgePos : 0 < edge) :
    edge < 1 / value ↔ 0 < value ∧ value < 1 / edge := by
  rcases nonneg.eq_or_lt with zero | positive
  · simp [← zero, edgePos.not_gt]
  · rw [lt_div_iff₀ positive, lt_div_iff₀ edgePos, and_iff_right positive, mul_comm]

lemma zero_band {value : ℝ} (nonneg : 0 ≤ value) :
    abs (1 / value) < π / 2 ↔ value = 0 ∨ 2 / π < value := by
  rcases nonneg.eq_or_lt with zero | positive
  · simp [← zero, pi_pos]
  · rw [abs_of_nonneg (one_div_nonneg.mpr nonneg), div_lt_iff₀ positive,
      or_iff_right positive.ne', div_lt_iff₀ pi_pos]
    constructor <;> intro bound <;> linarith

lemma inverted_band {value center : ℝ} (nonneg : 0 ≤ value) (separated : π / 2 < center) :
    abs (1 / value - center) < π / 2 ↔
      1 / (center + π / 2) < value ∧ value < 1 / (center - π / 2) := by
  have lowerPos := sub_pos.mpr separated
  have centerPos : 0 < center := by linarith [pi_pos]
  have upperPos : 0 < center + π / 2 := by linarith [pi_pos]
  rcases nonneg.eq_or_lt with zero | positive
  · simp [← zero, abs_of_pos centerPos, not_lt_of_ge upperPos.le, separated.le]
  · have lower := (reciprocal_tail nonneg lowerPos).trans (and_iff_right positive)
    have upper : 1 / value < center + π / 2 ↔ 1 / (center + π / 2) < value := by
      rw [div_lt_iff₀ positive, div_lt_iff₀ upperPos, mul_comm]
    rw [abs_lt]
    constructor
    · rintro ⟨left, right⟩
      exact ⟨upper.mp (by linarith), lower.mp (by linarith)⟩
    · rintro ⟨left, right⟩
      exact ⟨by linarith [lower.mpr right], by linarith [upper.mpr left]⟩

lemma inverted_band_width (offset : ℕ) :
    1 / (((offset + 1 : ℕ) : ℝ) * (2 * π) - π / 2) - 1 / (((offset + 1 : ℕ) : ℝ) * (2 * π) + π / 2) =
      (2 / π) * (1 / (4 * (offset : ℝ) + 3) - 1 / (4 * (offset : ℝ) + 5)) := by
  have left : ((offset + 1 : ℕ) : ℝ) * (2 * π) - π / 2 = (4 * (offset : ℝ) + 3) * π / 2 := by push_cast; ring
  have right : ((offset + 1 : ℕ) : ℝ) * (2 * π) + π / 2 = (4 * (offset : ℝ) + 5) * π / 2 := by push_cast; ring
  rw [left, right]
  have posLeft : (0 : ℝ) < 4 * offset + 3 := by positivity
  have posRight : (0 : ℝ) < 4 * offset + 5 := by positivity
  field_simp [pi_ne_zero, posLeft.ne', posRight.ne']

lemma folded_transfer (seed : ℤ) (index : ℕ)
    (inside : 5 / 16 < abs (cos (a seed index)) ∧ abs (cos (a seed index)) < 10 / 31) :
    499 / 500 < abs (cos (a seed (index + 1))) := by
  let value := abs (cos (a seed index))
  change 5 / 16 < value ∧ value < 10 / 31 at inside
  have valuePos : 0 < value := by linarith [inside.1]
  have angleLo : (31 / 10 : ℝ) < 1 / value := (lt_div_iff₀ valuePos).mpr (by linarith [inside.2])
  have angleHi : 1 / value < (16 / 5 : ℝ) := (div_lt_iff₀ valuePos).mpr (by linarith [inside.1])
  let delta := 1 / value - π
  have left : 0 < delta + 3 / 50 := by dsimp [delta]; linarith only [angleLo, pi_lt_d2]
  have right : 0 < 3 / 50 - delta := by dsimp [delta]; linarith only [angleHi, pi_gt_d2]
  have square : delta ^ 2 < (3 / 50 : ℝ) ^ 2 := by nlinarith only [mul_pos left right]
  have cosine : 499 / 500 < cos delta := by linarith only [square, one_sub_sq_div_two_le_cos (x := delta)]
  rw [← cos_abs (a seed (index + 1))]
  simp only [a, abs_div, abs_one]
  change 499 / 500 < abs (cos (1 / value))
  exact cosine.trans_le (by dsimp [delta]; rw [cos_sub_pi]; exact neg_le_abs _)

lemma folded_not_uniform (seed : ℤ) :
    let value (index : ℕ) := abs (cos (a seed index))
    ¬ (Tendsto (fun size : ℕ => (∑ index ∈ range size,
        if 5 / 16 < value index ∧ value index < 10 / 31 then (1 : ℝ) else 0) / size)
        atTop (𝓝 (10 / 31 - 5 / 16)) ∧
       Tendsto (fun size : ℕ => (∑ index ∈ range size,
        if 499 / 500 < value index then (1 : ℝ) else 0) / size) atTop (𝓝 (1 / 500))) := by
  dsimp only
  rintro ⟨insideLimit, topLimit⟩
  let inside (index : ℕ) := if 5 / 16 < abs (cos (a seed index)) ∧ abs (cos (a seed index)) < 10 / 31
    then (1 : ℝ) else 0
  let top (index : ℕ) := if 499 / 500 < abs (cos (a seed index)) then (1 : ℝ) else 0
  have majorizes (index : ℕ) : inside index ≤ top (index + 1) := by
    dsimp only [inside, top]
    split_ifs with source destination
    · norm_num
    · exact False.elim (destination (folded_transfer seed index source))
    · norm_num
    · norm_num
  have inequality (size : ℕ) : (∑ index ∈ range size, inside index) / size ≤
      (∑ index ∈ range size, top index) / size + 1 / size := by
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg size)
    have counted := sum_le_sum (s := range size) (fun index _ => majorizes index)
    have telescope := (sum_range_succ' top size).symm.trans (sum_range_succ top size)
    have nonneg : 0 ≤ top 0 := by dsimp [top]; split_ifs <;> norm_num
    have bounded : top size ≤ 1 := by dsimp [top]; split_ifs <;> norm_num
    linarith
  have impossible := le_of_tendsto_of_tendsto' insideLimit
    (topLimit.add (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))) inequality
  norm_num at impossible

lemma pointwise_bracket (angle : ℝ) (nonneg : 0 ≤ angle) (cutoff : ℕ) :
    let retained := ∑ band ∈ range (cutoff + 1),
      if abs (angle - (band : ℝ) * (2 * π)) < π / 2 then (1 : ℝ) else 0
    retained ≤ (if 0 < cos angle then 1 else 0) ∧ (if 0 < cos angle then 1 else 0) ≤
      retained + (if (cutoff : ℝ) * (2 * π) + 3 * π / 2 < angle then 1 else 0) := by
  dsimp only
  rw [sum_ite_zero (range (cutoff + 1)) (fun band : ℕ => abs (angle - (band : ℝ) * (2 * π)) < π / 2)
    (fun _ _ _ _ left right => band_unique left right) (1 : ℝ)]
  by_cases found : ∃ band ∈ range (cutoff + 1), abs (angle - (band : ℝ) * (2 * π)) < π / 2
  · rw [if_pos found]
    obtain ⟨band, _, member⟩ := found
    rw [if_pos (positive_in_band member)]
    split_ifs <;> norm_num
  · rw [if_neg found]
    by_cases positive : 0 < cos angle
    · have far : (cutoff : ℝ) * (2 * π) + 3 * π / 2 < angle :=
        lt_of_not_ge (fun near => found (positive_cover nonneg positive cutoff near))
      simp [positive, far]
    · rw [if_neg positive]; split_ifs <;> norm_num

lemma empirical_bracket (phase : ℕ → ℝ) (nonneg : ∀ index, 0 ≤ phase index) (cutoff size : ℕ) :
    let kept := ∑ band ∈ range (cutoff + 1), (∑ index ∈ range size,
      if abs (phase index - (band : ℝ) * (2 * π)) < π / 2 then (1 : ℝ) else 0) / size
    let positive := (∑ index ∈ range size, if 0 < cos (phase index) then (1 : ℝ) else 0) / size
    let tail := (∑ index ∈ range size,
      if (cutoff : ℝ) * (2 * π) + 3 * π / 2 < phase index then (1 : ℝ) else 0) / size
    kept ≤ positive ∧ positive ≤ kept + tail := by
  dsimp only
  let piece (band index : ℕ) := if abs (phase index - (band : ℝ) * (2 * π)) < π / 2 then (1 : ℝ) else 0
  have swap : (∑ band ∈ range (cutoff + 1), (∑ index ∈ range size, piece band index) / size) =
      (∑ index ∈ range size, ∑ band ∈ range (cutoff + 1), piece band index) / size := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [swap, ← add_div, ← sum_add_distrib]
  constructor
  · exact div_le_div_of_nonneg_right (sum_le_sum (fun index _ =>
      (pointwise_bracket (phase index) (nonneg index) cutoff).1)) (Nat.cast_nonneg size)
  · exact div_le_div_of_nonneg_right (sum_le_sum (fun index _ =>
      (pointwise_bracket (phase index) (nonneg index) cutoff).2)) (Nat.cast_nonneg size)

lemma shift_two (scores : ℕ → ℝ) (bounds : ∀ index, 0 ≤ scores index ∧ scores index ≤ 1)
    (size : ℕ) : abs ((∑ index ∈ range size, scores index) / size -
      (∑ index ∈ range size, scores (index + 2)) / size) ≤ 2 / size := by
  have cancel (length : ℕ) : (∑ index ∈ range length, scores index) + scores length + scores (length + 1) =
      scores 0 + scores 1 + (∑ index ∈ range length, scores (index + 2)) := by
    induction length with
    | zero => simp
    | succ length prior =>
      rw [sum_range_succ, sum_range_succ]
      linarith
  rw [← sub_div, abs_div, abs_of_nonneg (show 0 ≤ (size : ℝ) from Nat.cast_nonneg size)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg size)
  exact abs_le.mpr ⟨by linarith [(bounds 0).1, (bounds 1).1, (bounds size).2,
    (bounds (size + 1)).2, cancel size], by linarith [(bounds 0).2, (bounds 1).2,
    (bounds size).1, (bounds (size + 1)).1, cancel size]⟩

lemma uniform_width_limit (width : ℕ → ℝ) (first : width 0 = 1 - 2 / π)
    (rest : ∀ offset : ℕ, width (offset + 1) =
      (2 / π) * (1 / (4 * (offset : ℝ) + 3) - 1 / (4 * (offset : ℝ) + 5))) :
    Tendsto (fun cutoff : ℕ => ∑ band ∈ range (cutoff + 1), width band) atTop (𝓝 (1 / 2)) := by
  let term (index : ℕ) := (-1 : ℝ) ^ index / (2 * (index : ℝ) + 1)
  have partialSum (cutoff : ℕ) : (∑ band ∈ range (cutoff + 1), width band) =
      1 - (2 / π) * (∑ index ∈ range (2 * cutoff + 1), term index) := by
    induction cutoff with
    | zero => simp [term, first]
    | succ cutoff prior =>
      have neg : (-1 : ℝ) ^ (2 * cutoff + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      have pos : (-1 : ℝ) ^ (2 * cutoff + 1 + 1) = 1 := by rw [pow_succ, neg]; norm_num
      rw [sum_range_succ width, prior, rest,
        show 2 * (cutoff + 1) + 1 = (2 * cutoff + 1 + 1) + 1 by omega,
        sum_range_succ term (2 * cutoff + 1 + 1), sum_range_succ term (2 * cutoff + 1)]
      simp only [term, neg, pos, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      ring_nf
  have divergent : Tendsto (fun cutoff : ℕ => 2 * cutoff + 1) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro bound
    exact ⟨bound, fun cutoff large => by omega⟩
  have leibniz : Tendsto (fun cutoff : ℕ => ∑ index ∈ range (2 * cutoff + 1), term index)
      atTop (𝓝 (π / 4)) := tendsto_sum_pi_div_four.comp divergent
  have benchmark : 1 - (2 / π) * (π / 4) = 1 / 2 := by field_simp [pi_ne_zero]; ring
  rw [show (fun cutoff : ℕ => ∑ band ∈ range (cutoff + 1), width band) = _ from funext partialSum,
    ← benchmark]
  exact tendsto_const_nhds.sub (tendsto_const_nhds.mul leibniz)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mse_4781942.main := by
  intro common tight skew seed
  let visits (start : ℤ) (band size : ℕ) := (∑ index ∈ range size,
    if abs (abs (a start (index + 1)) - (band : ℝ) * (2 * π)) < π / 2 then (1 : ℝ) else 0) / size
  let weight (band : ℕ) := limsup (visits 0 band) atTop
  let limit := 1 / sqrt (2 * π)
  have total : Tendsto (fun cutoff : ℕ => ∑ band ∈ range (cutoff + 1), weight band) atTop (𝓝 limit) :=
    skew
  let phase (index : ℕ) := abs (a seed (index + 1))
  let score (index : ℕ) := if 0 < a seed index then (1 : ℝ) else 0
  let ordinary (size : ℕ) := (∑ index ∈ range size, score index) / size
  let shifted (size : ℕ) := (∑ index ∈ range size, score (index + 2)) / size
  let tail (cutoff size : ℕ) := (∑ index ∈ range size, if 0 < abs (cos (a seed index)) ∧
    abs (cos (a seed index)) < 1 / ((cutoff : ℝ) * (2 * π) + 3 * π / 2) then (1 : ℝ) else 0) / size
  have bracket (cutoff size : ℕ) : (∑ band ∈ range (cutoff + 1), visits seed band size) ≤ shifted size ∧
      shifted size ≤ (∑ band ∈ range (cutoff + 1), visits seed band size) + tail cutoff size := by
    have signEq (index : ℕ) : (if 0 < cos (phase index) then (1 : ℝ) else 0) = score (index + 2) := by
      simp only [phase, score, show a seed (index + 2) = 1 / cos (a seed (index + 1)) from rfl,
        cos_abs, one_div, inv_pos]
    have tailEq (index : ℕ) : (cutoff : ℝ) * (2 * π) + 3 * π / 2 < phase index ↔
        0 < abs (cos (a seed index)) ∧ abs (cos (a seed index)) < 1 / ((cutoff : ℝ) * (2 * π) + 3 * π / 2) := by
      dsimp only [phase, a]
      rw [abs_div, abs_one]
      exact reciprocal_tail (abs_nonneg _) (by positivity)
    have both := empirical_bracket phase (fun index => abs_nonneg _) cutoff size
    dsimp only at both
    simp_rw [signEq, tailEq] at both
    exact both
  have original : Tendsto ordinary atTop (𝓝 limit) := by
    apply Metric.tendsto_nhds.mpr
    intro eps epsPos
    let tol := eps / 4
    have tolPos : 0 < tol := by dsimp [tol]; positivity
    obtain ⟨cutoff, mass, tailSmall⟩ := ((Metric.tendsto_nhds.mp total tol tolPos).and (tight seed tol tolPos)).exists
    have finiteLimit : Tendsto (fun size : ℕ => ∑ band ∈ range (cutoff + 1), visits seed band size) atTop
        (𝓝 (∑ band ∈ range (cutoff + 1), weight band)) :=
      tendsto_finsetSum _ (fun band _ => common seed band)
    have edgeLimit := tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)
    filter_upwards [Metric.tendsto_nhds.mp finiteLimit tol tolPos, tailSmall,
      Metric.tendsto_nhds.mp edgeLimit tol tolPos] with size bands tiny edges
    change tail cutoff size < tol at tiny
    rw [Real.dist_eq] at mass bands edges ⊢
    rw [sub_zero] at edges
    have endpoint : abs (ordinary size - shifted size) ≤ 2 / size := shift_two score
      (fun index => by dsimp [score]; split_ifs <;> norm_num) size
    obtain ⟨low, high⟩ := bracket cutoff size
    obtain ⟨massLow, massHigh⟩ := abs_lt.mp mass
    obtain ⟨bandsLow, bandsHigh⟩ := abs_lt.mp bands
    obtain ⟨left, right⟩ := abs_le.mp endpoint
    have edgeBound := (abs_lt.mp edges).2
    dsimp only [tol] at *
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  apply original.congr
  intro size
  dsimp only [ordinary]
  congr 1
  rw [card_filter, Nat.cast_sum]
  apply sum_congr rfl
  intro index _
  by_cases positive : 0 < a seed index <;> simp [score, positive]

end OMA.R_mse_4781942_R2
