import OMAStatements.S_oeis_a214923

-- uses note #88751
namespace OMA.R_oeis_a214923_R2

open Finset Filter OMA.S_oeis_a214923
open scoped Topology

theorem goldenBinaryIrrational : Irrational (Real.log Real.goldenRatio / Real.log 2) := by
  rintro ⟨rational, equal⟩
  have nonzero : (rational.den : ℝ) ≠ 0 := by exact_mod_cast rational.den_ne_zero
  have logNonzero : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  rw [Rat.cast_def] at equal
  have multiplied := (div_eq_div_iff nonzero logNonzero).mp equal
  have sameLogs : Real.log ((2 : ℝ) ^ rational.num) = Real.log (Real.goldenRatio ^ rational.den) := by
    rw [Real.log_zpow, Real.log_pow]; linarith
  have same := Real.log_injOn_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _) (pow_pos Real.goldenRatio_pos _) sameLogs
  have irrationalPower : Irrational (Real.goldenRatio ^ rational.den) := by
    obtain ⟨previous, shape⟩ := Nat.exists_eq_succ_of_ne_zero rational.den_ne_zero
    rw [shape, ← Real.goldenRatio_mul_fib_succ_add_fib]
    exact (Real.goldenRatio_irrational.mul_natCast (Nat.fib_pos.mpr (Nat.succ_pos _)).ne').add_natCast _
  apply irrationalPower
  exact ⟨(2 : ℚ) ^ rational.num, by simpa using same⟩

theorem rotationWidthsDense {angle lower upper : ℝ} (irrational : Irrational angle)
    (low : 0 ≤ lower) (high : upper ≤ 1) (gap : lower < upper) :
    ∃ step : ℤ, lower < Int.fract ((step : ℝ) * angle) ∧ Int.fract ((step : ℝ) * angle) < upper := by
  let project (value : ℝ) : AddCircle (1 : ℝ) := value
  have dense : DenseRange (fun step : ℤ => step • project angle) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using irrational)
  have openImage : IsOpen (project '' Set.Ioo lower upper) :=
    QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  obtain ⟨step, representative, inside, same⟩ := dense.exists_mem_open openImage
    (Set.Nonempty.image project (Set.nonempty_Ioo.mpr gap))
  have eqCircle : (↑(Int.fract ((step : ℝ) * angle)) : AddCircle (1 : ℝ)) = project representative := by
    rw [AddCircle.coe_fract, ← zsmul_eq_mul, AddCircle.coe_zsmul]
    exact same.symm
  have canonical : Int.fract ((step : ℝ) * angle) = representative :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ))
      ⟨Int.fract_nonneg _, by simpa using Int.fract_lt_one ((step : ℝ) * angle)⟩
      ⟨low.trans inside.1.le, by simpa using inside.2.trans_le high⟩).mp eqCircle
  exact ⟨step, canonical.symm ▸ inside⟩


set_option maxRecDepth 8192 in
theorem sixBitLogProduct : (∑ word ∈ Ico 32 64, (balance word : ℝ) * Real.log (((word : ℝ) + 1) / word)) =
    Real.log (((2 ^ 120 / 839627810491391983594064608696601289 : ℚ) : ℝ)) := by
  let ratio : ℚ := 2 ^ 120 / 839627810491391983594064608696601289
  have rationalProduct : (∏ word ∈ Ico (32 : ℕ) 64, (((word : ℚ) + 1) / word) ^ balance word) = ratio := by
    dsimp only [ratio]; decide +kernel
  have realProduct : (∏ word ∈ Ico (32 : ℕ) 64, (((word : ℝ) + 1) / word) ^ balance word) = (ratio : ℝ) := by
    simpa only [Rat.cast_prod, Rat.cast_zpow, Rat.cast_div, Rat.cast_add, Rat.cast_one, Rat.cast_natCast] using
      congrArg (fun value : ℚ => (value : ℝ)) rationalProduct
  change _ = Real.log (ratio : ℝ)
  rw [← realProduct, Real.log_prod]
  · simp [Real.log_zpow]
  · intro word member
    have lower : 0 < word := by have := (mem_Ico.mp member).1; omega
    exact zpow_ne_zero _ (div_ne_zero (by positivity) (by exact_mod_cast lower.ne'))

set_option maxRecDepth 8192 in
theorem sixBitMean :
    let mean := (∑ word ∈ Ico 32 64, (balance word : ℝ) * Real.log (((word : ℝ) + 1) / word)) / Real.log 2
    (53 : ℝ) / 80 < mean ∧ mean < 199 / 300 := by
  let ratio : ℚ := 2 ^ 120 / 839627810491391983594064608696601289
  have exactLog : (∑ word ∈ Ico 32 64, (balance word : ℝ) * Real.log (((word : ℝ) + 1) / word)) = Real.log (ratio : ℝ) := sixBitLogProduct
  have positive : 0 < (ratio : ℝ) := by dsimp [ratio]; norm_num
  have lowRat : (2 : ℚ) ^ 53 < ratio ^ 80 := by dsimp only [ratio]; decide +kernel
  have highRat : ratio ^ 300 < (2 : ℚ) ^ 199 := by dsimp only [ratio]; decide +kernel
  have low : (2 : ℝ) ^ 53 < (ratio : ℝ) ^ 80 := by exact_mod_cast lowRat
  have high : (ratio : ℝ) ^ 300 < (2 : ℝ) ^ 199 := by exact_mod_cast highRat
  have lowLog := Real.log_lt_log (by positivity : 0 < (2 : ℝ) ^ 53) low
  have highLog := Real.log_lt_log (pow_pos positive 300) high
  simp only [Real.log_pow, Nat.cast_ofNat] at lowLog highLog
  rw [exactLog]
  have logPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · apply (lt_div_iff₀ logPos).mpr
    field_simp; linarith only [lowLog]
  · apply (div_lt_iff₀ logPos).mpr
    field_simp; linarith only [highLog]

theorem floorWindow (position step : ℝ) :
    (⌊position + Int.fract step⌋ : ℝ) - ⌊position⌋ =
      Int.fract step + Int.fract position - Int.fract (position + step) := by
  have translate : position + step = (position + Int.fract step) + (⌊step⌋ : ℝ) :=
    (congrArg (position + ·) (Int.fract_add_floor step).symm).trans (add_assoc _ _ _).symm
  conv_rhs => rw [translate, Int.fract_add_intCast]
  simp only [Int.fract]
  ring

private theorem shiftError (orbit : ℕ → ℝ) (bounded : ∀ index, 0 ≤ orbit index ∧ orbit index ≤ 1)
    (step count : ℕ) : |∑ index ∈ range count, (orbit index - orbit (step + index))| ≤ step := by
  rw [sum_sub_distrib]
  have first := sum_range_add orbit count step
  have second := sum_range_add orbit step count
  rw [Nat.add_comm count step] at first
  have ends (offset : ℕ) : 0 ≤ ∑ index ∈ range step, orbit (offset + index) ∧
      (∑ index ∈ range step, orbit (offset + index)) ≤ step := by
    refine ⟨sum_nonneg (fun index _ => (bounded (offset + index)).1), ?_⟩
    calc
      _ ≤ ∑ _index ∈ range step, (1 : ℝ) := sum_le_sum fun index _ => (bounded (offset + index)).2
      _ = _ := by simp
  have before := ends 0
  simp only [Nat.zero_add] at before
  have after := ends count
  exact abs_le.mpr (by constructor <;> linarith)

theorem signedWindowDiscrepancy (angle start : ℝ) (shift : ℤ) (count : ℕ) :
    |(∑ index ∈ range count,
       ((⌊start + (index : ℝ) * angle + Int.fract ((shift : ℝ) * angle)⌋ : ℝ) - ⌊start + (index : ℝ) * angle⌋)) -
       count * Int.fract ((shift : ℝ) * angle)| ≤ shift.natAbs := by
  rw [show (∑ index ∈ range count,
      ((⌊start + (index : ℝ) * angle + Int.fract ((shift : ℝ) * angle)⌋ : ℝ) - ⌊start + (index : ℝ) * angle⌋)) =
      count * Int.fract ((shift : ℝ) * angle) + ∑ index ∈ range count,
        (Int.fract (start + (index : ℝ) * angle) - Int.fract (start + (index : ℝ) * angle + (shift : ℝ) * angle)) by
      simp_rw [floorWindow, add_sub_assoc, sum_add_distrib]; simp]
  rw [add_sub_cancel_left]
  have forward (origin : ℝ) (step : ℕ) :
      |∑ index ∈ range count, (Int.fract (origin + (index : ℝ) * angle) -
        Int.fract (origin + (index : ℝ) * angle + (step : ℝ) * angle))| ≤ step := by
    have estimate := shiftError (fun index : ℕ => Int.fract (origin + (index : ℝ) * angle))
      (fun index => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩) step count
    simpa only [Nat.cast_add, add_mul, add_assoc, add_comm, add_left_comm] using estimate
  cases shift with
  | ofNat step => simpa using forward start step
  | negSucc prior =>
    let step := prior + 1
    change |∑ index ∈ range count, (Int.fract (start + (index : ℝ) * angle) -
      Int.fract (start + (index : ℝ) * angle + ((Int.negSucc prior : ℤ) : ℝ) * angle))| ≤ (step : ℝ)
    have flip (index : ℕ) : Int.fract (start + (index : ℝ) * angle) -
        Int.fract (start + (index : ℝ) * angle + ((Int.negSucc prior : ℤ) : ℝ) * angle) =
      -(Int.fract (start - (step : ℝ) * angle + (index : ℝ) * angle) -
        Int.fract (start - (step : ℝ) * angle + (index : ℝ) * angle + (step : ℝ) * angle)) := by
      have across : start + (index : ℝ) * angle + ((Int.negSucc prior : ℤ) : ℝ) * angle =
          start - (step : ℝ) * angle + (index : ℝ) * angle := by simp only [step, Int.cast_negSucc, Nat.cast_add, Nat.cast_one]; ring
      rw [across, show start - (step : ℝ) * angle + (index : ℝ) * angle + (step : ℝ) * angle =
        start + (index : ℝ) * angle by ring]; ring
    simp_rw [flip]; rw [sum_neg_distrib, abs_neg]
    exact forward _ _

theorem rotationWindowBound {angle width : ℝ} (denseWidths : ∀ low high : ℝ, 0 ≤ low → high ≤ 1 → low < high →
      ∃ shift : ℤ, low < Int.fract ((shift : ℝ) * angle) ∧ Int.fract ((shift : ℝ) * angle) < high)
    (positive : 0 < width) (below : width < 1) {tolerance : ℝ} (accuracy : 0 < tolerance) :
    ∃ overhead : ℝ, 0 ≤ overhead ∧ ∀ start : ℝ, ∀ count : ℕ,
      |(∑ index ∈ range count,
        ((⌊start + (index : ℝ) * angle + width⌋ : ℝ) - ⌊start + (index : ℝ) * angle⌋)) - count * width| ≤
        count * tolerance + overhead := by
  obtain ⟨lower, closeLower, lowerWidth⟩ := denseWidths (max 0 (width - tolerance)) width (le_max_left _ _)
    below.le (max_lt positive (by linarith))
  obtain ⟨upper, upperWidth, closeUpper⟩ := denseWidths width (min 1 (width + tolerance)) positive.le
    (min_le_left _ _) (lt_min below (by linarith))
  refine ⟨(lower.natAbs : ℝ) + upper.natAbs, by positivity, ?_⟩
  intro start count
  let total (span : ℝ) := ∑ index ∈ range count,
    ((⌊start + (index : ℝ) * angle + span⌋ : ℝ) - ⌊start + (index : ℝ) * angle⌋)
  change |total width - count * width| ≤ _
  have monotone : Monotone total := by
    intro left right order
    apply sum_le_sum
    intro index _
    apply sub_le_sub_right
    exact_mod_cast Int.floor_le_floor (show start + (index : ℝ) * angle + left ≤ start + (index : ℝ) * angle + right by gcongr)
  have lowerBound := (abs_le.mp (signedWindowDiscrepancy angle start lower count)).1
  have upperBound := (abs_le.mp (signedWindowDiscrepancy angle start upper count)).2
  change -(lower.natAbs : ℝ) ≤ total (Int.fract ((lower : ℝ) * angle)) - count * Int.fract ((lower : ℝ) * angle) at lowerBound
  change total (Int.fract ((upper : ℝ) * angle)) - count * Int.fract ((upper : ℝ) * angle) ≤ (upper.natAbs : ℝ) at upperBound
  have nearLow := mul_le_mul_of_nonneg_left ((le_max_right 0 (width - tolerance)).trans closeLower.le) (Nat.cast_nonneg count : (0 : ℝ) ≤ count)
  have nearHigh := mul_le_mul_of_nonneg_left (closeUpper.le.trans (min_le_right 1 (width + tolerance))) (Nat.cast_nonneg count : (0 : ℝ) ≤ count)
  exact abs_le.mpr ⟨by nlinarith only [lowerBound, nearLow, monotone lowerWidth.le, Nat.cast_nonneg upper.natAbs (α := ℝ)],
    by nlinarith only [upperBound, nearHigh, monotone upperWidth.le, Nat.cast_nonneg lower.natAbs (α := ℝ)]⟩

theorem fibonacciPhase :
    Tendsto (fun index : ℕ => Real.log (Nat.fib index) / Real.log 2 -
      ((index : ℝ) * (Real.log Real.goldenRatio / Real.log 2) - Real.log (Real.sqrt 5) / Real.log 2)) atTop (𝓝 0) := by
  let ratio := Real.goldenConj / Real.goldenRatio
  have small : |ratio| < 1 := by
    dsimp [ratio]; rw [abs_div, abs_of_neg Real.goldenConj_neg, abs_of_pos Real.goldenRatio_pos,
      div_lt_one Real.goldenRatio_pos]; linarith [Real.neg_one_lt_goldenConj, Real.one_lt_goldenRatio]
  have powerLimit := tendsto_pow_atTop_nhds_zero_of_abs_lt_one small
  have toOne : Tendsto (fun index : ℕ => 1 - ratio ^ index) atTop (𝓝 (1 : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub powerLimit
  have zeroLog : Tendsto (fun index : ℕ => Real.log (1 - ratio ^ index) / Real.log 2) atTop (𝓝 0) := by
    have composed := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp toOne
    simpa using composed.div_const (Real.log 2)
  apply zeroLog.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with index positive
  have phiPos := pow_pos Real.goldenRatio_pos index
  have fibPos : 0 < (Nat.fib index : ℝ) := by exact_mod_cast Nat.fib_pos.mpr positive
  have rootPos : 0 < Real.sqrt 5 := by positivity
  have identity : (Nat.fib index : ℝ) = Real.goldenRatio ^ index * (1 - ratio ^ index) / Real.sqrt 5 := by
    rw [Real.coe_fib_eq, show ratio ^ index = Real.goldenConj ^ index / Real.goldenRatio ^ index by simp [ratio, div_pow]]
    field_simp
  have correction : 1 - ratio ^ index ≠ 0 := fun zero => by rw [identity, zero] at fibPos; simp at fibPos
  rw [identity, Real.log_div (mul_ne_zero phiPos.ne' correction) rootPos.ne', Real.log_mul phiPos.ne' correction, Real.log_pow]
  ring

private theorem floorUnit {position width : ℝ} (low : 0 ≤ width) (high : width ≤ 1) :
    0 ≤ (⌊position + width⌋ : ℝ) - ⌊position⌋ ∧ (⌊position + width⌋ : ℝ) - ⌊position⌋ ≤ 1 := by
  have first := Int.floor_le_floor (show position ≤ position + width by linarith)
  have last := Int.floor_le_floor (show position + width ≤ position + 1 by linarith)
  rw [Int.floor_add_one] at last
  exact ⟨sub_nonneg.mpr (by exact_mod_cast first), (sub_le_iff_le_add).mpr (by exact_mod_cast (add_comm 1 ⌊position⌋ ▸ last))⟩

private theorem prefixCount (count cutoff : ℕ) :
    (∑ index ∈ range count, if index < cutoff then (1 : ℝ) else 0) = (min count cutoff : ℕ) := by
  induction count with
  | zero => simp
  | succ count prior =>
    rw [sum_range_succ, prior]
    by_cases before : count < cutoff
    · rw [if_pos before, min_eq_left before.le, min_eq_left before]; push_cast; ring
    · rw [if_neg before, min_eq_right (le_of_not_gt before), min_eq_right (by omega)]; ring

theorem perturbedWindowFrequency {angle start width : ℝ} {phase : ℕ → ℝ} (irrational : Irrational angle)
    (positive : 0 < width) (below : width < 1)
    (approaches : Tendsto (fun index : ℕ => phase index - (start + (index : ℝ) * angle)) atTop (𝓝 0)) :
    Tendsto (fun count : ℕ => (∑ index ∈ range count, ((⌊phase index + width⌋ : ℝ) - ⌊phase index⌋)) / count)
      atTop (𝓝 width) := by
  let window (position span : ℝ) := (⌊position + span⌋ : ℝ) - ⌊position⌋
  let actual (count : ℕ) := ∑ index ∈ range count, window (phase index) width
  let orbit (origin span : ℝ) (count : ℕ) := ∑ index ∈ range count, window (origin + (index : ℝ) * angle) span
  change Tendsto (fun count : ℕ => actual count / count) atTop (𝓝 width)
  rw [Metric.tendsto_atTop]
  intro epsilon epsilonPos
  let slack := min (epsilon / 8) (min (width / 4) ((1 - width) / 4))
  have slackPos : 0 < slack := lt_min (by positivity) (lt_min (by positivity) (by linarith))
  have precision : slack ≤ epsilon / 8 := min_le_left _ _
  have smallLo : slack ≤ width / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have smallHi : slack ≤ (1 - width) / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have goodLo : 0 < width - 2 * slack := by linarith
  have goodHi : width + 2 * slack < 1 := by linarith
  have dense := fun low high lowBound highBound gap => rotationWidthsDense irrational (lower := low) (upper := high) lowBound highBound gap
  obtain ⟨costLo, nonnegLo, loBound⟩ := rotationWindowBound dense goodLo (by linarith : width - 2 * slack < 1) slackPos
  obtain ⟨costHi, nonnegHi, hiBound⟩ := rotationWindowBound dense (by linarith : 0 < width + 2 * slack) goodHi slackPos
  obtain ⟨cutoff, close⟩ := Metric.tendsto_atTop.mp approaches slack slackPos
  obtain ⟨threshold, affordable⟩ := exists_nat_gt ((costLo + costHi + cutoff) / slack)
  refine ⟨threshold + 1, ?_⟩
  intro count late
  have countPos : 0 < (count : ℝ) := Nat.cast_pos.mpr (by omega)
  have budget : costLo + costHi + cutoff < count * slack := by
    apply (div_lt_iff₀ slackPos).mp
    exact affordable.trans_le (by exact_mod_cast (show threshold ≤ count by omega))
  have compare (index : ℕ) :
      window ((start + slack) + (index : ℝ) * angle) (width - 2 * slack) - (if index < cutoff then (1 : ℝ) else 0) ≤
      window (phase index) width ∧ window (phase index) width ≤
      window ((start - slack) + (index : ℝ) * angle) (width + 2 * slack) + (if index < cutoff then (1 : ℝ) else 0) := by
    by_cases early : index < cutoff
    · rw [if_pos early]
      have lo := (floorUnit (position := (start + slack) + (index : ℝ) * angle) goodLo.le (by linarith)).2
      have hi := (floorUnit (position := (start - slack) + (index : ℝ) * angle) (by linarith : 0 ≤ width + 2 * slack) goodHi.le).1
      have actualUnit := floorUnit (position := phase index) positive.le below.le
      dsimp [window]; constructor <;> linarith
    · rw [if_neg early, sub_zero, add_zero]
      have distance := close index (le_of_not_gt early)
      rw [Real.dist_eq, sub_zero, abs_lt] at distance
      have cover {left right : ℝ} (order : left ≤ right) : (⌊left⌋ : ℝ) ≤ ⌊right⌋ := by exact_mod_cast Int.floor_le_floor order
      dsimp [window]
      constructor <;> apply sub_le_sub <;> apply cover <;> linarith
  have firstComparison := sum_le_sum (s := range count) fun index _ => (compare index).1
  have lastComparison := sum_le_sum (s := range count) fun index _ => (compare index).2
  rw [sum_sub_distrib, prefixCount] at firstComparison
  rw [sum_add_distrib, prefixCount] at lastComparison
  change orbit (start + slack) (width - 2 * slack) count - (min count cutoff : ℕ) ≤ actual count at firstComparison
  change actual count ≤ orbit (start - slack) (width + 2 * slack) count + (min count cutoff : ℕ) at lastComparison
  have lo := (abs_le.mp (loBound (start + slack) count)).1
  have hi := (abs_le.mp (hiBound (start - slack) count)).2
  change -(count * slack + costLo) ≤ orbit (start + slack) (width - 2 * slack) count - count * (width - 2 * slack) at lo
  change orbit (start - slack) (width + 2 * slack) count - count * (width + 2 * slack) ≤ count * slack + costHi at hi
  have prefixBound : ((min count cutoff : ℕ) : ℝ) ≤ cutoff := by exact_mod_cast (min_le_right count cutoff)
  have scaledPrecision := mul_le_mul_of_nonneg_left precision countPos.le
  have discrepancy : |actual count - count * width| < count * epsilon := abs_lt.mpr
    ⟨by nlinarith only [lo, firstComparison, prefixBound, budget, nonnegHi, scaledPrecision, mul_pos countPos epsilonPos],
     by nlinarith only [hi, lastComparison, prefixBound, budget, nonnegLo, scaledPrecision, mul_pos countPos epsilonPos]⟩
  rw [Real.dist_eq, show actual count / count - width = (actual count - count * width) / count by field_simp, abs_div, abs_of_pos countPos, div_lt_iff₀ countPos]
  simpa only [mul_comm] using discrepancy

theorem leadingWordFrequency (word : ℕ) (low : 32 ≤ word) (high : word < 64) :
    Tendsto (fun count : ℕ => (∑ index ∈ range count,
      ((⌊Real.log (Nat.fib index) / Real.log 2 - Real.log word / Real.log 2⌋ : ℝ) -
        ⌊Real.log (Nat.fib index) / Real.log 2 - Real.log ((word : ℝ) + 1) / Real.log 2⌋)) / count)
      atTop (𝓝 (Real.log (((word : ℝ) + 1) / word) / Real.log 2)) := by
  let base := Real.log 2
  let upper := Real.log ((word : ℝ) + 1) / base
  let width := Real.log (((word : ℝ) + 1) / word) / base
  let angle := Real.log Real.goldenRatio / base
  let offset := -Real.log (Real.sqrt 5) / base - upper
  let phase (index : ℕ) := Real.log (Nat.fib index) / base - upper
  have basePos : 0 < base := Real.log_pos (by norm_num)
  have wordLarge : (1 : ℝ) < word := by exact_mod_cast (show 1 < word by omega)
  have wordPos : (0 : ℝ) < word := by linarith
  have positive : 0 < width := div_pos (Real.log_pos ((lt_div_iff₀ wordPos).mpr (by linarith))) basePos
  have below : width < 1 := (div_lt_iff₀ basePos).mpr (by
    rw [one_mul]; exact Real.log_lt_log (by positivity) ((div_lt_iff₀ wordPos).mpr (by linarith)))
  have approaches : Tendsto (fun index : ℕ => phase index - (offset + (index : ℝ) * angle)) atTop (𝓝 0) := by
    convert fibonacciPhase using 1
    ext index; dsimp [angle, base, offset, phase]; ring
  have cancellation (index : ℕ) : phase index + width = Real.log (Nat.fib index) / base - Real.log word / base := by
    dsimp [phase, upper, width]; rw [Real.log_div (by positivity) wordPos.ne']; ring
  have reaches := perturbedWindowFrequency (start := offset) (phase := phase) (angle := angle) goldenBinaryIrrational positive below approaches
  simpa only [cancellation, phase, base, upper, width] using reaches

theorem sixLeadingFrequency :
    Tendsto (fun count : ℕ => (∑ index ∈ range count, ∑ word ∈ Ico 32 64,
      (OMA.S_oeis_a214923.balance word : ℝ) * ((⌊Real.log (Nat.fib index) / Real.log 2 - Real.log word / Real.log 2⌋ : ℝ) -
        ⌊Real.log (Nat.fib index) / Real.log 2 - Real.log ((word : ℝ) + 1) / Real.log 2⌋)) / count)
       atTop (𝓝 ((∑ word ∈ Ico 32 64, (OMA.S_oeis_a214923.balance word : ℝ) * Real.log (((word : ℝ) + 1) / word)) / Real.log 2)) := by
  have tends := tendsto_finsetSum (Ico 32 64) fun word member =>
    (leadingWordFrequency word (mem_Ico.mp member).1 (mem_Ico.mp member).2).const_mul (OMA.S_oeis_a214923.balance word : ℝ)
  convert tends using 1
  · ext count; rw [sum_comm]; simp only [div_eq_mul_inv, sum_mul, mul_sum, mul_assoc]
  · simp only [div_eq_mul_inv, sum_mul, mul_assoc]

private theorem wordFloor {value word exponent : ℕ} (lower : 32 * 2 ^ exponent ≤ value)
    (upper : value < 64 * 2 ^ exponent) (wordLo : 32 ≤ word) (wordHi : word ≤ 64) :
    ⌊Real.log value / Real.log 2 - Real.log word / Real.log 2⌋ =
      if word ≤ value / 2 ^ exponent then (exponent : ℤ) else (exponent : ℤ) - 1 := by
  have scalePos : 0 < 2 ^ exponent := Nat.two_pow_pos _
  have valuePos : 0 < (value : ℝ) := by exact_mod_cast (show 0 < value by omega)
  have wordPos : 0 < (word : ℝ) := by exact_mod_cast (show 0 < word by omega)
  have logPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have lowAll : word * 2 ^ exponent ≤ 2 * value := calc
    _ ≤ 64 * 2 ^ exponent := Nat.mul_le_mul_right _ wordHi
    _ = 2 * (32 * 2 ^ exponent) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ lower
  have highAll : value < 2 * (word * 2 ^ exponent) := calc
    _ < 64 * 2 ^ exponent := upper
    _ = 2 * (32 * 2 ^ exponent) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ wordLo)
  have lowLog := Real.log_le_log (mul_pos wordPos (pow_pos (by norm_num : (0 : ℝ) < 2) _))
    (show (word : ℝ) * 2 ^ exponent ≤ 2 * value by exact_mod_cast lowAll)
  have highLog := Real.log_lt_log valuePos (show (value : ℝ) < 2 * ((word : ℝ) * 2 ^ exponent) by exact_mod_cast highAll)
  have expand : Real.log ((word : ℝ) * 2 ^ exponent) = Real.log word + exponent * Real.log 2 := by
    rw [Real.log_mul wordPos.ne' (by positivity), Real.log_pow]
  rw [expand, Real.log_mul (by norm_num) valuePos.ne'] at lowLog
  rw [Real.log_mul (by norm_num) (by positivity), expand] at highLog
  rw [← sub_div]
  by_cases hit : word ≤ value / 2 ^ exponent
  · rw [if_pos hit, Int.floor_eq_iff]
    have logHit := Real.log_le_log (mul_pos wordPos (pow_pos (by norm_num : (0 : ℝ) < 2) _))
      (show (word : ℝ) * 2 ^ exponent ≤ value by exact_mod_cast (Nat.le_div_iff_mul_le scalePos).mp hit)
    rw [expand] at logHit
    push_cast
    exact ⟨(le_div_iff₀ logPos).mpr (by linarith only [logHit]), (div_lt_iff₀ logPos).mpr (by nlinarith only [highLog])⟩
  · rw [if_neg hit, Int.floor_eq_iff]
    have missing : value < word * 2 ^ exponent := lt_of_not_ge (fun held => hit ((Nat.le_div_iff_mul_le scalePos).mpr held))
    have logMissing := Real.log_lt_log valuePos (show (value : ℝ) < (word : ℝ) * 2 ^ exponent by exact_mod_cast missing)
    rw [expand] at logMissing
    push_cast
    exact ⟨(le_div_iff₀ logPos).mpr (by nlinarith only [lowLog]), (div_lt_iff₀ logPos).mpr (by nlinarith only [logMissing])⟩

theorem sixLeadingDigits {value : ℕ} (large : 32 ≤ value) :
    (∑ word ∈ Ico 32 64, (balance word : ℝ) *
      ((⌊Real.log value / Real.log 2 - Real.log word / Real.log 2⌋ : ℝ) -
       ⌊Real.log value / Real.log 2 - Real.log ((word : ℝ) + 1) / Real.log 2⌋)) =
      balance (value / 2 ^ (Nat.log 2 value - 5)) := by
  let exponent := Nat.log 2 value - 5
  let leading := value / 2 ^ exponent
  have positive : value ≠ 0 := by omega
  have enough : 5 ≤ Nat.log 2 value := (Nat.le_log_iff_pow_le (by decide : 1 < 2) positive).mpr large
  have shape : 5 + exponent = Nat.log 2 value := by dsimp [exponent]; omega
  have lower : 32 * 2 ^ exponent ≤ value := by
    calc
      _ = 2 ^ (5 + exponent) := by rw [pow_add]; norm_num
      _ ≤ _ := shape ▸ Nat.pow_log_le_self 2 positive
  have upper : value < 64 * 2 ^ exponent := calc
    _ < 2 ^ (Nat.log 2 value + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) value
    _ = _ := by rw [← shape, pow_succ, pow_add]; ring
  have lowerWord : 32 ≤ leading := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr lower
  have higherWord : leading < 64 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr upper
  have term {word : ℕ} (member : word ∈ Ico 32 64) :
      (balance word : ℝ) * ((⌊Real.log value / Real.log 2 - Real.log word / Real.log 2⌋ : ℝ) -
        ⌊Real.log value / Real.log 2 - Real.log ((word : ℝ) + 1) / Real.log 2⌋) =
      if word = leading then (balance leading : ℝ) else 0 := by
    obtain ⟨lo, hi⟩ := mem_Ico.mp member
    rw [← Nat.cast_add_one word, wordFloor lower upper lo hi.le, wordFloor lower upper (by omega) (by omega)]
    change (balance word : ℝ) * (((if word ≤ leading then (exponent : ℤ) else (exponent : ℤ) - 1 : ℤ) : ℝ) -
      ((if word + 1 ≤ leading then (exponent : ℤ) else (exponent : ℤ) - 1 : ℤ) : ℝ)) = _
    rcases lt_trichotomy word leading with less | equal | greater
    · simp [less.le, Nat.succ_le_of_lt less, less.ne]
    · subst word; simp
    · simp [not_le.mpr greater, show ¬ word + 1 ≤ leading by omega, greater.ne']
  rw [sum_congr rfl (fun word member => term member)]
  simp [mem_Ico.mpr ⟨lowerWord, higherWord⟩, leading, exponent]

private theorem binaryRemoval {width value : ℕ} (positive : 0 < value / 2 ^ width) :
    balance value = balance (value / 2 ^ width) + ∑ bit ∈ range width, (2 * ((value / 2 ^ bit % 2 : ℕ) : ℤ) - 1) := by
  induction width with
  | zero => simp
  | succ width prior =>
    have divide : value / 2 ^ (width + 1) = value / 2 ^ width / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
    have halfPos : 0 < value / 2 ^ width / 2 := divide ▸ positive
    have wholePos : 0 < value / 2 ^ width := by omega
    have step : balance (value / 2 ^ width) = balance (value / 2 ^ width / 2) + (2 * ((value / 2 ^ width % 2 : ℕ) : ℤ) - 1) := by
      rw [balance, if_neg wholePos.ne', balance, if_neg halfPos.ne', Nat.digits_eq_cons_digits_div (by decide : 1 < (2 : ℕ)) wholePos.ne']
      rcases Nat.mod_two_eq_zero_or_one (value / 2 ^ width) with residue | residue <;> simp [residue] <;> omega
    rw [prior wholePos, step, divide, sum_range_succ]; ring

theorem sixTrailingDigits {value : ℕ} (large : 64 ≤ value) :
    balance value - balance (value / 64) = balance (64 + value % 64) - 1 := by
  have positive : 0 < value / 2 ^ 6 := by norm_num; omega
  have padded : (64 + value % 64) / 2 ^ 6 = 1 := by norm_num
  have first := binaryRemoval positive
  have second := binaryRemoval (width := 6) (value := 64 + value % 64) (by rw [padded]; decide)
  have congruent (bit : ℕ) (member : bit ∈ range 6) : value / 2 ^ bit % 2 = (64 + value % 64) / 2 ^ bit % 2 := by
    have := mem_range.mp member
    interval_cases bit <;> norm_num at * <;> omega
  rw [sum_congr rfl (fun bit member => by rw [congruent bit member])] at first
  rw [padded, show balance 1 = 1 by decide +kernel] at second
  norm_num only [Nat.reducePow] at first
  omega

private theorem fibreLowPeriodic : Function.Periodic (fun index : ℕ => balance (64 + Nat.fib index % 64) - 1) 96 := by
  intro index
  have recurrence := Nat.fib_add 95 index
  rw [show 95 + index + 1 = index + 96 by omega] at recurrence
  have modulo : Nat.fib (index + 96) % 64 = Nat.fib index % 64 := by
    rw [recurrence, Nat.add_mod, Nat.mul_mod (Nat.fib 95), Nat.mul_mod (Nat.fib (95 + 1)),
      show Nat.fib 95 % 64 = 1 by decide +kernel, show Nat.fib (95 + 1) % 64 = 0 by decide +kernel]
    simp
  simp only [modulo]

set_option maxRecDepth 8192 in
theorem trailingDiscrepancy (count : ℕ) :
    -64 ≤ 3 * (∑ index ∈ range count, (balance (64 + Nat.fib index % 64) - 1)) + 2 * (count : ℤ) ∧
     3 * (∑ index ∈ range count, (balance (64 + Nat.fib index % 64) - 1)) + 2 * (count : ℤ) ≤ 10 := by
  let digit := fun index : ℕ => balance (64 + Nat.fib index % 64) - 1
  have cycle : (∑ index ∈ range 96, digit index) = -64 := by dsimp only [digit]; decide +kernel
  have repeatSum (blocks : ℕ) : (∑ index ∈ range (blocks * 96), digit index) = (blocks : ℤ) * (-64) := by
    induction blocks with
    | zero => simp
    | succ blocks prior =>
      rw [Nat.succ_mul, sum_range_add, prior]
      have same (index : ℕ) : digit (blocks * 96 + index) = digit index := by rw [Nat.add_comm]; exact fibreLowPeriodic.nat_mul blocks index
      simp_rw [same]; rw [cycle]; push_cast; ring
  have finite : ∀ remainder : Fin 96, -64 ≤ 3 * (∑ index ∈ range remainder.val, digit index) + 2 * (remainder.val : ℤ) ∧
      3 * (∑ index ∈ range remainder.val, digit index) + 2 * (remainder.val : ℤ) ≤ 10 := by dsimp only [digit]; decide +kernel
  let blocks := count / 96
  let remainder := count % 96
  have shape : count = blocks * 96 + remainder := by dsimp [blocks, remainder]; omega
  have sumShape : (∑ index ∈ range count, digit index) = (blocks : ℤ) * (-64) + ∑ index ∈ range remainder, digit index := by
    conv_lhs => rw [shape, sum_range_add, repeatSum]
    congr 1
    exact sum_congr rfl fun index _ => by rw [Nat.add_comm]; exact fibreLowPeriodic.nat_mul blocks index
  have arithmetic : (count : ℤ) = (blocks : ℤ) * 96 + (remainder : ℤ) := by exact_mod_cast shape
  have endpoint := finite ⟨remainder, Nat.mod_lt _ (by decide)⟩
  change -64 ≤ 3 * (∑ index ∈ range count, digit index) + 2 * (count : ℤ) ∧ _
  change -64 ≤ 3 * (∑ index ∈ range remainder, digit index) + 2 * (remainder : ℤ) ∧ _ at endpoint
  change _ ∧ 3 * (∑ index ∈ range count, digit index) + 2 * (count : ℤ) ≤ 10
  rw [sumShape]; constructor <;> linarith

private theorem finiteMeanZero {error : ℕ → ℝ} (cutoff : ℕ) (vanishes : ∀ index ≥ cutoff, error index = 0) :
    Tendsto (fun count : ℕ => (∑ index ∈ range count, error index) / count) atTop (𝓝 0) := by
  apply (tendsto_const_div_atTop_nhds_zero_nat (∑ index ∈ range cutoff, error index)).congr'
  filter_upwards [eventually_ge_atTop cutoff] with count large
  have split : (∑ index ∈ range count, error index) = ∑ index ∈ range cutoff, error index := by
    obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le large
    rw [sum_range_add, sum_eq_zero (fun index _ => vanishes (cutoff + index) (by omega)), add_zero]
  rw [split]

theorem sixTrailingFrequency : Tendsto (fun count : ℕ =>
    ((∑ index ∈ range count, (balance (64 + Nat.fib index % 64) - 1) : ℤ) : ℝ) / count) atTop (𝓝 (-(2/3) : ℝ)) := by
  rw [Metric.tendsto_atTop]
  intro tolerance positive
  obtain ⟨threshold, affordable⟩ := exists_nat_gt (64 / tolerance)
  refine ⟨threshold + 1, ?_⟩
  intro count large
  let total : ℤ := ∑ index ∈ range count, (balance (64 + Nat.fib index % 64) - 1)
  have npos : 0 < (count : ℝ) := Nat.cast_pos.mpr (by omega)
  have budget : (64 : ℝ) < count * tolerance := (div_lt_iff₀ positive).mp (affordable.trans_le (by exact_mod_cast (show threshold ≤ count by omega)))
  have pair := trailingDiscrepancy count
  have lo : (-64 : ℝ) ≤ 3 * (total : ℝ) + 2 * count := by exact_mod_cast pair.1
  have hi : 3 * (total : ℝ) + 2 * count ≤ 10 := by exact_mod_cast pair.2
  change dist ((total : ℝ) / count) (-(2/3)) < tolerance
  rw [Real.dist_eq, show (total : ℝ) / count - -(2/3) = (3 * total + 2 * count) / (3 * count) by field_simp; ring,
    abs_div, abs_of_pos (by positivity : 0 < 3 * (count : ℝ)), div_lt_iff₀ (by positivity : 0 < 3 * (count : ℝ)), abs_lt]
  constructor <;> nlinarith only [budget, lo, hi, mul_pos npos positive]

theorem edgeMean :
    let middle (index : ℕ) := if 18 ≤ index then
      balance (Nat.fib index / 64) - balance (Nat.fib index / 2 ^ (Nat.log 2 (Nat.fib index) - 5)) else 0
    Tendsto (fun count : ℕ => (((∑ index ∈ range count, balance (Nat.fib index) : ℤ) : ℝ) -
       ((∑ index ∈ range count, middle index : ℤ) : ℝ)) / count) atTop
       (𝓝 ((∑ word ∈ Ico 32 64, (balance word : ℝ) * Real.log (((word : ℝ) + 1) / word)) / Real.log 2 - 2 / 3)) := by
  let middle (index : ℕ) : ℤ := if 18 ≤ index then
    balance (Nat.fib index / 64) - balance (Nat.fib index / 2 ^ (Nat.log 2 (Nat.fib index) - 5)) else 0
  let head (index : ℕ) := ∑ word ∈ Ico 32 64, (balance word : ℝ) *
    ((⌊Real.log (Nat.fib index) / Real.log 2 - Real.log word / Real.log 2⌋ : ℝ) -
      ⌊Real.log (Nat.fib index) / Real.log 2 - Real.log ((word : ℝ) + 1) / Real.log 2⌋)
  let tail (index : ℕ) : ℤ := balance (64 + Nat.fib index % 64) - 1
  let error (index : ℕ) := (balance (Nat.fib index) : ℝ) - (middle index : ℝ) - head index - (tail index : ℝ)
  have vanishes (index : ℕ) (large : 18 ≤ index) : error index = 0 := by
    have size := (show 2048 ≤ Nat.fib 18 by decide +kernel).trans (Nat.fib_mono large)
    have front := sixLeadingDigits (value := Nat.fib index) (by omega)
    have back := sixTrailingDigits (value := Nat.fib index) (by omega)
    change head index = _ at front
    have backReal : (balance (Nat.fib index) : ℝ) - (balance (Nat.fib index / 64) : ℝ) = (tail index : ℝ) := by exact_mod_cast back
    dsimp only [error, middle]; rw [if_pos large, Int.cast_sub, front]; linarith only [backReal]
  let mean := (∑ word ∈ Ico 32 64, (balance word : ℝ) * Real.log (((word : ℝ) + 1) / word)) / Real.log 2
  have headLimit : Tendsto (fun count : ℕ => (∑ index ∈ range count, head index) / count) atTop (𝓝 mean) := sixLeadingFrequency
  have tailLimit : Tendsto (fun count : ℕ => ((∑ index ∈ range count, tail index : ℤ) : ℝ) / count) atTop (𝓝 (-(2/3) : ℝ)) := sixTrailingFrequency
  have combined := (headLimit.add tailLimit).add (finiteMeanZero 18 vanishes)
  change Tendsto (fun count : ℕ => (((∑ index ∈ range count, balance (Nat.fib index) : ℤ) : ℝ) -
    ((∑ index ∈ range count, middle index : ℤ) : ℝ)) / count) atTop (𝓝 (mean - 2/3))
  convert combined using 1
  · ext count
    simp only [error, Int.cast_sum, sum_sub_distrib, sub_div]
    ring
  · simp [sub_eq_add_neg]

theorem edgeBounds :
    let middle (index : ℕ) := if 18 ≤ index then balance (Nat.fib index / 64) -
      balance (Nat.fib index / 2 ^ (Nat.log 2 (Nat.fib index) - 5)) else 0
    ∃ threshold : ℕ, ∀ count ≥ threshold,
      let difference := (∑ index ∈ range count, balance (Nat.fib index)) - (∑ index ∈ range count, middle index);
      -(count : ℤ) < 240 * difference ∧ 300 * difference < -(count : ℤ) := by
  let middle (index : ℕ) : ℤ := if 18 ≤ index then balance (Nat.fib index / 64) -
    balance (Nat.fib index / 2 ^ (Nat.log 2 (Nat.fib index) - 5)) else 0
  let difference (count : ℕ) : ℤ := (∑ index ∈ range count, balance (Nat.fib index)) - ∑ index ∈ range count, middle index
  let mean := (∑ word ∈ Ico 32 64, (balance word : ℝ) * Real.log (((word : ℝ) + 1) / word)) / Real.log 2
  have bounds : (53 : ℝ) / 80 < mean ∧ mean < 199 / 300 := sixBitMean
  have reaches : Tendsto (fun count : ℕ => (difference count : ℝ) / count) atTop (𝓝 (mean - 2/3)) := by
    simpa only [difference, middle, mean, Int.cast_sub] using edgeMean
  have lower := (tendsto_order.mp reaches).1 (-(1/240 : ℝ)) (by linarith only [bounds.1])
  have upper := (tendsto_order.mp reaches).2 (-(1/300 : ℝ)) (by linarith only [bounds.2])
  apply eventually_atTop.mp
  filter_upwards [lower, upper, eventually_gt_atTop (0 : ℕ)] with count lo hi large
  have positive : 0 < (count : ℝ) := Nat.cast_pos.mpr large
  have lo' := (lt_div_iff₀ positive).mp lo
  have hi' := (div_lt_iff₀ positive).mp hi
  field_simp at lo' hi'
  change -(count : ℤ) < 240 * difference count ∧ 300 * difference count < -(count : ℤ)
  constructor
  · exact_mod_cast (show -(count : ℝ) < 240 * difference count by linarith only [lo'])
  · exact_mod_cast (show 300 * (difference count : ℝ) < -(count : ℝ) by linarith only [hi'])

def H1 : Prop :=
  ∀ cutoff : ℕ, ∃ count : ℕ, cutoff ≤ count ∧ (count : ℤ) ≤ 240 * ∑ index ∈ range count,
    if 18 ≤ index then balance (Nat.fib index / 64) - balance (Nat.fib index / 2 ^ (Nat.log 2 (Nat.fib index) - 5)) else 0

def H2 : Prop :=
  ∀ cutoff : ℕ, ∃ count : ℕ, cutoff ≤ count ∧ 300 * (∑ index ∈ range count,
    if 18 ≤ index then balance (Nat.fib index / 64) - balance (Nat.fib index / 2 ^ (Nat.log 2 (Nat.fib index) - 5)) else 0) ≤ (count : ℤ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a214923.main := by
  intro positive negative
  obtain ⟨threshold, bound⟩ := edgeBounds
  constructor <;> apply Set.infinite_of_forall_exists_gt
  · intro cutoff
    obtain ⟨count, big, rise⟩ := positive (max threshold (cutoff + 2))
    have room := (le_max_right threshold (cutoff + 2)).trans big
    have estimate := (bound count ((le_max_left _ _).trans big)).1
    refine ⟨count - 1, ?_, by omega⟩
    change 0 < a (count - 1)
    rw [a, show count - 1 + 1 = count by omega]
    dsimp only at estimate
    linarith only [estimate, rise]
  · intro cutoff
    obtain ⟨count, big, fall⟩ := negative (max threshold (cutoff + 2))
    have room := (le_max_right threshold (cutoff + 2)).trans big
    have estimate := (bound count ((le_max_left _ _).trans big)).2
    refine ⟨count - 1, ?_, by omega⟩
    change a (count - 1) < 0
    rw [a, show count - 1 + 1 = count by omega]
    dsimp only at estimate
    linarith only [estimate, fall]

theorem necessaryMiddleExcursions (oscillation : type_of% @OMA.S_oeis_a214923.main) :
    let middle (index : ℕ) := if 18 ≤ index then balance (Nat.fib index / 64) -
      balance (Nat.fib index / 2 ^ (Nat.log 2 (Nat.fib index) - 5)) else 0
    (∀ cutoff : ℕ, ∃ count > cutoff, (count : ℤ) < 300 * ∑ index ∈ range count, middle index) ∧
    (∀ cutoff : ℕ, ∃ count > cutoff, 240 * (∑ index ∈ range count, middle index) < (count : ℤ)) := by
  obtain ⟨threshold, bounds⟩ := edgeBounds
  obtain ⟨above, below⟩ := oscillation
  constructor
  · intro cutoff
    obtain ⟨index, pos, late⟩ := above.exists_gt (max threshold cutoff)
    have large : threshold ≤ index + 1 := by have := le_max_left threshold cutoff; omega
    have test := (bounds (index + 1) large).2
    refine ⟨index + 1, by have := le_max_right threshold cutoff; omega, ?_⟩
    change 0 < ∑ place ∈ range (index + 1), balance (Nat.fib place) at pos
    dsimp only at test
    linarith only [test, pos]
  · intro cutoff
    obtain ⟨index, neg, late⟩ := below.exists_gt (max threshold cutoff)
    have large : threshold ≤ index + 1 := by have := le_max_left threshold cutoff; omega
    have test := (bounds (index + 1) large).1
    refine ⟨index + 1, by have := le_max_right threshold cutoff; omega, ?_⟩
    change (∑ place ∈ range (index + 1), balance (Nat.fib place)) < 0 at neg
    dsimp only at test
    linarith only [test, neg]

end OMA.R_oeis_a214923_R2
