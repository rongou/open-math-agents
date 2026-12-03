import OMAReductions.R_Erdos699_erdos_szekeres_strengthening_R1

/-!
For each fixed height, every band around a reduced rational slope of that height admits a
common prime strictly greater than the smaller index once that index and the ratio of indices
are sufficiently large. In fact the first base-prime digits already give both carries.
Failure on a band would make a reduced arithmetic progression smooth. Removing one largest
valuation per prime leaves a product dividing a factorial, contrary to the Chebyshev bound.
The first remaining step is the short-interval estimate implied by Baker, Harman and Pintz,
The difference between consecutive primes, II (2001). The second concerns large, separated
triples and is not an assertion that the full strict prime-divisor conjecture is proved.
-/

namespace OMA.R_Erdos699_erdos_szekeres_strengthening_R1_H2_R1

open Finset Filter
open scoped Topology

private theorem distanceProduct (center right : ℕ) :
    (∏ index ∈ range (center + 1 + right),
      if index < center then center - index else if index = center then 1 else index - center) =
    center.factorial * right.factorial := by
  rw [prod_range_add, prod_range_succ]
  simp only [lt_irrefl, if_false, if_true, mul_one]
  congr 1
  · rw [← prod_range_add_one_eq_factorial, ← prod_range_reflect (fun index => index + 1) center]
    apply prod_congr rfl
    intro index member
    have below := mem_range.mp member
    rw [if_pos below]
    omega
  · rw [← prod_range_add_one_eq_factorial]
    apply prod_congr rfl
    intro index member
    rw [if_neg (by omega), if_neg (by omega)]
    omega

private theorem progressionDifference {prime stride base first last power : ℕ}
    (free : Nat.Coprime prime stride)
    (low : prime ^ power ∣ base + stride * first) (high : prime ^ power ∣ base + stride * last) :
    prime ^ power ∣ last - first := by
  apply (free.pow_left power).dvd_of_dvd_mul_left
  rw [Nat.mul_sub]
  simpa only [Nat.add_sub_add_left] using Nat.dvd_sub high low

theorem smoothProgressionBound {base stride count limit floor : ℕ}
    (positive : 0 < base) (nonempty : 0 < count) (coprime : Nat.Coprime base stride)
    (lower : floor ≤ base) (floorPos : 0 < floor)
    (smooth : ∀ index < count, ∀ prime : ℕ, prime.Prime → prime ∣ base + stride * index → prime ≤ limit) :
    floor ^ (count - Nat.primeCounting limit) ≤ count ^ count := by
  classical
  let value (index : ℕ) := base + stride * index
  have valPos (index : ℕ) : 0 < value index := by dsimp only [value]; omega
  have maximum (prime : ℕ) := (range count).exists_max_image (fun index => (value index).factorization prime)
    ⟨0, mem_range.mpr nonempty⟩
  choose peak peakIn tallest using maximum
  let removed := (Nat.primesLE limit).image peak
  let kept := range count \ removed
  have cardBound : count - Nat.primeCounting limit ≤ kept.card := by
    have hrem : removed.card ≤ Nat.primeCounting limit := (card_image_le).trans_eq (Nat.primesLE_card_eq_primeCounting limit)
    have hsub : removed ⊆ range count := by
      intro index member
      obtain ⟨prime, _, rfl⟩ := mem_image.mp member
      exact peakIn prime
    dsimp only [kept]
    rw [card_sdiff_of_subset hsub, card_range]
    omega
  have keptDvd : (∏ index ∈ kept, value index) ∣ count.factorial := by
    apply (Nat.factorization_le_iff_dvd (Finset.prod_ne_zero_iff.mpr (fun index _ => (valPos index).ne')) (Nat.factorial_pos _).ne').mp
    intro prime
    by_cases hp : prime.Prime
    · rw [Nat.factorization_prod_apply (fun index _ => (valPos index).ne')]
      by_cases member : prime ∈ Nat.primesLE limit
      · let center := peak prime
        let gap (index : ℕ) := if index < center then center - index else if index = center then 1 else index - center
        have centerLt : center < count := mem_range.mp (peakIn prime)
        have gapPos (index : ℕ) : 0 < gap index := by dsimp only [gap]; split <;> (try split) <;> omega
        have compare (index : ℕ) (memberIndex : index ∈ kept) : (value index).factorization prime ≤ (gap index).factorization prime := by
          obtain ⟨inside, outside⟩ := mem_sdiff.mp memberIndex
          have ne : index ≠ center := fun eq => outside (eq ▸ mem_image.mpr ⟨prime, member, rfl⟩)
          by_cases dv : prime ∣ value index
          · have free : Nat.Coprime prime stride := hp.coprime_iff_not_dvd.mpr (by
              intro ds
              have db : prime ∣ base := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left ds index)).mpr dv
              have unit := Nat.dvd_gcd db ds
              rw [coprime] at unit
              exact hp.not_dvd_one unit)
            let power := (value index).factorization prime
            have self := (hp.pow_dvd_iff_le_factorization (valPos index).ne').mpr (le_refl power)
            have maxDvd := (hp.pow_dvd_iff_le_factorization (valPos center).ne').mpr (tallest prime index inside)
            apply (hp.pow_dvd_iff_le_factorization (gapPos index).ne').mp
            by_cases before : index < center
            · rw [show gap index = center - index by simp [gap, before]]
              exact progressionDifference free self maxDvd
            · rw [show gap index = index - center by simp [gap, before, ne]]
              exact progressionDifference free maxDvd self
          · simp [Nat.factorization_eq_zero_of_not_dvd dv]
        have rem : center + 1 + (count - 1 - center) = count := by omega
        have gapDvd : (∏ index ∈ range count, gap index) ∣ count.factorial := by
          have dist := distanceProduct center (count - 1 - center)
          rw [rem] at dist
          rw [show (∏ index ∈ range count, gap index) = _ from dist]
          refine (Nat.factorial_mul_factorial_dvd_factorial_add _ _).trans (Nat.factorial_dvd_factorial (by omega))
        calc
          _ ≤ ∑ index ∈ kept, (gap index).factorization prime := sum_le_sum compare
          _ ≤ ∑ index ∈ range count, (gap index).factorization prime := sum_le_sum_of_subset_of_nonneg sdiff_subset (by intros; omega)
          _ = (∏ index ∈ range count, gap index).factorization prime := (Nat.factorization_prod_apply (fun index _ => (gapPos index).ne')).symm
          _ ≤ count.factorial.factorization prime := (Nat.factorization_le_iff_dvd (Finset.prod_ne_zero_iff.mpr (fun index _ => (gapPos index).ne')) (Nat.factorial_pos _).ne').mpr gapDvd prime
      · have vanish (index : ℕ) (hi : index ∈ kept) : (value index).factorization prime = 0 :=
          Nat.factorization_eq_zero_of_not_dvd (fun divisor => member (Nat.mem_primesLE.mpr ⟨smooth index (mem_range.mp (mem_sdiff.mp hi).1) prime hp divisor, hp⟩))
        rw [sum_eq_zero vanish]; omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  calc
    floor ^ (count - Nat.primeCounting limit) ≤ floor ^ kept.card := Nat.pow_le_pow_right floorPos cardBound
    _ = ∏ _index ∈ kept, floor := (prod_const floor).symm
    _ ≤ ∏ index ∈ kept, value index := prod_le_prod (by intros; omega) (fun index _ => lower.trans (Nat.le_add_right _ _))
    _ ≤ count.factorial := Nat.le_of_dvd (Nat.factorial_pos _) keptDvd
    _ ≤ count ^ count := Nat.factorial_le_pow count

private theorem countLogEstimate (rate : ℕ) (positive : 0 < rate) :
    ∀ᶠ index : ℕ in atTop, (Nat.primeCounting (rate * index) : ℝ) * Real.log index ≤
      (Real.log 4 + 1) * rate * index := by
  have goes : Tendsto (fun index : ℕ => (rate : ℝ) * index) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by exact_mod_cast positive)
  have bound := goes.eventually (Chebyshev.eventually_primeCounting_le (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [eventually_ge_atTop (2 : ℕ), bound] with index large estimate
  have indexOne : 1 < (index : ℝ) := by exact_mod_cast (show 1 < index by omega)
  have bigger : (index : ℝ) ≤ (rate : ℝ) * index := by
    have one : (1 : ℝ) ≤ rate := by exact_mod_cast positive
    simpa using mul_le_mul_of_nonneg_right one (Nat.cast_nonneg index)
  change (Nat.primeCounting ⌊(rate : ℝ) * index⌋₊ : ℝ) ≤ _ at estimate
  rw [← Nat.cast_mul, Nat.floor_natCast] at estimate
  simp only [Nat.cast_mul] at estimate
  calc
    _ ≤ (Nat.primeCounting (rate * index) : ℝ) * Real.log ((rate : ℝ) * index) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) bigger) (Nat.cast_nonneg _)
    _ ≤ _ := by
      have hh := (le_div_iff₀ (Real.log_pos (indexOne.trans_le bigger))).mp estimate
      linarith only [hh]

theorem smoothScaleImpossible (rate density : ℕ) (ratePos : 0 < rate) (densityPos : 0 < density) :
    ∃ threshold : ℕ, 1 ≤ threshold ∧ ∀ index count value : ℕ, threshold ≤ index →
      threshold * index < value → count ≤ index → index ≤ density * count →
      count ^ count < value ^ (count - Nat.primeCounting (rate * index)) := by
  let coefficient := (Real.log 4 + 1) * (rate : ℝ) * density
  have coeffPos : 0 < coefficient := by dsimp only [coefficient]; positivity [Real.log_pos (by norm_num : (1 : ℝ) < 4)]
  obtain ⟨start, countBound⟩ := eventually_atTop.mp (countLogEstimate rate ratePos)
  obtain ⟨threshold, above⟩ := exists_nat_gt (max (start : ℝ) (max 2 (Real.exp (2 * coefficient))))
  have early : start ≤ threshold := by exact_mod_cast ((le_max_left _ _).trans above.le)
  have threshTwo : 2 < (threshold : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt above
  have hExp : Real.exp (2 * coefficient) < threshold := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt above
  have hLog := Real.log_lt_log (Real.exp_pos _) hExp
  rw [Real.log_exp] at hLog
  have threshPos : 0 < threshold := by exact_mod_cast (show (0 : ℝ) < threshold by linarith)
  refine ⟨threshold, threshPos, ?_⟩
  intro index count value hi hv ck ik
  have ip : 0 < index := threshPos.trans_le hi
  have cp : 0 < count := by by_contra! hc; simp [Nat.eq_zero_of_le_zero hc] at ik; omega
  have vp : 0 < value := (Nat.mul_pos threshPos ip).trans hv
  let primes := Nat.primeCounting (rate * index)
  have ikR : (index : ℝ) ≤ (density : ℝ) * count := by exact_mod_cast ik
  have estimate : (primes : ℝ) * Real.log index ≤ coefficient * count := by
    have base := countBound index (early.trans hi)
    have pr : 0 ≤ (Real.log 4 + 1) * (rate : ℝ) := by positivity [Real.log_pos (by norm_num : (1 : ℝ) < 4)]
    exact base.trans (by simpa only [coefficient, mul_assoc] using mul_le_mul_of_nonneg_left ikR pr)
  have bigLog : 2 * coefficient < Real.log (index : ℝ) := hLog.trans_le (Real.log_le_log (by exact_mod_cast threshPos) (by exact_mod_cast hi))
  have halfR : 2 * (primes : ℝ) ≤ count := by
    apply le_of_mul_le_mul_left _ coeffPos
    have compare := mul_le_mul_of_nonneg_left bigLog.le (Nat.cast_nonneg primes)
    nlinarith only [compare, estimate]
  have half : 2 * primes ≤ count := by exact_mod_cast halfR
  have spare : primes < count := by omega
  have delta : 0 < (count : ℝ) - primes := sub_pos.mpr (by exact_mod_cast spare)
  have valueLog := Real.log_lt_log (mul_pos (by exact_mod_cast threshPos : (0 : ℝ) < threshold) (by exact_mod_cast ip : (0 : ℝ) < index)) (show (threshold : ℝ) * index < value by exact_mod_cast hv)
  rw [Real.log_mul (by positivity) (by positivity)] at valueLog
  have gain : 2 * coefficient < Real.log (value : ℝ) - Real.log index := by linarith only [valueLog, hLog]
  have strict := mul_lt_mul_of_pos_left gain delta
  have high := mul_le_mul_of_nonneg_left halfR coeffPos.le
  have upper := mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast cp) (show (count : ℝ) ≤ index by exact_mod_cast ck)) (Nat.cast_nonneg count)
  by_contra! reverse
  have realReverse : (value : ℝ) ^ (count - primes) ≤ (count : ℝ) ^ count := by exact_mod_cast reverse
  have powerLog := Real.log_le_log (pow_pos (by exact_mod_cast vp : (0 : ℝ) < value) _) realReverse
  simp only [Real.log_pow, Nat.cast_sub spare.le] at powerLog
  nlinarith only [strict, high, estimate, upper, powerLog]

private theorem linearRowBound {n i j cap multiplier stride value prime : ℕ}
    (capPos : 0 < cap) (strideBig : 2 ≤ stride) (smallM : multiplier ≤ cap) (smallS : stride ≤ cap)
    (relatively : Nat.Coprime multiplier stride) (rowFree : Nat.Coprime value stride)
    (upper : value ≤ n) (short : n - value < i)
    (nearL : multiplier * n ≤ stride * j + cap * i) (nearR : stride * j ≤ multiplier * n + cap * i)
    (noCarry : ¬ ∃ p : ℕ, p.Prime ∧ i < p ∧ n % p < i ∧ n % p < j % p)
    (prim : prime.Prime) (divisor : prime ∣ value) : prime ≤ 2 * cap * i := by
  rw [Nat.mul_assoc]
  by_cases small : prime ≤ i
  · have enough : i ≤ cap * i := Nat.le_mul_of_pos_left i capPos
    omega
  let offset := n - value
  have addBack : value + offset = n := by dsimp [offset]; omega
  have inside : offset < i := short
  have large : i < prime := by omega
  have nmod : n % prime = offset := by
    rw [← addBack, Nat.add_mod, Nat.mod_eq_zero_of_dvd divisor, Nat.mod_eq_of_lt (inside.trans large)]
    simpa using Nat.mod_eq_of_lt (inside.trans large)
  let rem := j % prime
  have remSmall : rem ≤ offset := by
    by_contra! greater
    exact noCarry ⟨prime, prim, large, nmod ▸ inside, nmod ▸ greater⟩
  have remLe : rem ≤ j := Nat.mod_le _ _
  have jdiv : prime ∣ j - rem := by
    refine ⟨j / prime, ?_⟩
    have relation := Nat.mod_add_div j prime
    change j - j % prime = _
    omega
  have lhs := dvd_mul_of_dvd_right divisor multiplier
  have rhs := dvd_mul_of_dvd_right jdiv stride
  have apart : multiplier * value ≠ stride * (j - rem) := by
    intro eq
    have divides : stride ∣ multiplier := rowFree.symm.dvd_of_dvd_mul_right (show stride ∣ multiplier * value from ⟨j - rem, eq⟩)
    have unit := Nat.dvd_gcd divides (dvd_refl stride)
    rw [relatively] at unit
    have impossible := Nat.le_of_dvd (by decide : 0 < 1) unit
    omega
  have nEq := congrArg (multiplier * ·) addBack
  have jEq := congrArg (stride * ·) (Nat.sub_add_cancel remLe)
  simp only [Nat.mul_add] at nEq jEq
  have errN := Nat.mul_le_mul smallM inside.le
  have errJ := Nat.mul_le_mul smallS (remSmall.trans inside.le)
  rcases lt_or_gt_of_ne apart with before | after
  · have test := Nat.le_of_dvd (Nat.sub_pos_of_lt before) (Nat.dvd_sub rhs lhs)
    omega
  · have test := Nat.le_of_dvd (Nat.sub_pos_of_lt after) (Nat.dvd_sub lhs rhs)
    omega

theorem rationalStrip (height : ℕ) (positive : 0 < height) :
    ∃ bound : ℕ, 1 ≤ bound ∧ ∀ n i j multiplier stride : ℕ, bound ≤ i → bound * i < j →
      i < j → j ≤ n / 2 → multiplier ≤ height → stride ≤ height → 2 ≤ stride →
      Nat.Coprime multiplier stride → multiplier * n ≤ stride * j + height * i →
      stride * j ≤ multiplier * n + height * i → ∃ p : ℕ, p.Prime ∧ i < p ∧ n % p < i ∧ n % p < j % p := by
  obtain ⟨start, startPos, scale⟩ := smoothScaleImpossible (2 * height) (4 * height) (by omega) (by omega)
  let bound := max start (4 * height + 2)
  refine ⟨bound, startPos.trans (le_max_left _ _), ?_⟩
  intro n i j multiplier stride late high ij half mLe sLe sBig free left right
  have startLe : start ≤ i := (le_max_left _ _).trans late
  have big : 4 * height + 2 ≤ i := (le_max_right _ _).trans late
  have highStart : start * i < j := (Nat.mul_le_mul_right i (le_max_left _ _)).trans_lt high
  let count := i / (2 * height)
  have countPos : 0 < count := Nat.div_pos (by omega) (by omega)
  have countLe : count ≤ i := Nat.div_le_self _ _
  have room := Nat.mod_add_div i (2 * height)
  change i % (2 * height) + (2 * height) * count = i at room
  have remLt := Nat.mod_lt i (show 0 < 2 * height by omega)
  have blockPos : 2 * height ≤ 2 * height * count := Nat.le_mul_of_pos_right _ countPos
  have density : i ≤ (4 * height) * count := by nlinarith only [room, remLt, blockPos]
  have full : 2 * (height * count) ≤ i := by nlinarith only [room, Nat.zero_le (i % (2 * height))]
  let base := stride * ((n - i) / stride + 1) + 1
  have baseFree : Nat.Coprime base stride := by dsimp only [base]; simp
  have basePos : 0 < base := by dsimp only [base]; omega
  have adjusted := Nat.mod_add_div (n - i) stride
  have remainder := Nat.mod_lt (n - i) (show 0 < stride by omega)
  have expand : base = stride * ((n - i) / stride) + stride + 1 := by dsimp only [base]; ring
  have lower : n - i < base := by omega
  have upper : base ≤ n - i + stride + 1 := by omega
  by_contra none
  apply (not_le_of_gt (scale i count j startLe highStart countLe density))
  apply smoothProgressionBound (base := base) (stride := stride) basePos countPos baseFree (by omega) (by omega)
  intro index inside prime prim divisor
  have size := Nat.mul_le_mul sLe (show index + 1 ≤ count by omega)
  simp only [Nat.mul_add, Nat.mul_one] at size
  have fits : base + stride * index ≤ n := by omega
  have near : n - (base + stride * index) < i := by omega
  have rowFree : Nat.Coprime (base + stride * index) stride := (Nat.coprime_add_mul_left_left _ _ _).mpr baseFree
  exact linearRowBound positive sBig mLe sLe free rowFree fits near left right none prim divisor

private theorem eventuallyFew (degree : ℕ) :
    ∀ᶠ index : ℕ in atTop, (degree + 1) * Nat.primeCounting index ≤ index := by
  have goes : Tendsto (fun index : ℕ => Real.log (index : ℝ)) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have positive : 0 < Real.log 4 + 1 := by positivity [Real.log_pos (by norm_num : (1 : ℝ) < 4)]
  filter_upwards [countLogEstimate 1 (by decide), goes.eventually (eventually_ge_atTop (((degree : ℝ) + 1) * (Real.log 4 + 1)))] with index estimate high
  simp only [one_mul, Nat.cast_one, mul_one] at estimate
  have compare := mul_le_mul_of_nonneg_right high (Nat.cast_nonneg (Nat.primeCounting index))
  have result : ((degree : ℝ) + 1) * Nat.primeCounting index ≤ index := by
    apply le_of_mul_le_mul_left _ positive
    nlinarith only [compare, estimate]
  exact_mod_cast result

theorem powerRefinement {n i j degree : ℕ} (hn : 0 < n) (hi : 0 < i)
    (few : (degree + 1) * Nat.primeCounting i ≤ i)
    (estimate : n ^ i ≤ n ^ (Nat.primeCounting i) * j ^ i) : n ^ degree ≤ j ^ (degree + 1) := by
  apply le_of_pow_le_pow_left₀ hi.ne' (Nat.zero_le _)
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hn i)
  have powered := Nat.pow_le_pow_left estimate (degree + 1)
  rw [mul_pow] at powered
  have primePower : (n ^ (Nat.primeCounting i)) ^ (degree + 1) ≤ n ^ i := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hn (by simpa only [Nat.mul_comm] using few)
  calc
    n ^ i * (n ^ degree) ^ i = (n ^ i) ^ (degree + 1) := by rw [pow_succ, ← pow_mul, ← pow_mul, Nat.mul_comm degree i, Nat.mul_comm (n^i)]
    _ ≤ _ := powered
    _ ≤ n ^ i * (j ^ i) ^ (degree + 1) := Nat.mul_le_mul_right _ primePower
    _ = n ^ i * (j ^ (degree + 1)) ^ i := by rw [← pow_mul, ← pow_mul, Nat.mul_comm i (degree + 1)]

private theorem carryFromChoose {n j prime : ℕ} (prim : prime.Prime) (small : j ≤ n) (divisor : prime ∣ n.choose j) :
    ∃ exponent : ℕ, 0 < exponent ∧ n % prime ^ exponent < j % prime ^ exponent := by
  have count := (prim.dvd_iff_one_le_factorization (Nat.choose_pos small).ne').mp divisor
  rw [Nat.factorization_choose prim small (Nat.lt_add_one _)] at count
  obtain ⟨exponent, member⟩ := card_pos.mp count
  obtain ⟨interval, wrap⟩ := mem_filter.mp member
  refine ⟨exponent, (mem_Ico.mp interval).1, ?_⟩
  let modulus := prime ^ exponent
  have pos : 0 < modulus := pow_pos prim.pos _
  have left := Nat.mod_lt j pos
  have right := Nat.mod_lt (n - j) pos
  change modulus ≤ j % modulus + (n - j) % modulus at wrap
  have total := Nat.add_mod j (n - j) modulus
  have enough : j % modulus + (n - j) % modulus - modulus < modulus := by omega
  have reduced : (j % modulus + (n - j) % modulus) % modulus = j % modulus + (n - j) % modulus - modulus := by
    rw [Nat.mod_eq_sub_mod wrap, Nat.mod_eq_of_lt enough]
  rw [Nat.add_sub_of_le small, reduced] at total
  change n % modulus < j % modulus
  omega

theorem carryFromRowGcd {n i j : ℕ} (ij : i < j) (half : j ≤ n / 2)
    (unsupported : ¬ (Nat.gcd (n.descFactorial i) (n.choose j)).primeFactors ⊆ Nat.primesLE i) :
    ∃ p a b : ℕ, p.Prime ∧ i < p ∧ 0 < a ∧ 0 < b ∧ n % p ^ a < i % p ^ a ∧ n % p ^ b < j % p ^ b := by
  obtain ⟨prime, factor, outside⟩ := Finset.not_subset.mp unsupported
  have prim := Nat.prime_of_mem_primeFactors factor
  have large : i < prime := by by_contra! small; exact outside (Nat.mem_primesLE.mpr ⟨small, prim⟩)
  obtain ⟨low, high⟩ := Nat.dvd_gcd_iff.mp (Nat.dvd_of_mem_primeFactors factor)
  rw [Nat.descFactorial_eq_prod_range, prim.prime.dvd_finsetProd_iff] at low
  obtain ⟨offset, inside, row⟩ := low
  have below := mem_range.mp inside
  have nmod : n % prime = offset := by
    have total := Nat.add_mod (n - offset) offset prime
    rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_zero_of_dvd row, Nat.mod_eq_of_lt (below.trans large), Nat.zero_add, Nat.mod_eq_of_lt (below.trans large)] at total
    exact total
  obtain ⟨exponent, positive, digit⟩ := carryFromChoose prim (by omega) high
  exact ⟨prime, 1, exponent, prim, large, by decide, positive, by simpa only [pow_one, nmod, Nat.mod_eq_of_lt large] using below, digit⟩

def H1 : Prop :=
  ∃ start : ℕ, ∀ n width : ℕ, start ≤ n → width ≤ n → n ^ 2 ≤ width ^ 3 →
    ∃ prime ∈ Nat.primesLE n, n - width < prime

def H2 : Prop :=
  ∃ height start : ℕ, 2 ≤ height ∧ 1 ≤ start ∧ ∀ n i j : ℕ, start ≤ i → start * i < j → i < j → j ≤ n / 2 →
    i ^ 3 < n ^ 2 → n ^ height ≤ j ^ (height + 1) → n ^ i ≤ n ^ (Nat.primeCounting i) * j ^ i →
    Nat.primesLE n = Nat.primesLE (n - i) →
    (∀ multiplier stride : ℕ, multiplier ≤ height → stride ≤ height → 2 ≤ stride → Nat.Coprime multiplier stride →
      stride * j + height * i < multiplier * n ∨ multiplier * n + height * i < stride * j) →
    ¬ (Nat.gcd (n.descFactorial i) (n.choose j)).primeFactors ⊆ Nat.primesLE i

theorem main : H1 → H2 → OMA.R_Erdos699_erdos_szekeres_strengthening_R1.H2 := by
  rintro ⟨gapStart, gap⟩ ⟨height, start, heightPos, startPos, sparse⟩
  obtain ⟨stripStart, _, onStrip⟩ := rationalStrip height (by omega)
  obtain ⟨countStart, density⟩ := eventually_atTop.mp (eventuallyFew height)
  let bound := max (max gapStart start) (max stripStart countStart)
  have gapLe : gapStart ≤ bound := (le_max_left _ _).trans (le_max_left _ _)
  have startLe : start ≤ bound := (le_max_right _ _).trans (le_max_left _ _)
  have stripLe : stripStart ≤ bound := (le_max_left _ _).trans (le_max_right _ _)
  have countLe : countStart ≤ bound := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨bound, startPos.trans startLe, ?_⟩
  intro n i j big high ij half _cube estimate empty
  by_cases near : n ^ 2 ≤ i ^ 3
  · obtain ⟨prime, member, close⟩ := gap n i (by omega) (by omega) near
    rw [empty] at member
    exact (not_le_of_gt close (Nat.le_of_mem_primesLE member)).elim
  by_cases strip : ∃ multiplier stride : ℕ, multiplier ≤ height ∧ stride ≤ height ∧ 2 ≤ stride ∧ Nat.Coprime multiplier stride ∧
      multiplier * n ≤ stride * j + height * i ∧ stride * j ≤ multiplier * n + height * i
  · obtain ⟨multiplier, stride, hm, hs, ht, cop, left, right⟩ := strip
    obtain ⟨p, prime, large, small, carry⟩ := onStrip n i j multiplier stride (stripLe.trans big) ((Nat.mul_le_mul_right i stripLe).trans_lt high) ij half hm hs ht cop left right
    exact ⟨p, 1, 1, prime, large, by decide, by decide, by simpa only [pow_one, Nat.mod_eq_of_lt large] using small, by simpa only [pow_one] using carry⟩
  · apply carryFromRowGcd ij half
    have power := powerRefinement (by omega : 0 < n) (by omega : 0 < i) (density i (countLe.trans big)) estimate
    apply sparse n i j (startLe.trans big) ((Nat.mul_le_mul_right i startLe).trans_lt high) ij half (by omega) power estimate empty
    intro multiplier stride hm hs ht cop
    by_contra! close
    exact strip ⟨multiplier, stride, hm, hs, ht, cop, close.1, close.2⟩

end OMA.R_Erdos699_erdos_szekeres_strengthening_R1_H2_R1
