import OMAReductions.R_oeis_a342070_R2

/-!
# Proof of `OMA.R_oeis_a342070_R2.H2`

We prove the finite prime-counting statement `H2` up to `k < 758711` (requiring exact values of
`Nat.primeCounting` up to `3 * 758710 = 2276130`):

1. `2 * (2 * 1323).primeCounting < 1323.primeCounting + (3 * 1323).primeCounting`, and
2. for every `k` with `1323 < k < 758711`,
   `(3 * k).primeCounting - (2 * k).primeCounting ≤ (2 * k).primeCounting - k.primeCounting`.

The proof builds a kernel-verified bitwise Eratosthenes sieve up to `2276136` using binary-doubling
bit-repetition over the 239 primes `p ≤ 1499` (`1509 ^ 2 > 2276136`), indexes the resulting bitmask
in a binary prefix-sum tree with 4096-bit SWAR popcount leaves, and verifies all 536 monotonicity
intervals covering `[1324, 758710]` together with the reversal at `k = 1323` by pure kernel
reduction (`rfl`).
-/

-- Credit: @Typelin

namespace OMA.OEISA342070_R2_H2

/-! ## Section 1: Binary-doubling bit patterns and SWAR popcount -/

/-- Repeat a `stride`-bit pattern `2 ^ d` times by binary doubling. -/
private def repeatPow (pat stride : ℕ) : ℕ → ℕ
  | 0 => pat
  | d + 1 =>
    let r := repeatPow pat stride d
    r ||| (r <<< (stride <<< d))

private lemma repeatPow_lt (pat stride : ℕ) (hpat : pat < 2 ^ stride) :
    ∀ d : ℕ, repeatPow pat stride d < 2 ^ (stride * 2 ^ d)
  | 0 => by simpa [repeatPow] using hpat
  | d + 1 => by
    have ih := repeatPow_lt pat stride hpat d
    have hshift : stride <<< d = stride * 2 ^ d := Nat.shiftLeft_eq stride d
    have h2 : stride * 2 ^ (d + 1) = stride * 2 ^ d + stride * 2 ^ d := by ring
    change repeatPow pat stride d ||| (repeatPow pat stride d <<< (stride <<< d)) < _
    rw [hshift, h2]
    refine Nat.or_lt_two_pow ?_ ?_
    · exact ih.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.shiftLeft_eq, pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (by positivity)

private lemma repeatPow_testBit (pat stride : ℕ) (hpat : pat < 2 ^ stride) :
    ∀ (d j : ℕ),
      (repeatPow pat stride d).testBit j =
        if j < stride * 2 ^ d then pat.testBit (j % stride) else false
  | 0, j => by
    simp only [repeatPow, pow_zero, mul_one]
    split_ifs with hj
    · rw [Nat.mod_eq_of_lt hj]
    · exact Nat.testBit_lt_two_pow (hpat.trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hj)))
  | d + 1, j => by
    have ih := repeatPow_testBit pat stride hpat d
    have hlt := repeatPow_lt pat stride hpat d
    have hshift : stride <<< d = stride * 2 ^ d := Nat.shiftLeft_eq stride d
    have h2 : stride * 2 ^ (d + 1) = stride * 2 ^ d + stride * 2 ^ d := by ring
    change (repeatPow pat stride d ||| (repeatPow pat stride d <<< (stride <<< d))).testBit j = _
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, hshift]
    by_cases h1 : j < stride * 2 ^ d
    · have hge : ¬ (stride * 2 ^ d ≤ j) := not_le_of_gt h1
      have h2' : j < stride * 2 ^ (d + 1) := by omega
      simp [hge, h1, h2', ih j]
    · have hge : stride * 2 ^ d ≤ j := Nat.le_of_not_lt h1
      have hleft : (repeatPow pat stride d).testBit j = false :=
        Nat.testBit_lt_two_pow (hlt.trans_le (Nat.pow_le_pow_right (by omega) hge))
      rw [hleft, Bool.false_or, decide_eq_true hge, Bool.true_and, ih (j - stride * 2 ^ d)]
      by_cases h2' : j < stride * 2 ^ (d + 1)
      · have hsub : j - stride * 2 ^ d < stride * 2 ^ d := by omega
        have hmod : (j - stride * 2 ^ d) % stride = j % stride := by
          have hdvd : stride ∣ stride * 2 ^ d := dvd_mul_right _ _
          rcases hdvd with ⟨q, hq⟩
          have heq : j = (j - stride * 2 ^ d) + stride * q := by omega
          conv_rhs => rw [heq]
          rw [Nat.add_mul_mod_self_left]
        simp [h2', hsub, hmod]
      · have hsub : ¬ (j - stride * 2 ^ d < stride * 2 ^ d) := by omega
        simp [h2', hsub]

/-- No-carry digitwise addition in base `B`. -/
private lemma base_add_div_mod {B : ℕ} (hB : 0 < B) :
    ∀ (i a b : ℕ),
      (∀ t, a / B ^ t % B + b / B ^ t % B < B) →
      (a + b) / B ^ i % B = a / B ^ i % B + b / B ^ i % B ∧
      (a + b) / B ^ i = a / B ^ i + b / B ^ i
  | 0, a, b, h => by
    have h0 := h 0
    simp only [pow_zero, Nat.div_one] at h0 ⊢
    refine ⟨?_, trivial⟩
    have ha := Nat.div_add_mod a B
    have hb := Nat.div_add_mod b B
    have hmul : B * (a / B + b / B) = B * (a / B) + B * (b / B) := mul_add B _ _
    have heq : a + b = B * (a / B + b / B) + (a % B + b % B) := by omega
    rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt h0]
  | i + 1, a, b, h => by
    have h0 := h 0
    simp only [pow_zero, Nat.div_one] at h0
    have hstep_div : (a + b) / B = a / B + b / B := by
      have ha := Nat.div_add_mod a B
      have hb := Nat.div_add_mod b B
      have hmul : B * (a / B + b / B) = B * (a / B) + B * (b / B) := mul_add B _ _
      have heq : a + b = (a % B + b % B) + B * (a / B + b / B) := by omega
      rw [heq, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt h0, zero_add]
    have h' : ∀ t, (a / B) / B ^ t % B + (b / B) / B ^ t % B < B := by
      intro t
      simpa [Nat.div_div_eq_div_mul, pow_succ'] using h (t + 1)
    have ih := base_add_div_mod hB i (a / B) (b / B) h'
    have hpow : B ^ (i + 1) = B * B ^ i := pow_succ' B i
    rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
      hstep_div]
    exact ih

/-- Sum of `m` consecutive `w`-bit chunks of `x`. -/
private def chunkSum (w m x : ℕ) : ℕ :=
  ∑ i ∈ Finset.range m, (x / 2 ^ (w * i)) % 2 ^ w

private lemma masked_chunk (w r y i : ℕ) :
    let mask := repeatPow ((1 <<< w) - 1) (2 * w) r
    (y &&& mask) / (2 ^ (2 * w)) ^ i % 2 ^ (2 * w) =
      if i < 2 ^ r then (y / 2 ^ (2 * w * i)) % 2 ^ w else 0 := by
  intro mask
  apply Nat.eq_of_testBit_eq
  intro j
  have hpat : (1 <<< w) - 1 < 2 ^ (2 * w) := by
    rw [Nat.shiftLeft_eq, one_mul]
    have h1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
    have h2 : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  rw [Nat.testBit_mod_two_pow, ← pow_mul, Nat.testBit_div_two_pow,
    Nat.testBit_and, repeatPow_testBit _ _ hpat r]
  have hpat_bit : ∀ t, ((1 <<< w) - 1).testBit t = decide (t < w) := by
    intro t
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < 2 ^ r
  · rw [if_pos hi, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    by_cases hj : j < 2 * w
    · have hlt : j + 2 * w * i < 2 * w * 2 ^ r := by
        have hmul : 2 * w * (i + 1) ≤ 2 * w * 2 ^ r := Nat.mul_le_mul_left _ hi
        rw [Nat.mul_succ] at hmul
        omega
      have hmod : (j + 2 * w * i) % (2 * w) = j := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
      rw [if_pos hlt, hmod, hpat_bit, decide_eq_true hj, Bool.true_and]
      by_cases hjw : j < w
      · simp [hjw]
      · simp [hjw]
    · have hjw : ¬ (j < w) := by omega
      simp [hj, hjw]
  · rw [if_neg hi, Nat.zero_testBit]
    by_cases hj : j < 2 * w
    · have hge : ¬ (j + 2 * w * i < 2 * w * 2 ^ r) := by
        have : 2 * w * 2 ^ r ≤ 2 * w * i := Nat.mul_le_mul_left _ (Nat.le_of_not_lt hi)
        omega
      rw [if_neg hge]
      simp
    · simp [hj]

/-- One SWAR reduction pass merging adjacent `2 ^ k`-bit lanes inside a `2 ^ d`-bit word. -/
private def swarStep (d k x : ℕ) : ℕ :=
  let w := 1 <<< k
  let mask := repeatPow ((1 <<< w) - 1) (2 * w) (d - k - 1)
  (x &&& mask) + ((x >>> w) &&& mask)

private lemma swarStep_spec {d k x : ℕ} (hk : k < d) :
    swarStep d k x < 2 ^ (2 ^ d) ∧
    chunkSum (2 ^ (k + 1)) (2 ^ (d - (k + 1))) (swarStep d k x) =
      chunkSum (2 ^ k) (2 ^ (d - k)) x := by
  unfold swarStep
  set w := 2 ^ k
  have hw_eq : 1 <<< k = w := by simp [w, Nat.shiftLeft_eq]
  rw [hw_eq]
  set r := d - k - 1
  set mask := repeatPow ((1 <<< w) - 1) (2 * w) r
  set a := x &&& mask
  set b := (x >>> w) &&& mask
  set B := 2 ^ (2 * w)
  have hw_pos : 1 ≤ w := Nat.one_le_two_pow
  have hB_pos : 0 < B := by positivity
  have h2w : 2 ^ (k + 1) = 2 * w := pow_succ' 2 k
  have hr_eq : d - (k + 1) = r := by omega
  have hpow_d : 2 * w * 2 ^ r = 2 ^ d := by
    calc 2 * w * 2 ^ r = 2 ^ (k + 1) * 2 ^ (d - (k + 1)) := by rw [h2w, hr_eq]
      _ = 2 ^ ((k + 1) + (d - (k + 1))) := (pow_add 2 _ _).symm
      _ = 2 ^ d := by congr 1; omega
  have hpat : (1 <<< w) - 1 < 2 ^ (2 * w) := by
    rw [Nat.shiftLeft_eq, one_mul]
    have h1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
    have h2 : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hmask_lt : mask < 2 ^ (2 ^ d) := by
    rw [← hpow_d]
    exact repeatPow_lt _ _ hpat r
  have ha_lt : a < 2 ^ (2 ^ d) := Nat.and_lt_two_pow x hmask_lt
  have hb_lt : b < 2 ^ (2 ^ d) := Nat.and_lt_two_pow (x >>> w) hmask_lt
  have hno_carry : ∀ t, a / B ^ t % B + b / B ^ t % B < B := by
    intro t
    have ha_t := masked_chunk w r x t
    have hb_t := masked_chunk w r (x >>> w) t
    have ha_b : a / B ^ t % B < 2 ^ w := by
      change (x &&& mask) / (2 ^ (2 * w)) ^ t % 2 ^ (2 * w) < 2 ^ w
      rw [ha_t]
      split_ifs
      · exact Nat.mod_lt _ (by positivity)
      · positivity
    have hb_b : b / B ^ t % B < 2 ^ w := by
      change ((x >>> w) &&& mask) / (2 ^ (2 * w)) ^ t % 2 ^ (2 * w) < 2 ^ w
      rw [hb_t]
      split_ifs
      · exact Nat.mod_lt _ (by positivity)
      · positivity
    have h2le : 2 ^ w + 2 ^ w ≤ B := by
      calc 2 ^ w + 2 ^ w = 2 ^ (w + 1) := by rw [pow_succ, mul_two]
        _ ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  constructor
  · have hBm : B ^ (2 ^ r) = 2 ^ (2 ^ d) := by
      rw [← pow_mul, hpow_d]
    have hdiv := (base_add_div_mod hB_pos (2 ^ r) a b hno_carry).2
    rw [hBm] at hdiv
    have hzero : (a + b) / 2 ^ (2 ^ d) = 0 := by
      rw [hdiv, Nat.div_eq_of_lt ha_lt, Nat.div_eq_of_lt hb_lt]
    by_contra hge
    have hle : 2 ^ (2 ^ d) ≤ a + b := Nat.le_of_not_lt hge
    have hpos : 0 < (a + b) / 2 ^ (2 ^ d) := Nat.div_pos hle (by positivity)
    omega
  · rw [h2w, hr_eq]
    unfold chunkSum
    have hdk : 2 ^ (d - k) = 2 * 2 ^ r := by
      have : d - k = r + 1 := by omega
      rw [this, pow_succ']
    rw [hdk]
    have hsum_split :
        ∑ i ∈ Finset.range (2 * 2 ^ r), x / 2 ^ (w * i) % 2 ^ w =
          ∑ i ∈ Finset.range (2 ^ r),
            (x / 2 ^ (w * (2 * i)) % 2 ^ w + x / 2 ^ (w * (2 * i + 1)) % 2 ^ w) := by
      have hgen : ∀ (m : ℕ) (f : ℕ → ℕ),
          ∑ i ∈ Finset.range (2 * m), f i = ∑ i ∈ Finset.range m, (f (2 * i) + f (2 * i + 1)) := by
        intro m f
        induction m with
        | zero => simp
        | succ m ih =>
          rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega,
            Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
          ring
      exact hgen (2 ^ r) (fun i => x / 2 ^ (w * i) % 2 ^ w)
    rw [hsum_split]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hi' : i < 2 ^ r := Finset.mem_range.mp hi
    have hdm := (base_add_div_mod hB_pos i a b hno_carry).1
    have hBi : B ^ i = 2 ^ (2 * w * i) := (pow_mul 2 (2 * w) i).symm
    rw [← hBi]
    change (a + b) / B ^ i % B = _
    rw [hdm]
    have ha_i : a / B ^ i % B = x / 2 ^ (2 * w * i) % 2 ^ w := by
      simpa [a, B, mask, hi'] using masked_chunk w r x i
    have hb_i : b / B ^ i % B = (x >>> w) / 2 ^ (2 * w * i) % 2 ^ w := by
      simpa [b, B, mask, hi'] using masked_chunk w r (x >>> w) i
    rw [ha_i, hb_i, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
    congr 1
    · congr 2; ring
    · congr 2; ring

private def swarPopAux (d : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | fuel + 1, x =>
    let k := d - (fuel + 1)
    swarPopAux d fuel (swarStep d k x)

private lemma swarPopAux_spec (d : ℕ) :
    ∀ (fuel x : ℕ), fuel ≤ d → x < 2 ^ (2 ^ d) →
      swarPopAux d fuel x = chunkSum (2 ^ (d - fuel)) (2 ^ fuel) x
  | 0, x, _, hx => by
    simp only [swarPopAux, Nat.sub_zero, pow_zero, chunkSum, Finset.range_one,
      Finset.sum_singleton, mul_zero, pow_zero, Nat.div_one]
    exact (Nat.mod_eq_of_lt hx).symm
  | fuel + 1, x, hle, _ => by
    have hk : d - (fuel + 1) < d := by omega
    have hstep := swarStep_spec hk (x := x)
    have hsub1 : d - (fuel + 1) + 1 = d - fuel := by omega
    have hsub2 : d - (d - fuel) = fuel := by omega
    have hsub3 : d - (d - (fuel + 1)) = fuel + 1 := by omega
    change swarPopAux d fuel (swarStep d (d - (fuel + 1)) x) = _
    rw [swarPopAux_spec d fuel _ (by omega) hstep.1]
    rw [hsub1, hsub2, hsub3] at hstep
    exact hstep.2

/-- Exact SWAR popcount on a `2 ^ d`-bit natural number. -/
private def swarPop (d x : ℕ) : ℕ :=
  swarPopAux d d x

/-- Number of set bits of `x` strictly below `n`. -/
private def popPrefix (x n : ℕ) : ℕ :=
  ((Finset.range n).filter (fun j => x.testBit j = true)).card

private lemma swarPop_eq_popPrefix {d x : ℕ} (hx : x < 2 ^ (2 ^ d)) :
    swarPop d x = popPrefix x (2 ^ d) := by
  unfold swarPop popPrefix
  rw [swarPopAux_spec d d x le_rfl hx, Nat.sub_self, pow_zero]
  unfold chunkSum
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp only [one_mul, pow_one, Nat.testBit_eq_decide_div_mod_eq]
  have hmod : x / 2 ^ i % 2 < 2 := Nat.mod_lt _ (by omega)
  by_cases h1 : x / 2 ^ i % 2 = 1
  · simp [h1]
  · have h0 : x / 2 ^ i % 2 = 0 := by omega
    simp [h0]

/-! ## Section 2: Prefix-sum binary tree over 4096-bit leaves -/

private def leafLog : ℕ := 12

private inductive BitTree where
  | empty
  | leaf (bits : ℕ) (cnt : ℕ)
  | node (left right : BitTree) (leftCnt : ℕ) (totalCnt : ℕ)

private def BitTree.total : BitTree → ℕ
  | .empty => 0
  | .leaf _ c => c
  | .node _ _ _ t => t

private def buildTree (L : ℕ) : ℕ → ℕ → BitTree
  | 0, x => if x = 0 then .empty else .leaf x (swarPop L x)
  | h + 1, x =>
    if x = 0 then .empty
    else
      let half := 1 <<< (L + h)
      let lo := x &&& ((1 <<< half) - 1)
      let hi := x >>> half
      let lTree := buildTree L h lo
      let rTree := buildTree L h hi
      .node lTree rTree lTree.total (lTree.total + rTree.total)

private def queryTree (L : ℕ) : ℕ → BitTree → ℕ → ℕ
  | _, .empty, _ => 0
  | 0, .leaf bits _, n => swarPop L (bits &&& ((1 <<< n) - 1))
  | 0, .node _ _ _ _, _ => 0
  | _ + 1, .leaf _ _, _ => 0
  | h + 1, .node lTree rTree leftCnt _, n =>
    let half := 1 <<< (L + h)
    if n < half then queryTree L h lTree n
    else leftCnt + queryTree L h rTree (n - half)

private lemma popPrefix_zero (n : ℕ) : popPrefix 0 n = 0 := by
  simp [popPrefix]

private lemma popPrefix_mask {x n m : ℕ} (hnm : n ≤ m) :
    popPrefix (x &&& ((1 <<< n) - 1)) m = popPrefix x n := by
  unfold popPrefix
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range, Nat.testBit_and, Nat.shiftLeft_eq, one_mul,
    Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨_, hx, hj⟩
    exact ⟨hj, hx⟩
  · rintro ⟨hj, hx⟩
    exact ⟨lt_of_lt_of_le hj hnm, hx, hj⟩

private lemma popPrefix_split (x a b : ℕ) :
    popPrefix x (a + b) = popPrefix (x &&& ((1 <<< a) - 1)) a + popPrefix (x >>> a) b := by
  rw [popPrefix_mask le_rfl]
  unfold popPrefix
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [Nat.testBit_shiftRight]

private def TreeOK (L h x : ℕ) (t : BitTree) : Prop :=
  t.total = popPrefix x (2 ^ (L + h)) ∧
  ∀ n ≤ 2 ^ (L + h), queryTree L h t n = popPrefix x n

private lemma buildTree_ok (L : ℕ) :
    ∀ (h x : ℕ), x < 2 ^ (2 ^ (L + h)) → TreeOK L h x (buildTree L h x)
  | 0, x, hx => by
    unfold buildTree TreeOK
    split_ifs with hx0
    · subst hx0
      exact ⟨by simp only [BitTree.total, popPrefix_zero],
        fun n _ => by simp only [queryTree, popPrefix_zero]⟩
    · constructor
      · simp only [BitTree.total, Nat.add_zero]
        rw [Nat.add_zero] at hx
        exact swarPop_eq_popPrefix hx
      · intro n hn
        simp only [queryTree]
        rw [Nat.add_zero] at hn
        have hlt : x &&& ((1 <<< n) - 1) < 2 ^ (2 ^ L) := by
          have h1 : x &&& ((1 <<< n) - 1) < 2 ^ n := by
            apply Nat.and_lt_two_pow
            rw [Nat.shiftLeft_eq, one_mul]
            exact Nat.sub_lt (Nat.two_pow_pos n) (by decide)
          exact h1.trans_le (Nat.pow_le_pow_right (by decide) hn)
        rw [swarPop_eq_popPrefix hlt, popPrefix_mask hn]
  | h + 1, x, hx => by
    unfold buildTree TreeOK
    split_ifs with hx0
    · subst hx0
      exact ⟨by simp only [BitTree.total, popPrefix_zero],
        fun n _ => by simp only [queryTree, popPrefix_zero]⟩
    · set half := 2 ^ (L + h)
      have hhalf_eq : 1 <<< (L + h) = half := by simp [half, Nat.shiftLeft_eq]
      have h2half : 2 ^ (L + (h + 1)) = half + half := by
        rw [show L + (h + 1) = (L + h) + 1 by omega, pow_succ, mul_two]
      set lo := x &&& ((1 <<< half) - 1)
      set hi := x >>> half
      have hlo_lt : lo < 2 ^ half := by
        apply Nat.and_lt_two_pow
        rw [Nat.shiftLeft_eq, one_mul]
        exact Nat.sub_lt (Nat.two_pow_pos half) (by omega)
      have hhi_lt : hi < 2 ^ half := by
        dsimp only [hi]
        rw [Nat.shiftRight_eq_div_pow]
        apply Nat.div_lt_of_lt_mul
        rw [← pow_add, ← h2half]
        exact hx
      have ihL := buildTree_ok L h lo hlo_lt
      have ihR := buildTree_ok L h hi hhi_lt
      have hlo_eq : ∀ n ≤ half, popPrefix lo n = popPrefix x n := by
        intro n hn
        unfold popPrefix
        congr 1
        ext j
        simp only [Finset.mem_filter, Finset.mem_range, lo, Nat.testBit_and, Nat.shiftLeft_eq,
          one_mul, Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨hj, hx', _⟩; exact ⟨hj, hx'⟩
        · rintro ⟨hj, hx'⟩; exact ⟨hj, hx', lt_of_lt_of_le hj hn⟩
      constructor
      · rw [hhalf_eq, h2half]
        change (buildTree L h lo).total + (buildTree L h hi).total = popPrefix x (half + half)
        rw [ihL.1, ihR.1, popPrefix_split x half half]
      · intro n hn
        dsimp only
        rw [queryTree, hhalf_eq]
        split_ifs with hlt
        · rw [ihL.2 n (le_of_lt hlt), hlo_eq n (le_of_lt hlt)]
        · have hge : half ≤ n := Nat.le_of_not_lt hlt
          have hsub : n - half ≤ half := by omega
          rw [ihL.1, ihR.2 (n - half) hsub]
          have hsplit := popPrefix_split x half (n - half)
          rw [show half + (n - half) = n by omega] at hsplit
          exact hsplit.symm

/-! ## Section 3: Binary-doubling Eratosthenes sieve -/

/-- Set bits at `0, p, 2p, ..., (m - 1)p` using `fuel` halving steps (`m < 2 ^ fuel`). -/
private def repAux (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _, 0 => 0
  | fuel + 1, m =>
    let half := m / 2
    let r := repAux p fuel half
    let dbl := r ||| (r <<< (p * half))
    if m % 2 = 0 then dbl else 1 ||| (dbl <<< p)

private lemma repAux_testBit (p : ℕ) (hp : 0 < p) :
    ∀ (fuel m j : ℕ), m < 2 ^ fuel →
      (repAux p fuel m).testBit j = decide (j % p = 0 ∧ j / p < m)
  | 0, m, j, hm => by
    have hm0 : m = 0 := by simpa using hm
    subst hm0
    simp [repAux]
  | fuel + 1, 0, j, _ => by
    simp [repAux]
  | fuel + 1, m + 1, j, hm => by
    set n := m + 1
    set half := n / 2
    have hhalf : half < 2 ^ fuel := by
      have : n < 2 * 2 ^ fuel := by simpa [pow_succ'] using hm
      omega
    have ih := fun i => repAux_testBit p hp fuel half i hhalf
    set r := repAux p fuel half
    set dbl := r ||| (r <<< (p * half))
    have hdbl : ∀ i, dbl.testBit i = decide (i % p = 0 ∧ i / p < 2 * half) := by
      intro i
      rw [Nat.testBit_or, Nat.testBit_shiftLeft, ih i, ih (i - p * half)]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨hle, h1, h2⟩)
        · exact ⟨h1, by omega⟩
        · have heq : i = (i - p * half) + p * half := by omega
          have hmod : i % p = 0 := by
            conv_lhs => rw [heq]
            rw [Nat.add_mul_mod_self_left, h1]
          have hdiv : i / p = (i - p * half) / p + half := by
            conv_lhs => rw [heq]
            rw [Nat.add_mul_div_left _ _ hp]
          exact ⟨hmod, by omega⟩
      · rintro ⟨h1, h2⟩
        by_cases hlt : i / p < half
        · exact Or.inl ⟨h1, hlt⟩
        · refine Or.inr ?_
          have hge : half ≤ i / p := Nat.le_of_not_lt hlt
          have hle : p * half ≤ i := by
            have := Nat.div_add_mod i p
            have := Nat.mul_le_mul_left p hge
            omega
          have heq : i = (i - p * half) + p * half := by omega
          have hmod : (i - p * half) % p = 0 := by
            have h0 := h1
            rw [heq, Nat.add_mul_mod_self_left] at h0
            exact h0
          have hdiv : i / p = (i - p * half) / p + half := by
            conv_lhs => rw [heq]
            rw [Nat.add_mul_div_left _ _ hp]
          exact ⟨hle, hmod, by omega⟩
    change (if n % 2 = 0 then dbl else 1 ||| (dbl <<< p)).testBit j = _
    split_ifs with heven
    · rw [hdbl j, show 2 * half = n by omega]
    · rw [Nat.testBit_or, Nat.testBit_shiftLeft, hdbl (j - p)]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_one_eq_true_iff_self_eq_zero]
      constructor
      · rintro (rfl | ⟨hle, h1, h2⟩)
        · exact ⟨Nat.zero_mod p, by rw [Nat.zero_div]; omega⟩
        · have heq : j = (j - p) + p * 1 := by omega
          have hmod : j % p = 0 := by
            conv_lhs => rw [heq]
            rw [Nat.add_mul_mod_self_left, h1]
          have hdiv : j / p = (j - p) / p + 1 := by
            conv_lhs => rw [heq]
            rw [Nat.add_mul_div_left _ _ hp]
          exact ⟨hmod, by omega⟩
      · rintro ⟨h1, h2⟩
        by_cases hj0 : j = 0
        · exact Or.inl hj0
        · refine Or.inr ?_
          have hle : p ≤ j := by
            have hdivmod := Nat.div_add_mod j p
            rw [h1, add_zero] at hdivmod
            have hq : 1 ≤ j / p := Nat.pos_of_ne_zero (fun hq0 => by
              rw [hq0, mul_zero] at hdivmod
              exact hj0 hdivmod.symm)
            have hmul := Nat.mul_le_mul_left p hq
            rw [mul_one] at hmul
            omega
          have heq : j = (j - p) + p * 1 := by omega
          have hmod : (j - p) % p = 0 := by
            have h0 := h1
            rw [heq, Nat.add_mul_mod_self_left] at h0
            exact h0
          have hdiv : j / p = (j - p) / p + 1 := by
            conv_lhs => rw [heq]
            rw [Nat.add_mul_div_left _ _ hp]
          exact ⟨hle, hmod, by omega⟩

/-- Mark all proper multiples `2p, 3p, ... < N` for each `p ∈ ps`. -/
private def markPrimes (N : ℕ) (acc : ℕ) : List ℕ → ℕ
  | [] => acc
  | p :: rest =>
    let m := (N - 1) / p
    if m < 2 then markPrimes N acc rest
    else
      let bits := (repAux p 22 (m - 1)) <<< (2 * p)
      markPrimes N (acc ||| bits) rest

private lemma markPrimes_testBit (N : ℕ) (hN : N ≤ 2 ^ 22) (ps : List ℕ) (acc n : ℕ)
    (hps : ∀ p ∈ ps, 2 ≤ p) :
    (markPrimes N acc ps).testBit n = true ↔
      acc.testBit n = true ∨ (n < N ∧ ∃ p ∈ ps, 2 * p ≤ n ∧ p ∣ n) := by
  induction ps generalizing acc with
  | nil => simp [markPrimes]
  | cons p rest ih =>
    have hp : 2 ≤ p := hps p (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, 2 ≤ q := fun q hq => hps q (List.mem_cons_of_mem p hq)
    unfold markPrimes
    dsimp only
    set m := (N - 1) / p
    split_ifs with hm
    · rw [ih acc hrest]
      constructor
      · rintro (h | ⟨hn, q, hq, h2q, hdvd⟩)
        · exact Or.inl h
        · exact Or.inr ⟨hn, q, List.mem_cons_of_mem p hq, h2q, hdvd⟩
      · rintro (h | ⟨hn, q, hq, h2q, hdvd⟩)
        · exact Or.inl h
        · rcases List.mem_cons.mp hq with hqp | hq'
          · subst hqp
            exfalso
            have hle : 2 * q ≤ N - 1 := by omega
            have hm2 : 2 ≤ (N - 1) / q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
            omega
          · exact Or.inr ⟨hn, q, hq', h2q, hdvd⟩
    · rw [ih _ hrest, Nat.testBit_or, Bool.or_eq_true,
        Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
      have hm1 : m - 1 < 2 ^ 22 := by
        have : m ≤ N - 1 := Nat.div_le_self _ _
        omega
      rw [repAux_testBit p (by omega) 22 (m - 1) (n - 2 * p) hm1, decide_eq_true_eq]
      have hbit_iff : (2 * p ≤ n ∧ (n - 2 * p) % p = 0 ∧ (n - 2 * p) / p < m - 1) ↔
          (n < N ∧ 2 * p ≤ n ∧ p ∣ n) := by
        constructor
        · rintro ⟨h2p, hmod, hdiv⟩
          have heq : n = (n - 2 * p) + p * 2 := by omega
          have hdvd : p ∣ n := by
            rw [Nat.dvd_iff_mod_eq_zero, heq, Nat.add_mul_mod_self_left, hmod]
          have hq : n / p = (n - 2 * p) / p + 2 := by
            conv_lhs => rw [heq]
            rw [Nat.add_mul_div_left _ _ (by omega)]
          have hqm : n / p ≤ m := by omega
          have hmul : p * (n / p) = n := Nat.mul_div_cancel' hdvd
          have hmN : p * m ≤ N - 1 := Nat.mul_div_le (N - 1) p
          have hleN : n ≤ N - 1 := by
            calc n = p * (n / p) := hmul.symm
              _ ≤ p * m := Nat.mul_le_mul_left p hqm
              _ ≤ N - 1 := hmN
          exact ⟨by omega, h2p, hdvd⟩
        · rintro ⟨hn, h2p, hdvd⟩
          have heq : n = (n - 2 * p) + p * 2 := by omega
          have hmod : (n - 2 * p) % p = 0 := by
            have h0 : n % p = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd
            rw [heq, Nat.add_mul_mod_self_left] at h0
            exact h0
          have hq : n / p = (n - 2 * p) / p + 2 := by
            conv_lhs => rw [heq]
            rw [Nat.add_mul_div_left _ _ (by omega)]
          have hqm : n / p ≤ m := Nat.div_le_div_right (by omega)
          exact ⟨h2p, hmod, by omega⟩
      rw [hbit_iff]
      constructor
      · rintro ((hacc | ⟨hn, h2p, hdvd⟩) | ⟨hn, q, hq, h2q, hdvd⟩)
        · exact Or.inl hacc
        · exact Or.inr ⟨hn, p, List.mem_cons_self .., h2p, hdvd⟩
        · exact Or.inr ⟨hn, q, List.mem_cons_of_mem p hq, h2q, hdvd⟩
      · rintro (hacc | ⟨hn, q, hq, h2q, hdvd⟩)
        · exact Or.inl (Or.inl hacc)
        · rcases List.mem_cons.mp hq with rfl | hq'
          · exact Or.inl (Or.inr ⟨hn, h2q, hdvd⟩)
          · exact Or.inr ⟨hn, q, hq', h2q, hdvd⟩

private def sieveSingle (N : ℕ) (ps : List ℕ) : ℕ :=
  (((1 <<< (N - 2)) - 1) <<< 2) ^^^ markPrimes N 0 ps

/-! ## Section 4: Concrete problem data and kernel verification -/

private def limitN : ℕ := 2276136

/-- All 239 primes `p ≤ 1508` (`1509 ^ 2 = 2277081 > 2276136`). -/
private def smallPrimes : List ℕ := [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
  97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191,
  193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283,
  293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401,
  409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509,
  521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631,
  641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751,
  757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877,
  881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009,
  1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097,
  1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217,
  1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307,
  1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447,
  1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499
]

/-- Primes `< 40` (`40 ^ 2 > 1509`), used to certify completeness of `smallPrimes`. -/
private def tinyPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]

private def isCompositeOrSmall (n : ℕ) : Bool :=
  decide (n < 2) || tinyPrimes.any (fun d => decide (d < n) && decide (n % d = 0))

/-- Linear-time scan certifying every prime in `[cur, cur + count)` appears in `ps`. -/
private def checkRange : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => true
  | count + 1, cur, ps =>
    match ps with
    | p :: rest =>
      if cur = p then checkRange count (cur + 1) rest
      else isCompositeOrSmall cur && checkRange count (cur + 1) (p :: rest)
    | [] =>
      isCompositeOrSmall cur && checkRange count (cur + 1) []

set_option maxRecDepth 20000 in
private theorem checkRange_ok : checkRange 1509 0 smallPrimes = true := by rfl

set_option maxRecDepth 20000 in
private theorem smallPrimes_ge_two_ok : smallPrimes.all (fun p => decide (2 ≤ p)) = true := by rfl

private theorem tinyPrimes_ge_two_ok : tinyPrimes.all (fun d => decide (2 ≤ d)) = true := by rfl

private lemma smallPrimes_ge_two : ∀ p ∈ smallPrimes, 2 ≤ p := by
  intro p hp
  have h := List.all_eq_true.mp smallPrimes_ge_two_ok p hp
  exact of_decide_eq_true h

private lemma not_prime_of_isCompositeOrSmall {n : ℕ} (h : isCompositeOrSmall n = true) :
    ¬ Nat.Prime n := by
  intro hprime
  unfold isCompositeOrSmall at h
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true] at h
  rcases h with h2 | ⟨d, hd, hdn, hmod⟩
  · have := hprime.two_le; omega
  · have hd2 : 2 ≤ d := of_decide_eq_true (List.all_eq_true.mp tinyPrimes_ge_two_ok d hd)
    have hdvd : d ∣ n := Nat.dvd_iff_mod_eq_zero.mpr hmod
    rcases hprime.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega

private lemma checkRange_sound :
    ∀ (count cur : ℕ) (ps : List ℕ) (p : ℕ),
      checkRange count cur ps = true →
      cur ≤ p → p < cur + count → Nat.Prime p → p ∈ ps
  | 0, _, _, _, _, hlo, hhi, _ => by omega
  | count + 1, cur, ps, p, hchk, hlo, hhi, hprime => by
    unfold checkRange at hchk
    cases ps with
    | nil =>
      simp only [Bool.and_eq_true] at hchk
      by_cases hcur : p = cur
      · subst hcur
        exact absurd hprime (not_prime_of_isCompositeOrSmall hchk.1)
      · exact checkRange_sound count (cur + 1) [] p hchk.2 (by omega) (by omega) hprime
    | cons q rest =>
      dsimp only at hchk
      split_ifs at hchk with heq
      · by_cases hcur : p = cur
        · subst hcur; rw [heq]; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem q
            (checkRange_sound count (cur + 1) rest p hchk (by omega) (by omega) hprime)
      · simp only [Bool.and_eq_true] at hchk
        by_cases hcur : p = cur
        · subst hcur
          exact absurd hprime (not_prime_of_isCompositeOrSmall hchk.1)
        · exact checkRange_sound count (cur + 1) (q :: rest) p hchk.2 (by omega) (by omega) hprime

private lemma smallPrimes_complete : ∀ p < 1509, Nat.Prime p → p ∈ smallPrimes := by
  intro p hp hprime
  exact checkRange_sound 1509 0 smallPrimes p checkRange_ok (Nat.zero_le p) (by omega) hprime

private def primeMask : ℕ := sieveSingle limitN smallPrimes

private lemma primeMask_testBit (n : ℕ) (hn : n < limitN) :
    primeMask.testBit n = true ↔ Nat.Prime n := by
  unfold primeMask sieveSingle
  rw [Nat.testBit_xor]
  have hmask_bit : ((((1 <<< (limitN - 2)) - 1) <<< 2).testBit n) = decide (2 ≤ n) := by
    rw [Nat.testBit_shiftLeft, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    by_cases h2 : 2 ≤ n
    · have hsub : n - 2 < limitN - 2 := by omega
      simp [h2, hsub]
    · simp [h2]
  rw [hmask_bit]
  have hmark := markPrimes_testBit limitN (by decide) smallPrimes 0 n smallPrimes_ge_two
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or] at hmark
  constructor
  · intro hxor
    have h2 : 2 ≤ n := by
      by_contra hlt
      have hfalse : decide (2 ≤ n) = false := decide_eq_false hlt
      rw [hfalse, Bool.false_xor] at hxor
      rcases hmark.mp hxor with ⟨_, p, hp, h2p, _⟩
      have := smallPrimes_ge_two p hp
      omega
    have hcomp_false : (markPrimes limitN 0 smallPrimes).testBit n = false := by
      rw [decide_eq_true h2, Bool.true_xor, Bool.not_eq_true'] at hxor
      exact hxor
    by_contra hnotp
    have hmin_p : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
    have hmin_dvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hmin_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnotp
    have hmin_lt : n.minFac < 1509 := by
      by_contra hge
      have h1 : 1509 ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left (Nat.le_of_not_lt hge) 2
      have h2' : limitN < 1509 ^ 2 := by decide
      omega
    have hmin_mem : n.minFac ∈ smallPrimes := smallPrimes_complete n.minFac hmin_lt hmin_p
    have h2min : 2 * n.minFac ≤ n := by
      have h2' : 2 ≤ n.minFac := hmin_p.two_le
      nlinarith
    have htrue : (markPrimes limitN 0 smallPrimes).testBit n = true :=
      hmark.mpr ⟨hn, n.minFac, hmin_mem, h2min, hmin_dvd⟩
    rw [hcomp_false] at htrue
    exact Bool.false_ne_true htrue
  · intro hp
    have h2 : 2 ≤ n := hp.two_le
    rw [decide_eq_true h2, Bool.true_xor, Bool.not_eq_true']
    cases h : (markPrimes limitN 0 smallPrimes).testBit n with
    | false => rfl
    | true =>
      exfalso
      rcases hmark.mp h with ⟨_, p, hp_mem, h2p, hdvd⟩
      have hp2 : 2 ≤ p := smallPrimes_ge_two p hp_mem
      rcases hp.eq_one_or_self_of_dvd p hdvd with rfl | rfl <;> omega

private lemma mask_above_two_lt (m : ℕ) (hm : 2 ≤ m) :
    (((1 <<< (m - 2)) - 1) <<< 2) < 2 ^ m := by
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul]
  have hsub : 2 ^ (m - 2) - 1 < 2 ^ (m - 2) :=
    Nat.sub_lt (Nat.two_pow_pos (m - 2)) (by decide)
  have hexp : m - 2 + 2 = m := by omega
  calc (2 ^ (m - 2) - 1) * 2 ^ 2 < 2 ^ (m - 2) * 2 ^ 2 :=
        Nat.mul_lt_mul_of_pos_right hsub (by decide)
    _ = 2 ^ (m - 2 + 2) := (pow_add 2 (m - 2) 2).symm
    _ = 2 ^ m := by rw [hexp]

private lemma primeMask_lt : primeMask < 2 ^ (2 ^ (leafLog + 10)) := by
  have hN_le : limitN ≤ 2 ^ (leafLog + 10) := by decide
  have h1 : (((1 <<< (limitN - 2)) - 1) <<< 2) < 2 ^ limitN :=
    mask_above_two_lt limitN (by decide)
  have h2 : markPrimes limitN 0 smallPrimes < 2 ^ limitN := by
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    cases h : (markPrimes limitN 0 smallPrimes).testBit i with
    | false => rfl
    | true =>
      exfalso
      have hmark := (markPrimes_testBit limitN (by decide) smallPrimes 0 i smallPrimes_ge_two).mp h
      simp only [Nat.zero_testBit, Bool.false_eq_true, false_or] at hmark
      omega
  have hxor : primeMask < 2 ^ limitN := Nat.xor_lt_two_pow h1 h2
  exact hxor.trans_le (Nat.pow_le_pow_right (by omega) hN_le)

private def primeTree : BitTree := buildTree leafLog 10 primeMask

private lemma queryTree_eq_primeCounting {n : ℕ} (hn : n < limitN) :
    queryTree leafLog 10 primeTree (n + 1) = n.primeCounting := by
  have hok := buildTree_ok leafLog 10 primeMask primeMask_lt
  have hle : n + 1 ≤ 2 ^ (leafLog + 10) := by
    have : limitN ≤ 2 ^ (leafLog + 10) := by decide
    omega
  rw [primeTree, hok.2 (n + 1) hle, ← Nat.primesLE_card_eq_primeCounting]
  unfold popPrefix
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, Nat.mem_primesLE]
  constructor
  · rintro ⟨hm, hbit⟩
    exact ⟨hm, (primeMask_testBit m (by omega)).mp hbit⟩
  · rintro ⟨hm, hprime⟩
    exact ⟨hm, (primeMask_testBit m (by omega)).mpr hprime⟩

/-- First half (268 intervals) of the monotonicity partition covering `[1324, 758711)`. -/
private def steps1 : List ℕ := [
  6, 8, 12, 26, 35, 36, 34, 26, 28, 25, 23, 14, 16, 22, 21, 11, 26, 23, 17, 21, 21, 32, 33, 40,
  27, 34, 35, 47, 40, 30, 30, 35, 45, 36, 36, 41, 24, 41, 32, 37, 28, 38, 45, 56, 48, 34, 25,
  39, 44, 39, 48, 41, 65, 43, 40, 50, 45, 62, 55, 52, 44, 50, 55, 60, 60, 57, 48, 37, 40, 67,
  76, 66, 61, 59, 53, 49, 45, 46, 37, 53, 61, 69, 63, 64, 66, 88, 92, 86, 88, 84, 92, 88, 83,
  85, 69, 86, 73, 77, 51, 53, 63, 76, 64, 65, 70, 92, 115, 103, 108, 102, 94, 111, 112, 90, 60,
  80, 92, 112, 84, 85, 119, 118, 110, 131, 124, 123, 114, 123, 111, 122, 112, 131, 139, 153,
  108, 99, 90, 96, 100, 117, 124, 124, 124, 118, 151, 121, 162, 147, 147, 154, 159, 183, 164,
  185, 202, 177, 153, 157, 158, 152, 169, 174, 207, 183, 145, 168, 161, 199, 203, 201, 183,
  180, 180, 169, 201, 176, 159, 182, 205, 206, 225, 247, 232, 250, 248, 219, 225, 240, 251,
  247, 240, 214, 219, 229, 226, 233, 226, 251, 259, 323, 318, 283, 305, 285, 289, 288, 292,
  242, 242, 241, 272, 296, 311, 329, 291, 333, 318, 318, 299, 294, 334, 308, 354, 354, 389,
  433, 430, 433, 415, 408, 383, 346, 391, 370, 349, 389, 356, 367, 371, 360, 346, 360, 392,
  443, 448, 425, 424, 470, 457, 459, 498, 463, 493, 520, 522, 495, 485, 465, 463, 494, 499,
  500, 506, 508, 493, 570, 556, 622
]

/-- Second half (268 intervals) of the monotonicity partition covering `[1324, 758711)`. -/
private def steps2 : List ℕ := [
  623, 611, 570, 547, 571, 610, 574, 633, 575, 648, 608,
  665, 666, 657, 623, 603, 658, 636, 597, 653, 667, 683, 717, 713, 711, 717, 763, 722, 774,
  753, 811, 813, 808, 816, 892, 846, 788, 799, 793, 875, 879, 881, 983, 964, 904, 895, 909,
  856, 846, 835, 865, 912, 910, 922, 932, 918, 943, 963, 972, 1027, 1015, 1043, 1083, 1139,
  1161, 1177, 1113, 1076, 1166, 1184, 1169, 1185, 1152, 1121, 1186, 1173, 1205, 1228, 1300,
  1280, 1268, 1176, 1241, 1240, 1310, 1320, 1386, 1406, 1445, 1396, 1330, 1332, 1408, 1541,
  1558, 1496, 1522, 1553, 1579, 1410, 1515, 1393, 1480, 1426, 1413, 1591, 1569, 1486, 1551,
  1620, 1761, 1703, 1818, 1854, 1893, 1909, 1830, 1911, 1868, 1947, 1966, 1941, 1985, 1897,
  1908, 1952, 1927, 1936, 1854, 1979, 2042, 2022, 1950, 1933, 2003, 2055, 2056, 2217, 2112,
  2314, 2285, 2319, 2379, 2404, 2280, 2256, 2247, 2343, 2442, 2450, 2418, 2463, 2575, 2659,
  2584, 2637, 2582, 2718, 2740, 2726, 2796, 2737, 2651, 2757, 2712, 2794, 2819, 2828, 2908,
  3028, 3044, 3079, 3107, 3082, 3305, 3259, 3104, 3150, 3016, 3162, 3241, 3195, 3146, 3197,
  3339, 3351, 3402, 3455, 3585, 3617, 3534, 3631, 3670, 3597, 3591, 3679, 3798, 3764, 3673,
  3698, 3922, 3897, 4008, 4131, 4275, 4157, 4222, 4146, 4119, 4365, 4326, 4395, 4533, 4459,
  4564, 4564, 4635, 4724, 4638, 4529, 4573, 4684, 4470, 4440, 4613, 4843, 4891, 4863, 4859,
  4920, 4835, 4966, 5075, 5035, 5132, 5427, 5317, 5511, 5402, 5438, 5752, 5794, 5997, 5972,
  5969, 5880, 5712, 5923, 5964, 6204, 6072, 6120, 6263, 6337, 6123, 6201, 6286, 6323, 6480,
  6635, 6550, 6492, 6651, 6753, 6897, 6979, 7170, 5211
]

private def steps : List ℕ := steps1 ++ steps2

private def checkAll (T : BitTree) : ℕ → List ℕ → Bool
  | _, [] => true
  | lo, s :: rest =>
    let hi := lo + s - 1
    let lhs := queryTree leafLog 10 T (3 * hi + 1) + queryTree leafLog 10 T (hi + 1)
    let rhs := 2 * queryTree leafLog 10 T (2 * lo + 1)
    if lhs ≤ rhs then checkAll T (lo + s) rest else false

private def runCheck : Bool :=
  let T := primeTree
  let p1323 := queryTree leafLog 10 T (1323 + 1)
  let p2646 := queryTree leafLog 10 T (2 * 1323 + 1)
  let p3969 := queryTree leafLog 10 T (3 * 1323 + 1)
  decide (2 * p2646 < p1323 + p3969) && checkAll T 1324 steps

set_option maxRecDepth 20000 in
private theorem steps_sum : 1324 + steps.sum = 758711 := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem runCheck_ok : runCheck = true := by rfl

private lemma runCheck_parts :
    2 * queryTree leafLog 10 primeTree (2 * 1323 + 1) <
      queryTree leafLog 10 primeTree (1323 + 1) + queryTree leafLog 10 primeTree (3 * 1323 + 1) ∧
    checkAll primeTree 1324 steps = true := by
  have h := runCheck_ok
  unfold runCheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

private lemma checkAll_sound (T : BitTree)
    (hT : ∀ {n : ℕ}, n < limitN → queryTree leafLog 10 T (n + 1) = n.primeCounting) :
    ∀ (ss : List ℕ) (lo k : ℕ),
      checkAll T lo ss = true →
      lo + ss.sum ≤ 758711 →
      lo ≤ k → k < lo + ss.sum →
      (3 * k).primeCounting - (2 * k).primeCounting ≤
        (2 * k).primeCounting - k.primeCounting
  | [], lo, k, _, _, hlo, hhi => by simp at hhi; omega
  | s :: rest, lo, k, hchk, hbound, hlo, hhi => by
    unfold checkAll at hchk
    dsimp only at hchk
    simp only [List.sum_cons] at hbound hhi
    split_ifs at hchk with hineq
    by_cases hk : k < lo + s
    · set hi := lo + s - 1
      have hkhi : k ≤ hi := by omega
      have hhi_lt : 3 * hi < limitN := by unfold limitN; omega
      have h2lo_lt : 2 * lo < limitN := by unfold limitN; omega
      rw [hT hhi_lt, hT (by omega : hi < limitN), hT h2lo_lt] at hineq
      have h1 : k.primeCounting ≤ hi.primeCounting := Nat.monotone_primeCounting hkhi
      have h2 : (3 * k).primeCounting ≤ (3 * hi).primeCounting :=
        Nat.monotone_primeCounting (by omega)
      have h3 : (2 * lo).primeCounting ≤ (2 * k).primeCounting :=
        Nat.monotone_primeCounting (by omega)
      omega
    · exact checkAll_sound T hT rest (lo + s) k hchk (by omega) (by omega) (by omega)

end OMA.OEISA342070_R2_H2

theorem OMA.solution : OMA.R_oeis_a342070_R2.H2 := by
  rcases OMA.OEISA342070_R2_H2.runCheck_parts with ⟨hrev, hall⟩
  constructor
  · rw [OMA.OEISA342070_R2_H2.queryTree_eq_primeCounting (n := 2 * 1323) (by decide),
      OMA.OEISA342070_R2_H2.queryTree_eq_primeCounting (n := 1323) (by decide),
      OMA.OEISA342070_R2_H2.queryTree_eq_primeCounting (n := 3 * 1323) (by decide)] at hrev
    exact hrev
  · intro k hlo hhi
    have hsum := OMA.OEISA342070_R2_H2.steps_sum
    exact OMA.OEISA342070_R2_H2.checkAll_sound OMA.OEISA342070_R2_H2.primeTree
      (fun hn => OMA.OEISA342070_R2_H2.queryTree_eq_primeCounting hn)
      OMA.OEISA342070_R2_H2.steps 1324 k hall (by omega) (by omega) (by omega)
