import OMAStatements.S_oeis_a334917

/-!
Fixed-point witnesses and strict lower bounds identify all eleven record bases below 107.
The same bounds make 107 a record whenever its least fixed point greater than one exists.
-/

namespace OMA.P_oeis_a334917

open OMA.S_oeis_a334917

private def step (s d : ℕ) : ℕ := (s + d) * d

private theorem step_mono {s t d e : ℕ} (hst : s ≤ t) (hde : d ≤ e) :
    step s d ≤ step t e :=
  Nat.mul_le_mul (Nat.add_le_add hst hde) hde

private theorem eval_div {b : ℕ} (hb : 1 < b) (n : ℕ) :
    digitEval b n = step (digitEval b (n / b)) (n % b) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [digitEval, step]
  · simp [digitEval, Nat.digits_eq_cons_digits_div hb hn.ne', List.foldl_append, step]

private theorem eval_single {b n : ℕ} (hb : 1 < b) (hn : n < b) :
    digitEval b n = n * n := by
  rw [eval_div hb, Nat.div_eq_of_lt hn, Nat.mod_eq_of_lt hn]
  simp [digitEval, step]

private def evalThree (b n : ℕ) : ℕ :=
  let a := n / b / b
  step (step (a * a) (n / b % b)) (n % b)

private theorem eval_eq_evalThree {b n : ℕ} (hb : 1 < b) (hn : n / b / b < b) :
    digitEval b n = evalThree b n := by
  rw [eval_div hb n, eval_div hb (n / b), eval_single hb hn]
  rfl

private theorem step_step_lt_cube {b a y z : ℕ} (hb : 1 < b) (ha : a ≤ 1)
    (hy : y < b) (hz : z < b) : step (step a y) z < b ^ 3 := by
  have h := step_mono (step_mono ha (show y ≤ b - 1 by omega))
    (show z ≤ b - 1 by omega)
  refine h.trans_lt ?_
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  unfold step
  nlinarith [Nat.zero_le (c ^ 2)]

private theorem eval_prefix_lt_cube {b n : ℕ} (hb : 1 < b) (hn : n < 2 * b ^ 2) :
    digitEval b n < b ^ 3 := by
  have hb0 : 0 < b := by omega
  have ha : n / b / b < 2 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity)]
    simpa [pow_two] using hn
  rw [eval_eq_evalThree hb (by omega)]
  have ha' : n / b / b ≤ 1 := by omega
  exact step_step_lt_cube hb (Nat.mul_le_mul ha' ha')
    (Nat.mod_lt _ hb0) (Nat.mod_lt _ hb0)

private def suffixValue (b x y z : ℕ) : ℕ := (x * b + y) * b + z

private def suffixEval (x y z : ℕ) : ℕ := step (step (x * x) y) z

private theorem eval_split_three {b n : ℕ} (hb : 1 < b) :
    digitEval b n = (n / b / b % b) * (n / b % b) * (n % b) * digitEval b (n / b ^ 3) +
      suffixEval (n / b / b % b) (n / b % b) (n % b) := by
  rw [eval_div hb n, eval_div hb (n / b), eval_div hb (n / b / b)]
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_two, show b * b ^ 2 = b ^ 3 by ring]
  unfold suffixEval step
  ring

private theorem value_split_three (b n : ℕ) :
    n = b ^ 3 * (n / b ^ 3) + suffixValue b (n / b / b % b) (n / b % b) (n % b) := by
  conv_lhs => rw [← Nat.mod_add_div n b, ← Nat.mod_add_div (n / b) b,
    ← Nat.mod_add_div (n / b / b) b]
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_two, ← pow_succ]
  unfold suffixValue
  ring

private theorem suffixEval_lt_of_prod_zero {b x y z : ℕ} (hb : 1 < b)
    (hy : y < b) (hz : z < b) (h : x * y * z = 0) : suffixEval x y z < b ^ 3 := by
  rcases mul_eq_zero.mp h with hxy | rfl
  · rcases mul_eq_zero.mp hxy with rfl | rfl
    · exact step_step_lt_cube hb (by decide : (0 : ℕ) ≤ 1) hy hz
    · simpa [suffixEval, step] using
        (step_step_lt_cube hb (a := 0) (y := 0) (z := z) (by decide) (by omega) hz)
  · simp [suffixEval, step, show 0 < b ^ 3 by positivity]

-- For a fixed prefix, the equation for the last digit is quadratic.
private def lastDigit (b p t : ℕ) : ℕ :=
  let c := if t = 0 then 1 else (t - 1) ^ 2
  (Nat.sqrt (4 * (b * p) + c) + 1 - t) / 2

private theorem lastDigit_eq {b p t d : ℕ} (hd : 0 < d)
    (h : step t d = b * p + d) : lastDigit b p t = d := by
  unfold step at h
  cases t with
  | zero =>
      obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
      have hs : 4 * (b * p) + 1 = (2 * e + 1) ^ 2 := by nlinarith only [h]
      change (Nat.sqrt (4 * (b * p) + 1) + 1) / 2 = e + 1
      rw [hs, Nat.sqrt_eq']
      omega
  | succ t =>
      have hs : 4 * (b * p) + t ^ 2 = (2 * d + t) ^ 2 := by nlinarith only [h]
      simp only [lastDigit, Nat.succ_ne_zero, if_false, Nat.succ_sub_one, hs, Nat.sqrt_eq']
      omega

private def excludesPrefix (b K p : ℕ) : Bool :=
  let t := digitEval b p
  let d := lastDigit b p t
  let n := b * p + d
  decide (n ≤ 1) || decide (K < n) || decide (b ≤ d) || step t d != n

private def checkPrefixes (b K block : ℕ) : Bool :=
  (List.range' (64 * block) 64).all fun p => Nat.blt (K / b) p || excludesPrefix b K p

private theorem checkPrefixes_sound {b K : ℕ} (hb : 1 < b)
    (h : ∀ q : Fin (K / b / 64 + 1), checkPrefixes b K q.val = true)
    {n : ℕ} (hn : 1 < n) (hK : n ≤ K) : digitEval b n ≠ n := by
  intro he
  let p := n / b
  let d := n % b
  have hn' : b * p + d = n := by simpa [p, d, add_comm] using Nat.mod_add_div n b
  have he' : step (digitEval b p) d = n := (eval_div hb n).symm.trans he
  have hd : 0 < d := by
    by_contra! hh
    have : d = 0 := by omega
    simp [this, step] at he'
    omega
  have hp : p ≤ K / b := Nat.div_le_div_right hK
  have hq : p / 64 < K / b / 64 + 1 := Nat.lt_succ_of_le (Nat.div_le_div_right hp)
  have hm : p ∈ List.range' (64 * (p / 64)) 64 := List.mem_range'_1.mpr (by omega)
  have H := List.all_eq_true.mp (h ⟨p / 64, hq⟩) p hm
  have hlast := lastDigit_eq hd (he'.trans hn'.symm)
  simp [excludesPrefix, hlast, hn', he', Nat.not_le_of_lt hn, Nat.not_lt_of_ge hp, Nat.not_lt_of_ge hK,
    Nat.not_le_of_lt (show d < b from Nat.mod_lt n (by omega))] at H

private def digitInverse (b d : ℕ) : ℕ :=
  (Nat.gcdA d (b ^ 3) % ((b ^ 3 : ℕ) : ℤ)).toNat

private theorem digitInverse_spec {b d : ℕ} (hb : b.Prime) (hd : 0 < d) (hd' : d < b) :
    d * digitInverse b d ≡ 1 [MOD b ^ 3] := by
  have hcop : d.Coprime b := (hb.coprime_iff_not_dvd.mpr fun h =>
    (Nat.not_le_of_lt hd') (Nat.le_of_dvd hd h)).symm
  have hM : ((b ^ 3 : ℕ) : ℤ) ≠ 0 := by exact_mod_cast pow_ne_zero 3 hb.ne_zero
  have hinv : (digitInverse b d : ℤ) ≡ Nat.gcdA d (b ^ 3) [ZMOD ((b ^ 3 : ℕ) : ℤ)] := by
    unfold digitInverse
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hM)]
    exact Int.mod_modEq _ _
  have h := Int.gcd_a_modEq d (b ^ 3)
  rw [(hcop.pow_right 3).gcd_eq_one] at h
  apply Int.natCast_modEq_iff.mp
  rw [Nat.cast_mul, Nat.cast_one]
  exact (hinv.mul_left (d : ℤ)).trans h

private def prefixSeed (M v u ix iy iz : ℕ) : ℕ :=
  ((v + M - u % M) * ix * iy * iz) % M

-- The final three digits make the full evaluation affine in the evaluation of the prefix.
-- For nonzero digits in a prime base, that affine equation determines the prefix evaluation modulo the cube.
private theorem prefixSeed_eq {b x y z p t : ℕ} (hb : b.Prime)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hx' : x < b) (hy' : y < b) (hz' : z < b)
    (ht : t < b ^ 3) (he : x * y * z * t + suffixEval x y z = b ^ 3 * p + suffixValue b x y z) :
    prefixSeed (b ^ 3) (suffixValue b x y z) (suffixEval x y z)
      (digitInverse b x) (digitInverse b y) (digitInverse b z) = t := by
  let M := b ^ 3
  let D := x * y * z
  let u := suffixEval x y z
  let v := suffixValue b x y z
  let w := v + M - u % M
  let ix := digitInverse b x
  let iy := digitInverse b y
  let iz := digitInverse b z
  have hprod : D * ix * iy * iz ≡ 1 [MOD M] := by
    calc
      D * ix * iy * iz = (x * ix) * (y * iy) * (z * iz) := by dsimp [D]; ring
      _ ≡ 1 [MOD M] := by
        simpa only [mul_one] using
          ((digitInverse_spec hb hx hx').mul (digitInverse_spec hb hy hy')).mul
            (digitInverse_spec hb hz hz')
  have hsum : D * t + u ≡ v [MOD M] := by
    rw [show D * t + u = M * p + v from he]
    exact Nat.ModEq.modulus_mul_add
  have hshift : w + u ≡ v [MOD M] := by
    have hmod : u % M ≤ v + M := (Nat.mod_lt u (pow_pos hb.pos _)).le.trans (Nat.le_add_left _ _)
    calc
      w + u ≡ w + u % M [MOD M] := (Nat.mod_modEq u M).symm.add_left w
      _ = v + M := Nat.sub_add_cancel hmod
      _ ≡ v [MOD M] := by simp [Nat.ModEq]
  have hval : D * t ≡ w [MOD M] := (hsum.trans hshift.symm).add_right_cancel' u
  have hseed : t ≡ w * ix * iy * iz [MOD M] := by
    calc
      t ≡ (D * ix * iy * iz) * t [MOD M] := by simpa using hprod.symm.mul_right t
      _ = (D * t) * ix * iy * iz := by ring
      _ ≡ w * ix * iy * iz [MOD M] := ((hval.mul_right ix).mul_right iy).mul_right iz
  rw [Nat.ModEq, Nat.mod_eq_of_lt ht] at hseed
  exact hseed.symm

private def excludesSuffix (b K x y z ix iy iz : ℕ) : Bool :=
  let u := suffixEval x y z
  let v := suffixValue b x y z
  let D := x * y * z
  if D = 0 then
    Nat.ble u 1 || Nat.blt K u || u != v
  else
    let M := b ^ 3
    let t := prefixSeed M v u ix iy iz
    let n := D * t + u
    Nat.blt K n || evalThree b (n / M) != t

private def digitsWithInverses (b : ℕ) : List (ℕ × ℕ) :=
  (List.range b).map fun d => (d, digitInverse b d)

private def checkSuffixes (b K x block : ℕ) : Bool :=
  let ix := digitInverse b x
  (List.range' (8 * block) 8).all fun y =>
    if y < b then
      (digitsWithInverses b).all fun (z, iz) =>
        excludesSuffix b K x y z ix (digitInverse b y) iz
    else true

private theorem checkSuffixes_sound {b K : ℕ} (hb : b.Prime) (hlim : K < 2 * b ^ 5)
    (h : ∀ (x : Fin b) (q : Fin ((b - 1) / 8 + 1)), checkSuffixes b K x.val q.val = true)
    {n : ℕ} (hn : 1 < n) (hK : n ≤ K) : digitEval b n ≠ n := by
  intro he
  let p := n / b ^ 3
  let x := n / b / b % b
  let y := n / b % b
  let z := n % b
  have hx : x < b := Nat.mod_lt _ hb.pos
  have hy : y < b := Nat.mod_lt _ hb.pos
  have hz : z < b := Nat.mod_lt _ hb.pos
  have hp : p < 2 * b ^ 2 := by
    apply (Nat.div_lt_iff_lt_mul (pow_pos hb.pos _)).2
    calc
      n ≤ K := hK
      _ < 2 * b ^ 5 := hlim
      _ = 2 * b ^ 2 * b ^ 3 := by ring
  have hval : n = b ^ 3 * p + suffixValue b x y z := value_split_three b n
  have hev : digitEval b n = x * y * z * digitEval b p + suffixEval x y z :=
    eval_split_three hb.one_lt
  have hmem (d : ℕ) (hd : d < b) : (d, digitInverse b d) ∈ digitsWithInverses b :=
    List.mem_map.mpr ⟨d, List.mem_range.mpr hd, rfl⟩
  have hq : y / 8 < (b - 1) / 8 + 1 := Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
  have hm : y ∈ List.range' (8 * (y / 8)) 8 := List.mem_range'_1.mpr (by omega)
  have Hy := List.all_eq_true.mp (h ⟨x, hx⟩ ⟨y / 8, hq⟩) y hm
  simp only [if_pos hy] at Hy
  have Hz := List.all_eq_true.mp Hy _ (hmem z hz)
  change excludesSuffix b K x y z (digitInverse b x) (digitInverse b y) (digitInverse b z) = true at Hz
  by_cases hD : x * y * z = 0
  · have hu : suffixEval x y z = n := by simpa [he, hD] using hev.symm
    have hu' := suffixEval_lt_of_prod_zero hb.one_lt hy hz hD
    have hp0 : p = 0 := Nat.div_eq_of_lt (hu ▸ hu')
    have hv : suffixValue b x y z = n := by simpa [hp0] using hval.symm
    simp [excludesSuffix, hD, hu, hv, Nat.not_le_of_lt hn, Nat.not_lt_of_ge hK] at Hz
  · have hxp : 0 < x := Nat.pos_of_ne_zero fun hx0 => hD (by simp [hx0])
    have hyp : 0 < y := Nat.pos_of_ne_zero fun hy0 => hD (by simp [hy0])
    have hzp : 0 < z := Nat.pos_of_ne_zero fun hz0 => hD (by simp [hz0])
    have hseed := prefixSeed_eq hb hxp hyp hzp hx hy hz (eval_prefix_lt_cube hb.one_lt hp)
      (hev.symm.trans (he.trans hval))
    have hn' : x * y * z * digitEval b p + suffixEval x y z = n := hev.symm.trans he
    have hsmall : p / b / b < b := by
      have h2 : p / b / b < 2 := by
        rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (Nat.mul_pos hb.pos hb.pos)]
        simpa [pow_two] using hp
      exact h2.trans_le hb.two_le
    have hprefix := eval_eq_evalThree hb.one_lt hsmall
    simp only [excludesSuffix, if_neg hD, hseed, hn', Bool.or_eq_true, Nat.blt_eq,
      Nat.not_lt_of_ge hK, false_or] at Hz
    change (evalThree b p != digitEval b p) = true at Hz
    simp [hprefix] at Hz

private theorem smallBase_initial : ∀ b : Fin 4, 2 ≤ b.val →
    (∀ n : Fin 27, 1 < n.val → digitEval b.val n.val ≠ n.val) ∧
    (∀ n : Fin 81, 27 ≤ n.val → digitEval b.val n.val < n.val) := by decide

private theorem smallBase_tail {b : ℕ} (hb : b = 2 ∨ b = 3) (n : ℕ) (hn : 27 ≤ n) :
    digitEval b n < n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases hs : n < 81
      · have hb' : 2 ≤ b := by omega
        exact (smallBase_initial ⟨b, by omega⟩ hb').2 ⟨n, hs⟩ hn
      have hp : 27 ≤ n / b := by rcases hb with rfl | rfl <;> omega
      have hlt : n / b < n := Nat.div_lt_self (by omega) (by omega)
      have he := ih (n / b) hlt hp
      rw [eval_div (by omega : 1 < b)]
      apply (step_mono (Nat.le_of_lt he) (le_refl (n % b))).trans_lt
      rcases hb with rfl | rfl
      · have hmul : step (n / 2) (n % 2) ≤ (n / 2 + n % 2) * 1 :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      · have hmul : step (n / 3) (n % 3) ≤ (n / 3 + n % 3) * 2 :=
          Nat.mul_le_mul_left _ (by omega)
        omega

private theorem smallBase_zero {b : ℕ} (hb : b < 4) : A334916 b = 0 := by
  classical
  unfold A334916
  apply dif_neg
  rintro ⟨hb', n, hn, he⟩
  by_cases hn' : n < 27
  · exact (smallBase_initial ⟨b, hb⟩ hb').1 ⟨n, hn'⟩ hn he
  · exact (smallBase_tail (by omega) n (by omega)).ne he

private theorem value_bounds_of_fixed {b n : ℕ} (hb : 2 ≤ b) (hn : 1 < n)
    (he : digitEval b n = n) : 0 < A334916 b ∧ A334916 b ≤ n := by
  classical
  have hw : 2 ≤ b ∧ ∃ m, 1 < m ∧ digitEval b m = m := ⟨hb, n, hn, he⟩
  rw [A334916, dif_pos hw]
  exact ⟨Nat.zero_lt_one.trans (Nat.find_spec hw.2).1, Nat.find_min' hw.2 ⟨hn, he⟩⟩

private theorem positive_value_spec {b : ℕ} (hp : 0 < A334916 b) :
    1 < A334916 b ∧ digitEval b (A334916 b) = A334916 b := by
  classical
  by_cases h : 2 ≤ b ∧ ∃ n, 1 < n ∧ digitEval b n = n
  · rw [A334916, dif_pos h]
    exact Nat.find_spec h.2
  · rw [A334916, dif_neg h] at hp
    omega

private def records : List ℕ := [4, 5, 6, 7, 8, 10, 18, 24, 32, 43, 73]

-- Each positive entry is a fixed point in the base given by its index.
private def upper (b : ℕ) : ℕ :=
  ([0, 0, 0, 0, 6, 12, 160, 324, 405, 12,
    8385, 36, 189, 784, 32, 1656, 20, 721, 25215, 80,
    45, 559, 2585, 5525, 323844, 30, 160, 60, 90, 150,
    1071, 11650, 1038448, 6275, 2669, 77, 42, 2224, 324224, 1817,
    2016, 252, 7425, 1593074855, 96, 5450, 192, 345906, 23541, 56,
    2929, 162, 525, 1080289, 117, 392, 1044820, 154017, 10880, 126736,
    190, 8096, 575501, 636, 72, 140, 405, 45600, 350, 22505500,
    25792, 576, 928992, 25683204625, 17723, 460, 6579, 165, 6615, 26125,
    252, 90, 14801, 17926545, 7469, 39287, 466245, 10969, 48609, 810,
    192, 286, 1386, 30700, 576, 2757742, 313720, 16316136, 30821, 10384,
    110, 1421, 22113, 8490420, 221, 23296, 259435][b]?).getD 0

-- Each bound dominates all earlier witnesses and those between its record and the next one.
private def lower : ℕ → ℕ
  | 5 => 6
  | 6 => 12
  | 7 => 160
  | 8 => 324
  | 10 => 1656
  | 18 => 8385
  | 24 => 25215
  | 32 => 324224
  | 43 => 22505500
  | 73 => 1593074855
  | 107 => 25683204625
  | _ => 0

set_option maxHeartbeats 1000000 in
private theorem upper_witness : ∀ b : Fin 107, 4 ≤ b.val →
    1 < upper b.val ∧ digitEval b.val (upper b.val) = upper b.val := by decide

private theorem value_pos_below_107 {b : ℕ} (hb : b < 107) (hb' : 4 ≤ b) : 0 < A334916 b := by
  obtain ⟨hn, he⟩ := upper_witness ⟨b, hb⟩ hb'
  exact (value_bounds_of_fixed (show 2 ≤ b by omega) hn he).1

private theorem value_le_upper {b : ℕ} (hb : b < 107) : A334916 b ≤ upper b := by
  by_cases hb' : 4 ≤ b
  · obtain ⟨hn, he⟩ := upper_witness ⟨b, hb⟩ hb'
    exact (value_bounds_of_fixed (show 2 ≤ b by omega) hn he).2
  · rw [smallBase_zero (by omega)]
    exact Nat.zero_le _

set_option maxHeartbeats 0 in
private theorem exclude_small_record {b : ℕ} (hb : b < 33) (hr : b ∈ records) :
    ∀ q : Fin (lower b / b / 64 + 1), checkPrefixes b (lower b) q.val = true := by
  simp [records] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | omega | (intro q; fin_cases q <;> decide +kernel)

set_option maxHeartbeats 0 in
private theorem exclude_43 (x : Fin 43) (q : Fin 6) :
    checkSuffixes 43 (lower 43) x.val q.val = true := by
  fin_cases x <;> fin_cases q <;> decide +kernel

set_option maxHeartbeats 0 in
private theorem exclude_73 (x : Fin 73) (q : Fin 10) :
    checkSuffixes 73 (lower 73) x.val q.val = true := by
  fin_cases x <;> fin_cases q <;> decide +kernel

set_option maxHeartbeats 0 in
private theorem exclude_107 (x : Fin 107) (q : Fin 14) :
    checkSuffixes 107 (lower 107) x.val q.val = true := by
  fin_cases x <;> fin_cases q <;> decide +kernel

private theorem value_gt_lower {b : ℕ} (hr : b ∈ records ∨ b = 107) (hp : 0 < A334916 b) :
    lower b < A334916 b := by
  have ⟨hn, he⟩ := positive_value_spec hp
  by_contra! hK
  have hb : 4 ≤ b := by
    rcases hr with h | rfl
    · simp [records] at h
      omega
    · decide
  by_cases h33 : b < 33
  · have hr' : b ∈ records := hr.resolve_right (by omega)
    exact checkPrefixes_sound (by omega) (exclude_small_record h33 hr') hn hK he
  · have hbig : b = 43 ∨ b = 73 ∨ b = 107 := by
      rcases hr with h | rfl
      · simp [records] at h
        omega
      · simp
    rcases hbig with rfl | rfl | rfl
    · exact checkSuffixes_sound (by decide) (by decide) exclude_43 hn hK he
    · exact checkSuffixes_sound (by decide) (by decide) exclude_73 hn hK he
    · exact checkSuffixes_sound (by decide) (by decide) exclude_107 hn hK he

set_option maxHeartbeats 0 in
private theorem earlier_upper_le_lower (b : Fin 107) : ∀ m : Fin 107,
    b.val ∈ records → m.val < b.val → upper m.val ≤ lower b.val := by
  fin_cases b <;> decide +kernel

set_option maxHeartbeats 0 in
private theorem previous_record_bound (b : Fin 107) : 4 ≤ b.val → b.val ∉ records →
    ∃ r : Fin 107, r.val < b.val ∧ r.val ∈ records ∧ upper b.val ≤ lower r.val := by
  fin_cases b <;> decide +kernel

private theorem max_upper : ∀ b : Fin 107, upper b.val ≤ lower 107 := by decide

private theorem records_below_107 {b : ℕ} (hb : b < 107) : IsRecord b ↔ b ∈ records := by
  constructor
  · intro hr
    by_contra hnot
    have hb' : 4 ≤ b := by
      by_contra! hsmall
      have hp := hr.1
      rw [smallBase_zero hsmall] at hp
      omega
    obtain ⟨r, hrb, hrl, hbound⟩ := previous_record_bound ⟨b, hb⟩ hb' hnot
    have hrl' : 4 ≤ r.val := by simp [records] at hrl; omega
    have hlt : A334916 b < A334916 r.val :=
      ((value_le_upper hb).trans hbound).trans_lt
        (value_gt_lower (Or.inl hrl) (value_pos_below_107 r.isLt hrl'))
    exact hlt.not_gt (hr.2 _ hrb)
  · intro hr
    have hp := value_pos_below_107 hb (by simp [records] at hr; omega)
    refine ⟨hp, fun m hm => ?_⟩
    exact ((value_le_upper (hm.trans hb)).trans
      (earlier_upper_le_lower ⟨b, hb⟩ ⟨m, hm.trans hb⟩ hr hm)).trans_lt
        (value_gt_lower (Or.inl hr) hp)

-- Bounded count congruence is adapted from `count_congr_lt` in oeis-a165640.lean.
private theorem count_congr_lt {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q] :
    ∀ n, (∀ i, i < n → (p i ↔ q i)) → Nat.count p n = Nat.count q n := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro h
    rw [Nat.count_succ, Nat.count_succ, ih (fun i hi => h i (by omega))]
    have hn := h n (by omega)
    by_cases hp : p n
    · rw [if_pos hp, if_pos (hn.mp hp)]
    · rw [if_neg hp, if_neg (fun hq => hp (hn.mpr hq))]

private theorem count_listed : Nat.count (fun b => b ∈ records) 107 = 11 := by decide

theorem result (hp : 0 < A334916 107) : a 12 = 107 := by
  have hr : IsRecord 107 := ⟨hp, fun m hm =>
    ((value_le_upper hm).trans (max_upper ⟨m, hm⟩)).trans_lt
      (value_gt_lower (Or.inr rfl) hp)⟩
  classical
  have hc : Nat.count IsRecord 107 = 11 := by
    rw [count_congr_lt (q := fun b => b ∈ records) 107 (fun _ hb => records_below_107 hb)]
    exact count_listed
  change Nat.nth IsRecord 11 = 107
  rw [← hc]
  exact Nat.nth_count hr

end OMA.P_oeis_a334917

theorem OMA.solution : type_of% @OMA.S_oeis_a334917.main := by
  intro h
  exact OMA.P_oeis_a334917.result (h 107 (by decide))
