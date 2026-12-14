import OMAReductions.R_oeis_a071824_R1

-- Source of the definitions: statements/oeis-a071824.lean and reductions/oeis-a071824.R1.lean
-- License: Apache-2.0

open OMA.S_oeis_a071824

namespace LargestFactorCount

-- Structural recursion permits direct kernel evaluation of bounded trial division.
private def trial (n : ℕ) : ℕ → ℕ → ℕ
  | 0, k => Nat.minFacAux n k
  | fuel + 1, k =>
    if n < k * k then n else if n % k = 0 then k else trial n fuel (k + 2)

private theorem trial_eq (n fuel k : ℕ) : trial n fuel k = Nat.minFacAux n k := by
  induction fuel generalizing k with
  | zero => rfl
  | succ fuel ih =>
    rw [trial, Nat.minFacAux]
    simp only [Nat.dvd_iff_mod_eq_zero, ih]

private def factor (n : ℕ) := if n % 2 = 0 then 2 else trial n 51 3

private theorem factor_eq (n : ℕ) : factor n = n.minFac := by
  simp only [factor, Nat.minFac, trial_eq, Nat.dvd_iff_mod_eq_zero]

private def largest : ℕ → ℕ → ℕ
  | 0, n => gpf n
  | fuel + 1, n =>
    if n < 2 then 0 else
      let p := factor n
      if p = n then n else max p (largest fuel (n / p))

private theorem largest_eq (fuel n : ℕ) : largest fuel n = gpf n := by
  induction fuel generalizing n with
  | zero => rfl
  | succ fuel ih =>
    rw [largest]
    split
    · interval_cases n <;> simp [gpf]
    · rename_i h
      have hp : Nat.Prime (factor n) := factor_eq n ▸ Nat.minFac_prime (by omega)
      dsimp only
      split
      · rename_i he
        have hn : n.Prime := he ▸ hp
        simp [gpf, hn.primeFactors]
      · rw [ih]
        have hd : factor n ∣ n := factor_eq n ▸ Nat.minFac_dvd n
        have he := Nat.mul_div_cancel' hd
        have hq : n / factor n ≠ 0 := by
          intro hz
          rw [hz, Nat.mul_zero] at he
          omega
        conv_rhs => rw [← he]
        simp [gpf, Nat.primeFactors_mul hp.ne_zero hq, hp.primeFactors]

private theorem next_count (n : ℕ) :
    bSeq (n + 1) = bSeq n + (if largest 16 (n + 1) % 4 = 3 then 1 else 0) := by
  have h : insert (n+1) (Finset.Icc 1 n) = Finset.Icc 1 (n+1) :=
    Finset.insert_Icc_right_eq_Icc_succ (by omega : 1 ≤ n+1)
  simp only [bSeq, ← h, Finset.filter_insert, largest_eq]
  split <;> simp_all

private def sufficient (n b : ℕ) : Prop := n ≤ 1000 ∨ 4 * n < (2 * b - n) ^ 2

private def block : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, b, stop => b == stop
  | len + 1, n, b, stop =>
    let m := n + 1
    let c := b + (if largest 16 m % 4 = 3 then 1 else 0)
    (decide (m ≤ 1000) || decide (4 * m < (2*c-m)^2)) && block len m c stop

private theorem block_sound (len n stop : ℕ) (h : block len n (bSeq n) stop = true) :
    bSeq (n + len) = stop ∧ ∀ m, n < m → m ≤ n + len → sufficient m (bSeq m) := by
  induction len generalizing n with
  | zero =>
    exact ⟨by simpa [block] using h, fun m hm hmn => by omega⟩
  | succ len ih =>
    simp only [block, ← next_count, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨he, hall⟩ := ih (n+1) h.2
    constructor
    · simpa only [Nat.add_right_comm n 1 len, Nat.add_assoc] using he
    · intro m hm hml
      rcases Nat.eq_or_lt_of_le (by omega : n+1 ≤ m) with rfl | hlt
      · exact h.1
      · exact hall m hlt (by omega)

-- The list stores the counts at multiples of 100. Each block checks its ending
-- count, so its successor can start with a numeral.
private def blocks : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => true
  | stop :: stops, n, b => block 100 n b stop && blocks stops (n+100) stop

private theorem blocks_sound (stops : List ℕ) (n : ℕ) (h : blocks stops n (bSeq n) = true) :
    ∀ m, n < m → m ≤ n + 100 * stops.length → sufficient m (bSeq m) := by
  induction stops generalizing n with
  | nil =>
    intro m hm hmn
    simp at hmn
    omega
  | cons stop stops ih =>
    simp only [blocks, Bool.and_eq_true] at h
    obtain ⟨he, hall⟩ := block_sound 100 n stop h.1
    rw [← he] at h
    intro m hm hml
    by_cases hb : m ≤ n+100
    · exact hall m hm hb
    · exact ih (n+100) h.2 m (by omega) (by simp at hml; omega)

private theorem counts_le (n : ℕ) : aSeq n + bSeq n ≤ n := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 n)
    (fun m => gpf m % 4 = 1)
  have hs : (Finset.Icc 1 n).filter (fun m => gpf m % 4 = 3) ⊆
      (Finset.Icc 1 n).filter (fun m => ¬ gpf m % 4 = 1) := by
    intro m hm
    simp only [Finset.mem_filter] at hm ⊢
    exact ⟨hm.1, by omega⟩
  unfold aSeq bSeq
  calc
    _ ≤ _ := Nat.add_le_add_left (Finset.card_le_card hs) _
    _ = n := by simpa using h

private theorem conclude {n : ℕ} (hn : 1000 < n) (hc : sufficient n (bSeq n)) :
    (aSeq n : ℝ) - n / 2 < -Real.sqrt n ∧ (bSeq n : ℝ) - n / 2 > Real.sqrt n := by
  have hs := hc.resolve_left (by omega)
  have hpos : n < 2 * bSeq n := by
    by_contra! h
    simp [Nat.sub_eq_zero_of_le h] at hs
  have hr : (4:ℝ) * n < (2 * (bSeq n : ℝ) - n)^2 := by
    simpa only [Nat.cast_pow, Nat.cast_sub hpos.le, Nat.cast_mul, Nat.cast_ofNat] using
      (Nat.cast_lt (α := ℝ)).mpr hs
  have hp : (n:ℝ) < 2 * (bSeq n : ℝ) := by exact_mod_cast hpos
  have hb : Real.sqrt n < (bSeq n : ℝ) - n / 2 :=
    (Real.sqrt_lt' (by linarith)).2 (by nlinarith)
  have ha : (aSeq n : ℝ) + bSeq n ≤ n := by exact_mod_cast counts_le n
  exact ⟨by linarith, hb⟩

private def checkpoints : List ℕ :=
  [55, 108, 161, 217, 271, 322, 376, 429, 482, 537,
   588, 640, 690, 742, 798, 855, 901, 957, 1011, 1066,
   1113, 1165, 1218, 1268, 1320, 1372, 1429, 1481, 1527, 1585,
   1640, 1692, 1739, 1789, 1844, 1898, 1952, 2004, 2050, 2111,
   2159, 2210, 2258, 2313, 2367, 2421, 2472, 2525, 2575, 2625,
   2677, 2730, 2782, 2836, 2891, 2942, 2991, 3043, 3102, 3148,
   3200, 3254, 3310, 3360, 3405, 3459, 3514, 3559, 3612, 3666,
   3716, 3769, 3822, 3875, 3922, 3976, 4025, 4072, 4129, 4187,
   4236, 4287, 4338, 4390, 4437, 4482, 4534, 4588, 4642, 4697,
   4752, 4797, 4849, 4903, 4955, 5010, 5056, 5112, 5160, 5214]

set_option maxHeartbeats 8000000 in
private theorem checked : blocks checkpoints 0 0 = true := by decide +kernel

theorem finite_result : OMA.R_oeis_a071824_R1.H1 := by
  intro n hn hi
  apply conclude hn
  have hz : bSeq 0 = 0 := by simp [bSeq]
  apply blocks_sound checkpoints 0 (hz ▸ checked) n (by omega)
  exact hi

end LargestFactorCount

theorem OMA.solution : OMA.R_oeis_a071824_R1.H1 := LargestFactorCount.finite_result
