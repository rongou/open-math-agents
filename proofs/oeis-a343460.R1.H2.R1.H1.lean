import OMAReductions.R_oeis_a343460_R1_H2_R1

namespace A343460Interval

/-- Shift the input bitmap by each offset and take the union. -/
private def shiftedMask {α : Type} (offset : α → ℕ) (values : List α) (bits : ℕ) : ℕ :=
  values.foldr (fun a acc => (bits <<< offset a) ||| acc) 0

private theorem shiftedBitWitness {α : Type} {offset : α → ℕ} {values : List α}
    {bits n : ℕ} (h : (shiftedMask offset values bits).testBit n = true) :
    ∃ a ∈ values, ∃ i, bits.testBit i = true ∧ i + offset a = n := by
  induction values with
  | nil => simp [shiftedMask] at h
  | cons a values ih =>
    simp only [shiftedMask, List.foldr_cons, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with ha | hv
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true] at ha
      exact ⟨a, List.mem_cons_self, n - offset a, ha.2, Nat.sub_add_cancel (of_decide_eq_true ha.1)⟩
    · obtain ⟨b, hb, i, hi, hsum⟩ := ih hv
      exact ⟨b, List.mem_cons_of_mem _ hb, i, hi, hsum⟩

private def signedIndices : List ℤ :=
  (List.range 183).map Int.ofNat ++ (List.range 182).map (fun z => -((z + 1 : ℕ) : ℤ))

private def pentagonal (z : ℤ) : ℕ := (z * (3 * z + 1) / 2).toNat

private theorem pentagonal_cast (z : ℤ) : (pentagonal z : ℤ) = z * (3 * z + 1) / 2 := by
  apply Int.toNat_of_nonneg
  apply Int.ediv_nonneg _ (by decide)
  rcases le_or_gt 0 z with hz | hz
  · exact mul_nonneg hz (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos hz.le (by omega)

private def pentagonalBits : ℕ := shiftedMask pentagonal signedIndices 1

private def sixthBits : ℕ := shiftedMask (fun x : ℕ => x ^ 6) (List.range 7) pentagonalBits

private def cubeBits : ℕ := shiftedMask (fun y : ℕ => y ^ 3) (List.range 37) sixthBits

private def allSums : ℕ := shiftedMask (fun k : ℕ => 2 ^ (k + 1)) (List.range 15) cubeBits

private def intervalBits : ℕ := ((1 <<< 49700) - 1) <<< 301

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem coversInterval : allSums &&& intervalBits = intervalBits := by decide

private theorem runBit {start count n : ℕ} (hlo : start ≤ n) (hhi : n - start < count) :
    (((1 <<< count) - 1) <<< start).testBit n = true := by
  rw [Nat.testBit_shiftLeft, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
  simp [hlo, hhi]

private theorem coveredBit {bits wanted n : ℕ} (hcover : bits &&& wanted = wanted)
    (hwanted : wanted.testBit n = true) : bits.testBit n = true := by
  simpa only [Nat.testBit_and, hwanted, Bool.and_true]
    using congrArg (fun mask : ℕ => mask.testBit n) hcover

private theorem bitInInterval {n : ℕ} (hlo : 300 < n) (hhi : n ≤ 50000) :
    allSums.testBit n = true := by
  have hwanted : intervalBits.testBit n = true :=
    runBit (start := 301) (count := 49700) (by omega) (by omega)
  exact coveredBit coversInterval hwanted

private theorem represent {n : ℕ} (hn : allSums.testBit n = true) :
    ∃ x y k : ℕ, ∃ z : ℤ, 0 < k ∧
      (x : ℤ) ^ 6 + (y : ℤ) ^ 3 + z * (3 * z + 1) / 2 + 2 ^ k = (n : ℤ) := by
  unfold allSums at hn
  obtain ⟨k, _, c, hc, hk⟩ := shiftedBitWitness hn
  unfold cubeBits at hc
  obtain ⟨y, _, b, hb, hy⟩ := shiftedBitWitness hc
  unfold sixthBits at hb
  obtain ⟨x, _, a, ha, hx⟩ := shiftedBitWitness hb
  unfold pentagonalBits at ha
  obtain ⟨z, _, i, hi, hz⟩ := shiftedBitWitness ha
  have hzero := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hi
  have hsum : x ^ 6 + y ^ 3 + pentagonal z + 2 ^ (k + 1) = n := by omega
  have hsumInt :
      (x : ℤ) ^ 6 + (y : ℤ) ^ 3 + (pentagonal z : ℤ) + 2 ^ (k + 1) = (n : ℤ) := by
    exact_mod_cast hsum
  exact ⟨x, y, k + 1, z, Nat.succ_pos k, by simpa only [pentagonal_cast] using hsumInt⟩

end A343460Interval

theorem OMA.solution : OMA.R_oeis_a343460_R1_H2_R1.H1 := by
  intro n hlo hhi
  exact A343460Interval.represent (A343460Interval.bitInInterval hlo hhi)
