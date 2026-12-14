import OMAStatements.S_oeis_a249280

/-!
# A249280: the finite prefix `n < 240`, and the tail split by the digit zero

The target is: every `n ≥ 1` reaches a pandigital number, and the number of steps is
uniformly bounded. The reduction proves the whole finite prefix `1 ≤ n < 240` by
computation inside this file (witness steps are decimal digit tests on the exact
definition `revAdd`), and leaves two hypotheses about `n ≥ 240`:

* `H1`: zero-free starts of size at least `240` reach a pandigital number within a
  uniform bound;
* `H2`: starts of size at least `240` that already contain a zero digit do the same.

The split is genuine: a zero-free start must produce the digit `0` somewhere, while a
start that already has a `0` needs the nine nonzero digits. `main` combines the two
bounds with the finite prefix by a case split on `n < 240` and on `0 ∈ Nat.digits 10 n`.
-/

namespace OMA.R_oeis_a249280_R2

open OMA.S_oeis_a249280

/-- Decimal digits of `n`, least significant first, computed with fuel `k`; it stops at `0`. -/
private def digitsUpTo : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, n => if n = 0 then [] else n % 10 :: digitsUpTo k (n / 10)

/-- `true` when the decimal digits of `n` contain every digit `0, …, 9`. -/
private def allpan (n : ℕ) : Bool := (List.range 10).all fun d => (digitsUpTo n n).contains d

private theorem digits_correct (k n : ℕ) (h : n < 10 ^ k) : digitsUpTo k n = Nat.digits 10 n := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simpa using h
    simp [this, digitsUpTo]
  | succ k ih =>
    by_cases hz : n = 0
    · simp [hz, digitsUpTo]
    · rw [digitsUpTo, if_neg hz, Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hz)]
      congr 1
      apply ih
      exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [pow_succ] using h)

private theorem digits_self (n : ℕ) : digitsUpTo n n = Nat.digits 10 n := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    simp [digitsUpTo]
  · exact digits_correct n n (by
      have h : n < 2 ^ n := Nat.lt_two_pow_self
      exact lt_of_lt_of_le h (Nat.pow_le_pow_left (by decide : 2 ≤ 10) n))

private theorem allpan_iff (n : ℕ) : allpan n = true ↔ IsPandigital n := by
  unfold allpan IsPandigital
  rw [digits_self n]
  simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fin_prefix (n : ℕ) (h1 : 1 ≤ n) (h2 : n < 240) :
    ∃ k : ℕ, k < 76 ∧ IsPandigital (revAdd^[k] n) := by
  interval_cases n
  · exact ⟨38, by norm_num, (allpan_iff (revAdd^[38] 1)).mp (by decide +kernel)⟩
  · exact ⟨37, by norm_num, (allpan_iff (revAdd^[37] 2)).mp (by decide +kernel)⟩
  · exact ⟨35, by norm_num, (allpan_iff (revAdd^[35] 3)).mp (by decide +kernel)⟩
  · exact ⟨36, by norm_num, (allpan_iff (revAdd^[36] 4)).mp (by decide +kernel)⟩
  · exact ⟨54, by norm_num, (allpan_iff (revAdd^[54] 5)).mp (by decide +kernel)⟩
  · exact ⟨34, by norm_num, (allpan_iff (revAdd^[34] 6)).mp (by decide +kernel)⟩
  · exact ⟨45, by norm_num, (allpan_iff (revAdd^[45] 7)).mp (by decide +kernel)⟩
  · exact ⟨35, by norm_num, (allpan_iff (revAdd^[35] 8)).mp (by decide +kernel)⟩
  · exact ⟨48, by norm_num, (allpan_iff (revAdd^[48] 9)).mp (by decide +kernel)⟩
  · exact ⟨53, by norm_num, (allpan_iff (revAdd^[53] 10)).mp (by decide +kernel)⟩
  · exact ⟨52, by norm_num, (allpan_iff (revAdd^[52] 11)).mp (by decide +kernel)⟩
  · exact ⟨33, by norm_num, (allpan_iff (revAdd^[33] 12)).mp (by decide +kernel)⟩
  · exact ⟨51, by norm_num, (allpan_iff (revAdd^[51] 13)).mp (by decide +kernel)⟩
  · exact ⟨44, by norm_num, (allpan_iff (revAdd^[44] 14)).mp (by decide +kernel)⟩
  · exact ⟨32, by norm_num, (allpan_iff (revAdd^[32] 15)).mp (by decide +kernel)⟩
  · exact ⟨34, by norm_num, (allpan_iff (revAdd^[34] 16)).mp (by decide +kernel)⟩
  · exact ⟨50, by norm_num, (allpan_iff (revAdd^[50] 17)).mp (by decide +kernel)⟩
  · exact ⟨47, by norm_num, (allpan_iff (revAdd^[47] 18)).mp (by decide +kernel)⟩
  · exact ⟨43, by norm_num, (allpan_iff (revAdd^[43] 19)).mp (by decide +kernel)⟩
  · exact ⟨52, by norm_num, (allpan_iff (revAdd^[52] 20)).mp (by decide +kernel)⟩
  · exact ⟨33, by norm_num, (allpan_iff (revAdd^[33] 21)).mp (by decide +kernel)⟩
  · exact ⟨51, by norm_num, (allpan_iff (revAdd^[51] 22)).mp (by decide +kernel)⟩
  · exact ⟨44, by norm_num, (allpan_iff (revAdd^[44] 23)).mp (by decide +kernel)⟩
  · exact ⟨32, by norm_num, (allpan_iff (revAdd^[32] 24)).mp (by decide +kernel)⟩
  · exact ⟨34, by norm_num, (allpan_iff (revAdd^[34] 25)).mp (by decide +kernel)⟩
  · exact ⟨50, by norm_num, (allpan_iff (revAdd^[50] 26)).mp (by decide +kernel)⟩
  · exact ⟨47, by norm_num, (allpan_iff (revAdd^[47] 27)).mp (by decide +kernel)⟩
  · exact ⟨43, by norm_num, (allpan_iff (revAdd^[43] 28)).mp (by decide +kernel)⟩
  · exact ⟨42, by norm_num, (allpan_iff (revAdd^[42] 29)).mp (by decide +kernel)⟩
  · exact ⟨33, by norm_num, (allpan_iff (revAdd^[33] 30)).mp (by decide +kernel)⟩
  · exact ⟨51, by norm_num, (allpan_iff (revAdd^[51] 31)).mp (by decide +kernel)⟩
  · exact ⟨44, by norm_num, (allpan_iff (revAdd^[44] 32)).mp (by decide +kernel)⟩
  · exact ⟨32, by norm_num, (allpan_iff (revAdd^[32] 33)).mp (by decide +kernel)⟩
  · exact ⟨34, by norm_num, (allpan_iff (revAdd^[34] 34)).mp (by decide +kernel)⟩
  · exact ⟨50, by norm_num, (allpan_iff (revAdd^[50] 35)).mp (by decide +kernel)⟩
  · exact ⟨47, by norm_num, (allpan_iff (revAdd^[47] 36)).mp (by decide +kernel)⟩
  · exact ⟨43, by norm_num, (allpan_iff (revAdd^[43] 37)).mp (by decide +kernel)⟩
  · exact ⟨42, by norm_num, (allpan_iff (revAdd^[42] 38)).mp (by decide +kernel)⟩
  · exact ⟨31, by norm_num, (allpan_iff (revAdd^[31] 39)).mp (by decide +kernel)⟩
  · exact ⟨51, by norm_num, (allpan_iff (revAdd^[51] 40)).mp (by decide +kernel)⟩
  · exact ⟨44, by norm_num, (allpan_iff (revAdd^[44] 41)).mp (by decide +kernel)⟩
  · exact ⟨32, by norm_num, (allpan_iff (revAdd^[32] 42)).mp (by decide +kernel)⟩
  · exact ⟨34, by norm_num, (allpan_iff (revAdd^[34] 43)).mp (by decide +kernel)⟩
  · exact ⟨50, by norm_num, (allpan_iff (revAdd^[50] 44)).mp (by decide +kernel)⟩
  · exact ⟨47, by norm_num, (allpan_iff (revAdd^[47] 45)).mp (by decide +kernel)⟩
  · exact ⟨43, by norm_num, (allpan_iff (revAdd^[43] 46)).mp (by decide +kernel)⟩
  · exact ⟨42, by norm_num, (allpan_iff (revAdd^[42] 47)).mp (by decide +kernel)⟩
  · exact ⟨31, by norm_num, (allpan_iff (revAdd^[31] 48)).mp (by decide +kernel)⟩
  · exact ⟨41, by norm_num, (allpan_iff (revAdd^[41] 49)).mp (by decide +kernel)⟩
  · exact ⟨44, by norm_num, (allpan_iff (revAdd^[44] 50)).mp (by decide +kernel)⟩
  · exact ⟨32, by norm_num, (allpan_iff (revAdd^[32] 51)).mp (by decide +kernel)⟩
  · exact ⟨34, by norm_num, (allpan_iff (revAdd^[34] 52)).mp (by decide +kernel)⟩
  · exact ⟨50, by norm_num, (allpan_iff (revAdd^[50] 53)).mp (by decide +kernel)⟩
  · exact ⟨47, by norm_num, (allpan_iff (revAdd^[47] 54)).mp (by decide +kernel)⟩
  · exact ⟨43, by norm_num, (allpan_iff (revAdd^[43] 55)).mp (by decide +kernel)⟩
  · exact ⟨42, by norm_num, (allpan_iff (revAdd^[42] 56)).mp (by decide +kernel)⟩
  · exact ⟨31, by norm_num, (allpan_iff (revAdd^[31] 57)).mp (by decide +kernel)⟩
  · exact ⟨41, by norm_num, (allpan_iff (revAdd^[41] 58)).mp (by decide +kernel)⟩
  · exact ⟨33, by norm_num, (allpan_iff (revAdd^[33] 59)).mp (by decide +kernel)⟩
  · exact ⟨32, by norm_num, (allpan_iff (revAdd^[32] 60)).mp (by decide +kernel)⟩
  · exact ⟨34, by norm_num, (allpan_iff (revAdd^[34] 61)).mp (by decide +kernel)⟩
  · exact ⟨50, by norm_num, (allpan_iff (revAdd^[50] 62)).mp (by decide +kernel)⟩
  · exact ⟨47, by norm_num, (allpan_iff (revAdd^[47] 63)).mp (by decide +kernel)⟩
  · exact ⟨43, by norm_num, (allpan_iff (revAdd^[43] 64)).mp (by decide +kernel)⟩
  · exact ⟨42, by norm_num, (allpan_iff (revAdd^[42] 65)).mp (by decide +kernel)⟩
  · exact ⟨31, by norm_num, (allpan_iff (revAdd^[31] 66)).mp (by decide +kernel)⟩
  · exact ⟨41, by norm_num, (allpan_iff (revAdd^[41] 67)).mp (by decide +kernel)⟩
  · exact ⟨33, by norm_num, (allpan_iff (revAdd^[33] 68)).mp (by decide +kernel)⟩
  · exact ⟨30, by norm_num, (allpan_iff (revAdd^[30] 69)).mp (by decide +kernel)⟩
  · exact ⟨34, by norm_num, (allpan_iff (revAdd^[34] 70)).mp (by decide +kernel)⟩
  · exact ⟨50, by norm_num, (allpan_iff (revAdd^[50] 71)).mp (by decide +kernel)⟩
  · exact ⟨47, by norm_num, (allpan_iff (revAdd^[47] 72)).mp (by decide +kernel)⟩
  · exact ⟨43, by norm_num, (allpan_iff (revAdd^[43] 73)).mp (by decide +kernel)⟩
  · exact ⟨42, by norm_num, (allpan_iff (revAdd^[42] 74)).mp (by decide +kernel)⟩
  · exact ⟨31, by norm_num, (allpan_iff (revAdd^[31] 75)).mp (by decide +kernel)⟩
  · exact ⟨41, by norm_num, (allpan_iff (revAdd^[41] 76)).mp (by decide +kernel)⟩
  · exact ⟨33, by norm_num, (allpan_iff (revAdd^[33] 77)).mp (by decide +kernel)⟩
  · exact ⟨30, by norm_num, (allpan_iff (revAdd^[30] 78)).mp (by decide +kernel)⟩
  · exact ⟨49, by norm_num, (allpan_iff (revAdd^[49] 79)).mp (by decide +kernel)⟩
  · exact ⟨50, by norm_num, (allpan_iff (revAdd^[50] 80)).mp (by decide +kernel)⟩
  · exact ⟨47, by norm_num, (allpan_iff (revAdd^[47] 81)).mp (by decide +kernel)⟩
  · exact ⟨43, by norm_num, (allpan_iff (revAdd^[43] 82)).mp (by decide +kernel)⟩
  · exact ⟨42, by norm_num, (allpan_iff (revAdd^[42] 83)).mp (by decide +kernel)⟩
  · exact ⟨31, by norm_num, (allpan_iff (revAdd^[31] 84)).mp (by decide +kernel)⟩
  · exact ⟨41, by norm_num, (allpan_iff (revAdd^[41] 85)).mp (by decide +kernel)⟩
  · exact ⟨33, by norm_num, (allpan_iff (revAdd^[33] 86)).mp (by decide +kernel)⟩
  · exact ⟨30, by norm_num, (allpan_iff (revAdd^[30] 87)).mp (by decide +kernel)⟩
  · exact ⟨49, by norm_num, (allpan_iff (revAdd^[49] 88)).mp (by decide +kernel)⟩
  · exact ⟨40, by norm_num, (allpan_iff (revAdd^[40] 89)).mp (by decide +kernel)⟩
  · exact ⟨47, by norm_num, (allpan_iff (revAdd^[47] 90)).mp (by decide +kernel)⟩
  · exact ⟨43, by norm_num, (allpan_iff (revAdd^[43] 91)).mp (by decide +kernel)⟩
  · exact ⟨42, by norm_num, (allpan_iff (revAdd^[42] 92)).mp (by decide +kernel)⟩
  · exact ⟨31, by norm_num, (allpan_iff (revAdd^[31] 93)).mp (by decide +kernel)⟩
  · exact ⟨41, by norm_num, (allpan_iff (revAdd^[41] 94)).mp (by decide +kernel)⟩
  · exact ⟨33, by norm_num, (allpan_iff (revAdd^[33] 95)).mp (by decide +kernel)⟩
  · exact ⟨30, by norm_num, (allpan_iff (revAdd^[30] 96)).mp (by decide +kernel)⟩
  · exact ⟨49, by norm_num, (allpan_iff (revAdd^[49] 97)).mp (by decide +kernel)⟩
  · exact ⟨40, by norm_num, (allpan_iff (revAdd^[40] 98)).mp (by decide +kernel)⟩
  · exact ⟨46, by norm_num, (allpan_iff (revAdd^[46] 99)).mp (by decide +kernel)⟩
  · exact ⟨48, by norm_num, (allpan_iff (revAdd^[48] 100)).mp (by decide +kernel)⟩
  · exact ⟨47, by norm_num, (allpan_iff (revAdd^[47] 101)).mp (by decide +kernel)⟩
  · exact ⟨33, by norm_num, (allpan_iff (revAdd^[33] 102)).mp (by decide +kernel)⟩
  · exact ⟨46, by norm_num, (allpan_iff (revAdd^[46] 103)).mp (by decide +kernel)⟩
  · exact ⟨33, by norm_num, (allpan_iff (revAdd^[33] 104)).mp (by decide +kernel)⟩
  · exact ⟨32, by norm_num, (allpan_iff (revAdd^[32] 105)).mp (by decide +kernel)⟩
  · exact ⟨46, by norm_num, (allpan_iff (revAdd^[46] 106)).mp (by decide +kernel)⟩
  · exact ⟨45, by norm_num, (allpan_iff (revAdd^[45] 107)).mp (by decide +kernel)⟩
  · exact ⟨25, by norm_num, (allpan_iff (revAdd^[25] 108)).mp (by decide +kernel)⟩
  · exact ⟨32, by norm_num, (allpan_iff (revAdd^[32] 109)).mp (by decide +kernel)⟩
  · exact ⟨42, by norm_num, (allpan_iff (revAdd^[42] 110)).mp (by decide +kernel)⟩
  · exact ⟨45, by norm_num, (allpan_iff (revAdd^[45] 111)).mp (by decide +kernel)⟩
  · exact ⟨48, by norm_num, (allpan_iff (revAdd^[48] 112)).mp (by decide +kernel)⟩
  · exact ⟨46, by norm_num, (allpan_iff (revAdd^[46] 113)).mp (by decide +kernel)⟩
  · exact ⟨48, by norm_num, (allpan_iff (revAdd^[48] 114)).mp (by decide +kernel)⟩
  · exact ⟨49, by norm_num, (allpan_iff (revAdd^[49] 115)).mp (by decide +kernel)⟩
  · exact ⟨47, by norm_num, (allpan_iff (revAdd^[47] 116)).mp (by decide +kernel)⟩
  · exact ⟨34, by norm_num, (allpan_iff (revAdd^[34] 117)).mp (by decide +kernel)⟩
  · exact ⟨40, by norm_num, (allpan_iff (revAdd^[40] 118)).mp (by decide +kernel)⟩
  · exact ⟨44, by norm_num, (allpan_iff (revAdd^[44] 119)).mp (by decide +kernel)⟩
  · exact ⟨47, by norm_num, (allpan_iff (revAdd^[47] 120)).mp (by decide +kernel)⟩
  · exact ⟨41, by norm_num, (allpan_iff (revAdd^[41] 121)).mp (by decide +kernel)⟩
  · exact ⟨59, by norm_num, (allpan_iff (revAdd^[59] 122)).mp (by decide +kernel)⟩
  · exact ⟨44, by norm_num, (allpan_iff (revAdd^[44] 123)).mp (by decide +kernel)⟩
  · exact ⟨40, by norm_num, (allpan_iff (revAdd^[40] 124)).mp (by decide +kernel)⟩
  · exact ⟨47, by norm_num, (allpan_iff (revAdd^[47] 125)).mp (by decide +kernel)⟩
  · exact ⟨29, by norm_num, (allpan_iff (revAdd^[29] 126)).mp (by decide +kernel)⟩
  · exact ⟨45, by norm_num, (allpan_iff (revAdd^[45] 127)).mp (by decide +kernel)⟩
  · exact ⟨44, by norm_num, (allpan_iff (revAdd^[44] 128)).mp (by decide +kernel)⟩
  · exact ⟨47, by norm_num, (allpan_iff (revAdd^[47] 129)).mp (by decide +kernel)⟩
  · exact ⟨42, by norm_num, (allpan_iff (revAdd^[42] 130)).mp (by decide +kernel)⟩
  · exact ⟨46, by norm_num, (allpan_iff (revAdd^[46] 131)).mp (by decide +kernel)⟩
  · exact ⟨30, by norm_num, (allpan_iff (revAdd^[30] 132)).mp (by decide +kernel)⟩
  · exact ⟨52, by norm_num, (allpan_iff (revAdd^[52] 133)).mp (by decide +kernel)⟩
  · exact ⟨43, by norm_num, (allpan_iff (revAdd^[43] 134)).mp (by decide +kernel)⟩
  · exact ⟨35, by norm_num, (allpan_iff (revAdd^[35] 135)).mp (by decide +kernel)⟩
  · exact ⟨43, by norm_num, (allpan_iff (revAdd^[43] 136)).mp (by decide +kernel)⟩
  · exact ⟨43, by norm_num, (allpan_iff (revAdd^[43] 137)).mp (by decide +kernel)⟩
  · exact ⟨47, by norm_num, (allpan_iff (revAdd^[47] 138)).mp (by decide +kernel)⟩
  · exact ⟨48, by norm_num, (allpan_iff (revAdd^[48] 139)).mp (by decide +kernel)⟩
  · exact ⟨46, by norm_num, (allpan_iff (revAdd^[46] 140)).mp (by decide +kernel)⟩
  · exact ⟨46, by norm_num, (allpan_iff (revAdd^[46] 141)).mp (by decide +kernel)⟩
  · exact ⟨49, by norm_num, (allpan_iff (revAdd^[49] 142)).mp (by decide +kernel)⟩
  · exact ⟨40, by norm_num, (allpan_iff (revAdd^[40] 143)).mp (by decide +kernel)⟩
  · exact ⟨31, by norm_num, (allpan_iff (revAdd^[31] 144)).mp (by decide +kernel)⟩
  · exact ⟨58, by norm_num, (allpan_iff (revAdd^[58] 145)).mp (by decide +kernel)⟩
  · exact ⟨44, by norm_num, (allpan_iff (revAdd^[44] 146)).mp (by decide +kernel)⟩
  · exact ⟨43, by norm_num, (allpan_iff (revAdd^[43] 147)).mp (by decide +kernel)⟩
  · exact ⟨43, by norm_num, (allpan_iff (revAdd^[43] 148)).mp (by decide +kernel)⟩
  · exact ⟨39, by norm_num, (allpan_iff (revAdd^[39] 149)).mp (by decide +kernel)⟩
  · exact ⟨34, by norm_num, (allpan_iff (revAdd^[34] 150)).mp (by decide +kernel)⟩
  · exact ⟨34, by norm_num, (allpan_iff (revAdd^[34] 151)).mp (by decide +kernel)⟩
  · exact ⟨47, by norm_num, (allpan_iff (revAdd^[47] 152)).mp (by decide +kernel)⟩
  · exact ⟨26, by norm_num, (allpan_iff (revAdd^[26] 153)).mp (by decide +kernel)⟩
  · exact ⟨32, by norm_num, (allpan_iff (revAdd^[32] 154)).mp (by decide +kernel)⟩
  · exact ⟨31, by norm_num, (allpan_iff (revAdd^[31] 155)).mp (by decide +kernel)⟩
  · exact ⟨31, by norm_num, (allpan_iff (revAdd^[31] 156)).mp (by decide +kernel)⟩
  · exact ⟨30, by norm_num, (allpan_iff (revAdd^[30] 157)).mp (by decide +kernel)⟩
  · exact ⟨48, by norm_num, (allpan_iff (revAdd^[48] 158)).mp (by decide +kernel)⟩
  · exact ⟨30, by norm_num, (allpan_iff (revAdd^[30] 159)).mp (by decide +kernel)⟩
  · exact ⟨60, by norm_num, (allpan_iff (revAdd^[60] 160)).mp (by decide +kernel)⟩
  · exact ⟨41, by norm_num, (allpan_iff (revAdd^[41] 161)).mp (by decide +kernel)⟩
  · exact ⟨30, by norm_num, (allpan_iff (revAdd^[30] 162)).mp (by decide +kernel)⟩
  · exact ⟨45, by norm_num, (allpan_iff (revAdd^[45] 163)).mp (by decide +kernel)⟩
  · exact ⟨44, by norm_num, (allpan_iff (revAdd^[44] 164)).mp (by decide +kernel)⟩
  · exact ⟨29, by norm_num, (allpan_iff (revAdd^[29] 165)).mp (by decide +kernel)⟩
  · exact ⟨45, by norm_num, (allpan_iff (revAdd^[45] 166)).mp (by decide +kernel)⟩
  · exact ⟨51, by norm_num, (allpan_iff (revAdd^[51] 167)).mp (by decide +kernel)⟩
  · exact ⟨44, by norm_num, (allpan_iff (revAdd^[44] 168)).mp (by decide +kernel)⟩
  · exact ⟨42, by norm_num, (allpan_iff (revAdd^[42] 169)).mp (by decide +kernel)⟩
  · exact ⟨50, by norm_num, (allpan_iff (revAdd^[50] 170)).mp (by decide +kernel)⟩
  · exact ⟨32, by norm_num, (allpan_iff (revAdd^[32] 171)).mp (by decide +kernel)⟩
  · exact ⟨45, by norm_num, (allpan_iff (revAdd^[45] 172)).mp (by decide +kernel)⟩
  · exact ⟨44, by norm_num, (allpan_iff (revAdd^[44] 173)).mp (by decide +kernel)⟩
  · exact ⟨47, by norm_num, (allpan_iff (revAdd^[47] 174)).mp (by decide +kernel)⟩
  · exact ⟨43, by norm_num, (allpan_iff (revAdd^[43] 175)).mp (by decide +kernel)⟩
  · exact ⟨48, by norm_num, (allpan_iff (revAdd^[48] 176)).mp (by decide +kernel)⟩
  · exact ⟨28, by norm_num, (allpan_iff (revAdd^[28] 177)).mp (by decide +kernel)⟩
  · exact ⟨42, by norm_num, (allpan_iff (revAdd^[42] 178)).mp (by decide +kernel)⟩
  · exact ⟨47, by norm_num, (allpan_iff (revAdd^[47] 179)).mp (by decide +kernel)⟩
  · exact ⟨31, by norm_num, (allpan_iff (revAdd^[31] 180)).mp (by decide +kernel)⟩
  · exact ⟨45, by norm_num, (allpan_iff (revAdd^[45] 181)).mp (by decide +kernel)⟩
  · exact ⟨46, by norm_num, (allpan_iff (revAdd^[46] 182)).mp (by decide +kernel)⟩
  · exact ⟨45, by norm_num, (allpan_iff (revAdd^[45] 183)).mp (by decide +kernel)⟩
  · exact ⟨23, by norm_num, (allpan_iff (revAdd^[23] 184)).mp (by decide +kernel)⟩
  · exact ⟨48, by norm_num, (allpan_iff (revAdd^[48] 185)).mp (by decide +kernel)⟩
  · exact ⟨53, by norm_num, (allpan_iff (revAdd^[53] 186)).mp (by decide +kernel)⟩
  · exact ⟨39, by norm_num, (allpan_iff (revAdd^[39] 187)).mp (by decide +kernel)⟩
  · exact ⟨45, by norm_num, (allpan_iff (revAdd^[45] 188)).mp (by decide +kernel)⟩
  · exact ⟨30, by norm_num, (allpan_iff (revAdd^[30] 189)).mp (by decide +kernel)⟩
  · exact ⟨47, by norm_num, (allpan_iff (revAdd^[47] 190)).mp (by decide +kernel)⟩
  · exact ⟨24, by norm_num, (allpan_iff (revAdd^[24] 191)).mp (by decide +kernel)⟩
  · exact ⟨54, by norm_num, (allpan_iff (revAdd^[54] 192)).mp (by decide +kernel)⟩
  · exact ⟨46, by norm_num, (allpan_iff (revAdd^[46] 193)).mp (by decide +kernel)⟩
  · exact ⟨46, by norm_num, (allpan_iff (revAdd^[46] 194)).mp (by decide +kernel)⟩
  · exact ⟨51, by norm_num, (allpan_iff (revAdd^[51] 195)).mp (by decide +kernel)⟩
  · exact ⟨50, by norm_num, (allpan_iff (revAdd^[50] 196)).mp (by decide +kernel)⟩
  · exact ⟨44, by norm_num, (allpan_iff (revAdd^[44] 197)).mp (by decide +kernel)⟩
  · exact ⟨45, by norm_num, (allpan_iff (revAdd^[45] 198)).mp (by decide +kernel)⟩
  · exact ⟨46, by norm_num, (allpan_iff (revAdd^[46] 199)).mp (by decide +kernel)⟩
  · exact ⟨47, by norm_num, (allpan_iff (revAdd^[47] 200)).mp (by decide +kernel)⟩
  · exact ⟨33, by norm_num, (allpan_iff (revAdd^[33] 201)).mp (by decide +kernel)⟩
  · exact ⟨46, by norm_num, (allpan_iff (revAdd^[46] 202)).mp (by decide +kernel)⟩
  · exact ⟨33, by norm_num, (allpan_iff (revAdd^[33] 203)).mp (by decide +kernel)⟩
  · exact ⟨32, by norm_num, (allpan_iff (revAdd^[32] 204)).mp (by decide +kernel)⟩
  · exact ⟨46, by norm_num, (allpan_iff (revAdd^[46] 205)).mp (by decide +kernel)⟩
  · exact ⟨45, by norm_num, (allpan_iff (revAdd^[45] 206)).mp (by decide +kernel)⟩
  · exact ⟨25, by norm_num, (allpan_iff (revAdd^[25] 207)).mp (by decide +kernel)⟩
  · exact ⟨32, by norm_num, (allpan_iff (revAdd^[32] 208)).mp (by decide +kernel)⟩
  · exact ⟨31, by norm_num, (allpan_iff (revAdd^[31] 209)).mp (by decide +kernel)⟩
  · exact ⟨45, by norm_num, (allpan_iff (revAdd^[45] 210)).mp (by decide +kernel)⟩
  · exact ⟨48, by norm_num, (allpan_iff (revAdd^[48] 211)).mp (by decide +kernel)⟩
  · exact ⟨46, by norm_num, (allpan_iff (revAdd^[46] 212)).mp (by decide +kernel)⟩
  · exact ⟨48, by norm_num, (allpan_iff (revAdd^[48] 213)).mp (by decide +kernel)⟩
  · exact ⟨49, by norm_num, (allpan_iff (revAdd^[49] 214)).mp (by decide +kernel)⟩
  · exact ⟨47, by norm_num, (allpan_iff (revAdd^[47] 215)).mp (by decide +kernel)⟩
  · exact ⟨34, by norm_num, (allpan_iff (revAdd^[34] 216)).mp (by decide +kernel)⟩
  · exact ⟨40, by norm_num, (allpan_iff (revAdd^[40] 217)).mp (by decide +kernel)⟩
  · exact ⟨44, by norm_num, (allpan_iff (revAdd^[44] 218)).mp (by decide +kernel)⟩
  · exact ⟨29, by norm_num, (allpan_iff (revAdd^[29] 219)).mp (by decide +kernel)⟩
  · exact ⟨41, by norm_num, (allpan_iff (revAdd^[41] 220)).mp (by decide +kernel)⟩
  · exact ⟨59, by norm_num, (allpan_iff (revAdd^[59] 221)).mp (by decide +kernel)⟩
  · exact ⟨44, by norm_num, (allpan_iff (revAdd^[44] 222)).mp (by decide +kernel)⟩
  · exact ⟨40, by norm_num, (allpan_iff (revAdd^[40] 223)).mp (by decide +kernel)⟩
  · exact ⟨47, by norm_num, (allpan_iff (revAdd^[47] 224)).mp (by decide +kernel)⟩
  · exact ⟨29, by norm_num, (allpan_iff (revAdd^[29] 225)).mp (by decide +kernel)⟩
  · exact ⟨45, by norm_num, (allpan_iff (revAdd^[45] 226)).mp (by decide +kernel)⟩
  · exact ⟨44, by norm_num, (allpan_iff (revAdd^[44] 227)).mp (by decide +kernel)⟩
  · exact ⟨47, by norm_num, (allpan_iff (revAdd^[47] 228)).mp (by decide +kernel)⟩
  · exact ⟨43, by norm_num, (allpan_iff (revAdd^[43] 229)).mp (by decide +kernel)⟩
  · exact ⟨46, by norm_num, (allpan_iff (revAdd^[46] 230)).mp (by decide +kernel)⟩
  · exact ⟨30, by norm_num, (allpan_iff (revAdd^[30] 231)).mp (by decide +kernel)⟩
  · exact ⟨52, by norm_num, (allpan_iff (revAdd^[52] 232)).mp (by decide +kernel)⟩
  · exact ⟨43, by norm_num, (allpan_iff (revAdd^[43] 233)).mp (by decide +kernel)⟩
  · exact ⟨35, by norm_num, (allpan_iff (revAdd^[35] 234)).mp (by decide +kernel)⟩
  · exact ⟨43, by norm_num, (allpan_iff (revAdd^[43] 235)).mp (by decide +kernel)⟩
  · exact ⟨43, by norm_num, (allpan_iff (revAdd^[43] 236)).mp (by decide +kernel)⟩
  · exact ⟨47, by norm_num, (allpan_iff (revAdd^[47] 237)).mp (by decide +kernel)⟩
  · exact ⟨48, by norm_num, (allpan_iff (revAdd^[48] 238)).mp (by decide +kernel)⟩
  · exact ⟨41, by norm_num, (allpan_iff (revAdd^[41] 239)).mp (by decide +kernel)⟩

/-- Zero-free starts at least 240 reach a pandigital number within a uniform bound. -/
def H1 : Prop := ∃ c : ℕ, ∀ n : ℕ, 240 ≤ n → 0 ∉ Nat.digits 10 n →
  ∃ k < c, IsPandigital (revAdd^[k] n)

/-- Starts at least 240 whose digits already contain a zero reach a pandigital number within a uniform bound. -/
def H2 : Prop := ∃ c : ℕ, ∀ n : ℕ, 240 ≤ n → 0 ∈ Nat.digits 10 n →
  ∃ k < c, IsPandigital (revAdd^[k] n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a249280.main := by
  rintro ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
  have key : ∀ n : ℕ, 1 ≤ n → ∃ k < max (max c₁ c₂) 76, IsPandigital (revAdd^[k] n) := by
    intro n hn
    by_cases hN : n < 240
    · obtain ⟨k, hk, hp⟩ := fin_prefix n hn hN
      exact ⟨k, lt_of_lt_of_le hk (le_max_right _ _), hp⟩
    · have hN' : 240 ≤ n := not_lt.mp hN
      by_cases h0 : 0 ∈ Nat.digits 10 n
      · obtain ⟨k, hk, hp⟩ := h₂ n hN' h0
        exact ⟨k, lt_of_lt_of_le hk ((le_max_right c₁ c₂).trans (le_max_left _ _)), hp⟩
      · obtain ⟨k, hk, hp⟩ := h₁ n hN' h0
        exact ⟨k, lt_of_lt_of_le hk ((le_max_left c₁ c₂).trans (le_max_left _ _)), hp⟩
  refine ⟨fun n hn => ?_, ⟨_, key⟩⟩
  obtain ⟨k, _, hp⟩ := key n hn
  exact ⟨k, hp⟩

end OMA.R_oeis_a249280_R2
