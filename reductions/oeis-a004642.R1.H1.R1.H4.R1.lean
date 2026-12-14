import OMAReductions.R_oeis_a004642_R1_H1_R1
import Mathlib.Data.Nat.Digits.Lemmas

/-!
Reduction `oeis-a004642.R1.H1.R1.H4.R1` of step `H4` of `oeis-a004642.R1.H1.R1`:
lifting the 16 surviving residue classes mod 1458 to 10 ternary digits mod 59049 (period 39366),
eliminating 304 of 432 lifted classes (70.4%) and partitioning the 128 survivors into four blocks of 32.
-/

namespace OMA.R_oeis_a004642_R1_H1_R1_H4_R1

def H1 : Prop := ∀ n : ℕ, 15 < n → n % 39366 ∈ [2582, 6956, 15704, 17162, 20078, 21536, 30284, 34658, 1156, 15736, 18652, 24484, 27400, 28858, 31774, 37606, 5536, 6994, 15742, 20116, 23032, 28864, 31780, 36154, 2642, 4100, 24512, 25970, 28886, 30344, 37634, 39092] → 0 ∈ Nat.digits 3 (2 ^ n)

def H2 : Prop := ∀ n : ℕ, 15 < n → n % 39366 ∈ [2672, 4130, 12878, 17252, 24542, 28916, 37664, 39122, 2696, 4154, 7070, 8528, 15818, 17276, 20192, 21650, 7100, 11474, 20222, 21680, 24596, 26054, 34802, 39176, 7156, 8614, 17362, 21736, 24652, 30484, 33400, 37774] → 0 ∈ Nat.digits 3 (2 ^ n)

def H3 : Prop := ∀ n : ℕ, 15 < n → n % 39366 ∈ [1336, 2794, 5710, 11542, 14458, 29038, 31954, 37786, 1360, 10108, 14482, 17398, 23230, 26146, 30520, 39268, 2830, 5746, 11578, 14494, 15952, 18868, 24700, 27616, 1376, 5750, 13040, 17414, 26162, 27620, 30536, 31994] → 0 ∈ Nat.digits 3 (2 ^ n)

def H4 : Prop := ∀ n : ℕ, 15 < n → n % 39366 ∈ [2852, 10142, 14516, 23264, 24722, 27638, 29096, 37844, 2872, 7246, 15994, 17452, 26200, 30574, 33490, 39322, 1430, 10178, 14552, 21842, 26216, 34964, 36422, 39338, 2902, 4360, 7276, 13108, 16024, 30604, 33520, 39352] → 0 ∈ Nat.digits 3 (2 ^ n)

section Helpers

private theorem zeroDigit (i : ℕ) : ∀ N : ℕ, 3 ^ i ≤ N → N / 3 ^ i % 3 = 0 → 0 ∈ Nat.digits 3 N := by
  induction i with
  | zero =>
    intro N hN hz
    rw [Nat.digits_def' (by decide) (by simp only [pow_zero] at hN; omega)]
    simp only [pow_zero, Nat.div_one] at hz
    rw [hz]
    exact List.mem_cons_self
  | succ i ih =>
    intro N hN hz
    have hn : 0 < N := (Nat.pow_pos (by decide) : 0 < (3 : ℕ) ^ (i + 1)).trans_le hN
    rw [pow_succ] at hN hz
    rw [Nat.mul_comm (3 ^ i) 3, ← Nat.div_div_eq_div_mul] at hz
    rw [Nat.digits_def' (by decide) hn]
    exact List.mem_cons_of_mem _ (ih (N / 3)
      ((Nat.le_div_iff_mul_le (by decide)).mpr hN) hz)

private theorem storedDigit10 (N i : ℕ) (hi : i < 10) :
    N % 59049 / 3 ^ i % 3 = N / 3 ^ i % 3 := by
  have h59 : 59049 = 3 ^ i * (3 * 3 ^ (9 - i)) := by
    rw [← pow_succ', ← pow_add, show i + (9 - i + 1) = 10 by omega]
    decide
  conv_rhs => rw [← Nat.div_add_mod N 59049]
  rw [h59, mul_assoc (3 ^ i) (3 * 3 ^ (9 - i)),
    Nat.mul_add_div (Nat.pow_pos (by decide) : 0 < (3 : ℕ) ^ i),
    mul_assoc 3, Nat.mul_add_mod]

private theorem periodic10 (n : ℕ) : 2 ^ n % 59049 = 2 ^ (n % 39366) % 59049 := by
  have h1 : (2 : ℕ) ^ 1458 ≡ 34993 [MOD 59049] := by decide +kernel
  have h2 : (34993 : ℕ) ^ 27 ≡ 1 [MOD 59049] := by decide +kernel
  have hp : (2 : ℕ) ^ 39366 ≡ 1 [MOD 59049] := by
    rw [show (39366 : ℕ) = 1458 * 27 by decide, pow_mul]
    exact (h1.pow 27).trans h2
  have hk : 2 ^ (39366 * (n / 39366)) ≡ 1 [MOD 59049] := by
    rw [pow_mul]
    simpa only [one_pow] using hp.pow (n / 39366)
  have h := (Nat.ModEq.refl (2 ^ (n % 39366))).mul hk
  rw [mul_one, ← pow_add, Nat.mod_add_div] at h
  exact h

private def pow2Mod10 (r0 t : ℕ) : ℕ :=
  ((2 ^ r0 % 59049) * ((34993 : ℕ) ^ t % 59049)) % 59049

private theorem pow2Mod10_eq (r0 t : ℕ) : 2 ^ (r0 + 1458 * t) % 59049 = pow2Mod10 r0 t := by
  have h1 : (2 : ℕ) ^ 1458 ≡ 34993 [MOD 59049] := by decide +kernel
  have ht : (2 : ℕ) ^ (1458 * t) ≡ (34993 : ℕ) ^ t [MOD 59049] := by
    rw [pow_mul]
    exact h1.pow t
  have hmul := (Nat.ModEq.refl (2 ^ r0)).mul ht
  rw [← pow_add] at hmul
  change 2 ^ (r0 + 1458 * t) % 59049 = (2 ^ r0 * (34993 : ℕ) ^ t) % 59049 at hmul
  rw [hmul, Nat.mul_mod]
  rfl

private def checkRes (r0 t : ℕ) : Bool :=
  (List.range 10).any (fun j => pow2Mod10 r0 t / 3 ^ j % 3 == 0) ||
  decide ((r0 + 1458 * t) ∈ ([2582, 6956, 15704, 17162, 20078, 21536, 30284, 34658, 1156, 15736, 18652, 24484, 27400, 28858, 31774, 37606, 5536, 6994, 15742, 20116, 23032, 28864, 31780, 36154, 2642, 4100, 24512, 25970, 28886, 30344, 37634, 39092] : List ℕ)) ||
  decide ((r0 + 1458 * t) ∈ ([2672, 4130, 12878, 17252, 24542, 28916, 37664, 39122, 2696, 4154, 7070, 8528, 15818, 17276, 20192, 21650, 7100, 11474, 20222, 21680, 24596, 26054, 34802, 39176, 7156, 8614, 17362, 21736, 24652, 30484, 33400, 37774] : List ℕ)) ||
  decide ((r0 + 1458 * t) ∈ ([1336, 2794, 5710, 11542, 14458, 29038, 31954, 37786, 1360, 10108, 14482, 17398, 23230, 26146, 30520, 39268, 2830, 5746, 11578, 14494, 15952, 18868, 24700, 27616, 1376, 5750, 13040, 17414, 26162, 27620, 30536, 31994] : List ℕ)) ||
  decide ((r0 + 1458 * t) ∈ ([2852, 10142, 14516, 23264, 24722, 27638, 29096, 37844, 2872, 7246, 15994, 17452, 26200, 30574, 33490, 39322, 1430, 10178, 14552, 21842, 26216, 34964, 36422, 39338, 2902, 4360, 7276, 13108, 16024, 30604, 33520, 39352] : List ℕ))

private theorem classify_ok :
    ([1124, 1156, 1162, 1184, 1214, 1238, 1268, 1324, 1336, 1360, 1372, 1376, 1394, 1414, 1430, 1444] : List ℕ).all (fun r0 => (List.range 27).all (fun t => checkRes r0 t)) = true := by
  decide +kernel

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a004642_R1_H1_R1.H4 := by
  intro h1 h2 h3 h4 n hn hmem
  have hdiv : 1458 ∣ 39366 := by decide
  have hmod : n % 1458 = (n % 39366) % 1458 := (Nat.mod_mod_of_dvd n hdiv).symm
  have hdecomp : n % 39366 = n % 1458 + 1458 * (n % 39366 / 1458) := by
    rw [hmod]
    exact (Nat.mod_add_div (n % 39366) 1458).symm
  have ht : n % 39366 / 1458 < 27 :=
    Nat.div_lt_of_lt_mul (Nat.mod_lt n (by decide))
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp classify_ok (n % 1458) hmem)
    (n % 39366 / 1458) (List.mem_range.mpr ht)
  simp only [checkRes, Bool.or_eq_true, List.any_eq_true, List.mem_range,
    beq_iff_eq, decide_eq_true_eq] at hchk
  rcases hchk with ((((⟨j, hj, hdig⟩ | hs1) | hs2) | hs3) | hs4)
  · apply zeroDigit j (2 ^ n)
    · calc
        3 ^ j ≤ 3 ^ 9 := Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ 2 ^ 16 := by decide
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
    · rw [← storedDigit10 (2 ^ n) j hj, periodic10 n, hdecomp, pow2Mod10_eq]
      exact hdig
  · exact h1 n hn (hdecomp ▸ hs1)
  · exact h2 n hn (hdecomp ▸ hs2)
  · exact h3 n hn (hdecomp ▸ hs3)
  · exact h4 n hn (hdecomp ▸ hs4)

end OMA.R_oeis_a004642_R1_H1_R1_H4_R1
