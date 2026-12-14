import OMAReductions.R_oeis_a004642_R1_H1_R1
import Mathlib.Data.Nat.Digits.Lemmas

/-!
Reduction `oeis-a004642.R1.H1.R1.H2.R1` of step `H2` of `oeis-a004642.R1.H1.R1`:
lifting the 16 surviving residue classes mod 1458 to 10 ternary digits mod 59049 (period 39366),
eliminating 304 of 432 lifted classes (70.4%) and partitioning the 128 survivors into four blocks of 32.
-/

namespace OMA.R_oeis_a004642_R1_H1_R1_H2_R1

def H1 : Prop := ∀ n : ℕ, 15 < n → n % 39366 ∈ [364, 14944, 17860, 23692, 26608, 28066, 30982, 36814, 1880, 6254, 15002, 16460, 19376, 20834, 29582, 33956, 1900, 10648, 12106, 20854, 25228, 28144, 33976, 36892, 458, 1916, 4832, 6290, 15038, 19412, 26702, 31076] → 0 ∈ Nat.digits 3 (2 ^ n)

def H2 : Prop := ∀ n : ℕ, 15 < n → n % 39366 ∈ [1930, 16510, 19426, 25258, 28174, 29632, 32548, 38380, 476, 1934, 4850, 6308, 15056, 19430, 26720, 31094, 7808, 9266, 12182, 13640, 20930, 22388, 25304, 26762, 550, 4924, 7840, 13672, 16588, 20962, 29710, 31168] → 0 ∈ Nat.digits 3 (2 ^ n)

def H3 : Prop := ∀ n : ℕ, 15 < n → n % 39366 ∈ [2020, 16600, 19516, 25348, 28264, 29722, 32638, 38470, 568, 3484, 7858, 16606, 18064, 26812, 31186, 34102, 572, 2030, 22442, 23900, 26816, 28274, 35564, 37022, 3500, 12248, 13706, 16622, 18080, 26828, 31202, 38492] → 0 ∈ Nat.digits 3 (2 ^ n)

def H4 : Prop := ∀ n : ℕ, 15 < n → n % 39366 ∈ [3554, 10844, 15218, 23966, 25424, 28340, 29798, 38546, 2128, 16708, 19624, 25456, 28372, 29830, 32746, 38578, 680, 3596, 5054, 12344, 13802, 16718, 18176, 38588, 8018, 12392, 19682, 24056, 32804, 34262, 37178, 38636] → 0 ∈ Nat.digits 3 (2 ^ n)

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
  decide ((r0 + 1458 * t) ∈ ([364, 14944, 17860, 23692, 26608, 28066, 30982, 36814, 1880, 6254, 15002, 16460, 19376, 20834, 29582, 33956, 1900, 10648, 12106, 20854, 25228, 28144, 33976, 36892, 458, 1916, 4832, 6290, 15038, 19412, 26702, 31076] : List ℕ)) ||
  decide ((r0 + 1458 * t) ∈ ([1930, 16510, 19426, 25258, 28174, 29632, 32548, 38380, 476, 1934, 4850, 6308, 15056, 19430, 26720, 31094, 7808, 9266, 12182, 13640, 20930, 22388, 25304, 26762, 550, 4924, 7840, 13672, 16588, 20962, 29710, 31168] : List ℕ)) ||
  decide ((r0 + 1458 * t) ∈ ([2020, 16600, 19516, 25348, 28264, 29722, 32638, 38470, 568, 3484, 7858, 16606, 18064, 26812, 31186, 34102, 572, 2030, 22442, 23900, 26816, 28274, 35564, 37022, 3500, 12248, 13706, 16622, 18080, 26828, 31202, 38492] : List ℕ)) ||
  decide ((r0 + 1458 * t) ∈ ([3554, 10844, 15218, 23966, 25424, 28340, 29798, 38546, 2128, 16708, 19624, 25456, 28372, 29830, 32746, 38578, 680, 3596, 5054, 12344, 13802, 16718, 18176, 38588, 8018, 12392, 19682, 24056, 32804, 34262, 37178, 38636] : List ℕ))

private theorem classify_ok :
    ([364, 422, 442, 458, 472, 476, 518, 550, 562, 568, 572, 584, 638, 670, 680, 728] : List ℕ).all (fun r0 => (List.range 27).all (fun t => checkRes r0 t)) = true := by
  decide +kernel

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a004642_R1_H1_R1.H2 := by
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

end OMA.R_oeis_a004642_R1_H1_R1_H2_R1
