import OMAReductions.R_oeis_a004642_R1_H1_R1
import Mathlib.Data.Nat.Digits.Lemmas

/-!
Reduction `oeis-a004642.R1.H1.R1.H1.R1` of step `H1` of `oeis-a004642.R1.H1.R1`:
lifting the 16 surviving residue classes mod 1458 to 10 ternary digits mod 59049 (period 39366),
eliminating 304 of 432 lifted classes (70.4%) and partitioning the 128 survivors into four blocks of 32.
-/

namespace OMA.R_oeis_a004642_R1_H1_R1_H1_R1

def H1 : Prop := ∀ n : ℕ, 15 < n → n % 39366 ∈ [1480, 2938, 5854, 11686, 14602, 29182, 32098, 37930, 32, 7322, 8780, 11696, 13154, 33566, 35024, 37940, 40, 5872, 8788, 23368, 26284, 32116, 35032, 36490, 50, 2966, 4424, 24836, 26294, 29210, 30668, 37958] → 0 ∈ Nat.digits 3 (2 ^ n)

def H2 : Prop := ∀ n : ℕ, 15 < n → n % 39366 ∈ [8834, 10292, 13208, 14666, 21956, 23414, 26330, 27788, 98, 7388, 11762, 20510, 21968, 24884, 26342, 35090, 16142, 17600, 20516, 21974, 29264, 30722, 33638, 35096, 1606, 7438, 10354, 11812, 14728, 20560, 23476, 38056] → 0 ∈ Nat.digits 3 (2 ^ n)

def H3 : Prop := ∀ n : ℕ, 15 < n → n % 39366 ∈ [1648, 4564, 10396, 13312, 17686, 26434, 27892, 36640, 194, 3110, 4568, 24980, 26438, 29354, 30812, 38102, 212, 3128, 4586, 24998, 26456, 29372, 30830, 38120, 1702, 7534, 10450, 14824, 23572, 25030, 33778, 38152] → 0 ∈ Nat.digits 3 (2 ^ n)

def H4 : Prop := ∀ n : ℕ, 15 < n → n % 39366 ∈ [248, 1706, 4622, 6080, 26492, 27950, 30866, 32324, 3182, 4640, 7556, 9014, 16304, 17762, 20678, 22136, 4654, 6112, 14860, 19234, 22150, 27982, 30898, 35272, 296, 4670, 11960, 16334, 25082, 26540, 29456, 30914] → 0 ∈ Nat.digits 3 (2 ^ n)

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
  decide ((r0 + 1458 * t) ∈ ([1480, 2938, 5854, 11686, 14602, 29182, 32098, 37930, 32, 7322, 8780, 11696, 13154, 33566, 35024, 37940, 40, 5872, 8788, 23368, 26284, 32116, 35032, 36490, 50, 2966, 4424, 24836, 26294, 29210, 30668, 37958] : List ℕ)) ||
  decide ((r0 + 1458 * t) ∈ ([8834, 10292, 13208, 14666, 21956, 23414, 26330, 27788, 98, 7388, 11762, 20510, 21968, 24884, 26342, 35090, 16142, 17600, 20516, 21974, 29264, 30722, 33638, 35096, 1606, 7438, 10354, 11812, 14728, 20560, 23476, 38056] : List ℕ)) ||
  decide ((r0 + 1458 * t) ∈ ([1648, 4564, 10396, 13312, 17686, 26434, 27892, 36640, 194, 3110, 4568, 24980, 26438, 29354, 30812, 38102, 212, 3128, 4586, 24998, 26456, 29372, 30830, 38120, 1702, 7534, 10450, 14824, 23572, 25030, 33778, 38152] : List ℕ)) ||
  decide ((r0 + 1458 * t) ∈ ([248, 1706, 4622, 6080, 26492, 27950, 30866, 32324, 3182, 4640, 7556, 9014, 16304, 17762, 20678, 22136, 4654, 6112, 14860, 19234, 22150, 27982, 30898, 35272, 296, 4670, 11960, 16334, 25082, 26540, 29456, 30914] : List ℕ))

private theorem classify_ok :
    ([22, 32, 40, 50, 86, 98, 104, 148, 190, 194, 212, 244, 248, 266, 280, 296] : List ℕ).all (fun r0 => (List.range 27).all (fun t => checkRes r0 t)) = true := by
  decide +kernel

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a004642_R1_H1_R1.H1 := by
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

end OMA.R_oeis_a004642_R1_H1_R1_H1_R1
