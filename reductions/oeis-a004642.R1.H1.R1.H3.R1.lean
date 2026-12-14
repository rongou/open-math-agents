import OMAReductions.R_oeis_a004642_R1_H1_R1
import Mathlib.Data.Nat.Digits.Lemmas

/-!
Reduction `oeis-a004642.R1.H1.R1.H3.R1` of step `H3` of `oeis-a004642.R1.H1.R1`:
lifting the 16 surviving residue classes mod 1458 to 10 ternary digits mod 59049 (period 39366),
eliminating 304 of 432 lifted classes (70.4%) and partitioning the 128 survivors into four blocks of 32.
-/

namespace OMA.R_oeis_a004642_R1_H1_R1_H3_R1

def H1 : Prop := ∀ n : ℕ, 15 < n → n % 39366 ∈ [5104, 6562, 15310, 19684, 22600, 28432, 31348, 35722, 734, 2192, 5108, 6566, 13856, 15314, 18230, 19688, 766, 9514, 13888, 16804, 22636, 25552, 29926, 38674, 838, 3754, 9586, 12502, 16876, 25624, 27082, 35830] → 0 ∈ Nat.digits 3 (2 ^ n)

def H2 : Prop := ∀ n : ℕ, 15 < n → n % 39366 ∈ [5248, 6706, 15454, 19828, 22744, 28576, 31492, 35866, 3802, 6718, 12550, 15466, 16924, 19840, 25672, 28588, 890, 8180, 12554, 21302, 22760, 25676, 27134, 35882, 6794, 11168, 18458, 22832, 31580, 33038, 35954, 37412] → 0 ∈ Nat.digits 3 (2 ^ n)

def H3 : Prop := ∀ n : ℕ, 15 < n → n % 39366 ∈ [2452, 3910, 6826, 12658, 15574, 30154, 33070, 38902, 1012, 6844, 9760, 11218, 14134, 19966, 22882, 37462, 2480, 3938, 24350, 25808, 28724, 30182, 37472, 38930, 2494, 8326, 11242, 15616, 24364, 25822, 34570, 38944] → 0 ∈ Nat.digits 3 (2 ^ n)

def H4 : Prop := ∀ n : ℕ, 15 < n → n % 39366 ∈ [1048, 15628, 18544, 24376, 27292, 28750, 31666, 37498, 8344, 12718, 15634, 21466, 24382, 28756, 37504, 38962, 15656, 17114, 20030, 21488, 28778, 30236, 33152, 34610, 12784, 15700, 21532, 24448, 25906, 28822, 34654, 37570] → 0 ∈ Nat.digits 3 (2 ^ n)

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
  decide ((r0 + 1458 * t) ∈ ([5104, 6562, 15310, 19684, 22600, 28432, 31348, 35722, 734, 2192, 5108, 6566, 13856, 15314, 18230, 19688, 766, 9514, 13888, 16804, 22636, 25552, 29926, 38674, 838, 3754, 9586, 12502, 16876, 25624, 27082, 35830] : List ℕ)) ||
  decide ((r0 + 1458 * t) ∈ ([5248, 6706, 15454, 19828, 22744, 28576, 31492, 35866, 3802, 6718, 12550, 15466, 16924, 19840, 25672, 28588, 890, 8180, 12554, 21302, 22760, 25676, 27134, 35882, 6794, 11168, 18458, 22832, 31580, 33038, 35954, 37412] : List ℕ)) ||
  decide ((r0 + 1458 * t) ∈ ([2452, 3910, 6826, 12658, 15574, 30154, 33070, 38902, 1012, 6844, 9760, 11218, 14134, 19966, 22882, 37462, 2480, 3938, 24350, 25808, 28724, 30182, 37472, 38930, 2494, 8326, 11242, 15616, 24364, 25822, 34570, 38944] : List ℕ)) ||
  decide ((r0 + 1458 * t) ∈ ([1048, 15628, 18544, 24376, 27292, 28750, 31666, 37498, 8344, 12718, 15634, 21466, 24382, 28756, 37504, 38962, 15656, 17114, 20030, 21488, 28778, 30236, 33152, 34610, 12784, 15700, 21532, 24448, 25906, 28822, 34654, 37570] : List ℕ))

private theorem classify_ok :
    ([730, 734, 766, 838, 874, 886, 890, 962, 994, 1012, 1022, 1036, 1048, 1054, 1076, 1120] : List ℕ).all (fun r0 => (List.range 27).all (fun t => checkRes r0 t)) = true := by
  decide +kernel

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a004642_R1_H1_R1.H3 := by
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

end OMA.R_oeis_a004642_R1_H1_R1_H3_R1
