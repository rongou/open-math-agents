import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1
import Mathlib
-- Earlier proofs by @ivillar and @takanashi898.


/-! A finite certificate identifies a ternary digit of the residue. Its index remains valid
for the full power by divisibility of the corresponding power of three. -/

theorem OMA.solution : OMA.R_Arxiv_2107_12475_CollatzLike_R1.H1 := by
  intro n _ hex
  let r : Fin 162 := ⟨n % 162, Nat.mod_lt _ (by decide)⟩
  have table : ∀ r : Fin 162,
      r.val ∉ ({0, 2, 8, 20, 24, 26, 54, 56, 62, 72, 74, 78, 80, 96, 126, 150} : Finset ℕ) →
      ∃ i : Fin 5, 2 ^ r.val % 243 / 3 ^ i.val % 3 = 2 := by decide +kernel
  obtain ⟨i, hi⟩ := table r hex
  have hmod : 2 ^ n % 243 = 2 ^ r.val % 243 := by
    change 2 ^ n % 243 = 2 ^ (n % 162) % 243
    conv_lhs => rw [← Nat.div_add_mod n 162, pow_add, pow_mul]
    rw [Nat.mul_mod, Nat.pow_mod]
    norm_num
  have dvd : 3 ^ i.val * 3 ∣ 243 :=
    (pow_succ 3 i.val).symm ▸ Nat.pow_dvd_pow 3 (by omega : i.val + 1 ≤ 5)
  have digit := Nat.getD_digits (2 ^ n) i.val (b := 3) (by decide)
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mod_of_dvd (2 ^ n) dvd, hmod,
    Nat.mod_mul_right_div_self, hi] at digit
  by_cases h : i.val < (Nat.digits 3 (2 ^ n)).length
  · rw [List.getD_eq_getElem _ _ h] at digit
    have mem := List.getElem_mem h
    rwa [digit] at mem
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)] at digit
    exact ((by decide : ¬ (default : ℕ) = 2) digit).elim
