import OMAReductions.R_oeis_a279144_R1_H2_R3_H3_R1_H2_R1
import Mathlib

-- Step oeis-a279144.R1.H2.R3.H3.R1.H2.R1.H1: at step 17 one of the cells (10, 0) and (9, 1) is on, checked by running the automaton on its light cone with stored bit masks and a kernel-verified step relation
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_oeis_a279144_R1_H2_R3_H3_R1_H2_R1.H1 := by
  show ∀ t : ℕ, 12 ≤ t → t ≤ 17 → t % 6 = 5 → (OMA.S_oeis_a279144.cell 137 t 10 0 || OMA.S_oeis_a279144.cell 137 t 9 1) = true
  obtain ⟨L, hB, hS, hF⟩ : ∃ L : List ℕ,
      (∀ a, a < 37 → ∀ b, b < 37 → decide (a = 9 ∧ b = 18) = (L.getD 0 0).testBit (a * 38 + b)) ∧
      (∀ t, t < 17 → ∀ a, t + 1 ≤ a → a < 36 - t → ∀ b, t + 1 ≤ b → b < 36 - t →
        (137 : ℕ).testBit (((L.getD t 0).testBit (a * 38 + b)).toNat + 2 * (((L.getD t 0).testBit ((a + 1) * 38 + b)).toNat + ((L.getD t 0).testBit ((a - 1) * 38 + b)).toNat + ((L.getD t 0).testBit (a * 38 + (b + 1))).toNat + ((L.getD t 0).testBit (a * 38 + (b - 1))).toNat)) = (L.getD (t + 1) 0).testBit (a * 38 + b)) ∧
      (∀ t, 12 ≤ t → t < 18 → t % 6 = 5 → ((L.getD t 0).testBit (19 * 38 + 18) || (L.getD t 0).testBit (18 * 38 + 19)) = true) :=
    ⟨[0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x3ffffffff8ffffffffe3ffffffff8ffffffffe3ffffffff8ffffffffe3ffffffff8ffffffffe3ffffffff8ffffffffe3ffffffff8ffffffffe3ffffffff8ffffffffe3ffffffff8ffffffffe3ffffffff8ffffffffe3ffffffff8ffffffffe3ffffffff8ffffffffe3ffffffff8ffffffffe3ffffffff8ffffbfffe3fffc7fff8ffffbfffe3ffffffff8ffffffffe3ffffffff8ffffffffe3ffffffff8ffffffffe3ffffffff8000000000, 0x10000000000000000005400000000000000000100000000000000000000000000000000000000000000000000000000000000000000000, 0xfffffffe03fffffff80fffffffe03fffffff80fffffffe03fffffff80fffffffe03fffffff80fffffffe03fffffff80fffffffe03fffffff80fffffffe03fffffff80fffffffe03fffffff80fffffffe03fffffff80fffffffe03fffffff80fffffffe03fffbfff80fffc7ffe03ffeafff80fff01ffe03ffeafff80fffc7ffe03fffbfff80fffffffe03fffffff80fffffffe00000000000000000000000000000, 0x100000000000000000010000000000000000015500000000000000000100000000000000000010000000000000000000000000000000000000000000000000000, 0x3ffffff800ffffffe003ffffff800ffffffe003ffffff800ffffffe003ffffff800ffffffe003ffffff800ffffffe003ffffff800ffffffe003ffffff800ffffffe003ffffff800ffffffe003ffffff800fffbffe003ffc7ff800fffbffe003ffc7ff800ffaabfe003fc007f800ffaabfe003ffc7ff800fffbffe003ffc7ff8000000000000000000000000000000000000000000000000, 0x10000000000000000005400000000a00000001110000000208000000555400000020800000011100000000a0000000000000000000000000000000000000000000000000000000000000, 0xfffffe0003fffff8000fffffe0003fffff8000fffffe0003fffff8000fffffe0003fffff8000fffffe0003fffff8000fffffe0003fffff8000fffffe0003ffbff8000ffc7fe0003feaff8000ff01fe0003fa0bf8000fc447e0003e8a2f8000f0001e0003e8a2f8000fc447e00000000000000000000000000000000000000000000000000000000000000000000, 0x100000000000000000010000000000000000005400000000e000000011100000002080000015d750000002080000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x3ffff80000ffffe00003ffff80000ffffe00003ffff80000ffffe00003ffff80000ffffe00003ffff80000ffbfe00003fc7f80000ffbfe00003fc7f80000feafe00003f11f80000faabe00003c54780000aaaaa0000014500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x10000000000000000005400000000a000000001000000000000000000440000000000000001101100000200080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xfffe000003fff800000fffe000003fff800000fffe000003fbf800000fc7e000003eaf800000f01e000003e0f800000fc7e000003eaf800000f11e000003aeb80000047c400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x100000000000000000010000000000000000015500000000e000000005400000000000000000540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x3ff8000000fbe0000003c78000000fbe0000003c78000000aaa0000000100000000aaa0000003118000000eae0000003018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x5400000000a00000001110000000208000000145000000000000000004400000002080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x20800000004400000000a000000001000000002e800000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xe0000000010000000000000000005400000000a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1000000000a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000], by decide +kernel⟩
  have hstep : ∀ (t : ℕ) (i j : ℤ), OMA.S_oeis_a279144.cell 137 (t + 1) i j = (137 : ℕ).testBit ((OMA.S_oeis_a279144.cell 137 t i j).toNat + 2 * ((OMA.S_oeis_a279144.cell 137 t (i + 1) j).toNat + (OMA.S_oeis_a279144.cell 137 t (i - 1) j).toNat + (OMA.S_oeis_a279144.cell 137 t i (j + 1)).toNat + (OMA.S_oeis_a279144.cell 137 t i (j - 1)).toNat)) := fun t i j => rfl
  have hC : ∀ t : ℕ, t ≤ 17 → ∀ a b : ℕ, t ≤ a → a ≤ 36 - t → t ≤ b → b ≤ 36 - t →
      OMA.S_oeis_a279144.cell 137 t ((a : ℤ) - 9) ((b : ℤ) - 18) = (L.getD t 0).testBit (a * 38 + b) := by
    intro t
    induction t with
    | zero =>
      intro _ a b _ ha _ hb
      rw [← hB a (by omega) b (by omega)]
      show decide ((a : ℤ) - 9 = 0 ∧ (b : ℤ) - 18 = 0) = decide (a = 9 ∧ b = 18)
      exact decide_eq_decide.mpr (by omega)
    | succ t ih =>
      intro ht a b ha1 ha2 hb1 hb2
      have e1 : (a : ℤ) - 9 + 1 = ((a + 1 : ℕ) : ℤ) - 9 := by push_cast; ring
      have e2 : (a : ℤ) - 9 - 1 = ((a - 1 : ℕ) : ℤ) - 9 := by omega
      have e3 : (b : ℤ) - 18 + 1 = ((b + 1 : ℕ) : ℤ) - 18 := by push_cast; ring
      have e4 : (b : ℤ) - 18 - 1 = ((b - 1 : ℕ) : ℤ) - 18 := by omega
      rw [hstep t, e1, e2, e3, e4,
        ih (by omega) a b (by omega) (by omega) (by omega) (by omega),
        ih (by omega) (a + 1) b (by omega) (by omega) (by omega) (by omega),
        ih (by omega) (a - 1) b (by omega) (by omega) (by omega) (by omega),
        ih (by omega) a (b + 1) (by omega) (by omega) (by omega) (by omega),
        ih (by omega) a (b - 1) (by omega) (by omega) (by omega) (by omega)]
      exact hS t (by omega) a ha1 (by omega) b hb1 (by omega)
  intro t hlo hhi
  have hc0 : OMA.S_oeis_a279144.cell 137 t 9 1 = (L.getD t 0).testBit (18 * 38 + 19) := by
    have h := hC t hhi 18 19 (by omega) (by omega) (by omega) (by omega)
    have e5 : ((18 : ℕ) : ℤ) - 9 = 9 := by norm_num
    have e6 : ((19 : ℕ) : ℤ) - 18 = 1 := by norm_num
    rw [e5, e6] at h
    exact h
  have hc1 : OMA.S_oeis_a279144.cell 137 t 10 0 = (L.getD t 0).testBit (19 * 38 + 18) := by
    have h := hC t hhi 19 18 (by omega) (by omega) (by omega) (by omega)
    have e5 : ((19 : ℕ) : ℤ) - 9 = 10 := by norm_num
    have e6 : ((18 : ℕ) : ℤ) - 18 = 0 := by norm_num
    rw [e5, e6] at h
    exact h
  rw [hc0, hc1]
  exact hF t hlo (by omega)
