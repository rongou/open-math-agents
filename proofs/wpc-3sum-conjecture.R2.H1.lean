import OMAReductions.R_wpc_3sum_conjecture_R2

/-!
# Proof of Step H1 of Reduction R2 for the 3SUM Conjecture

-- Credit: @bigdegenenergy

We prove `OMA.R_wpc_3sum_conjecture_R2.H1`: on a unit-cost word-RAM with word size
`w = cWord * (Nat.log2 n + 2)` (`cWord ≥ 2`, `n ≥ 3`), no program halts and decides
`HasThreeSum n arr` in strictly fewer than `n` steps across all injective, word-bounded
inputs `arr : Fin n → ℤ`.

Proof strategy (adversary / unread-cell flipping):
1. Run `prog` on the positive strictly increasing array `arr0 k = k + 1`, which has no
   zero-sum triple. By assumption it halts in `t0 < n` steps with `regs 0 = 0`.
2. In `t0 < n` steps, `loadMem` inspects at most `t0` memory addresses, so at least one
   input cell `idx.val + 1` (`idx : Fin n`) is never read during those `t0` steps.
3. Choose two distinct indices `i, j ∈ {0, 1, 2}` different from `idx`, and set
   `arr1 := Function.update arr0 idx (-(arr0 i + arr0 j))`. Then `arr1` is injective
   (negative at `idx`, positive elsewhere), word-bounded (`|arr1 idx| ≤ 5 < 16 ≤ 2^(w - 2)`
   and `|arr1 k| ≤ n < 2^(w - 2)`), and satisfies `HasThreeSum n arr1` via `(i, j, idx)`.
4. Because address `idx.val + 1` is never read in the first `t0` steps, `prog` reaches a
   state at step `t0` on `arr1` with the same `pc`, `regs`, and `halted = true` as on `arr0`.
   Since halted states are fixed points of `step`, any halting time `t1` on `arr1` yields the
   same final `regs 0 = 0`, contradicting correctness on `arr1`.
-/

namespace StepProof

open OMA.S_wpc_3sum_conjecture

lemma step_of_halted (w : ℕ) (prog : List Instr) (st : State) (h : st.halted = true) :
    step w prog st = st := by
  simp [step, h]

lemma iterate_step_of_halted (w : ℕ) (prog : List Instr) (st : State) (h : st.halted = true) :
    ∀ k : ℕ, (step w prog)^[k] st = st
  | 0 => rfl
  | k + 1 => by
      rw [Function.iterate_succ_apply', iterate_step_of_halted w prog st h k,
          step_of_halted w prog st h]

lemma iterate_eq_of_halted (w : ℕ) (prog : List Instr) (st : State) {t0 t1 : ℕ}
    (h0 : ((step w prog)^[t0] st).halted = true)
    (h1 : ((step w prog)^[t1] st).halted = true) :
    (step w prog)^[t0] st = (step w prog)^[t1] st := by
  rcases le_total t0 t1 with hle | hle
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [Nat.add_comm t0 d, Function.iterate_add_apply, iterate_step_of_halted w prog _ h0 d]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [Nat.add_comm t1 d, Function.iterate_add_apply, iterate_step_of_halted w prog _ h1 d]

/-- Two machine states agree on control, registers, and every memory address except `bad`. -/
def AgreeExcept (bad : ℕ) (s1 s2 : State) : Prop :=
  s1.pc = s2.pc ∧
  s1.regs = s2.regs ∧
  s1.halted = s2.halted ∧
  ∀ a : ℕ, a ≠ bad → s1.mem a = s2.mem a

/-- Memory address read by `loadMem` at the current `pc` (or `0` if not a `loadMem`). -/
def readAddr (prog : List Instr) (st : State) : ℕ :=
  match prog[st.pc]? with
  | some (.loadMem _ a) => st.regs a
  | _ => 0

lemma step_agreeExcept (w : ℕ) (prog : List Instr) {bad : ℕ} {s1 s2 : State}
    (hagree : AgreeExcept bad s1 s2) (hread : readAddr prog s1 ≠ bad) :
    AgreeExcept bad (step w prog s1) (step w prog s2) := by
  obtain ⟨hpc, hregs, hhalt, hmem⟩ := hagree
  unfold step
  rw [← hhalt]
  cases h : s1.halted
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← hpc]
    cases hi : prog[s1.pc]? with
    | none =>
        exact ⟨rfl, hregs, rfl, hmem⟩
    | some instr =>
        cases instr with
        | halt =>
            exact ⟨rfl, hregs, rfl, hmem⟩
        | loadConst d v =>
            refine ⟨rfl, ?_, rfl, hmem⟩
            dsimp only [setReg]
            rw [hregs]
        | move d s =>
            refine ⟨rfl, ?_, rfl, hmem⟩
            dsimp only [setReg]
            rw [hregs]
        | loadMem d a =>
            have ha_ne : s1.regs a ≠ bad := by
              simpa [readAddr, hi] using hread
            have hmem_eq : s1.mem (s1.regs a) = s2.mem (s1.regs a) :=
              hmem (s1.regs a) ha_ne
            refine ⟨rfl, ?_, rfl, hmem⟩
            dsimp only [setReg]
            rw [hmem_eq, hregs]
        | storeMem a v =>
            refine ⟨rfl, hregs, rfl, ?_⟩
            intro x hx
            dsimp only [setMem]
            simp only [← hregs, Function.update_apply]
            split_ifs
            · rfl
            · exact hmem x hx
        | add d a b =>
            refine ⟨rfl, ?_, rfl, hmem⟩
            dsimp only [setReg]
            rw [hregs]
        | sub d a b =>
            refine ⟨rfl, ?_, rfl, hmem⟩
            dsimp only [setReg]
            rw [hregs]
        | mul d a b =>
            refine ⟨rfl, ?_, rfl, hmem⟩
            dsimp only [setReg]
            rw [hregs]
        | div d a b =>
            refine ⟨rfl, ?_, rfl, hmem⟩
            dsimp only [setReg]
            rw [hregs]
        | mod d a b =>
            refine ⟨rfl, ?_, rfl, hmem⟩
            dsimp only [setReg]
            rw [hregs]
        | bitAnd d a b =>
            refine ⟨rfl, ?_, rfl, hmem⟩
            dsimp only [setReg]
            rw [hregs]
        | bitOr d a b =>
            refine ⟨rfl, ?_, rfl, hmem⟩
            dsimp only [setReg]
            rw [hregs]
        | bitXor d a b =>
            refine ⟨rfl, ?_, rfl, hmem⟩
            dsimp only [setReg]
            rw [hregs]
        | shl d a b =>
            refine ⟨rfl, ?_, rfl, hmem⟩
            dsimp only [setReg]
            rw [hregs]
        | shr d a b =>
            refine ⟨rfl, ?_, rfl, hmem⟩
            dsimp only [setReg]
            rw [hregs]
        | jz r t =>
            refine ⟨?_, hregs, rfl, hmem⟩
            dsimp only
            rw [hregs]
        | jlt a b t =>
            refine ⟨?_, hregs, rfl, hmem⟩
            dsimp only
            rw [hregs]
        | jmp t =>
            exact ⟨rfl, hregs, rfl, hmem⟩
  · simp only [↓reduceIte]
    exact ⟨hpc, hregs, hhalt, hmem⟩

lemma iterate_agreeExcept (w : ℕ) (prog : List Instr) {bad : ℕ} {s1 s2 : State}
    (hinit : AgreeExcept bad s1 s2) :
    ∀ t : ℕ, (∀ s < t, readAddr prog ((step w prog)^[s] s1) ≠ bad) →
      AgreeExcept bad ((step w prog)^[t] s1) ((step w prog)^[t] s2)
  | 0, _ => hinit
  | t + 1, hread => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      apply step_agreeExcept w prog
      · exact iterate_agreeExcept w prog hinit t (fun s hs => hread s (Nat.lt_succ_of_lt hs))
      · exact hread t (Nat.lt_succ_self t)

lemma initState_agreeExcept (w n : ℕ) (arr : Fin n → ℤ) (idx : Fin n) (val : ℤ) :
    AgreeExcept (idx.val + 1) (initState w n arr)
      (initState w n (Function.update arr idx val)) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro a ha
  simp only [initState]
  split_ifs with h0 hlt
  · rfl
  · have hne : (⟨a - 1, hlt⟩ : Fin n) ≠ idx := by
      intro heq
      have hval : a - 1 = idx.val := congrArg Fin.val heq
      omega
    rw [Function.update_of_ne hne]
  · rfl

lemma exists_unread_index {n t : ℕ} (ht : t < n) (f : ℕ → ℕ) :
    ∃ idx : Fin n, ∀ s < t, f s ≠ idx.val + 1 := by
  let S : Finset ℕ := (Finset.range t).image f
  let U : Finset ℕ := Finset.univ.image (fun i : Fin n => i.val + 1)
  have hS : S.card ≤ t := by
    calc
      S.card ≤ (Finset.range t).card := Finset.card_image_le
      _ = t := Finset.card_range t
  have hinj : Function.Injective (fun i : Fin n => i.val + 1) := by
    intro i j hij
    dsimp at hij
    ext
    omega
  have hU : U.card = n := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hnot_sub : ¬ U ⊆ S := by
    intro hsub
    have hle : U.card ≤ S.card := Finset.card_le_card hsub
    omega
  obtain ⟨x, hxU, hxS⟩ := Finset.not_subset.mp hnot_sub
  obtain ⟨idx, -, rfl⟩ := Finset.mem_image.mp hxU
  refine ⟨idx, ?_⟩
  intro s hs heq
  apply hxS
  exact Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr hs, heq⟩

lemma word_bounds {cWord n : ℕ} (hc : 2 ≤ cWord) (hn : 3 ≤ n) :
    5 < (2 ^ (cWord * (Nat.log2 n + 2) - 2) : ℤ) ∧
    (n : ℤ) < (2 ^ (cWord * (Nat.log2 n + 2) - 2) : ℤ) := by
  have hlog_ge1 : 1 ≤ Nat.log2 n := by
    by_contra hlt
    have hlt' : Nat.log 2 n < 1 := by
      rw [← Nat.log2_eq_log_two]
      omega
    have hn2 : n < 2 ^ 1 := Nat.lt_pow_of_log_lt (by decide) hlt'
    omega
  have hn_lt : n < 2 ^ (Nat.log2 n + 1) := by
    rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_of_log_lt (by decide) (Nat.lt_succ_self _)
  have hw_ge : 2 * (Nat.log2 n + 2) ≤ cWord * (Nat.log2 n + 2) :=
    Nat.mul_le_mul_right _ hc
  have hexp4 : 4 ≤ cWord * (Nat.log2 n + 2) - 2 := by omega
  have hexpL : Nat.log2 n + 1 ≤ cWord * (Nat.log2 n + 2) - 2 := by omega
  have h16 : 2 ^ 4 ≤ 2 ^ (cWord * (Nat.log2 n + 2) - 2) :=
    Nat.pow_le_pow_right (by decide) hexp4
  have hpowL : 2 ^ (Nat.log2 n + 1) ≤ 2 ^ (cWord * (Nat.log2 n + 2) - 2) :=
    Nat.pow_le_pow_right (by decide) hexpL
  constructor
  · have h5 : 5 < 2 ^ (cWord * (Nat.log2 n + 2) - 2) :=
      lt_of_lt_of_le (by decide : 5 < 2 ^ 4) h16
    exact_mod_cast h5
  · have hn' : n < 2 ^ (cWord * (Nat.log2 n + 2) - 2) := lt_of_lt_of_le hn_lt hpowL
    exact_mod_cast hn'

lemma exists_two_other {n : ℕ} (hn : 3 ≤ n) (idx : Fin n) :
    ∃ i j : Fin n, i ≠ j ∧ j ≠ idx ∧ i ≠ idx ∧ i.val ≤ 2 ∧ j.val ≤ 2 := by
  let a0 : Fin n := ⟨0, by omega⟩
  let a1 : Fin n := ⟨1, by omega⟩
  let a2 : Fin n := ⟨2, by omega⟩
  by_cases h0 : idx = a0
  · refine ⟨a1, a2, ?_, ?_, ?_, by simp [a1], by simp [a2]⟩ <;>
      · intro h; apply_fun Fin.val at h; subst h0; simp [a0, a1, a2] at h
  · by_cases h1 : idx = a1
    · refine ⟨a0, a2, ?_, ?_, ?_, by simp [a0], by simp [a2]⟩ <;>
        · intro h; apply_fun Fin.val at h; subst h1; simp [a0, a1, a2] at h
    · refine ⟨a0, a1, ?_, Ne.symm h1, Ne.symm h0, by simp [a0], by simp [a1]⟩
      intro h; apply_fun Fin.val at h; simp [a0, a1] at h

end StepProof

theorem OMA.solution : OMA.R_wpc_3sum_conjecture_R2.H1 := by
  intro prog cWord n hc hn w hall
  obtain ⟨h5_bound, hn_bound⟩ := StepProof.word_bounds hc hn
  let arr0 : Fin n → ℤ := fun k => (k.val : ℤ) + 1
  have harr0_inj : Function.Injective arr0 := by
    intro a b hab
    ext
    dsimp [arr0] at hab
    omega
  have harr0_bound : ∀ k : Fin n, |arr0 k| < (2 ^ (w - 2) : ℤ) := by
    intro k
    have hk_pos : 0 < arr0 k := by dsimp [arr0]; omega
    have hk_le : arr0 k ≤ (n : ℤ) := by
      have : k.val < n := k.isLt
      dsimp [arr0]
      omega
    rw [abs_of_pos hk_pos]
    exact lt_of_le_of_lt hk_le hn_bound
  have harr0_no3sum : ¬ OMA.S_wpc_3sum_conjecture.HasThreeSum n arr0 := by
    rintro ⟨i, j, k, -, -, -, hsum⟩
    dsimp [arr0] at hsum
    omega
  obtain ⟨t0, ht0_lt, hfinal0_halt, hfinal0_iff⟩ := hall arr0 harr0_inj harr0_bound
  have hfinal0_reg0 :
      ((OMA.S_wpc_3sum_conjecture.step w prog)^[t0]
        (OMA.S_wpc_3sum_conjecture.initState w n arr0)).regs 0 = 0 := by
    by_contra hne
    exact harr0_no3sum (hfinal0_iff.mp hne)
  obtain ⟨idx, hunread⟩ := StepProof.exists_unread_index ht0_lt (fun s =>
    StepProof.readAddr prog ((OMA.S_wpc_3sum_conjecture.step w prog)^[s]
      (OMA.S_wpc_3sum_conjecture.initState w n arr0)))
  obtain ⟨i, j, hij, hjidx, hiidx, hi_le, hj_le⟩ := StepProof.exists_two_other hn idx
  let newVal : ℤ := -(arr0 i + arr0 j)
  let arr1 : Fin n → ℤ := Function.update arr0 idx newVal
  have hij_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have hnewVal_neg : newVal < 0 := by
    dsimp [newVal, arr0]
    omega
  have hnewVal_abs : |newVal| ≤ 5 := by
    rw [abs_of_neg hnewVal_neg]
    dsimp [newVal, arr0]
    omega
  have harr1_inj : Function.Injective arr1 := by
    intro a b hab
    by_cases ha : a = idx
    · by_cases hb : b = idx
      · rw [ha, hb]
      · exfalso
        have ha_val : arr1 a = newVal := by subst ha; simp [arr1]
        have hb_pos : 0 < arr1 b := by
          simp only [arr1, Function.update_of_ne hb, arr0]
          omega
        linarith
    · by_cases hb : b = idx
      · exfalso
        have hb_val : arr1 b = newVal := by subst hb; simp [arr1]
        have ha_pos : 0 < arr1 a := by
          simp only [arr1, Function.update_of_ne ha, arr0]
          omega
        linarith
      · simp only [arr1, Function.update_of_ne ha, Function.update_of_ne hb] at hab
        exact harr0_inj hab
  have harr1_bound : ∀ k : Fin n, |arr1 k| < (2 ^ (w - 2) : ℤ) := by
    intro k
    by_cases hk : k = idx
    · subst hk
      simp only [arr1, Function.update_self]
      exact lt_of_le_of_lt hnewVal_abs h5_bound
    · simp only [arr1, Function.update_of_ne hk]
      exact harr0_bound k
  have harr1_3sum : OMA.S_wpc_3sum_conjecture.HasThreeSum n arr1 := by
    refine ⟨i, j, idx, hij, hjidx, hiidx, ?_⟩
    simp only [arr1, Function.update_of_ne hiidx, Function.update_of_ne hjidx,
      Function.update_self, newVal]
    ring
  obtain ⟨t1, -, hfinal1_halt, hfinal1_iff⟩ := hall arr1 harr1_inj harr1_bound
  have hagree_t0 : StepProof.AgreeExcept (idx.val + 1)
      ((OMA.S_wpc_3sum_conjecture.step w prog)^[t0]
        (OMA.S_wpc_3sum_conjecture.initState w n arr0))
      ((OMA.S_wpc_3sum_conjecture.step w prog)^[t0]
        (OMA.S_wpc_3sum_conjecture.initState w n arr1)) :=
    StepProof.iterate_agreeExcept w prog
      (StepProof.initState_agreeExcept w n arr0 idx newVal) t0 hunread
  obtain ⟨-, hregs_eq, hhalt_eq, -⟩ := hagree_t0
  have h1_halt_t0 :
      ((OMA.S_wpc_3sum_conjecture.step w prog)^[t0]
        (OMA.S_wpc_3sum_conjecture.initState w n arr1)).halted = true := by
    rw [← hhalt_eq]
    exact hfinal0_halt
  have hst1_eq :
      (OMA.S_wpc_3sum_conjecture.step w prog)^[t0]
        (OMA.S_wpc_3sum_conjecture.initState w n arr1) =
      (OMA.S_wpc_3sum_conjecture.step w prog)^[t1]
        (OMA.S_wpc_3sum_conjecture.initState w n arr1) :=
    StepProof.iterate_eq_of_halted w prog _ h1_halt_t0 hfinal1_halt
  have hfinal1_reg0 :
      ((OMA.S_wpc_3sum_conjecture.step w prog)^[t1]
        (OMA.S_wpc_3sum_conjecture.initState w n arr1)).regs 0 = 0 := by
    rw [← hst1_eq, ← hregs_eq]
    exact hfinal0_reg0
  exact (hfinal1_iff.mpr harr1_3sum) hfinal1_reg0
