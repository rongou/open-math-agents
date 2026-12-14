import OMAStatements.S_oeis_a358339

namespace OMA.R_oeis_a358339_R1

open OMA.S_oeis_a358339

set_option maxHeartbeats 0 in
lemma exists_pos_nat_of_int_lt {a b : ℤ} (h : a < b) :
    ∃ k : ℕ, 1 ≤ k ∧ (k : ℤ) = b - a ∧ b = a + (k : ℤ) := by
  refine ⟨(b - a).toNat, ?_, ?_, ?_⟩
  · have hnn : 0 ≤ b - a := le_of_lt (sub_pos.mpr h)
    have hk : ((b - a).toNat : ℤ) = b - a := Int.toNat_of_nonneg hnn
    have : (1 : ℤ) ≤ (b - a).toNat := by
      rw [hk]; omega
    exact_mod_cast this
  · exact Int.toNat_of_nonneg (le_of_lt (sub_pos.mpr h))
  · have hnn : 0 ≤ b - a := le_of_lt (sub_pos.mpr h)
    have hk : ((b - a).toNat : ℤ) = b - a := Int.toNat_of_nonneg hnn
    omega


set_option maxHeartbeats 0 in
lemma slide_east (blk : ℤ × ℤ → Prop) {q : ℤ × ℤ} {k : ℕ} (hk : 1 ≤ k)
    (hclear : ∀ j : ℕ, 1 ≤ j → j < k → ¬ blk (q.1 + ↑j, q.2)) :
    Slide blk q (q.1 + ↑k, q.2) := by
  refine ⟨(1, 0), ?_, k, hk, ?_, ?_⟩
  · simp [dirs]
  · simp
  · intro j hj1 hjk
    simpa using hclear j hj1 hjk


set_option maxHeartbeats 0 in
lemma slide_west (blk : ℤ × ℤ → Prop) {q : ℤ × ℤ} {k : ℕ} (hk : 1 ≤ k)
    (hclear : ∀ j : ℕ, 1 ≤ j → j < k → ¬ blk (q.1 + -↑j, q.2)) :
    Slide blk q (q.1 + -↑k, q.2) := by
  refine ⟨(-1, 0), ?_, k, hk, ?_, ?_⟩
  · simp [dirs]
  · simp [mul_neg, mul_one, mul_zero, add_zero]
  · intro j hj1 hjk
    simpa [mul_neg, mul_one, mul_zero, add_zero] using hclear j hj1 hjk


set_option maxHeartbeats 0 in
lemma slide_north (blk : ℤ × ℤ → Prop) {q : ℤ × ℤ} {k : ℕ} (hk : 1 ≤ k)
    (hclear : ∀ j : ℕ, 1 ≤ j → j < k → ¬ blk (q.1, q.2 + ↑j)) :
    Slide blk q (q.1, q.2 + ↑k) := by
  refine ⟨(0, 1), ?_, k, hk, ?_, ?_⟩
  · simp [dirs]
  · simp
  · intro j hj1 hjk
    simpa using hclear j hj1 hjk


set_option maxHeartbeats 0 in
lemma slide_south (blk : ℤ × ℤ → Prop) {q : ℤ × ℤ} {k : ℕ} (hk : 1 ≤ k)
    (hclear : ∀ j : ℕ, 1 ≤ j → j < k → ¬ blk (q.1, q.2 + -↑j)) :
    Slide blk q (q.1, q.2 + -↑k) := by
  refine ⟨(0, -1), ?_, k, hk, ?_, ?_⟩
  · simp [dirs]
  · simp [mul_neg, mul_one, mul_zero, add_zero]
  · intro j hj1 hjk
    simpa [mul_neg, mul_one, mul_zero, add_zero] using hclear j hj1 hjk


set_option maxHeartbeats 0 in
lemma not_attacked_skew {wk q b : ℤ × ℤ} (hx : q.1 ≠ b.1) (hy : q.2 ≠ b.2) :
    ¬ Attacked wk q b := by
  intro h
  rcases h with ⟨d, hd, k, hk, hs, -⟩
  have hd' : d = (1, 0) ∨ d = (-1, 0) ∨ d = (0, 1) ∨ d = (0, -1) := by
    simpa [dirs] using hd
  rcases hd' with rfl | rfl | rfl | rfl
  all_goals
    cases b
    cases q
    simp only [Prod.mk.injEq, mul_one, mul_zero, add_zero] at hs hx hy
    omega


set_option maxHeartbeats 0 in
lemma attacked_row_right {wk q b : ℤ × ℤ} (hrow : q.2 = b.2) (hlt : q.1 < b.1)
    (hclear : ∀ z : ℤ, q.1 < z → z < b.1 → wk ≠ (z, q.2)) :
    Attacked wk q b := by
  obtain ⟨k, hk, hkz, hb⟩ := exists_pos_nat_of_int_lt hlt
  have hb' : b = (q.1 + ↑k, q.2) := by
    cases b; cases q
    simp only [Prod.mk.injEq] at hb hrow ⊢
    omega
  rw [hb']
  apply slide_east (fun s => s = wk) hk
  intro j hj1 hjk
  intro h
  apply hclear (q.1 + ↑j)
  · have : (0 : ℤ) < j := by exact_mod_cast (Nat.succ_le_iff.mp hj1)
    omega
  · have : (j : ℤ) < k := by exact_mod_cast hjk
    omega
  · simpa [eq_comm] using h


set_option maxHeartbeats 0 in
lemma attacked_row_left {wk q b : ℤ × ℤ} (hrow : q.2 = b.2) (hlt : b.1 < q.1)
    (hclear : ∀ z : ℤ, b.1 < z → z < q.1 → wk ≠ (z, q.2)) :
    Attacked wk q b := by
  obtain ⟨k, hk, hkz, hq⟩ := exists_pos_nat_of_int_lt hlt
  have hb' : b = (q.1 + -↑k, q.2) := by
    have hb1 : b.1 = q.1 - ↑k := by omega
    have hr : q.1 - ↑k = q.1 + -↑k := by ring
    cases b; cases q
    simp only [Prod.mk.injEq] at hrow hb1 ⊢
    omega
  rw [hb']
  apply slide_west (fun s => s = wk) hk
  intro j hj1 hjk
  intro h
  have hrj : q.1 + -↑j = q.1 - ↑j := by ring
  apply hclear (q.1 - ↑j)
  · have hj : (j : ℤ) < k := by exact_mod_cast hjk
    omega
  · have hj : (0 : ℤ) < j := by exact_mod_cast (Nat.succ_le_iff.mp hj1)
    omega
  · rw [hrj] at h
    simpa [eq_comm] using h


set_option maxHeartbeats 0 in
lemma attacked_col_up {wk q b : ℤ × ℤ} (hcol : q.1 = b.1) (hlt : q.2 < b.2)
    (hclear : ∀ z : ℤ, q.2 < z → z < b.2 → wk ≠ (q.1, z)) :
    Attacked wk q b := by
  obtain ⟨k, hk, hkz, hb⟩ := exists_pos_nat_of_int_lt hlt
  have hb' : b = (q.1, q.2 + ↑k) := by
    cases b; cases q
    simp only [Prod.mk.injEq] at hb hcol ⊢
    omega
  rw [hb']
  apply slide_north (fun s => s = wk) hk
  intro j hj1 hjk
  intro h
  apply hclear (q.2 + ↑j)
  · have : (0 : ℤ) < j := by exact_mod_cast (Nat.succ_le_iff.mp hj1)
    omega
  · have : (j : ℤ) < k := by exact_mod_cast hjk
    omega
  · simpa [eq_comm] using h


set_option maxHeartbeats 0 in
lemma attacked_col_down {wk q b : ℤ × ℤ} (hcol : q.1 = b.1) (hlt : b.2 < q.2)
    (hclear : ∀ z : ℤ, b.2 < z → z < q.2 → wk ≠ (q.1, z)) :
    Attacked wk q b := by
  obtain ⟨k, hk, hkz, hq⟩ := exists_pos_nat_of_int_lt hlt
  have hb' : b = (q.1, q.2 + -↑k) := by
    have hb2 : b.2 = q.2 - ↑k := by omega
    have hr : q.2 - ↑k = q.2 + -↑k := by ring
    cases b; cases q
    simp only [Prod.mk.injEq] at hcol hb2 ⊢
    omega
  rw [hb']
  apply slide_south (fun s => s = wk) hk
  intro j hj1 hjk
  intro h
  have hrj : q.2 + -↑j = q.2 - ↑j := by ring
  apply hclear (q.2 - ↑j)
  · have hj : (j : ℤ) < k := by exact_mod_cast hjk
    omega
  · have hj : (0 : ℤ) < j := by exact_mod_cast (Nat.succ_le_iff.mp hj1)
    omega
  · rw [hrj] at h
    simpa [eq_comm] using h


set_option maxHeartbeats 0 in
lemma attacked_iff {wk q b : ℤ × ℤ} :
    Attacked wk q b ↔
      (q.2 = b.2 ∧ q.1 < b.1 ∧ ∀ z : ℤ, q.1 < z → z < b.1 → wk ≠ (z, q.2)) ∨
      (q.2 = b.2 ∧ b.1 < q.1 ∧ ∀ z : ℤ, b.1 < z → z < q.1 → wk ≠ (z, q.2)) ∨
      (q.1 = b.1 ∧ q.2 < b.2 ∧ ∀ z : ℤ, q.2 < z → z < b.2 → wk ≠ (q.1, z)) ∨
      (q.1 = b.1 ∧ b.2 < q.2 ∧ ∀ z : ℤ, b.2 < z → z < q.2 → wk ≠ (q.1, z)) := by
  constructor
  · intro h
    rcases h with ⟨d, hd, k, hk, hs, hclear⟩
    have hd' : d = (1, 0) ∨ d = (-1, 0) ∨ d = (0, 1) ∨ d = (0, -1) := by
      simpa [dirs] using hd
    rcases hd' with rfl | rfl | rfl | rfl
    · left
      have hb1 : b.1 = q.1 + ↑k := by simpa [mul_one, add_zero, mul_zero] using congrArg Prod.fst hs
      have hb2 : b.2 = q.2 := by simpa [mul_one, add_zero, mul_zero] using congrArg Prod.snd hs
      refine ⟨hb2.symm, ?_, ?_⟩
      · have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast hk
        omega
      · intro z hz1 hz2
        obtain ⟨j, hj1, hjz, hz⟩ := exists_pos_nat_of_int_lt hz1
        have hjk : j < k := by
          have : (j : ℤ) < k := by omega
          exact_mod_cast this
        have hne := hclear j hj1 hjk
        intro hwk
        apply hne
        simp [hz, mul_one, add_zero, mul_zero, hwk]
    · right; left
      have hb1 : b.1 = q.1 + ↑k * (-1) := by simpa [mul_zero, add_zero] using congrArg Prod.fst hs
      have hb2 : b.2 = q.2 := by simpa [mul_zero, add_zero] using congrArg Prod.snd hs
      refine ⟨hb2.symm, ?_, ?_⟩
      · have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast hk
        have : b.1 = q.1 - ↑k := by omega
        omega
      · intro z hz1 hz2
        have hzq : q.1 - z > 0 := by omega
        obtain ⟨j, hj1, hjz, hz⟩ := exists_pos_nat_of_int_lt (show z < q.1 by omega)
        have hjk : j < k := by
          have : (j : ℤ) < k := by
            have hb1' : b.1 = q.1 - ↑k := by omega
            omega
          exact_mod_cast this
        have hne := hclear j hj1 hjk
        intro hwk
        apply hne
        have hpt1 : q.1 + -↑j = z := by
          have h1 : q.1 + ↑j * (-1) = q.1 - ↑j := by ring
          have h2 : q.1 + -↑j = q.1 - ↑j := by ring
          omega
        have hpt2 : q.2 + ↑j * (0 : ℤ) = q.2 := by simp
        simp [hpt1, hpt2, hwk]
    · right; right; left
      have hb1 : b.1 = q.1 := by simpa [mul_zero, add_zero] using congrArg Prod.fst hs
      have hb2 : b.2 = q.2 + ↑k := by simpa [mul_one, mul_zero, add_zero] using congrArg Prod.snd hs
      refine ⟨hb1.symm, ?_, ?_⟩
      · have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast hk
        omega
      · intro z hz1 hz2
        obtain ⟨j, hj1, hjz, hz⟩ := exists_pos_nat_of_int_lt hz1
        have hjk : j < k := by
          have : (j : ℤ) < k := by omega
          exact_mod_cast this
        have hne := hclear j hj1 hjk
        intro hwk
        apply hne
        simp [hz, mul_one, mul_zero, add_zero, hwk]
    · right; right; right
      have hb1 : b.1 = q.1 := by simpa [mul_zero, add_zero] using congrArg Prod.fst hs
      have hb2 : b.2 = q.2 + ↑k * (-1) := by simpa [mul_zero, add_zero] using congrArg Prod.snd hs
      refine ⟨hb1.symm, ?_, ?_⟩
      · have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast hk
        have : b.2 = q.2 - ↑k := by omega
        omega
      · intro z hz1 hz2
        obtain ⟨j, hj1, hjz, hz⟩ := exists_pos_nat_of_int_lt (show z < q.2 by omega)
        have hjk : j < k := by
          have : (j : ℤ) < k := by
            have hb2' : b.2 = q.2 - ↑k := by omega
            omega
          exact_mod_cast this
        have hne := hclear j hj1 hjk
        intro hwk
        apply hne
        have hpt1 : q.1 + ↑j * (0 : ℤ) = q.1 := by simp
        have hpt2 : q.2 + -↑j = z := by
          have h1 : q.2 + ↑j * (-1) = q.2 - ↑j := by ring
          have h2 : q.2 + -↑j = q.2 - ↑j := by ring
          omega
        simp [hpt1, hpt2, hwk]
  · intro h
    rcases h with h | h | h | h
    · exact attacked_row_right h.1 h.2.1 h.2.2
    · exact attacked_row_left h.1 h.2.1 h.2.2
    · exact attacked_col_up h.1 h.2.1 h.2.2
    · exact attacked_col_down h.1 h.2.1 h.2.2


set_option maxHeartbeats 0 in
lemma kadj_up (x y : ℤ) : KAdj (x, y) (x, y + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    simp only [Prod.mk.injEq] at h
    omega
  · simp [abs_zero, abs_one]
  · simp [abs_zero, abs_one]


set_option maxHeartbeats 0 in
lemma kadj_down (x y : ℤ) : KAdj (x, y) (x, y - 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    simp only [Prod.mk.injEq] at h
    omega
  · simp
  · simp [abs_sub_comm, abs_one]


set_option maxHeartbeats 0 in
lemma onBoard_up {n : ℕ} {x y : ℤ} (h : OnBoard n (x, y)) (hy : y < (n : ℤ) - 1) :
    OnBoard n (x, y + 1) := by
  simp only [OnBoard] at h ⊢
  omega


set_option maxHeartbeats 0 in
lemma onBoard_down {n : ℕ} {x y : ℤ} (h : OnBoard n (x, y)) (hy : 0 < y) :
    OnBoard n (x, y - 1) := by
  simp only [OnBoard] at h ⊢
  omega


set_option maxHeartbeats 0 in
lemma hasDTM_zero_iff (n : ℕ) (p : Pos) :
    HasDTM n 0 p ↔ Legal n p ∧ MateIn n 0 p := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1⟩
  · rintro ⟨hL, hM⟩
    refine ⟨hL, hM, ?_⟩
    intro j hj
    exact Nat.zero_le j


set_option maxHeartbeats 0 in
lemma mateIn_zero_iff (n : ℕ) (p : Pos) :
    MateIn n 0 p ↔
      ¬ p.wtm ∧ Attacked p.wk p.wr p.bk ∧ ¬ ∃ b, BMove n p.wk p.wr p.bk b := by
  simp [MateIn]


set_option maxHeartbeats 0 in
lemma legal_btm {n : ℕ} {wk wr bk : ℤ × ℤ}
    (hwk : OnBoard n wk) (hwr : OnBoard n wr) (hbk : OnBoard n bk)
    (h1 : wk ≠ wr) (h2 : wr ≠ bk) (h3 : wk ≠ bk) (h4 : ¬ KAdj wk bk) :
    Legal n ⟨wk, wr, bk, false⟩ := by
  simp [Legal, hwk, hwr, hbk, h1, h2, h3, h4]


set_option maxHeartbeats 0 in
lemma d4_translate_x (n : ℕ) (i : Fin 8) (x y t : ℤ) :
    d4Apply n i (x + t, y) =
      match i.val with
      | 0 => ((d4Apply n i (x, y)).1 + t, (d4Apply n i (x, y)).2)
      | 1 => ((d4Apply n i (x, y)).1 - t, (d4Apply n i (x, y)).2)
      | 2 => ((d4Apply n i (x, y)).1 + t, (d4Apply n i (x, y)).2)
      | 3 => ((d4Apply n i (x, y)).1 - t, (d4Apply n i (x, y)).2)
      | 4 => ((d4Apply n i (x, y)).1, (d4Apply n i (x, y)).2 + t)
      | 5 => ((d4Apply n i (x, y)).1, (d4Apply n i (x, y)).2 + t)
      | 6 => ((d4Apply n i (x, y)).1, (d4Apply n i (x, y)).2 - t)
      | 7 => ((d4Apply n i (x, y)).1, (d4Apply n i (x, y)).2 - t)
      | _ => d4Apply n i (x, y) := by
  fin_cases i <;> simp [d4Apply] <;> ring


set_option maxHeartbeats 0 in
lemma d4_inv_apply (n : ℕ) (i : Fin 8) (s : ℤ × ℤ) :
    d4Apply n (match i.val with
      | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 6 | 6 => 5 | _ => 7) (d4Apply n i s) = s := by
  fin_cases i <;> cases s using Prod.casesOn with | mk x y => simp [d4Apply]


set_option maxHeartbeats 0 in
lemma d4_inj (n : ℕ) (i : Fin 8) : Function.Injective (d4Apply n i) := by
  intro a b h
  have := congrArg (d4Apply n (match i.val with
      | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 6 | 6 => 5 | _ => 7)) h
  simpa [d4_inv_apply] using this


set_option maxHeartbeats 0 in
lemma bmove_of_flight {n : ℕ} {wk wr bk b : ℤ × ℤ}
    (hon : OnBoard n b) (hk : KAdj bk b) (hne : b ≠ wk) (hnk : ¬ KAdj b wk)
    (hatt : ¬ Attacked wk wr b) :
    BMove n wk wr bk b := by
  exact ⟨hon, hk, hne, hnk, Or.inr hatt⟩


set_option maxHeartbeats 0 in
lemma kadj_iff (a b : ℤ × ℤ) :
    KAdj a b ↔ a ≠ b ∧ |a.1 - b.1| ≤ 1 ∧ |a.2 - b.2| ≤ 1 := Iff.rfl


set_option maxHeartbeats 0 in
lemma onBoard_cast (n : ℕ) (s : ℤ × ℤ) :
    OnBoard n s ↔ 0 ≤ s.1 ∧ s.1 < (n : ℤ) ∧ 0 ≤ s.2 ∧ s.2 < (n : ℤ) := by
  simp [OnBoard]

set_option maxHeartbeats 0 in
/-- A straight edge mate: black king and rook on rank 0, white king two squares inward. -/
lemma straight_bottom_hasDTM (n : ℕ) (hn : 3 ≤ n) (bx rx : ℤ)
    (hbx0 : 0 ≤ bx) (hbxn : bx < (n : ℤ)) (hrx0 : 0 ≤ rx) (hrxn : rx < (n : ℤ))
    (hfar : 2 ≤ |rx - bx|) :
    HasDTM n 0 ⟨(bx, 2), (rx, 0), (bx, 0), false⟩ := by
  rw [hasDTM_zero_iff, mateIn_zero_iff]
  refine ⟨?legal, ?wtm, ?att, ?nomove⟩
  · refine legal_btm ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp [OnBoard]; omega
    · simp [OnBoard]; omega
    · simp [OnBoard]; omega
    · intro h; simp only [Prod.mk.injEq] at h; omega
    · intro h; simp only [Prod.mk.injEq] at h
      have : |rx - bx| = 0 := by simp [h.1, abs_zero]
      omega
    · intro h; simp only [Prod.mk.injEq] at h; omega
    · intro h
      rw [kadj_iff] at h
      have : |(2 : ℤ) - 0| ≤ 1 := h.2.2
      simp at this
  · simp
  · have hneRx : rx ≠ bx := by
      intro h
      simp [h, abs_zero] at hfar
    by_cases hlt : rx < bx
    · apply attacked_row_right (wk := (bx, 2)) (q := (rx, 0)) (b := (bx, 0))
      · rfl
      · exact hlt
      · intro z _ _ hwk
        simp only [Prod.mk.injEq] at hwk
        omega
    · have hgt : bx < rx := by omega
      apply attacked_row_left (wk := (bx, 2)) (q := (rx, 0)) (b := (bx, 0))
      · rfl
      · exact hgt
      · intro z _ _ hwk
        simp only [Prod.mk.injEq] at hwk
        omega
  · intro ⟨b, hb⟩
    simp only [BMove] at hb
    obtain ⟨hon, hk, hne, hnk, hor⟩ := hb
    rw [kadj_iff] at hk
    rw [onBoard_cast] at hon
    have hdy : |b.2 - 0| ≤ 1 := by simpa [abs_sub_comm] using hk.2.2
    have hy : b.2 = 0 ∨ b.2 = 1 := by
      rw [abs_le] at hdy
      omega
    have hdx : |b.1 - bx| ≤ 1 := by simpa [abs_sub_comm] using hk.2.1
    rcases hy with hy | hy
    · rw [abs_le] at hdx
      have hxne : b.1 ≠ bx := by
        intro h
        apply hk.1
        exact Prod.ext h.symm hy.symm
      have hx : b.1 = bx - 1 ∨ b.1 = bx + 1 := by omega
      have hneR : b ≠ (rx, 0) := by
        intro h
        have h1 : b.1 = rx := by simpa using congrArg Prod.fst h
        have h2 : b.2 = 0 := by simpa using congrArg Prod.snd h
        rcases hx with hx | hx
        · have : |rx - bx| = 1 := by
            have : rx - bx = -1 := by omega
            simp [this, abs_neg, abs_one]
          omega
        · have : |rx - bx| = 1 := by
            have : rx - bx = 1 := by omega
            simp [this, abs_one]
          omega
      have hrank : Attacked (bx, 2) (rx, 0) b := by
        by_cases hlt : rx < b.1
        · apply attacked_row_right (wk := (bx, 2)) (q := (rx, 0)) (b := b)
          · exact hy.symm
          · exact hlt
          · intro z _ _ hwk
            simp only [Prod.mk.injEq] at hwk
            omega
        · have hbr : b.1 ≠ rx := by
            intro h
            exact hneR (Prod.ext h hy)
          have hgt : b.1 < rx := by omega
          apply attacked_row_left (wk := (bx, 2)) (q := (rx, 0)) (b := b)
          · exact hy.symm
          · exact hgt
          · intro z _ _ hwk
            simp only [Prod.mk.injEq] at hwk
            omega
      rcases hor with hor | hor
      · exact hneR hor
      · exact hor hrank
    · apply hnk
      rw [kadj_iff]
      refine ⟨?_, ?_, ?_⟩
      · intro h
        have : b.2 = 2 := by simpa using congrArg Prod.snd h
        omega
      · exact hdx
      · rw [hy]
        norm_num


set_option maxHeartbeats 0 in
lemma not_bmove_elim {n : ℕ} {wk wr bk b : ℤ × ℤ}
    (hnomove : ¬ ∃ t, BMove n wk wr bk t)
    (hon : OnBoard n b) (hk : KAdj bk b) (hatt : ¬ Attacked wk wr b) :
    b = wk ∨ KAdj b wk := by
  by_contra h
  push_neg at h
  apply hnomove
  exact ⟨b, bmove_of_flight hon hk h.1 h.2 hatt⟩


set_option maxHeartbeats 0 in
lemma attacked_aligned {wk q b : ℤ × ℤ} (h : Attacked wk q b) :
    q.1 = b.1 ∨ q.2 = b.2 := by
  rw [attacked_iff] at h
  rcases h with h | h | h | h
  · exact Or.inr h.1
  · exact Or.inr h.1
  · exact Or.inl h.1
  · exact Or.inl h.1


set_option maxHeartbeats 0 in
lemma y_pin {wy by_ : ℤ} (h1 : |wy - (by_ + 1)| ≤ 1) (h2 : |wy - (by_ - 1)| ≤ 1) :
    wy = by_ := by
  rw [abs_le] at h1 h2
  omega


set_option maxHeartbeats 0 in
lemma x_pin {wx bx : ℤ} (h1 : |(bx + 1) - wx| ≤ 1) (h2 : |(bx - 1) - wx| ≤ 1) :
    wx = bx := by
  rw [abs_le] at h1 h2
  omega

set_option maxHeartbeats 0 in
/-- Left-corner offset mate: black king in the corner, white king on `(1, 2)`. -/
lemma offset_left_hasDTM (n : ℕ) (hn : 3 ≤ n) (rx : ℤ)
    (hr0 : 2 ≤ rx) (hrn : rx < (n : ℤ)) :
    HasDTM n 0 ⟨(1, 2), (rx, 0), (0, 0), false⟩ := by
  rw [hasDTM_zero_iff, mateIn_zero_iff]
  refine ⟨?legal, ?wtm, ?att, ?nomove⟩
  · refine legal_btm ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp [OnBoard]; omega
    · simp [OnBoard]; omega
    · simp [OnBoard]; omega
    · intro h
      have : (1 : ℤ) = rx := by simpa using congrArg Prod.fst h
      have : (2 : ℤ) = 0 := by simpa using congrArg Prod.snd h
      omega
    · intro h
      have : rx = 0 := by simpa using congrArg Prod.fst h
      omega
    · intro h
      have : (0 : ℤ) = 1 := by simpa using congrArg Prod.fst h
      omega
    · intro h
      rw [kadj_iff] at h
      have : |(2 : ℤ) - 0| ≤ 1 := h.2.2
      simp at this
  · simp
  · apply attacked_row_left (wk := (1, 2)) (q := (rx, 0)) (b := (0, 0))
    · rfl
    · omega
    · intro z _ _ hwk
      simp only [Prod.mk.injEq] at hwk
      omega
  · intro ⟨b, hb⟩
    simp only [BMove] at hb
    obtain ⟨hon, hk, hne, hnk, hor⟩ := hb
    rw [kadj_iff] at hk
    rw [onBoard_cast] at hon
    have hdy : |b.2 - 0| ≤ 1 := by simpa [abs_sub_comm] using hk.2.2
    have hdx : |b.1 - 0| ≤ 1 := by simpa [abs_sub_comm] using hk.2.1
    have hy : b.2 = 0 ∨ b.2 = 1 := by
      rw [abs_le] at hdy
      omega
    have hx : b.1 = 0 ∨ b.1 = 1 := by
      rw [abs_le] at hdx
      omega
    rcases hy with hy | hy
    · rcases hx with hx | hx
      · apply hk.1
        exact Prod.ext hx.symm hy.symm
      · have hneR : b ≠ (rx, 0) := by
          intro h
          have : b.1 = rx := by simpa using congrArg Prod.fst h
          omega
        have hrank : Attacked (1, 2) (rx, 0) b := by
          apply attacked_row_left (wk := (1, 2)) (q := (rx, 0)) (b := b)
          · exact hy.symm
          · omega
          · intro z _ _ hwk
            simp only [Prod.mk.injEq] at hwk
            omega
        rcases hor with hor | hor
        · exact hneR hor
        · exact hor hrank
    · apply hnk
      rw [kadj_iff]
      refine ⟨?_, ?_, ?_⟩
      · intro h
        have : b.2 = 2 := by simpa using congrArg Prod.snd h
        omega
      · rw [abs_le] at hdx ⊢
        omega
      · rw [hy]
        norm_num


set_option maxHeartbeats 0 in
lemma no_interior_row {n : ℕ} {p : Pos} (h : HasDTM n 0 p)
    (hrow : p.wr.2 = p.bk.2) (hlo : 0 < p.bk.2) (hhi : p.bk.2 < (n : ℤ) - 1) :
    False := by
  obtain ⟨hL, hM⟩ := (hasDTM_zero_iff n p).1 h
  have hnk : ¬ KAdj p.wk p.bk := hL.2.2.2.2.2.2.1
  have hdistinct : p.wr ≠ p.bk := hL.2.2.2.2.1
  have hbkOn : OnBoard n p.bk := hL.2.2.1
  rw [onBoard_cast] at hbkOn
  obtain ⟨-, -, hNo⟩ := (mateIn_zero_iff n p).1 hM
  let bx := p.bk.1
  let by_ := p.bk.2
  let up : ℤ × ℤ := (bx, by_ + 1)
  let down : ℤ × ℤ := (bx, by_ - 1)
  have honUp : OnBoard n up := by
    simp only [OnBoard, up, bx, by_]
    omega
  have honDown : OnBoard n down := by
    simp only [OnBoard, down, bx, by_]
    omega
  have hattUp : ¬ Attacked p.wk p.wr up :=
    not_attacked_skew (q := p.wr) (b := up)
      (by
        intro h
        have hwr : p.wr.1 = p.bk.1 := by simpa [up, bx] using h
        have hxy : p.wr = p.bk := by
          apply Prod.ext hwr
          simpa [by_] using hrow
        exact hdistinct hxy)
      (by
        intro h
        have : p.wr.2 = by_ + 1 := by simpa [up, by_] using h
        omega)
  have hattDown : ¬ Attacked p.wk p.wr down :=
    not_attacked_skew (q := p.wr) (b := down)
      (by
        intro h
        have hwr : p.wr.1 = p.bk.1 := by simpa [down, bx] using h
        have hxy : p.wr = p.bk := Prod.ext hwr (by simpa [by_] using hrow)
        exact hdistinct hxy)
      (by
        intro h
        have : p.wr.2 = by_ - 1 := by simpa [down, by_] using h
        omega)
  have hkUp : KAdj p.bk up := by
    simpa [up, bx, by_, kadj_up] using kadj_up bx by_
  have hkDown : KAdj p.bk down := by
    have : KAdj (bx, by_) (bx, by_ - 1) := kadj_down bx by_
    simpa [down, bx, by_] using this
  have hUp := not_bmove_elim hNo honUp hkUp hattUp
  have hDown := not_bmove_elim hNo honDown hkDown hattDown
  have hnotUp : up ≠ p.wk := by
    intro h
    apply hnk
    have hwy : p.wk.2 = by_ + 1 := by simpa [up, by_] using congrArg Prod.snd h.symm
    have hwx : p.wk.1 = bx := by simpa [up, bx] using congrArg Prod.fst h.symm
    rw [kadj_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro heq
      have : p.wk.2 = p.bk.2 := by simpa using congrArg Prod.snd heq
      omega
    · have hbx : bx = p.bk.1 := rfl
      simp [hwx, hbx, abs_zero]
    · have hby : by_ = p.bk.2 := rfl
      rw [hwy, hby]
      norm_num
  have hnotDown : down ≠ p.wk := by
    intro h
    apply hnk
    have hwy : p.wk.2 = by_ - 1 := by simpa [down, by_] using congrArg Prod.snd h.symm
    have hwx : p.wk.1 = bx := by simpa [down, bx] using congrArg Prod.fst h.symm
    rw [kadj_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro heq
      have hwy2 : p.wk.2 = p.bk.2 := by simpa using congrArg Prod.snd heq
      have hby : p.bk.2 = by_ := rfl
      omega
    · have hbx : bx = p.bk.1 := rfl
      simp [hwx, hbx, abs_zero]
    · have hby : p.bk.2 = by_ := rfl
      have : p.wk.2 - p.bk.2 = -1 := by omega
      simp [this, abs_neg, abs_one]
  have hkadUp : KAdj up p.wk := by
    rcases hUp with hUp | hUp
    · exact (hnotUp hUp).elim
    · exact hUp
  have hkadDown : KAdj down p.wk := by
    rcases hDown with hDown | hDown
    · exact (hnotDown hDown).elim
    · exact hDown
  rw [kadj_iff] at hkadUp hkadDown
  have hsep : p.wk ≠ p.bk := hL.2.2.2.2.2.1
  have hwy : p.wk.2 = by_ :=
    y_pin (by simpa [up, by_, abs_sub_comm] using hkadUp.2.2)
      (by simpa [down, by_, abs_sub_comm] using hkadDown.2.2)
  by_cases heq : p.wk = p.bk
  · exact hsep heq
  · apply hnk
    rw [kadj_iff]
    refine ⟨heq, ?_, ?_⟩
    · have : |up.1 - p.wk.1| ≤ 1 := hkadUp.2.1
      have hbx : bx = p.bk.1 := rfl
      simpa [up, hbx, abs_sub_comm] using this
    · have hby : by_ = p.bk.2 := rfl
      simp [hwy, hby, abs_zero]


set_option maxHeartbeats 0 in
lemma no_interior_col {n : ℕ} {p : Pos} (h : HasDTM n 0 p)
    (hcol : p.wr.1 = p.bk.1) (hlo : 0 < p.bk.1) (hhi : p.bk.1 < (n : ℤ) - 1) :
    False := by
  obtain ⟨hL, hM⟩ := (hasDTM_zero_iff n p).1 h
  have hnk : ¬ KAdj p.wk p.bk := hL.2.2.2.2.2.2.1
  have hdistinct : p.wr ≠ p.bk := hL.2.2.2.2.1
  have hbkOn : OnBoard n p.bk := hL.2.2.1
  rw [onBoard_cast] at hbkOn
  obtain ⟨-, -, hNo⟩ := (mateIn_zero_iff n p).1 hM
  let bx := p.bk.1
  let by_ := p.bk.2
  let right : ℤ × ℤ := (bx + 1, by_)
  let left : ℤ × ℤ := (bx - 1, by_)
  have honR : OnBoard n right := by
    simp only [OnBoard, right, bx, by_]
    omega
  have honL : OnBoard n left := by
    simp only [OnBoard, left, bx, by_]
    omega
  have hattR : ¬ Attacked p.wk p.wr right :=
    not_attacked_skew (q := p.wr) (b := right)
      (by
        intro h
        have : p.wr.1 = bx + 1 := by simpa [right, bx] using h
        omega)
      (by
        intro h
        have hwr : p.wr.2 = p.bk.2 := by simpa [right, by_] using h
        exact hdistinct (Prod.ext (by simpa [bx] using hcol) hwr))
  have hattL : ¬ Attacked p.wk p.wr left :=
    not_attacked_skew (q := p.wr) (b := left)
      (by
        intro h
        have : p.wr.1 = bx - 1 := by simpa [left, bx] using h
        omega)
      (by
        intro h
        have hwr : p.wr.2 = p.bk.2 := by simpa [left, by_] using h
        exact hdistinct (Prod.ext (by simpa [bx] using hcol) hwr))
  have hkR : KAdj p.bk right := by
    rw [kadj_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have : bx = bx + 1 := by simpa [right, bx] using congrArg Prod.fst h
      omega
    · simp [right, bx, abs_one]
    · simp [right, by_, abs_zero]
  have hkL : KAdj p.bk left := by
    rw [kadj_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have : bx = bx - 1 := by simpa [left, bx] using congrArg Prod.fst h
      omega
    · simp [left, bx, abs_neg, abs_one]
    · simp [left, by_, abs_zero]
  have hR := not_bmove_elim hNo honR hkR hattR
  have hLft := not_bmove_elim hNo honL hkL hattL
  have hnotR : right ≠ p.wk := by
    intro h
    apply hnk
    have hwx : p.wk.1 = bx + 1 := by simpa [right, bx] using congrArg Prod.fst h.symm
    have hwy : p.wk.2 = by_ := by simpa [right, by_] using congrArg Prod.snd h.symm
    rw [kadj_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro heq
      have : p.wk.1 = p.bk.1 := by simpa using congrArg Prod.fst heq
      omega
    · have hbx : bx = p.bk.1 := rfl
      rw [hwx, hbx]
      norm_num
    · have hby : by_ = p.bk.2 := rfl
      simp [hwy, hby, abs_zero]
  have hnotL : left ≠ p.wk := by
    intro h
    apply hnk
    have hwx : p.wk.1 = bx - 1 := by simpa [left, bx] using congrArg Prod.fst h.symm
    have hwy : p.wk.2 = by_ := by simpa [left, by_] using congrArg Prod.snd h.symm
    rw [kadj_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro heq
      have : p.wk.1 = p.bk.1 := by simpa using congrArg Prod.fst heq
      omega
    · have hbx : bx = p.bk.1 := rfl
      have : p.wk.1 - p.bk.1 = -1 := by omega
      simp [this, abs_neg, abs_one]
    · have hby : by_ = p.bk.2 := rfl
      simp [hwy, hby, abs_zero]
  have hkadR : KAdj right p.wk := by
    rcases hR with hR | hR
    · exact (hnotR hR).elim
    · exact hR
  have hkadL : KAdj left p.wk := by
    rcases hLft with hLft | hLft
    · exact (hnotL hLft).elim
    · exact hLft
  rw [kadj_iff] at hkadR hkadL
  have hsep : p.wk ≠ p.bk := hL.2.2.2.2.2.1
  have hwx : p.wk.1 = bx :=
    x_pin (by simpa [right, bx, abs_sub_comm] using hkadR.2.1)
      (by simpa [left, bx, abs_sub_comm] using hkadL.2.1)
  by_cases heq : p.wk = p.bk
  · exact hsep heq
  · apply hnk
    rw [kadj_iff]
    refine ⟨heq, ?_, ?_⟩
    · have hbx : bx = p.bk.1 := rfl
      simp [hwx, hbx, abs_zero]
    · have : |left.2 - p.wk.2| ≤ 1 := hkadL.2.2
      have hby : by_ = p.bk.2 := rfl
      simpa [left, hby, abs_sub_comm] using this


set_option maxHeartbeats 0 in
lemma mate_on_edge {n : ℕ} {p : Pos} (h : HasDTM n 0 p) :
    (p.wr.2 = p.bk.2 ∧ (p.bk.2 = 0 ∨ p.bk.2 = (n : ℤ) - 1)) ∨
      (p.wr.1 = p.bk.1 ∧ (p.bk.1 = 0 ∨ p.bk.1 = (n : ℤ) - 1)) := by
  obtain ⟨hL, hM⟩ := (hasDTM_zero_iff n p).1 h
  obtain ⟨-, hAtt, -⟩ := (mateIn_zero_iff n p).1 hM
  have hbkOn : OnBoard n p.bk := hL.2.2.1
  rw [onBoard_cast] at hbkOn
  rcases attacked_aligned hAtt with hcol | hrow
  · by_cases h0 : p.bk.1 = 0
    · exact Or.inr ⟨hcol, Or.inl h0⟩
    · by_cases hm : p.bk.1 = (n : ℤ) - 1
      · exact Or.inr ⟨hcol, Or.inr hm⟩
      · exact False.elim <| no_interior_col h hcol
          (by omega) (by omega)
  · by_cases h0 : p.bk.2 = 0
    · exact Or.inl ⟨hrow, Or.inl h0⟩
    · by_cases hm : p.bk.2 = (n : ℤ) - 1
      · exact Or.inl ⟨hrow, Or.inr hm⟩
      · exact False.elim <| no_interior_row h hrow
          (by omega) (by omega)

set_option maxHeartbeats 0 in
/-- A bottom-rank mate has the white king on rank 2, directly in front of the black
king or on the single safe diagonal of a corner. -/
lemma bottom_shape {n : ℕ} {p : Pos} (hn : 3 ≤ n) (h : HasDTM n 0 p)
    (hwr : p.wr.2 = 0) (hbk : p.bk.2 = 0) :
    p.wk.2 = 2 ∧ |p.wk.1 - p.bk.1| ≤ 1 ∧ 2 ≤ |p.wr.1 - p.bk.1| ∧
      (p.wk.1 = p.bk.1 ∨
        p.bk.1 = 0 ∧ p.wk.1 = 1 ∨
        p.bk.1 = (n : ℤ) - 1 ∧ p.wk.1 = (n : ℤ) - 2) := by
  obtain ⟨hL, hM⟩ := (hasDTM_zero_iff n p).1 h
  have hnk : ¬ KAdj p.wk p.bk := hL.2.2.2.2.2.2.1
  have hsep : p.wk ≠ p.bk := hL.2.2.2.2.2.1
  have hdistinct : p.wr ≠ p.bk := hL.2.2.2.2.1
  have hwkOn : OnBoard n p.wk := hL.1
  have hwrOn : OnBoard n p.wr := hL.2.1
  have hbkOn : OnBoard n p.bk := hL.2.2.1
  rw [onBoard_cast] at hwkOn hwrOn hbkOn
  obtain ⟨-, -, hNo⟩ := (mateIn_zero_iff n p).1 hM
  let bx := p.bk.1
  let rx := p.wr.1
  have hbx : bx = p.bk.1 := rfl
  have hrx : rx = p.wr.1 := rfl
  have hne : rx ≠ bx := by
    intro heq
    apply hdistinct
    exact Prod.ext (by omega) (by rw [hwr, hbk])
  let up : ℤ × ℤ := (bx, 1)
  have honUp : OnBoard n up := by
    simp only [OnBoard, up]
    omega
  have hkUp : KAdj p.bk up := by
    have : KAdj (bx, 0) (bx, 1) := by
      simpa using kadj_up bx 0
    have hbkEq : p.bk = (bx, 0) := by
      apply Prod.ext
      · exact hbx.symm
      · exact hbk
    simpa [up, hbkEq] using this
  have hattUp : ¬ Attacked p.wk p.wr up :=
    not_attacked_skew
      (by
        intro heq
        have : rx = bx := by simpa [up, hrx, hbx] using heq
        exact hne this)
      (by
        intro heq
        have : p.wr.2 = 1 := by simpa [up] using heq
        omega)
  have hUp := not_bmove_elim hNo honUp hkUp hattUp
  have hnotWk : up ≠ p.wk := by
    intro heq
    apply hnk
    have hwx : p.wk.1 = bx := by simpa [up, hbx] using congrArg Prod.fst heq.symm
    have hwy : p.wk.2 = 1 := by simpa [up] using congrArg Prod.snd heq.symm
    rw [kadj_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have : p.wk.2 = p.bk.2 := by simpa using congrArg Prod.snd h
      omega
    · simp [hwx, hbx, abs_zero]
    · rw [hwy, hbk]; norm_num
  have hkad : KAdj up p.wk := by
    rcases hUp with hUp | hUp
    · exact (hnotWk hUp).elim
    · exact hUp
  rw [kadj_iff] at hkad
  have hdx : |p.wk.1 - bx| ≤ 1 := by simpa [up, hbx, abs_sub_comm] using hkad.2.1
  have hdy : |p.wk.2 - 1| ≤ 1 := by simpa [up, abs_sub_comm] using hkad.2.2
  have hwy2 : p.wk.2 = 2 := by
    have hy : p.wk.2 = 0 ∨ p.wk.2 = 1 ∨ p.wk.2 = 2 := by
      rw [abs_le] at hdy
      omega
    rcases hy with hy | hy | hy
    · by_cases heq : p.wk = p.bk
      · exact (hsep heq).elim
      · exfalso
        apply hnk
        rw [kadj_iff]
        refine ⟨heq, ?_, ?_⟩
        · simpa [hbx, abs_sub_comm] using hdx
        · simp [hy, hbk, abs_zero]
    · exfalso
      apply hnk
      rw [kadj_iff]
      refine ⟨?_, ?_, ?_⟩
      · intro heq
        have : p.wk.2 = p.bk.2 := by simpa using congrArg Prod.snd heq
        rw [hbk] at this
        omega
      · simpa [hbx, abs_sub_comm] using hdx
      · rw [hy, hbk]; norm_num
    · exact hy
  have hfar : 2 ≤ |rx - bx| := by
    by_contra hclose
    have hlt : |rx - bx| < 2 := lt_of_not_ge hclose
    have hne0 : rx - bx ≠ 0 := by
      intro h
      apply hne
      omega
    rw [abs_lt] at hlt
    have hside : rx = bx - 1 ∨ rx = bx + 1 := by omega
    apply hNo
    refine ⟨p.wr, ?_⟩
    refine ⟨hL.2.1, ?_, ?_, ?_, Or.inl rfl⟩
    · rw [kadj_iff]
      refine ⟨hdistinct.symm, ?_, ?_⟩
      · rcases hside with hside | hside
        · have : p.bk.1 - p.wr.1 = 1 := by omega
          rw [this]
          norm_num
        · have : p.bk.1 - p.wr.1 = -1 := by omega
          rw [this]
          norm_num
      · simp [hwr, hbk, abs_zero]
    · intro heq
      have : p.wr.2 = p.wk.2 := by simpa using congrArg Prod.snd heq
      omega
    · intro hk
      rw [kadj_iff] at hk
      have : |p.wr.2 - p.wk.2| ≤ 1 := hk.2.2
      rw [hwr, hwy2] at this
      norm_num at this
  refine ⟨hwy2, ?_, ?_, ?_⟩
  · simpa [hbx, abs_sub_comm] using hdx
  · simpa [hrx, hbx] using hfar
  · by_cases h0 : bx = 0
    · have : p.wk.1 = 0 ∨ p.wk.1 = 1 := by
        rw [abs_le] at hdx
        omega
      rcases this with hwx | hwx
      · left
        omega
      · right
        left
        exact ⟨by omega, hwx⟩
    · by_cases hm : bx = (n : ℤ) - 1
      · have : p.wk.1 = (n : ℤ) - 2 ∨ p.wk.1 = (n : ℤ) - 1 := by
          rw [abs_le] at hdx
          omega
        rcases this with hwx | hwx
        · right
          right
          exact ⟨by omega, hwx⟩
        · left
          omega
      · have hlo : 0 < bx := by omega
        have hhi : bx < (n : ℤ) - 1 := by omega
        let right : ℤ × ℤ := (bx + 1, 1)
        let left : ℤ × ℤ := (bx - 1, 1)
        have honR : OnBoard n right := by
          simp only [OnBoard, right]
          omega
        have honL : OnBoard n left := by
          simp only [OnBoard, left]
          omega
        have hattR : ¬ Attacked p.wk p.wr right :=
          not_attacked_skew
            (by
              intro heq
              have : rx = bx + 1 := by simpa [right, hrx] using heq
              have : |rx - bx| = 1 := by
                have : rx - bx = 1 := by omega
                simp [this, abs_one]
              omega)
            (by
              intro heq
              have : p.wr.2 = 1 := by simpa [right] using heq
              omega)
        have hattL : ¬ Attacked p.wk p.wr left :=
          not_attacked_skew
            (by
              intro heq
              have : rx = bx - 1 := by simpa [left, hrx] using heq
              have : |rx - bx| = 1 := by
                have : rx - bx = -1 := by omega
                simp [this, abs_neg, abs_one]
              omega)
            (by
              intro heq
              have : p.wr.2 = 1 := by simpa [left] using heq
              omega)
        have hkR : KAdj p.bk right := by
          rw [kadj_iff]
          refine ⟨?_, ?_, ?_⟩
          · intro heq
            have : bx = bx + 1 := by simpa [right, hbx] using congrArg Prod.fst heq
            omega
          · simp [right, hbx, abs_neg, abs_one, abs_sub_comm]
          · simp [right, hbk, abs_one]
        have hkL : KAdj p.bk left := by
          rw [kadj_iff]
          refine ⟨?_, ?_, ?_⟩
          · intro heq
            have : bx = bx - 1 := by simpa [left, hbx] using congrArg Prod.fst heq
            omega
          · simp [left, hbx, abs_neg, abs_one, abs_sub_comm]
          · simp [left, hbk, abs_one]
        have hR := not_bmove_elim hNo honR hkR hattR
        have hLf := not_bmove_elim hNo honL hkL hattL
        have hnotR : right ≠ p.wk := by
          intro heq
          have : p.wk.2 = 1 := by simpa [right] using congrArg Prod.snd heq.symm
          omega
        have hnotL : left ≠ p.wk := by
          intro heq
          have : p.wk.2 = 1 := by simpa [left] using congrArg Prod.snd heq.symm
          omega
        have hkadR : KAdj right p.wk := by
          rcases hR with hR | hR
          · exact (hnotR hR).elim
          · exact hR
        have hkadL : KAdj left p.wk := by
          rcases hLf with hLf | hLf
          · exact (hnotL hLf).elim
          · exact hLf
        rw [kadj_iff] at hkadR hkadL
        have hwx : p.wk.1 = bx :=
          x_pin (by simpa [right, abs_sub_comm] using hkadR.2.1)
            (by simpa [left, abs_sub_comm] using hkadL.2.1)
        left
        omega


set_option maxHeartbeats 0 in
lemma abs_reflect (m x y : ℤ) : |(m - x) - (m - y)| = |x - y| := by
  have : (m - x) - (m - y) = y - x := by ring
  rw [this, abs_sub_comm]


set_option maxHeartbeats 0 in
lemma onBoard_d4 (n : ℕ) (i : Fin 8) (s : ℤ × ℤ) :
    OnBoard n (d4Apply n i s) ↔ OnBoard n s := by
  fin_cases i
  · cases s using Prod.casesOn with | mk x y => simp [d4Apply, OnBoard]
  · cases s using Prod.casesOn with | mk x y =>
      simp only [d4Apply, OnBoard]; constructor <;> intro h <;> omega
  · cases s using Prod.casesOn with | mk x y =>
      simp only [d4Apply, OnBoard]; constructor <;> intro h <;> omega
  · cases s using Prod.casesOn with | mk x y =>
      simp only [d4Apply, OnBoard]; constructor <;> intro h <;> omega
  · cases s using Prod.casesOn with | mk x y =>
      simp only [d4Apply, OnBoard]
      constructor <;> rintro ⟨hx0, hxn, hy0, hyn⟩ <;> exact ⟨hy0, hyn, hx0, hxn⟩
  · cases s using Prod.casesOn with | mk x y =>
      simp only [d4Apply, OnBoard]; constructor <;> intro h <;> omega
  · cases s using Prod.casesOn with | mk x y =>
      simp only [d4Apply, OnBoard]; constructor <;> intro h <;> omega
  · cases s using Prod.casesOn with | mk x y =>
      simp only [d4Apply, OnBoard]; constructor <;> intro h <;> omega


set_option maxHeartbeats 0 in
lemma kadj_d4 (n : ℕ) (i : Fin 8) (a b : ℤ × ℤ) :
    KAdj (d4Apply n i a) (d4Apply n i b) ↔ KAdj a b := by
  cases a using Prod.casesOn with | mk ax ay =>
  cases b using Prod.casesOn with | mk bx by_ =>
  fin_cases i
  · simp [d4Apply, KAdj]
  · simp only [d4Apply, KAdj]; constructor <;> intro h <;> refine ⟨?_, ?_, h.2.2⟩
    · intro h1; apply h.1; simp only [Prod.mk.injEq] at h1 ⊢; omega
    · simpa [abs_reflect, abs_sub_comm] using h.2.1
    · intro h1; apply h.1; simp only [Prod.mk.injEq] at h1 ⊢; omega
    · simpa [abs_reflect, abs_sub_comm] using h.2.1
  · simp only [d4Apply, KAdj]; constructor <;> intro h <;> refine ⟨?_, h.2.1, ?_⟩
    · intro h1; apply h.1; simp only [Prod.mk.injEq] at h1 ⊢; omega
    · simpa [abs_reflect, abs_sub_comm] using h.2.2
    · intro h1; apply h.1; simp only [Prod.mk.injEq] at h1 ⊢; omega
    · simpa [abs_reflect, abs_sub_comm] using h.2.2
  · simp only [d4Apply, KAdj]; constructor <;> intro h <;> refine ⟨?_, ?_, ?_⟩
    · intro h1; apply h.1; simp only [Prod.mk.injEq] at h1 ⊢; omega
    · simpa [abs_reflect, abs_sub_comm] using h.2.1
    · simpa [abs_reflect, abs_sub_comm] using h.2.2
    · intro h1; apply h.1; simp only [Prod.mk.injEq] at h1 ⊢; omega
    · simpa [abs_reflect, abs_sub_comm] using h.2.1
    · simpa [abs_reflect, abs_sub_comm] using h.2.2
  · simp only [d4Apply, KAdj]; constructor <;> intro h <;> refine ⟨?_, ?_, ?_⟩
    · intro h1; apply h.1; simp only [Prod.mk.injEq] at h1 ⊢; omega
    · simpa using h.2.2
    · simpa using h.2.1
    · intro h1; apply h.1; simp only [Prod.mk.injEq] at h1 ⊢; omega
    · simpa using h.2.2
    · simpa using h.2.1
  · simp only [d4Apply, KAdj]; constructor <;> intro h <;> refine ⟨?_, ?_, ?_⟩
    · intro h1; apply h.1; simp only [Prod.mk.injEq] at h1 ⊢; omega
    · simpa [abs_reflect, abs_sub_comm] using h.2.2
    · simpa [abs_sub_comm] using h.2.1
    · intro h1; apply h.1; simp only [Prod.mk.injEq] at h1 ⊢; omega
    · simpa [abs_reflect, abs_sub_comm] using h.2.2
    · simpa using h.2.1
  · simp only [d4Apply, KAdj]; constructor <;> intro h <;> refine ⟨?_, ?_, ?_⟩
    · intro h1; apply h.1; simp only [Prod.mk.injEq] at h1 ⊢; omega
    · simpa [abs_sub_comm] using h.2.2
    · simpa [abs_reflect, abs_sub_comm] using h.2.1
    · intro h1; apply h.1; simp only [Prod.mk.injEq] at h1 ⊢; omega
    · simpa using h.2.2
    · simpa [abs_reflect, abs_sub_comm] using h.2.1
  · simp only [d4Apply, KAdj]; constructor <;> intro h <;> refine ⟨?_, ?_, ?_⟩
    · intro h1; apply h.1; simp only [Prod.mk.injEq] at h1 ⊢; omega
    · simpa [abs_reflect, abs_sub_comm] using h.2.2
    · simpa [abs_reflect, abs_sub_comm] using h.2.1
    · intro h1; apply h.1; simp only [Prod.mk.injEq] at h1 ⊢; omega
    · simpa [abs_reflect, abs_sub_comm] using h.2.2
    · simpa [abs_reflect, abs_sub_comm] using h.2.1


set_option maxHeartbeats 0 in
lemma row_right_d4 (n : ℕ) (i : Fin 8) {wk q b : ℤ × ℤ}
    (hrow : q.2 = b.2) (hlt : q.1 < b.1)
    (hclear : ∀ z : ℤ, q.1 < z → z < b.1 → wk ≠ (z, q.2)) :
    Attacked (d4Apply n i wk) (d4Apply n i q) (d4Apply n i b) := by
  fin_cases i
  · simpa [d4Apply] using attacked_row_right (wk := wk) (q := q) (b := b) hrow hlt hclear
  · apply attacked_row_left
    · simp only [d4Apply, hrow]
    · simp only [d4Apply] at hlt ⊢; omega
    · intro z hz1 hz2 hwk
      apply hclear ((n : ℤ) - 1 - z)
      · simp only [d4Apply] at hz1 hz2; omega
      · simp only [d4Apply] at hz1 hz2; omega
      · simp only [d4Apply, Prod.mk.injEq] at hwk
        exact Prod.ext (by omega) (by omega)
  · apply attacked_row_right
    · simp only [d4Apply, hrow]
    · simp only [d4Apply]; exact hlt
    · intro z hz1 hz2 hwk
      apply hclear z hz1 hz2
      simp only [d4Apply, Prod.mk.injEq] at hwk
      exact Prod.ext hwk.1 (by omega)
  · apply attacked_row_left
    · simp only [d4Apply, hrow]
    · simp only [d4Apply] at hlt ⊢; omega
    · intro z hz1 hz2 hwk
      apply hclear ((n : ℤ) - 1 - z)
      · simp only [d4Apply] at hz1 hz2; omega
      · simp only [d4Apply] at hz1 hz2; omega
      · simp only [d4Apply, Prod.mk.injEq] at hwk
        exact Prod.ext (by omega) (by omega)
  · apply attacked_col_up
    · simp only [d4Apply, hrow]
    · simp only [d4Apply]; exact hlt
    · intro z hz1 hz2 hwk
      apply hclear z hz1 hz2
      simp only [d4Apply, Prod.mk.injEq] at hwk
      exact Prod.ext hwk.2 (by omega)
  · apply attacked_col_up
    · simp only [d4Apply, hrow]
    · simp only [d4Apply]; exact hlt
    · intro z hz1 hz2 hwk
      apply hclear z hz1 hz2
      simp only [d4Apply, Prod.mk.injEq] at hwk
      exact Prod.ext hwk.2 (by omega)
  · apply attacked_col_down
    · simp only [d4Apply, hrow]
    · simp only [d4Apply] at hlt ⊢; omega
    · intro z hz1 hz2 hwk
      apply hclear ((n : ℤ) - 1 - z)
      · simp only [d4Apply] at hz1 hz2; omega
      · simp only [d4Apply] at hz1 hz2; omega
      · simp only [d4Apply, Prod.mk.injEq] at hwk
        exact Prod.ext (by omega) (by omega)
  · apply attacked_col_down
    · simp only [d4Apply, hrow]
    · simp only [d4Apply] at hlt ⊢; omega
    · intro z hz1 hz2 hwk
      apply hclear ((n : ℤ) - 1 - z)
      · simp only [d4Apply] at hz1 hz2; omega
      · simp only [d4Apply] at hz1 hz2; omega
      · simp only [d4Apply, Prod.mk.injEq] at hwk
        exact Prod.ext (by omega) (by omega)


set_option maxHeartbeats 0 in
lemma attack_comm {wk q b : ℤ × ℤ} : Attacked wk q b ↔ Attacked wk b q := by
  rw [attacked_iff, attacked_iff]
  constructor
  · intro h
    rcases h with h | h | h | h
    · exact Or.inr <| Or.inl ⟨h.1.symm, h.2.1, by simpa [h.1] using h.2.2⟩
    · exact Or.inl ⟨h.1.symm, h.2.1, by simpa [h.1] using h.2.2⟩
    · exact Or.inr <| Or.inr <| Or.inr ⟨h.1.symm, h.2.1, by simpa [h.1] using h.2.2⟩
    · exact Or.inr <| Or.inr <| Or.inl ⟨h.1.symm, h.2.1, by simpa [h.1] using h.2.2⟩
  · intro h
    rcases h with h | h | h | h
    · exact Or.inr <| Or.inl ⟨h.1.symm, h.2.1, by simpa [h.1] using h.2.2⟩
    · exact Or.inl ⟨h.1.symm, h.2.1, by simpa [h.1] using h.2.2⟩
    · exact Or.inr <| Or.inr <| Or.inr ⟨h.1.symm, h.2.1, by simpa [h.1] using h.2.2⟩
    · exact Or.inr <| Or.inr <| Or.inl ⟨h.1.symm, h.2.1, by simpa [h.1] using h.2.2⟩


set_option maxHeartbeats 0 in
lemma d4_after_transpose (n : ℕ) (i : Fin 8) (s : ℤ × ℤ) :
    d4Apply n (match i.val with
        | 0 => 4 | 1 => 5 | 2 => 6 | 3 => 7 | 4 => 0 | 5 => 1 | 6 => 2 | _ => 3)
        (d4Apply n 4 s) = d4Apply n i s := by
  fin_cases i <;> cases s using Prod.casesOn with
  | mk x y => simp [d4Apply]


set_option maxHeartbeats 0 in
lemma attacked_d4 (n : ℕ) (i : Fin 8) (wk q b : ℤ × ℤ) :
    Attacked wk q b →
      Attacked (d4Apply n i wk) (d4Apply n i q) (d4Apply n i b) := by
  intro h
  rw [attacked_iff] at h
  rcases h with h | h | h | h
  · exact row_right_d4 n i h.1 h.2.1 h.2.2
  · have hswap := row_right_d4 n i (wk := wk) (q := b) (b := q) h.1.symm h.2.1
      (by simpa [h.1] using h.2.2)
    exact attack_comm.1 hswap
  · let j : Fin 8 := match i.val with
      | 0 => 4 | 1 => 5 | 2 => 6 | 3 => 7 | 4 => 0 | 5 => 1 | 6 => 2 | _ => 3
    have htr := row_right_d4 n j (wk := d4Apply n 4 wk) (q := d4Apply n 4 q)
        (b := d4Apply n 4 b)
        (by simp [d4Apply, h.1])
        (by simp [d4Apply]; exact h.2.1)
        (by
          intro z hz1 hz2 hwk
          apply h.2.2 z hz1 hz2
          simp [d4Apply, Prod.mk.injEq] at hwk
          exact Prod.ext hwk.2 hwk.1)
    simpa [d4_after_transpose, j] using htr
  · let j : Fin 8 := match i.val with
      | 0 => 4 | 1 => 5 | 2 => 6 | 3 => 7 | 4 => 0 | 5 => 1 | 6 => 2 | _ => 3
    have htr := row_right_d4 n j (wk := d4Apply n 4 wk) (q := d4Apply n 4 b)
        (b := d4Apply n 4 q)
        (by simp [d4Apply, h.1])
        (by simp [d4Apply]; exact h.2.1)
        (by
          intro z hz1 hz2 hwk
          apply h.2.2 z hz1 hz2
          simp [d4Apply, Prod.mk.injEq] at hwk
          refine Prod.ext ?_ hwk.1
          change wk.1 = q.1
          rw [h.1]
          exact hwk.2)
    have hswap : Attacked (d4Apply n j (d4Apply n 4 wk)) (d4Apply n j (d4Apply n 4 q))
        (d4Apply n j (d4Apply n 4 b)) := attack_comm.1 htr
    simpa [d4_after_transpose, j] using hswap


set_option maxHeartbeats 0 in
lemma attacked_d4_iff (n : ℕ) (i : Fin 8) (wk q b : ℤ × ℤ) :
    Attacked wk q b ↔
      Attacked (d4Apply n i wk) (d4Apply n i q) (d4Apply n i b) := by
  constructor
  · exact attacked_d4 n i wk q b
  · intro h
    have h' := attacked_d4 n (match i.val with
        | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 6 | 6 => 5 | _ => 7)
        (d4Apply n i wk) (d4Apply n i q) (d4Apply n i b) h
    simpa [d4_inv_apply] using h'


set_option maxHeartbeats 0 in
lemma bmove_d4 (n : ℕ) (i : Fin 8) (wk wr bk b : ℤ × ℤ) :
    BMove n wk wr bk b →
      BMove n (d4Apply n i wk) (d4Apply n i wr) (d4Apply n i bk) (d4Apply n i b) := by
  intro h
  obtain ⟨hon, hk, hne, hnk, hor⟩ := h
  refine ⟨(onBoard_d4 n i b).2 hon, (kadj_d4 n i bk b).2 hk, ?_, ?_, ?_⟩
  · intro heq
    exact hne (d4_inj n i heq)
  · intro hk'
    exact hnk ((kadj_d4 n i b wk).1 hk')
  · rcases hor with hor | hor
    · exact Or.inl (congrArg (d4Apply n i) hor)
    · exact Or.inr fun hatt => hor ((attacked_d4_iff n i wk wr b).2 hatt)


set_option maxHeartbeats 0 in
lemma exists_bmove_d4 (n : ℕ) (i : Fin 8) (wk wr bk : ℤ × ℤ) :
    (∃ b, BMove n wk wr bk b) ↔
      ∃ b, BMove n (d4Apply n i wk) (d4Apply n i wr) (d4Apply n i bk) b := by
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨d4Apply n i b, bmove_d4 n i wk wr bk b hb⟩
  · rintro ⟨b, hb⟩
    have hb' := bmove_d4 n (match i.val with
        | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 6 | 6 => 5 | _ => 7)
        (d4Apply n i wk) (d4Apply n i wr) (d4Apply n i bk) b hb
    exact ⟨d4Apply n (match i.val with
        | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 6 | 6 => 5 | _ => 7) b,
      by simpa [d4_inv_apply] using hb'⟩


set_option maxHeartbeats 0 in
lemma legal_d4 (n : ℕ) (i : Fin 8) (p : Pos) :
    Legal n p ↔ Legal n (mapPos n i p) := by
  simp only [Legal, mapPos]
  constructor
  · intro h
    refine ⟨(onBoard_d4 n i p.wk).2 h.1, (onBoard_d4 n i p.wr).2 h.2.1,
      (onBoard_d4 n i p.bk).2 h.2.2.1, ?_, ?_, ?_, ?_, ?_⟩
    · intro heq; exact h.2.2.2.1 (d4_inj n i heq)
    · intro heq; exact h.2.2.2.2.1 (d4_inj n i heq)
    · intro heq; exact h.2.2.2.2.2.1 (d4_inj n i heq)
    · intro hk; exact h.2.2.2.2.2.2.1 ((kadj_d4 n i p.wk p.bk).1 hk)
    · intro hwtm hatt
      exact h.2.2.2.2.2.2.2 hwtm ((attacked_d4_iff n i p.wk p.wr p.bk).2 hatt)
  · intro h
    refine ⟨(onBoard_d4 n i p.wk).1 h.1, (onBoard_d4 n i p.wr).1 h.2.1,
      (onBoard_d4 n i p.bk).1 h.2.2.1, ?_, ?_, ?_, ?_, ?_⟩
    · intro heq; exact h.2.2.2.1 (congrArg (d4Apply n i) heq)
    · intro heq; exact h.2.2.2.2.1 (congrArg (d4Apply n i) heq)
    · intro heq; exact h.2.2.2.2.2.1 (congrArg (d4Apply n i) heq)
    · intro hk; exact h.2.2.2.2.2.2.1 ((kadj_d4 n i p.wk p.bk).2 hk)
    · intro hwtm hatt
      exact h.2.2.2.2.2.2.2 hwtm ((attacked_d4_iff n i p.wk p.wr p.bk).1 hatt)


set_option maxHeartbeats 0 in
lemma hasDTM_zero_mapPos (n : ℕ) (i : Fin 8) (p : Pos) :
    HasDTM n 0 p ↔ HasDTM n 0 (mapPos n i p) := by
  rw [hasDTM_zero_iff, hasDTM_zero_iff, mateIn_zero_iff, mateIn_zero_iff, legal_d4 n i p]
  simp only [mapPos]
  constructor
  · intro h
    refine ⟨h.1, h.2.1, attacked_d4 n i p.wk p.wr p.bk h.2.2.1, ?_⟩
    intro hb
    exact h.2.2.2 ((exists_bmove_d4 n i p.wk p.wr p.bk).2 hb)
  · intro h
    refine ⟨h.1, h.2.1, (attacked_d4_iff n i p.wk p.wr p.bk).2 h.2.2.1, ?_⟩
    intro hb
    exact h.2.2.2 ((exists_bmove_d4 n i p.wk p.wr p.bk).1 hb)


set_option maxHeartbeats 0 in
lemma d4Apply_comp (n : ℕ) (i j : Fin 8) :
    ∃ k : Fin 8, ∀ s : ℤ × ℤ, d4Apply n i (d4Apply n j s) = d4Apply n k s := by
  fin_cases i <;> fin_cases j
  · refine ⟨0, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩
  · refine ⟨1, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩
  · refine ⟨2, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩
  · refine ⟨3, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩
  · refine ⟨4, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩
  · refine ⟨5, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩
  · refine ⟨6, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩
  · refine ⟨7, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩
  · refine ⟨1, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩
  · refine ⟨0, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩
  · refine ⟨3, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩
  · refine ⟨2, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩
  · refine ⟨5, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩
  · refine ⟨4, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩
  · refine ⟨7, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩
  · refine ⟨6, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩
  · refine ⟨2, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩
  · refine ⟨3, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩
  · refine ⟨0, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩
  · refine ⟨1, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩
  · refine ⟨6, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩
  · refine ⟨7, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩
  · refine ⟨4, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩
  · refine ⟨5, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩
  · refine ⟨3, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩
  · refine ⟨2, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩
  · refine ⟨1, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩
  · refine ⟨0, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩
  · refine ⟨7, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩
  · refine ⟨6, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩
  · refine ⟨5, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩
  · refine ⟨4, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩
  · refine ⟨4, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩
  · refine ⟨6, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩
  · refine ⟨5, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩
  · refine ⟨7, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩
  · refine ⟨0, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩
  · refine ⟨2, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩
  · refine ⟨1, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩
  · refine ⟨3, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩
  · refine ⟨5, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩
  · refine ⟨7, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩
  · refine ⟨4, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩
  · refine ⟨6, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩
  · refine ⟨1, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩
  · refine ⟨3, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩
  · refine ⟨0, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩
  · refine ⟨2, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩
  · refine ⟨6, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩
  · refine ⟨4, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩
  · refine ⟨7, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩
  · refine ⟨5, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩
  · refine ⟨2, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩
  · refine ⟨0, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩
  · refine ⟨3, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩
  · refine ⟨1, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩
  · refine ⟨7, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩
  · refine ⟨5, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩
  · refine ⟨6, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩
  · refine ⟨4, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩
  · refine ⟨3, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩
  · refine ⟨1, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩
  · refine ⟨2, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩
  · refine ⟨0, fun s => by cases s using Prod.casesOn with | mk x y => simp [d4Apply] <;> omega⟩


set_option maxHeartbeats 0 in
lemma mapPos_zero (n : ℕ) (p : Pos) : mapPos n 0 p = p := by
  cases p with
  | mk wk wr bk wtm =>
    simp [mapPos, d4Apply]


set_option maxHeartbeats 0 in
lemma d4_one (n : ℕ) (s : ℤ × ℤ) : d4Apply n 1 s = ((n : ℤ) - 1 - s.1, s.2) := by
  cases s using Prod.casesOn with | mk x y => simp [d4Apply]


set_option maxHeartbeats 0 in
lemma d4_two (n : ℕ) (s : ℤ × ℤ) : d4Apply n 2 s = (s.1, (n : ℤ) - 1 - s.2) := by
  cases s using Prod.casesOn with | mk x y => simp [d4Apply]


set_option maxHeartbeats 0 in
lemma d4_three (n : ℕ) (s : ℤ × ℤ) :
    d4Apply n 3 s = ((n : ℤ) - 1 - s.1, (n : ℤ) - 1 - s.2) := by
  cases s using Prod.casesOn with | mk x y => simp [d4Apply]


set_option maxHeartbeats 0 in
lemma d4_four (n : ℕ) (s : ℤ × ℤ) : d4Apply n 4 s = (s.2, s.1) := by
  cases s using Prod.casesOn with | mk x y => simp [d4Apply]


set_option maxHeartbeats 0 in
lemma d4_five (n : ℕ) (s : ℤ × ℤ) :
    d4Apply n 5 s = ((n : ℤ) - 1 - s.2, s.1) := by
  cases s using Prod.casesOn with | mk x y => simp [d4Apply]


set_option maxHeartbeats 0 in
lemma d4_six (n : ℕ) (s : ℤ × ℤ) :
    d4Apply n 6 s = (s.2, (n : ℤ) - 1 - s.1) := by
  cases s using Prod.casesOn with | mk x y => simp [d4Apply]


set_option maxHeartbeats 0 in
lemma d4_seven (n : ℕ) (s : ℤ × ℤ) :
    d4Apply n 7 s = ((n : ℤ) - 1 - s.2, (n : ℤ) - 1 - s.1) := by
  cases s using Prod.casesOn with | mk x y => simp [d4Apply]


set_option maxHeartbeats 0 in
lemma pos_ext {p q : Pos} (hwk : p.wk = q.wk) (hwr : p.wr = q.wr)
    (hbk : p.bk = q.bk) (hwtm : p.wtm = q.wtm) : p = q := by
  cases p with
  | mk wk wr bk wtm =>
    cases q with
    | mk wk' wr' bk' wtm' =>
      cases hwk
      cases hwr
      cases hbk
      cases hwtm
      rfl


set_option maxHeartbeats 0 in
lemma mapPos_comp (n : ℕ) (i j : Fin 8) (p : Pos) :
    ∃ k : Fin 8, mapPos n i (mapPos n j p) = mapPos n k p := by
  obtain ⟨k, hk⟩ := d4Apply_comp n i j
  refine ⟨k, ?_⟩
  apply pos_ext
  · simpa [mapPos] using hk p.wk
  · simpa [mapPos] using hk p.wr
  · simpa [mapPos] using hk p.bk
  · rfl


set_option maxHeartbeats 0 in
lemma mapPos_inv (n : ℕ) (i : Fin 8) (p : Pos) :
    mapPos n (match i.val with
        | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 6 | 6 => 5 | _ => 7)
      (mapPos n i p) = p := by
  apply pos_ext
  · simpa [mapPos] using d4_inv_apply n i p.wk
  · simpa [mapPos] using d4_inv_apply n i p.wr
  · simpa [mapPos] using d4_inv_apply n i p.bk
  · rfl


set_option maxHeartbeats 0 in
lemma orbit_mapPos (n : ℕ) (i : Fin 8) (p : Pos) :
    orbit n (mapPos n i p) = orbit n p := by
  ext q
  constructor
  · intro hq
    rcases hq with ⟨j, hj⟩
    obtain ⟨k, hk⟩ := mapPos_comp n j i p
    exact ⟨k, by rw [← hk]; exact hj⟩
  · intro hq
    rcases hq with ⟨j, hj⟩
    let i' : Fin 8 := match i.val with
      | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 6 | 6 => 5 | _ => 7
    have hp : mapPos n i' (mapPos n i p) = p := mapPos_inv n i p
    obtain ⟨k, hk⟩ := mapPos_comp n j i' (mapPos n i p)
    refine ⟨k, ?_⟩
    rw [← hk, hp]
    exact hj


set_option maxHeartbeats 0 in
lemma equivPos_refl (n : ℕ) (p : Pos) : EquivPos n p p :=
  ⟨0, mapPos_zero n p⟩


set_option maxHeartbeats 0 in
lemma board_finite (n : ℕ) : {s : ℤ × ℤ | OnBoard n s}.Finite := by
  refine Set.Finite.subset ((Set.finite_Icc (0 : ℤ) (n : ℤ)).prod
    (Set.finite_Icc (0 : ℤ) (n : ℤ))) ?_
  intro s hs
  simp only [Set.mem_ofPred_eq] at hs
  rw [onBoard_cast] at hs
  exact ⟨⟨hs.1, le_of_lt hs.2.1⟩, ⟨hs.2.2.1, le_of_lt hs.2.2.2⟩⟩


set_option maxHeartbeats 0 in
lemma onBoard_succ {n : ℕ} {s : ℤ × ℤ} (h : OnBoard n s) : OnBoard (n + 1) s := by
  rw [onBoard_cast] at h ⊢
  omega

set_option maxHeartbeats 0 in
theorem a_zero_lt (n : ℕ) (hn : 3 ≤ n) : A n 0 < A (n + 1) 0 := by
  let Shape : ℕ → Pos → Prop := fun n p =>
    ¬ p.wtm ∧ p.wk.2 = 2 ∧ p.wr.2 = 0 ∧ p.bk.2 = 0 ∧
        |p.wk.1 - p.bk.1| ≤ 1 ∧ 2 ≤ |p.wr.1 - p.bk.1| ∧
        ((p.wk.1 = p.bk.1 ∧
            (2 * p.bk.1 + 1 < (n : ℤ) ∨ (n : ℤ) = 2 * p.bk.1 + 1 ∧ p.wr.1 < p.bk.1)) ∨
          p.bk.1 = 0 ∧ p.wk.1 = 1)

  have shape_succ {n : ℕ} (_hn : 3 ≤ n) {p : Pos} (h : Shape n p) : Shape (n + 1) p := by
    rcases h with ⟨hwtm, hwy, hwr, hbk, hnear, hfar, hor⟩
    refine ⟨hwtm, hwy, hwr, hbk, hnear, hfar, ?_⟩
    rcases hor with ⟨heq, hhalf⟩ | hoff
    · refine Or.inl ⟨heq, ?_⟩
      rcases hhalf with hlt | hcent
      · exact Or.inl (by omega)
      · exact Or.inl (by
          have hcent' : (n : ℤ) = 2 * p.bk.1 + 1 := hcent.1
          omega)
    · exact Or.inr hoff

  have shape_hasDTM {n : ℕ} (hn : 3 ≤ n) {p : Pos} (hS : Shape n p)
      (_hwk : OnBoard n p.wk) (hwr : OnBoard n p.wr) (hbk : OnBoard n p.bk) :
      HasDTM n 0 p := by
    rcases hS with ⟨hwtm, hwy, hwr2, hbk2, _hnear, hfar, hor⟩
    have hfalse : p.wtm = false := by simpa [Bool.not_eq_true] using hwtm
    rcases hor with ⟨heq, _hhalf⟩ | ⟨hbx, hwx⟩
    · have hpeq : p = ⟨(p.bk.1, 2), (p.wr.1, 0), (p.bk.1, 0), false⟩ := by
        apply pos_ext
        · exact Prod.ext heq hwy
        · exact Prod.ext rfl hwr2
        · exact Prod.ext rfl hbk2
        · exact hfalse
      rw [onBoard_cast] at hbk hwr
      rw [hpeq]
      exact straight_bottom_hasDTM n hn p.bk.1 p.wr.1 hbk.1 hbk.2.1 hwr.1 hwr.2.1 hfar
    · have hpeq : p = ⟨(1, 2), (p.wr.1, 0), (0, 0), false⟩ := by
        apply pos_ext
        · exact Prod.ext hwx hwy
        · exact Prod.ext rfl hwr2
        · exact Prod.ext hbx hbk2
        · exact hfalse
      rw [onBoard_cast] at hwr
      have hr0 : (2 : ℤ) ≤ p.wr.1 := by
        have hfar' : 2 ≤ |p.wr.1 - 0| := by simpa [hbx] using hfar
        rw [sub_zero, abs_of_nonneg hwr.1] at hfar'
        exact hfar'
      rw [hpeq]
      exact offset_left_hasDTM n hn p.wr.1 hr0 hwr.2.1

  have shape_of_x_reflect {n : ℕ} {p : Pos}
      (hwtm : ¬ p.wtm) (hwy : p.wk.2 = 2) (hwr : p.wr.2 = 0) (hbk : p.bk.2 = 0)
      (hnear : |p.wk.1 - p.bk.1| ≤ 1) (hfar : 2 ≤ |p.wr.1 - p.bk.1|)
      (heq : p.wk.1 = p.bk.1)
      (hhalf : 2 * ((n : ℤ) - 1 - p.bk.1) + 1 < (n : ℤ) ∨
        (n : ℤ) = 2 * ((n : ℤ) - 1 - p.bk.1) + 1 ∧
          (n : ℤ) - 1 - p.wr.1 < (n : ℤ) - 1 - p.bk.1) :
      Shape n (mapPos n 1 p) := by
    have hwk1 : (mapPos n 1 p).wk.1 = (n : ℤ) - 1 - p.wk.1 := by simp [mapPos, d4_one]
    have hwr1 : (mapPos n 1 p).wr.1 = (n : ℤ) - 1 - p.wr.1 := by simp [mapPos, d4_one]
    have hbk1 : (mapPos n 1 p).bk.1 = (n : ℤ) - 1 - p.bk.1 := by simp [mapPos, d4_one]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, Or.inl ⟨?_, ?_⟩⟩
    · simpa [mapPos] using hwtm
    · simpa [mapPos, d4_one] using hwy
    · simpa [mapPos, d4_one] using hwr
    · simpa [mapPos, d4_one] using hbk
    · rw [hwk1, hbk1, abs_reflect]; exact hnear
    · rw [hwr1, hbk1, abs_reflect]; exact hfar
    · rw [hwk1, hbk1, heq]
    · rw [← hbk1, ← hwr1] at hhalf
      exact hhalf

  have shape_of_right_reflect {n : ℕ} {p : Pos}
      (hwtm : ¬ p.wtm) (hwy : p.wk.2 = 2) (hwr : p.wr.2 = 0) (hbk : p.bk.2 = 0)
      (hfar : 2 ≤ |p.wr.1 - p.bk.1|)
      (hbx : p.bk.1 = (n : ℤ) - 1) (hwx : p.wk.1 = (n : ℤ) - 2) :
      Shape n (mapPos n 1 p) := by
    have hwk1 : (mapPos n 1 p).wk.1 = (n : ℤ) - 1 - p.wk.1 := by simp [mapPos, d4_one]
    have hwr1 : (mapPos n 1 p).wr.1 = (n : ℤ) - 1 - p.wr.1 := by simp [mapPos, d4_one]
    have hbk1 : (mapPos n 1 p).bk.1 = (n : ℤ) - 1 - p.bk.1 := by simp [mapPos, d4_one]
    have hwk' : (mapPos n 1 p).wk.1 = 1 := by rw [hwk1, hwx]; omega
    have hbk' : (mapPos n 1 p).bk.1 = 0 := by rw [hbk1, hbx]; omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, Or.inr ⟨hbk', hwk'⟩⟩
    · simpa [mapPos] using hwtm
    · simpa [mapPos, d4_one] using hwy
    · simpa [mapPos, d4_one] using hwr
    · simpa [mapPos, d4_one] using hbk
    · rw [hwk', hbk']; norm_num
    · rw [hwr1, hbk1, abs_reflect]; exact hfar

  have reflect_bottom {n : ℕ} (hn : 3 ≤ n) {p : Pos} (h : HasDTM n 0 p)
      (hwr : p.wr.2 = 0) (hbk : p.bk.2 = 0) :
      ∃ i : Fin 8, Shape n (mapPos n i p) := by
    obtain ⟨hwy, hnear, hfar, hor⟩ := bottom_shape hn h hwr hbk
    have hwtm : ¬ p.wtm := ((mateIn_zero_iff n p).1 ((hasDTM_zero_iff n p).1 h).2).1
    rcases hor with heq | hoff | hright
    · by_cases hlt : 2 * p.bk.1 + 1 < (n : ℤ)
      · refine ⟨0, ?_⟩
        rw [mapPos_zero]
        exact ⟨hwtm, hwy, hwr, hbk, hnear, hfar, Or.inl ⟨heq, Or.inl hlt⟩⟩
      · by_cases hcent : (n : ℤ) = 2 * p.bk.1 + 1
        · by_cases hrx : p.wr.1 < p.bk.1
          · refine ⟨0, ?_⟩
            rw [mapPos_zero]
            exact ⟨hwtm, hwy, hwr, hbk, hnear, hfar, Or.inl ⟨heq, Or.inr ⟨hcent, hrx⟩⟩⟩
          · refine ⟨1, shape_of_x_reflect hwtm hwy hwr hbk hnear hfar heq ?_⟩
            refine Or.inr ⟨?_, ?_⟩
            · have hr :
                  2 * ((n : ℤ) - 1 - p.bk.1) + 1 = 2 * (n : ℤ) - (2 * p.bk.1 + 1) := by ring
              omega
            · have hne : p.wr.1 ≠ p.bk.1 := by
                intro hsame
                have : |p.wr.1 - p.bk.1| = 0 := by simp [hsame, abs_zero]
                omega
              omega
        · refine ⟨1, shape_of_x_reflect hwtm hwy hwr hbk hnear hfar heq ?_⟩
          refine Or.inl ?_
          have hr : 2 * ((n : ℤ) - 1 - p.bk.1) + 1 = 2 * (n : ℤ) - (2 * p.bk.1 + 1) := by ring
          omega
    · refine ⟨0, ?_⟩
      rw [mapPos_zero]
      exact ⟨hwtm, hwy, hwr, hbk, hnear, hfar, Or.inr hoff⟩
    · exact ⟨1, shape_of_right_reflect hwtm hwy hwr hbk hfar hright.1 hright.2⟩

  have exists_shape {n : ℕ} (hn : 3 ≤ n) {p : Pos} (h : HasDTM n 0 p) :
      ∃ i : Fin 8, Shape n (mapPos n i p) := by
    rcases mate_on_edge h with ⟨heq, hedge⟩ | ⟨heq, hedge⟩
    · rcases hedge with h0 | hm
      · exact reflect_bottom hn h (heq.trans h0) h0
      · have hbot : HasDTM n 0 (mapPos n 2 p) := (hasDTM_zero_mapPos n 2 p).1 h
        have hw : (mapPos n 2 p).wr.2 = 0 := by
          simp [mapPos, d4_two]
          have : p.wr.2 = (n : ℤ) - 1 := heq.trans hm
          omega
        have hb : (mapPos n 2 p).bk.2 = 0 := by
          simp [mapPos, d4_two]
          omega
        obtain ⟨i, hi⟩ := reflect_bottom hn hbot hw hb
        obtain ⟨k, hk⟩ := mapPos_comp n i 2 p
        refine ⟨k, ?_⟩
        rw [← hk]
        exact hi
    · rcases hedge with h0 | hm
      · have hbot : HasDTM n 0 (mapPos n 4 p) := (hasDTM_zero_mapPos n 4 p).1 h
        have hw : (mapPos n 4 p).wr.2 = 0 := by
          simp [mapPos, d4_four]
          rw [heq, h0]
        have hb : (mapPos n 4 p).bk.2 = 0 := by
          simp [mapPos, d4_four, h0]
        obtain ⟨i, hi⟩ := reflect_bottom hn hbot hw hb
        obtain ⟨k, hk⟩ := mapPos_comp n i 4 p
        refine ⟨k, ?_⟩
        rw [← hk]
        exact hi
      · have hbot : HasDTM n 0 (mapPos n 6 p) := (hasDTM_zero_mapPos n 6 p).1 h
        have hw : (mapPos n 6 p).wr.2 = 0 := by
          simp [mapPos, d4_six]
          have : p.wr.1 = (n : ℤ) - 1 := heq.trans hm
          omega
        have hb : (mapPos n 6 p).bk.2 = 0 := by
          simp [mapPos, d4_six]
          omega
        obtain ⟨i, hi⟩ := reflect_bottom hn hbot hw hb
        obtain ⟨k, hk⟩ := mapPos_comp n i 6 p
        refine ⟨k, ?_⟩
        rw [← hk]
        exact hi

  have canon_unique {n : ℕ} (hn : 3 ≤ n) {p q : Pos}
      (hp : Shape n p) (hq : Shape n q) (i : Fin 8) (h : mapPos n i p = q) : p = q := by
    rcases hp with ⟨_hwtm, _hwy, _hywr, hybk, _hnear, hfar, hor⟩
    rcases hq with ⟨_qwtm, _qwy, qywr, qybk, _qnear, _qfar, qor⟩
    fin_cases i
    · simp only [mapPos, d4Apply] at h
      exact h
    · have hwkx : (n : ℤ) - 1 - p.wk.1 = q.wk.1 := by
        have hc := congrArg (fun r : Pos => r.wk.1) h
        simpa [mapPos, d4_one] using hc
      have hbkx : (n : ℤ) - 1 - p.bk.1 = q.bk.1 := by
        have hc := congrArg (fun r : Pos => r.bk.1) h
        simpa [mapPos, d4_one] using hc
      have hwrx : (n : ℤ) - 1 - p.wr.1 = q.wr.1 := by
        have hc := congrArg (fun r : Pos => r.wr.1) h
        simpa [mapPos, d4_one] using hc
      rcases hor with ⟨peq, phalf⟩ | ⟨pbx, pwx⟩
      · have qeq : q.wk.1 = q.bk.1 := by rw [← hwkx, ← hbkx, peq]
        rcases qor with ⟨_, qhalf⟩ | ⟨qbx, qwx⟩
        · have hring :
              2 * ((n : ℤ) - 1 - p.bk.1) + 1 = 2 * (n : ℤ) - (2 * p.bk.1 + 1) := by ring
          rcases phalf with hlt | hcent
          · rcases qhalf with qlt | qcent
            · have hqlt : 2 * q.bk.1 + 1 < (n : ℤ) := qlt
              rw [← hbkx, hring] at hqlt
              omega
            · have hqeq : (n : ℤ) = 2 * q.bk.1 + 1 := qcent.1
              rw [← hbkx, hring] at hqeq
              omega
          · rcases qhalf with qlt | qcent
            · have hqlt : 2 * q.bk.1 + 1 < (n : ℤ) := qlt
              rw [← hbkx, hring] at hqlt
              omega
            · have hqrx : q.wr.1 < q.bk.1 := qcent.2
              rw [← hwrx, ← hbkx] at hqrx
              have hprx : p.wr.1 < p.bk.1 := hcent.2
              omega
        · have h0 : q.wk.1 = 0 := by rw [qeq, qbx]
          rw [h0] at qwx
          omega
      · rcases qor with ⟨qeq, _qhalf⟩ | ⟨qbx, _qwx⟩
        · have hwk' : q.wk.1 = (n : ℤ) - 2 := by rw [← hwkx, pwx]; omega
          have hbk' : q.bk.1 = (n : ℤ) - 1 := by rw [← hbkx, pbx]; omega
          rw [hwk', hbk'] at qeq
          omega
        · have hbk' : q.bk.1 = (n : ℤ) - 1 := by rw [← hbkx, pbx]; omega
          rw [hbk'] at qbx
          omega
    · have hbky : (n : ℤ) - 1 - p.bk.2 = q.bk.2 := by
        have hc := congrArg (fun r : Pos => r.bk.2) h
        simpa [mapPos, d4_two] using hc
      rw [hybk] at hbky
      rw [qybk] at hbky
      omega
    · have hbky : (n : ℤ) - 1 - p.bk.2 = q.bk.2 := by
        have hc := congrArg (fun r : Pos => r.bk.2) h
        simpa [mapPos, d4_three] using hc
      rw [hybk] at hbky
      rw [qybk] at hbky
      omega
    · have hwr2 : p.wr.1 = q.wr.2 := by
        have hc := congrArg (fun r : Pos => r.wr.2) h
        simpa [mapPos, d4_four] using hc
      have hbk2 : p.bk.1 = q.bk.2 := by
        have hc := congrArg (fun r : Pos => r.bk.2) h
        simpa [mapPos, d4_four] using hc
      have hrx0 : p.wr.1 = 0 := hwr2.trans qywr
      have hbx0 : p.bk.1 = 0 := hbk2.trans qybk
      have : |p.wr.1 - p.bk.1| = 0 := by simp [hrx0, hbx0, abs_zero]
      omega
    · have hwr2 : p.wr.1 = q.wr.2 := by
        have hc := congrArg (fun r : Pos => r.wr.2) h
        simpa [mapPos, d4_five] using hc
      have hbk2 : p.bk.1 = q.bk.2 := by
        have hc := congrArg (fun r : Pos => r.bk.2) h
        simpa [mapPos, d4_five] using hc
      have hrx0 : p.wr.1 = 0 := hwr2.trans qywr
      have hbx0 : p.bk.1 = 0 := hbk2.trans qybk
      have : |p.wr.1 - p.bk.1| = 0 := by simp [hrx0, hbx0, abs_zero]
      omega
    · have hwr2 : (n : ℤ) - 1 - p.wr.1 = q.wr.2 := by
        have hc := congrArg (fun r : Pos => r.wr.2) h
        simpa [mapPos, d4_six] using hc
      have hbk2 : (n : ℤ) - 1 - p.bk.1 = q.bk.2 := by
        have hc := congrArg (fun r : Pos => r.bk.2) h
        simpa [mapPos, d4_six] using hc
      have hrx : p.wr.1 = (n : ℤ) - 1 := by
        have h0 : (n : ℤ) - 1 - p.wr.1 = 0 := hwr2.trans qywr
        omega
      have hbx : p.bk.1 = (n : ℤ) - 1 := by
        have h0 : (n : ℤ) - 1 - p.bk.1 = 0 := hbk2.trans qybk
        omega
      have : |p.wr.1 - p.bk.1| = 0 := by simp [hrx, hbx, abs_zero]
      omega
    · have hwr2 : (n : ℤ) - 1 - p.wr.1 = q.wr.2 := by
        have hc := congrArg (fun r : Pos => r.wr.2) h
        simpa [mapPos, d4_seven] using hc
      have hbk2 : (n : ℤ) - 1 - p.bk.1 = q.bk.2 := by
        have hc := congrArg (fun r : Pos => r.bk.2) h
        simpa [mapPos, d4_seven] using hc
      have hrx : p.wr.1 = (n : ℤ) - 1 := by
        have h0 : (n : ℤ) - 1 - p.wr.1 = 0 := hwr2.trans qywr
        omega
      have hbx : p.bk.1 = (n : ℤ) - 1 := by
        have h0 : (n : ℤ) - 1 - p.bk.1 = 0 := hbk2.trans qybk
        omega
      have : |p.wr.1 - p.bk.1| = 0 := by simp [hrx, hbx, abs_zero]
      omega

  have canon_finite (n : ℕ) : {p : Pos | Shape n p ∧ HasDTM n 0 p}.Finite := by
    refine Set.Finite.of_injOn
      (f := fun p : Pos => (p.wk, p.wr, p.bk))
      (s := {p | Shape n p ∧ HasDTM n 0 p})
      (t := {s | OnBoard n s} ×ˢ {s | OnBoard n s} ×ˢ {s | OnBoard n s})
      ?_ ?_ ?_
    · intro p hp
      exact ⟨hp.2.1.1, hp.2.1.2.1, hp.2.1.2.2.1⟩
    · intro p hp q hq h
      simp only [Prod.mk.injEq] at h
      apply pos_ext
      · exact h.1
      · exact h.2.1
      · exact h.2.2
      · have hpfalse : p.wtm = false := by simpa [Bool.not_eq_true] using hp.1.1
        have hqfalse : q.wtm = false := by simpa [Bool.not_eq_true] using hq.1.1
        rw [hpfalse, hqfalse]
    · exact (board_finite n).prod ((board_finite n).prod (board_finite n))

  have canon_subset {n : ℕ} (hn : 3 ≤ n) :
      {p | Shape n p ∧ HasDTM n 0 p} ⊆ {p | Shape (n + 1) p ∧ HasDTM (n + 1) 0 p} := by
    intro p hp
    have hS : Shape (n + 1) p := shape_succ hn hp.1
    refine ⟨hS, shape_hasDTM (by omega) hS
      (onBoard_succ hp.2.1.1) (onBoard_succ hp.2.1.2.1) (onBoard_succ hp.2.1.2.2.1)⟩

  have canon_ssubset {n : ℕ} (hn : 3 ≤ n) :
      {p | Shape n p ∧ HasDTM n 0 p} ⊂ {p | Shape (n + 1) p ∧ HasDTM (n + 1) 0 p} := by
    refine ⟨canon_subset hn, ?_⟩
    intro hsub
    let w : Pos := ⟨(1, 2), ((n : ℤ), 0), (0, 0), false⟩
    have hwS : Shape (n + 1) w := by
      refine ⟨by simp [w], rfl, rfl, rfl, ?_, ?_, Or.inr ⟨rfl, rfl⟩⟩
      · simp [w]
      · simp [w, abs_of_nonneg (Int.natCast_nonneg n)]
        omega
    have hwH : HasDTM (n + 1) 0 w := by
      simpa [w] using offset_left_hasDTM (n + 1) (by omega) (n : ℤ) (by omega) (by omega)
    have hleft : w ∈ {p | Shape n p ∧ HasDTM n 0 p} := hsub ⟨hwS, hwH⟩
    have hon : OnBoard n w.wr := hleft.2.1.2.1
    rw [onBoard_cast] at hon
    simp [w] at hon

  have a_zero_eq (n : ℕ) (hn : 3 ≤ n) :
      A n 0 = {p : Pos | Shape n p ∧ HasDTM n 0 p}.ncard := by
    rw [A]
    symm
    refine Set.ncard_congr (fun p _hp => orbit n p) ?_ ?_ ?_
    · intro p hp
      exact ⟨p, hp.2, rfl⟩
    · intro p q hp hq horb
      have hqmem : q ∈ orbit n p := by
        have hself : q ∈ orbit n q := equivPos_refl n q
        rwa [← horb] at hself
      rcases hqmem with ⟨i, hi⟩
      exact canon_unique hn hp.1 hq.1 i hi
    · intro o ho
      rcases ho with ⟨p, hpH, rfl⟩
      obtain ⟨i, hiS⟩ := exists_shape hn hpH
      refine ⟨mapPos n i p, ⟨hiS, (hasDTM_zero_mapPos n i p).1 hpH⟩, ?_⟩
      exact orbit_mapPos n i p

  have hlt := Set.ncard_lt_ncard (canon_ssubset hn) (canon_finite (n + 1))
  rw [← a_zero_eq n hn, ← a_zero_eq (n + 1) (by omega)] at hlt
  exact hlt

def H1 : Prop := ∀ n : ℕ, 3 ≤ n → A (n + 1) 1 ≠ 0 → A n 1 < A (n + 1) 1

def H2 : Prop := ∀ n : ℕ, 3 ≤ n → A (n + 1) 2 ≠ 0 → A n 2 < A (n + 1) 2

def H3 : Prop := ∀ n : ℕ, 3 ≤ n → A (n + 1) 3 ≠ 0 → A n 3 < A (n + 1) 3

def H4 : Prop := ∀ n k : ℕ, 3 ≤ n → 4 ≤ k → A (n + 1) k ≠ 0 → A n k < A (n + 1) k

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a358339.main := by
  intro h1 h2 h3 h4 n k hn hpos
  cases k with
  | zero => exact a_zero_lt n hn
  | succ k =>
    cases k with
    | zero => exact h1 n hn hpos
    | succ k =>
      cases k with
      | zero => exact h2 n hn hpos
      | succ k =>
        cases k with
        | zero => exact h3 n hn hpos
        | succ k => exact h4 n (k + 4) hn (by omega) hpos

end OMA.R_oeis_a358339_R1
-- retrigger
