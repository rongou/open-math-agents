-- Credit: @longvvy
import OMAReductions.R_oeis_a380317_R1

open OMA.S_oeis_a380317

private theorem start_succ (a : ℕ → ℕ) (i : ℕ) :
    runStart a (i + 1) = runStart a i + a i := by
  simp [runStart, Finset.sum_range_succ]

private theorem start_mono (a : ℕ → ℕ) : Monotone (runStart a) :=
  monotone_nat_of_le_succ fun i => by rw [start_succ]; omega

private theorem index_le_start (a : ℕ → ℕ) (ha : ∀ i, 0 < a i) (i : ℕ) :
    i ≤ runStart a i := by
  induction i with
  | zero => simp
  | succ i ih =>
      rw [start_succ]
      have := ha i
      omega

private structure Prefix where
  stop : ℕ
  value : ℕ → ℕ
  rise : Bool

-- At each boundary the next run length is already present in the prefix.
private def extend (i : ℕ) (initial : Prefix) : ℕ → Prefix
  | 0 => initial
  | k + 1 =>
      let p := extend i initial k
      ⟨p.stop + p.value (i + k),
        fun n => if n ≤ p.stop then p.value n
                 else p.value p.stop + (if p.rise then n - p.stop else 0),
        !p.rise⟩

-- Keep the old prefix through run i, then use alternating slopes 0 and 1.
private theorem extend_at (a : ℕ → ℕ) (i : ℕ) (ha : ∀ n, 0 < a n)
    (hruns : ∀ j < i,
      (∀ d < a j, firstDifference a (runStart a j + d) =
        firstDifference a (runStart a j)) ∧
      firstDifference a (runStart a (j + 1)) ≠ firstDifference a (runStart a j)) :
    ∃ b, HasOwnRunLengths b ∧ (∀ n ≤ runStart a i, b n = a n) ∧
      b (runStart a i + 1) ≤ a (runStart a i) + 1 := by
  let s := runStart a i
  let initialRise : Bool := decide (i ≠ 0 ∧ firstDifference a (runStart a (i - 1)) = 0)
  let P := extend i ⟨s, a, initialRise⟩
  let b (n : ℕ) := (P n).value n
  have end_succ (k : ℕ) : (P (k + 1)).stop = (P k).stop + (P k).value (i + k) := rfl
  have rise_succ (k : ℕ) : (P (k + 1)).rise = !(P k).rise := rfl
  have value_succ (k n : ℕ) :
      (P (k + 1)).value n = if n ≤ (P k).stop then (P k).value n
        else (P k).value (P k).stop + (if (P k).rise then n - (P k).stop else 0) := rfl
  have inv (k : ℕ) : i + k ≤ (P k).stop ∧ ∀ n ≤ (P k).stop, 0 < (P k).value n := by
    induction k with
    | zero => exact ⟨by simpa [P, extend, s] using index_le_start a ha i, fun n _ => ha n⟩
    | succ k ih =>
        obtain ⟨hi, hp⟩ := ih
        constructor
        · rw [end_succ]
          have := hp (i + k) hi
          omega
        · intro n hn
          rw [value_succ]
          split
          · exact hp n ‹_›
          · have := hp (P k).stop le_rfl
            omega
  have end_mono : Monotone (fun k => (P k).stop) :=
    monotone_nat_of_le_succ fun k => by rw [end_succ]; omega
  have agree (k l : ℕ) (hkl : k ≤ l) (n : ℕ) (hn : n ≤ (P k).stop) :
      (P l).value n = (P k).value n := by
    induction l, hkl using Nat.le_induction with
    | base => rfl
    | succ l hkl ih =>
        rw [value_succ, if_pos (hn.trans (end_mono hkl))]
        exact ih
  have b_stage (k n : ℕ) (hn : n ≤ (P k).stop) : b n = (P k).value n := by
    by_cases hk : k ≤ n
    · exact agree k n hk n hn
    · exact (agree n k (by omega) n (by have := (inv n).1; omega)).symm
  have initial (n : ℕ) (hn : n ≤ s) : b n = a n := b_stage 0 n hn
  have old_start (j : ℕ) (hj : j ≤ i) : runStart b j = runStart a j := by
    unfold runStart
    apply Finset.sum_congr rfl
    intro n hn
    have hnj := Finset.mem_range.mp hn
    have his : i ≤ s := index_le_start a ha i
    exact initial n (by omega)
  have new_start (k : ℕ) : runStart b (i + k) = (P k).stop := by
    induction k with
    | zero => simpa [P, extend, s] using old_start i le_rfl
    | succ k ih =>
        rw [show i + (k + 1) = i + k + 1 by omega, start_succ, ih, end_succ,
          b_stage k (i + k) (inv k).1]
  have segment (k j : ℕ) (hj : j ≤ (P k).value (i + k)) :
      b ((P k).stop + j) =
        (P k).value (P k).stop + (if (P k).rise then j else 0) := by
    rw [b_stage (k + 1) _ (by rw [end_succ]; omega), value_succ]
    by_cases h : j = 0
    · subst j
      simp
    · rw [if_neg (by omega), Nat.add_sub_cancel_left]
  have seg_diff (k j : ℕ) (hj : j < (P k).value (i + k)) :
      firstDifference b ((P k).stop + j) = if (P k).rise then 1 else 0 := by
    unfold firstDifference
    rw [show (P k).stop + j + 1 = (P k).stop + (j + 1) by omega,
      segment k (j + 1) (by omega), segment k j hj.le]
    cases (P k).rise <;> simp
  have old_diff (n : ℕ) (hn : n + 1 ≤ s) : firstDifference b n = firstDifference a n := by
    unfold firstDifference
    rw [initial (n + 1) hn, initial n (by omega)]
  have initial_diff : firstDifference b s = if initialRise then 1 else 0 := by
    exact seg_diff 0 0 (ha i)
  refine ⟨b, ⟨fun n => (inv n).2 n (by have := (inv n).1; omega), ?_⟩, initial, ?_⟩
  · intro j
    by_cases hj : j < i
    · have hbound : runStart a (j + 1) ≤ s := start_mono a (by omega)
      have hlen : 0 < a j := ha j
      have he : runStart a (j + 1) = runStart a j + a j := start_succ a j
      have hval : b j = a j := initial j ((index_le_start a ha i).trans' (by omega))
      rw [old_start j hj.le, old_start (j + 1) (by omega), hval]
      constructor
      · intro d hd
        rw [old_diff _ (by omega), old_diff _ (by omega)]
        exact (hruns j hj).1 d hd
      · by_cases hh : j + 1 < i
        · have hh' := start_mono a (show (j + 1) + 1 ≤ i by omega)
          have hn := start_succ a (j + 1)
          have hp := ha (j + 1)
          rw [old_diff _ (by omega), old_diff _ (by omega)]
          exact (hruns j hj).2
        · have hji : j + 1 = i := by omega
          rw [hji, old_diff (runStart a j) (by omega)]
          change firstDifference b s ≠ firstDifference a (runStart a j)
          rw [initial_diff]
          have hj' : i - 1 = j := by omega
          by_cases hz : firstDifference a (runStart a j) = 0
          · simp [initialRise, show i ≠ 0 by omega, hj', hz]
          · simp [initialRise, show i ≠ 0 by omega, hj', hz, Ne.symm hz]
    · obtain ⟨k, rfl⟩ : ∃ k, j = i + k := ⟨j - i, by omega⟩
      rw [new_start k, show i + k + 1 = i + (k + 1) by omega, new_start (k + 1),
        b_stage k (i + k) (inv k).1]
      have hlen (k : ℕ) := (inv k).2 (i + k) (inv k).1
      constructor
      · intro d hd
        exact (seg_diff k d hd).trans (seg_diff k 0 (hlen k)).symm
      · rw [← Nat.add_zero (P (k + 1)).stop, seg_diff (k + 1) 0 (hlen (k + 1)),
          ← Nat.add_zero (P k).stop, seg_diff k 0 (hlen k), rise_succ]
        cases (P k).rise <;> decide
  · have h := segment 0 1 (ha i)
    change b (s + 1) = a s + (if initialRise then 1 else 0) at h
    change b (s + 1) ≤ a s + 1
    rw [h]
    apply Nat.add_le_add_left
    split <;> decide

private theorem rejects_earlier {a b : ℕ → ℕ} (ha : IsA380317 a)
    (hb : HasOwnRunLengths b) (j : ℕ) (heq : ∀ k < j, b k = a k)
    (hlt : b j < a j) : False := by
  rcases ha.2 b hb with rfl | ⟨k, hk, hklt⟩
  · exact (lt_irrefl _) hlt
  · rcases lt_trichotomy k j with hkj | rfl | hjk
    · exact (ne_of_lt hklt) (heq k hkj).symm
    · exact (lt_asymm hlt hklt)
    · exact (ne_of_gt hlt) (hk j hjk)

theorem OMA.solution : OMA.R_oeis_a380317_R1.H2 := by
  intro a ha
  have hpos := ha.1.1
  constructor
  · by_contra h
    obtain ⟨b, hb, hsame, _⟩ := extend_at (fun _ => 1) 0 (by simp) (by simp)
    have h0 : b 0 = 1 := hsame 0 (Nat.zero_le _)
    exact rejects_earlier ha hb 0 (by simp) (by have := hpos 0; omega)
  · intro n
    by_contra h
    have hex : ∃ i, n < runStart a (i + 1) :=
      ⟨n, (Nat.lt_succ_self n).trans_le (index_le_start a hpos (n + 1))⟩
    let i := Nat.find hex
    have hright : n < runStart a (i + 1) := Nat.find_spec hex
    have hleft : runStart a i ≤ n := by
      cases hi : i with
      | zero => simp [runStart]
      | succ j =>
          exact Nat.le_of_not_gt (Nat.find_min hex (show j < Nat.find hex by change j < i; omega))
    have hd : n - runStart a i < a i := by
      rw [start_succ] at hright
      omega
    have he := (ha.1.2 i).1 (n - runStart a i) hd
    rw [show runStart a i + (n - runStart a i) = n by omega] at he
    obtain ⟨b, hb, hsame, hnext⟩ := extend_at a i hpos (fun j _ => ha.1.2 j)
    apply rejects_earlier ha hb (runStart a i + 1) (fun j hj => hsame j (by omega))
    unfold firstDifference at he
    omega
