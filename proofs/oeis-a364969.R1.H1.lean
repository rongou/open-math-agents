import OMAReductions.R_oeis_a364969_R1

namespace OMA.A364969H1

open OMA.S_oeis_a364969

private def next (m : ℕ) : ℕ :=
  if m = 0 then 1
  else if (m + 1) % 2 = 0 then (pre m).getD ((pre m).getLastD 0 - 1) 0
  else (pre m).count ((pre m).getLastD 0)

private theorem pre_succ (m : ℕ) : pre (m + 1) = pre m ++ [next m] := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rfl
  · simp only [pre, next, if_neg hm.ne']
    split_ifs <;> rfl

private theorem pre_length (m : ℕ) : (pre m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [pre_succ, ih]

private theorem a_succ (m : ℕ) : a (m + 1) = next m := by
  unfold a
  rw [pre_succ, List.getD_append_right _ _ _ _ (by simp [pre_length])]
  simp [pre_length]

private theorem last_pre {m : ℕ} (hm : 1 ≤ m) : (pre m).getLastD 0 = a m := by
  obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
  simp [pre_succ, a_succ]

private theorem odd_readout {m : ℕ} (hm : 1 ≤ m) (ho : (m + 1) % 2 ≠ 0) :
    a (m + 1) = (pre m).count (a m) := by
  rw [a_succ, next, if_neg (by omega : m ≠ 0), if_neg ho, last_pre hm]

/-- A valid even lookup selects an element of the previous prefix. -/
private theorem even_old {m : ℕ} (hm : 1 ≤ m) (he : (m + 1) % 2 = 0)
    (hbound : ∀ x ∈ pre m, x ≤ m) : next m ∈ pre m := by
  obtain ⟨i, hi⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
  have hlast : (pre m).getLastD 0 ∈ pre m := by
    rw [hi, pre_succ]
    simp
  have hi' : (pre m).getLastD 0 - 1 < (pre m).length := by
    have h := hbound _ hlast
    rw [pre_length]
    omega
  simpa only [next, if_neg (by omega : m ≠ 0), if_pos he, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi', Option.getD_some] using List.getElem_mem hi'

/-- The prefix invariant only needs an upper bound on the stored values. -/
private theorem prefix_bound (m : ℕ) : ∀ x ∈ pre m, x ≤ m := by
  induction m with
  | zero => simp [pre]
  | succ m ih =>
    rw [pre_succ]
    simp only [List.mem_append, List.mem_singleton]
    rintro x (hx | rfl)
    · exact (ih x hx).trans (Nat.le_succ m)
    by_cases hm : m = 0
    · subst m
      decide
    by_cases he : (m + 1) % 2 = 0
    · exact (ih _ (even_old (by omega) he ih)).trans (Nat.le_succ m)
    · have hc := List.count_le_length (l := pre m) (a := (pre m).getLastD 0)
      simpa [next, if_neg hm, if_neg he, pre_length] using hc.trans
        (show (pre m).length ≤ m + 1 by simp [pre_length])

private theorem count_step (m x : ℕ) :
    (pre (m + 1)).count x = (pre m).count x + if a (m + 1) = x then 1 else 0 := by
  rw [pre_succ, a_succ, List.count_append]
  by_cases h : next m = x <;> simp [h]

private theorem no_odd_one {n : ℕ} (hn : 3 ≤ n) (ho : n % 2 ≠ 0) : a n ≠ 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have he : a (m + 1) ∈ pre m := by
    rw [a_succ]
    exact even_old (by omega) (by omega) (prefix_bound m)
  have hp := List.count_pos_iff.mpr he
  rw [odd_readout (m := m + 1) (by omega) ho, count_step, if_pos rfl]
  omega

private theorem count_ones (m : ℕ) :
    (pre m).count 1 = ((Finset.range m).filter (fun i => a (i + 1) = 1)).card := by
  induction m with
  | zero => simp [pre]
  | succ m ih =>
    rw [count_step, ih, Finset.range_add_one, Finset.filter_insert]
    by_cases h : a (m + 1) = 1
    · rw [if_pos h, if_pos h, Finset.card_insert_of_notMem (by simp)]
    · rw [if_neg h, if_neg h, add_zero]

end OMA.A364969H1

open OMA.S_oeis_a364969 OMA.A364969H1 in
theorem OMA.solution : OMA.R_oeis_a364969_R1.H1 := by
  classical
  intro hi k hk
  by_cases hk1 : k = 1
  · subst k
    exact ⟨1, le_rfl, rfl⟩
  have hex : ∃ m, k ≤ (pre m).count 1 := by
    obtain ⟨s, hs, hcard⟩ := hi.exists_subset_card_eq k
    have hpos (i : ℕ) (hi : i ∈ s) : 1 ≤ i := by
      have he : a i = 1 := hs hi
      rcases i with _ | i
      · simp [a, pre] at he
      · omega
    refine ⟨s.sup id, ?_⟩
    rw [count_ones, ← hcard]
    apply Finset.card_le_card_of_injOn (fun i => i - 1)
    · intro i hi
      have hle : i ≤ s.sup id := Finset.le_sup (f := id) hi
      have hp := hpos i hi
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
      exact ⟨by omega, by rw [show i - 1 + 1 = i by omega]; exact hs hi⟩
    · intro i hi j hj h
      have hp := hpos i hi
      have hq := hpos j hj
      change i - 1 = j - 1 at h
      omega
  let n := Nat.find hex
  have hn : k ≤ (pre n).count 1 := Nat.find_spec hex
  have hn2 : 2 ≤ n := by
    have hc := List.count_le_length (a := (1 : ℕ)) (l := pre n)
    rw [pre_length] at hc
    omega
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hl : (pre m).count 1 < k := Nat.lt_of_not_ge (Nat.find_min hex (show m < n by omega))
  rw [hm, count_step] at hn
  have ha : a (m + 1) = 1 := by
    by_contra hn'
    rw [if_neg hn', add_zero] at hn
    omega
  have he : (m + 1) % 2 = 0 := by
    by_contra ho
    exact no_odd_one (by omega) ho ha
  have hcnt : (pre (m + 1)).count 1 = k := by
    rw [if_pos ha] at hn
    rw [count_step, if_pos ha]
    omega
  exact ⟨m + 2, by omega, (odd_readout (by omega) (by omega)).trans
    (show (pre (m + 1)).count (a (m + 1)) = k by rw [ha, hcnt])⟩
