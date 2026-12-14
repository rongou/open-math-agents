import OMAStatements.S_oeis_a193258

namespace OMA.S_oeis_a193258

private theorem missing_spec (s : Finset ℕ) :
    0 < firstMissing s ∧ firstMissing s ∉ covered s := by
  classical
  unfold firstMissing
  exact Nat.find_spec (p := fun n => 0 < n ∧ n ∉ covered s) _

private theorem covered_below_missing {s : Finset ℕ} {n : ℕ}
    (hn : 0 < n) (hlt : n < firstMissing s) : n ∈ covered s := by
  classical
  unfold firstMissing at hlt
  by_contra h
  exact Nat.find_min _ hlt ⟨hn, h⟩

private theorem one_sub_mem_candidates {s : Finset ℕ} {last : ℕ}
    (hOne : 1 ∈ s) (hLast : last + 1 < 2 * firstMissing s) :
    2 * firstMissing s - 1 ∈ candidates s last := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, 1, hOne, ?_⟩
  omega

private theorem next_mem_candidates {s : Finset ℕ} {last : ℕ}
    (h : (candidates s last).Nonempty) : next s last ∈ candidates s last := by
  let cs := candidates s last
  let best := cs.filter fun c => worth s c = cs.sup (worth s)
  obtain ⟨i, hi, hiEq⟩ := Finset.exists_mem_eq_sup cs h (worth s)
  have hb : best.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hiEq.symm⟩⟩
  obtain ⟨j, hj, hjEq⟩ := Finset.exists_mem_eq_sup best hb id
  change best.sup id ∈ cs
  rw [hjEq]
  exact (Finset.mem_filter.mp hj).1

private theorem covered_insert {s : Finset ℕ} {c n : ℕ}
    (h : n ∈ covered s) : n ∈ covered (insert c s) := by
  obtain ⟨hn, x, hx, y, hy, hxy⟩ := h
  exact ⟨hn, x, Finset.mem_insert_of_mem hx, y, Finset.mem_insert_of_mem hy, hxy⟩

private theorem firstMissing_lt_of_candidate {s : Finset ℕ} {last c : ℕ}
    (hc : c ∈ candidates s last) : firstMissing s < firstMissing (insert c s) := by
  have hnew := missing_spec (insert c s)
  by_contra! hle
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hnew.2 (covered_insert (covered_below_missing hnew.1 hlt))
  · obtain ⟨_, _, x, hx, hxc⟩ := Finset.mem_filter.mp hc
    apply hnew.2
    rw [heq]
    exact ⟨(missing_spec s).1, x, Finset.mem_insert_of_mem hx, c, Finset.mem_insert_self c s, hxc⟩

private theorem stage_invariants (t : ℕ) :
    1 ∈ (stage t).1 ∧ (stage t).2 + 1 < 2 * firstMissing (stage t).1 := by
  induction t with
  | zero =>
    change 1 ∈ ({1} : Finset ℕ) ∧ 1 + 1 < 2 * firstMissing {1}
    have hm := missing_spec ({1} : Finset ℕ)
    have hcovered : 1 ∈ covered ({1} : Finset ℕ) := by
      exact ⟨by decide, 1, by simp, 1, by simp, by decide⟩
    have hne : firstMissing ({1} : Finset ℕ) ≠ 1 := by
      intro h
      rw [h] at hm
      exact hm.2 hcovered
    exact ⟨by simp, by omega⟩
  | succ t ih =>
    let s := (stage t).1
    let c := next s (stage t).2
    have hc : c ∈ candidates s (stage t).2 :=
      next_mem_candidates ⟨_, one_sub_mem_candidates ih.1 ih.2⟩
    have hprogress := firstMissing_lt_of_candidate hc
    have hbound : c ≤ 2 * firstMissing s :=
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1).2
    change 1 ∈ insert c s ∧ c + 1 < 2 * firstMissing (insert c s)
    exact ⟨Finset.mem_insert_of_mem ih.1, by omega⟩

private theorem stage_lt_missing (t : ℕ) : t < firstMissing (stage t).1 := by
  induction t with
  | zero => exact (missing_spec _).1
  | succ t ih =>
    have h := stage_invariants t
    have hc := next_mem_candidates ⟨_, one_sub_mem_candidates h.1 h.2⟩
    have hp : firstMissing (stage t).1 < firstMissing (stage (t + 1)).1 :=
      firstMissing_lt_of_candidate hc
    omega

private theorem mem_S_of_mem_stage {t x : ℕ} (h : x ∈ (stage t).1) : x ∈ S := by
  induction t with
  | zero =>
    obtain rfl : x = 1 := by simpa [stage] using h
    exact ⟨1, by decide, rfl⟩
  | succ t ih =>
    change x ∈ insert (a (t + 1 + 1)) (stage t).1 at h
    rcases Finset.mem_insert.mp h with h | h
    · exact ⟨t + 1 + 1, by omega, h.symm⟩
    · exact ih h

end OMA.S_oeis_a193258

theorem OMA.solution : type_of% @OMA.S_oeis_a193258.main := by
  intro n hn heven
  obtain ⟨m, hm⟩ := heven
  have hmpos : 0 < m := by omega
  obtain ⟨_, x, hx, y, hy, hxy⟩ := OMA.S_oeis_a193258.covered_below_missing
    hmpos (OMA.S_oeis_a193258.stage_lt_missing m)
  exact ⟨x, OMA.S_oeis_a193258.mem_S_of_mem_stage hx,
    y, OMA.S_oeis_a193258.mem_S_of_mem_stage hy, by omega⟩
