import OMAStatements.S_oeis_a339415

open OMA.S_oeis_a339415

theorem OMA.solution : type_of% @OMA.S_oeis_a339415.main := by
  classical
  intro gold p q hpq
  rcases hpq with ⟨hp, hpp, hqp, hpq, _, hd⟩
  obtain ⟨a, ha⟩ := hpp.odd_of_ne_two (by omega)
  obtain ⟨b, hb⟩ := hqp.odd_of_ne_two (by omega)
  have he : Even ((p + q) / 2) := by
    refine ⟨(p + q) / 4, ?_⟩
    omega
  have hr : 4 ≤ (p + q) / 2 := by omega
  refine ⟨he, hr, ?_⟩
  let r := (p + q) / 2
  have hrr : r = 2 * (r / 2) := by
    obtain ⟨k, hk⟩ := he
    change (p + q) / 2 = k + k at hk
    dsimp [r]
    omega
  have hm : 2 ≤ r / 2 := by
    change 4 ≤ r at hr
    omega
  obtain ⟨s, t, hs, ht, hst⟩ := gold (r / 2) hm
  have hsum : s + t = r := by omega
  have hex : ∃ u : ℕ, u ≤ r / 2 ∧ u.Prime ∧ (r - u).Prime := by
    by_cases h : s ≤ t
    · exact ⟨s, by omega, hs, by convert ht using 1 <;> omega⟩
    · exact ⟨t, by omega, ht, by convert hs using 1 <;> omega⟩
  obtain ⟨u, hu, hup, hup'⟩ := hex
  have hmem : u ∈ (Finset.range (r / 2 + 1)).filter
      (fun s => s.Prime ∧ (r - s).Prime) := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hup, hup'⟩
  intro hn
  unfold row at hn
  have hlen := congrArg List.length hn
  simp only [List.length_mergeSort, List.length_map, List.length_nil] at hlen
  have hl : ((Finset.range (r / 2 + 1)).filter
      (fun s => s.Prime ∧ (r - s).Prime)).toList = [] :=
    List.length_eq_zero_iff.mp hlen
  have hml := Finset.mem_toList.mpr hmem
  rw [hl] at hml
  exact List.not_mem_nil hml
