import OMAReductions.R_oeis_a387889_R1

-- Credit: @longvvy

open OMA.S_oeis_a387889

private theorem powersInWindow {n : ℕ} (hl : 1331 ≤ n) (hu : n ≤ 2197)
    (hp : PerfectPower n) :
    n ∈ [1331, 1369, 1444, 1521, 1600, 1681, 1728, 1764, 1849, 1936,
      2025, 2048, 2116, 2187, 2197] := by
  obtain ⟨b, e, hb, he, rfl⟩ := hp
  have bb : b < 47 := by
    by_contra! h
    have hs := Nat.pow_le_pow_left h 2
    have ht := Nat.pow_le_pow_right (show 0 < b by omega) he
    norm_num at hs
    omega
  have ee : e < 12 := by
    by_contra! h
    have hs := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h
    have ht := Nat.pow_le_pow_left hb e
    norm_num at hs
    omega
  have table : ∀ (i : Fin 47) (j : Fin 12),
      1331 ≤ i.val ^ j.val → i.val ^ j.val ≤ 2197 →
      i.val ^ j.val ∈ ([1331, 1369, 1444, 1521, 1600, 1681, 1728, 1764, 1849,
        1936, 2025, 2048, 2116, 2187, 2197] : List ℕ) := by decide
  exact table ⟨b, bb⟩ ⟨e, ee⟩ hl hu

theorem OMA.solution : OMA.R_oeis_a387889_R1.H1 := by
  change DescentTo 10
  have pp1369 : PerfectPower 1369 := ⟨37, 2, by decide, by decide, by decide⟩
  have pp2187 : PerfectPower 2187 := ⟨3, 7, by decide, by decide, by decide⟩
  refine ⟨1331, 2187, 38, by decide, by decide, ?_, ?_, ?_⟩
  · refine ⟨by decide, by decide, by decide,
      ⟨11, 3, by decide, by decide, by decide⟩, pp1369, ?_⟩
    intro n h₁ h₂ hp
    have h := powersInWindow (by omega) (by omega) hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    omega
  · refine ⟨by decide, by decide, by decide, pp2187,
      ⟨13, 3, by decide, by decide, by decide⟩, ?_⟩
    intro n h₁ h₂ hp
    have h := powersInWindow (by omega) (by omega) hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    omega
  · intro n hlo hhi g hg
    obtain ⟨hnOdd, hentOdd, hgPos, hnPower, hentPower, hnone⟩ := hg
    have hEnd : n + g ≤ 2187 := by
      by_contra! hh
      exact hnone 2187 hhi hh pp2187
    have hs := powersInWindow (by omega) (by omega) hnPower
    have ht := powersInWindow (by omega) (by omega) hentPower
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ht
    have ho := Nat.odd_iff.mp hnOdd
    have he := Nat.odd_iff.mp hentOdd
    have hStarts : n = 1369 ∨ n = 1521 ∨ n = 1681 ∨ n = 1849 ∨ n = 2025 := by omega
    rcases hStarts with rfl | rfl | rfl | rfl | rfl
    · exact hnone 1444 (by decide) (by omega) ⟨38, 2, by decide, by decide, by decide⟩
    · exact hnone 1600 (by decide) (by omega) ⟨40, 2, by decide, by decide, by decide⟩
    · exact hnone 1728 (by decide) (by omega) ⟨12, 3, by decide, by decide, by decide⟩
    · exact hnone 1936 (by decide) (by omega) ⟨44, 2, by decide, by decide, by decide⟩
    · exact hnone 2048 (by decide) (by omega) ⟨2, 11, by decide, by decide, by decide⟩
