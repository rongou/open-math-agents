import OMAStatements.S_oeis_a147301

open OMA.S_oeis_a147301

namespace OMA.P_oeis_a147301

lemma score_symm (n m : ℕ) (h : m ≤ n) : score n (n - m) = score n m := by
  unfold score
  rw [Nat.sub_sub_self h]
  congr 1
  ring

end OMA.P_oeis_a147301

theorem OMA.solution : type_of% @OMA.S_oeis_a147301.main := by
  intro n hn
  have hs : (candidates n).Nonempty := ⟨1, by
    simp only [candidates, Finset.mem_Icc]
    omega⟩
  obtain ⟨m0, hm0, hbest⟩ := Finset.exists_mem_eq_sup _ hs (score n)
  set t := (candidates n).filter (fun m => score n m = (candidates n).sup (score n)) with ht
  have htne : t.Nonempty := ⟨m0, by
    rw [ht, Finset.mem_filter]
    exact ⟨hm0, hbest.symm⟩⟩
  have ha : a n = t.min' htne := dif_pos htne
  have hmem : t.min' htne ∈ (candidates n).filter
      (fun m => score n m = (candidates n).sup (score n)) := Finset.min'_mem _ _
  obtain ⟨hc, hsc⟩ := Finset.mem_filter.mp hmem
  simp only [candidates, Finset.mem_Icc] at hc
  rw [ha]
  have hn2 : n / 2 < n := by omega
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro m hm1 hm2
    rw [hsc]
    by_cases hmh : m ≤ n / 2
    · exact Finset.le_sup (f := score n) (by simp only [candidates, Finset.mem_Icc]; omega)
    · rw [← OMA.P_oeis_a147301.score_symm n m (by omega)]
      exact Finset.le_sup (f := score n) (by simp only [candidates, Finset.mem_Icc]; omega)
  · intro m hm1 hm2 heq
    by_cases hmh : m ≤ n / 2
    · apply Finset.min'_le
      rw [ht, Finset.mem_filter]
      refine ⟨by simp only [candidates, Finset.mem_Icc]; omega, ?_⟩
      rw [heq, hsc]
    · omega
