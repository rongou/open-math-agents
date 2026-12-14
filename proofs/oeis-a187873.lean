import OMAStatements.S_oeis_a187873

theorem OMA.solution : type_of% @OMA.S_oeis_a187873.main := by
  have c : ∀ m, 2 < m → m.Prime → ¬(m + 1).Prime := fun m h p q => by
    rcases p.eq_two_or_odd with _ | _ <;> rcases q.eq_two_or_odd with _ | _ <;> omega
  have k : ∀ n, 1 < n → n ^ 2 + 3 ≤ OMA.S_oeis_a187873.a n ∧
      (OMA.S_oeis_a187873.a n = n ^ 2 + 3 → (n ^ 2 + 1).Prime ∧ (n ^ 2 + 3).Prime) := by
    intro n hn
    have hi : {p | p.Prime ∧ n ^ 2 < p}.Infinite := Set.infinite_of_not_bddAbove fun ⟨m, hm⟩ => by
      obtain ⟨p, h, q⟩ := Nat.exists_infinite_primes (m + n ^ 2 + 1)
      exact absurd (hm ⟨q, by omega⟩) (by omega)
    obtain ⟨p0, _⟩ := Nat.nth_mem_of_infinite hi 0
    obtain ⟨p1, _⟩ := Nat.nth_mem_of_infinite hi 1
    have := Nat.nth_strictMono hi zero_lt_one
    have : 4 ≤ n ^ 2 := by nlinarith
    unfold OMA.S_oeis_a187873.a
    generalize Nat.nth (fun p => p.Prime ∧ n ^ 2 < p) 0 = x at *
    generalize Nat.nth (fun p => p.Prime ∧ n ^ 2 < p) 1 = y at *
    refine ⟨?_, fun e => ?_⟩
    · by_contra
      obtain rfl : y = x + 1 := by omega
      exact c x (by omega) p0 p1
    · subst e
      obtain rfl | rfl : x = n ^ 2 + 1 ∨ x = n ^ 2 + 2 := by omega
      · exact ⟨p0, p1⟩
      · exact (c _ (by omega) p0 p1).elim
  refine ⟨fun n h => (k n h).1, fun n h => ⟨(k n h).2, fun ⟨p, q⟩ => ?_⟩⟩
  have := Nat.nth_count (p := fun p => p.Prime ∧ n ^ 2 < p) (n := n ^ 2 + 3) ⟨q, by omega⟩
  rw [Nat.count_succ, Nat.count_succ, Nat.count_iff_forall_not.2] at this
  · simpa [OMA.S_oeis_a187873.a, p, c _ (by nlinarith) p] using this
  · rintro m _ ⟨_, _⟩
    omega
