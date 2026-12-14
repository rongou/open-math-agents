import OMAStatements.S_oeis_a065306

open OMA.S_oeis_a065306

theorem OMA.solution : type_of% @OMA.S_oeis_a065306.main := by
  classical
  intro g
  have o (v : ℕ) : ∃ k, valid k ∧ value k = v := by
    obtain ⟨p, q, hp, hq, hsum⟩ := g (2 * (v + 3)) (by omega) ⟨v + 3, by omega⟩
    have hp2 := hp.two_le
    have hq2 := hq.two_le
    have hpodd := hp.eq_two_or_odd
    have hqodd := hq.eq_two_or_odd
    rcases le_total q p with h | h
    · exact ⟨Nat.pair p q, by simpa [valid] using
        (show p.Prime ∧ q.Prime ∧ 2 < q ∧ q ≤ p from ⟨hp, hq, by omega, h⟩),
        by simp [value]; omega⟩
    · exact ⟨Nat.pair q p, by simpa [valid] using
        (show q.Prime ∧ p.Prime ∧ 2 < p ∧ p ≤ q from ⟨hq, hp, by omega, h⟩),
        by simp [value]; omega⟩
  let p (v : ℕ) := Nat.find (o v)
  have s (v : ℕ) : valid (p v) ∧ value (p v) = v := Nat.find_spec (o v)
  have f (v : ℕ) : firstOccurrence (p v) := by
    refine ⟨(s v).1, fun j hj hv he => Nat.find_min (o v) hj ?_⟩
    exact ⟨hv, he.trans (s v).2⟩
  have hinf : (Set.ofPred firstOccurrence).Infinite := by
    have i : Function.Injective p := fun x y h =>
      (s x).2.symm.trans ((congrArg value h).trans (s y).2)
    exact (Set.infinite_range_of_injective i).mono (by rintro _ ⟨v, rfl⟩; exact f v)
  have b : Function.Bijective (fun n => value (Nat.nth firstOccurrence n)) := by
    constructor
    · intro x y h
      apply Nat.nth_injective hinf
      have a := Nat.nth_mem_of_infinite hinf x
      have c := Nat.nth_mem_of_infinite hinf y
      apply le_antisymm
      · exact le_of_not_gt fun hlt => a.2 _ hlt c.1 h.symm
      · exact le_of_not_gt fun hlt => c.2 _ hlt a.1 h
    · intro v
      obtain ⟨n, _, hn⟩ := Nat.exists_lt_card_nth_eq (p := firstOccurrence) (x := p v) (f v)
      exact ⟨n, (congrArg value hn).trans (s v).2⟩
  have q : Function.Bijective a065306 :=
    Equiv.pnatEquivNat.symm.bijective.comp (b.comp Equiv.pnatEquivNat.bijective)
  exact ⟨q, Function.leftInverse_invFun q.1, Function.rightInverse_invFun q.2⟩
