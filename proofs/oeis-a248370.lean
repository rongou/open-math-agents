import OMAStatements.S_oeis_a248370

open OMA.S_oeis_a248370

theorem OMA.solution : type_of% @OMA.S_oeis_a248370.main := by
  intro a ha n
  obtain ⟨h0, h1, hs⟩ := ha
  have key : ∀ m, 1 ≤ m → (a m).Prime ∧ 3 ≤ a m := by
    intro m hm
    induction m with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [h1]
        exact ⟨Nat.prime_three, le_refl 3⟩
      · obtain ⟨hp, hlt, _⟩ := (hs k hk).1
        have := (ih hk).2
        exact ⟨hp, by omega⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun _ => by rw [h0, h1], fun h => ?_⟩
    exfalso
    apply h
    rw [h0]
    exact Nat.prime_three
  · obtain ⟨hpa, h3⟩ := key n hn
    have hodd := hpa.eq_two_or_odd
    obtain ⟨⟨hp, hlt, hmod⟩, hmin⟩ := hs n hn
    have hpodd := hp.eq_two_or_odd
    constructor
    · intro hq
      have hle : a (n + 1) ≤ a n + 2 := by
        apply hmin
        refine ⟨hq, by omega, ?_⟩
        rw [Nat.mod_eq_sub_mod (by omega), show a n + 2 - a n = 2 by omega,
          Nat.mod_eq_of_lt (by omega)]
        exact Nat.prime_two
      omega
    · intro hq
      by_contra hc
      push_neg at hc
      rcases Nat.lt_or_ge (a (n + 1)) (2 * a n) with hlt2 | hge
      · have hm : a (n + 1) % a n = a (n + 1) - a n := by
          rw [Nat.mod_eq_sub_mod (by omega)]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hm] at hmod
        have hd := hmod.eq_two_or_odd
        have h2 : a (n + 1) = a n + 2 := by omega
        rw [← h2] at hq
        exact hq hp
      · omega
