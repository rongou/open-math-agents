import OMAStatements.S_oeis_a268494

open OMA.S_oeis_a268494 Finset

private theorem next_fresh (i : ℕ) : a (i+1) ∉ (state i).2 := by
  let s := (state i).2
  let v := (state i).1
  have hn : (candidates v s).Nonempty := by
    obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (s.sup id + v^2 + 1)
    refine ⟨p-v^2, ?_, ?_⟩
    · intro h
      have : p-v^2 ≤ s.sup id := Finset.le_sup (f := id) h
      omega
    · rwa [Nat.add_sub_cancel' (by omega)]
  exact (Nat.sInf_mem hn).1

private theorem seq_inj : Function.Injective a := by
  have mono : Monotone (fun i => (state i).2) := monotone_nat_of_le_succ fun i => subset_insert _ _
  have mem (i : ℕ) : a i ∈ (state i).2 := by cases i <;> simp [a, state]
  have ne {i j : ℕ} (h : i < j) : a i ≠ a j := by
    obtain ⟨k,rfl⟩ : ∃ k, j = k + 1 := ⟨j-1, by omega⟩
    intro e
    exact next_fresh k (e ▸ mono (by omega) (mem i))
  intro i j e
  rcases lt_trichotomy i j with h|h|h
  exacts [(ne h e).elim, h, (ne h e.symm).elim]

theorem OMA.solution : type_of% @OMA.S_oeis_a268494.main := by
  have fresh (i : ℕ) : ∀ j < i, a j ≠ a i := fun _ hj e => hj.ne (seq_inj e)
  constructor
  · rintro ⟨_,hs⟩ i
    constructor
    · intro h
      refine ⟨fresh i, fun x hx => ?_⟩
      obtain ⟨k,rfl⟩ := hs x
      refine ⟨k, ?_, rfl⟩
      rcases lt_trichotomy k i with hk|rfl|hk
      exacts [hk, by omega, (Nat.lt_asymm hx (h k hk)).elim]
    · rintro ⟨_, hm⟩ j hj
      by_contra! hh
      obtain ⟨k,hk,he⟩ := hm (a j) (by have := fresh j i hj; omega)
      have := seq_inj he
      omega
  · constructor
    · rintro hfin ⟨_,hs⟩
      obtain ⟨B,hB⟩ := Set.finite_iff_bddAbove.mp hfin
      let s := (range (B+1)).image a
      obtain ⟨u,hu⟩ := Infinite.exists_notMem_finset s
      let v := sInf {z : ℕ | z ∉ s}
      have hv : v ∉ s := Nat.sInf_mem (s := {z | z ∉ s}) ⟨u,hu⟩
      obtain ⟨j,he⟩ := hs v
      have hj : B < j := by
        by_contra! h
        exact hv (he ▸ mem_image_of_mem a (mem_range.2 (by omega)))
      have hm : isMex j := by
        refine ⟨fresh j, fun x hx => ?_⟩
        have hxmem : x ∈ s := by
          by_contra h
          have hu' : v ≤ x := Nat.sInf_le h
          omega
        obtain ⟨k,hk,hke⟩ := mem_image.mp hxmem
        have := mem_range.mp hk
        exact ⟨k, by omega, hke⟩
      exact (Nat.not_le_of_gt hj) (hB hm)
    · intro h
      obtain ⟨u,hu⟩ : ∃ u, ∀ j, a j ≠ u := by simpa [Function.Surjective] using fun hs => h ⟨seq_inj,hs⟩
      apply ((Set.finite_Iic u).preimage seq_inj.injOn).subset
      intro i hi
      change a i ≤ u
      by_contra! hgt
      obtain ⟨j,_,he⟩ := hi.2 u hgt
      exact hu j he

