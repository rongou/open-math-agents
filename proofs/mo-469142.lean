import OMAStatements.S_mo_469142

open OMA.S_mo_469142

theorem OMA.solution : type_of% @OMA.S_mo_469142.main := by
  intro m n
  induction n with
  | zero =>
    intro sep last c
    classical
    refine ⟨if ∀ a, c a = 0 then {[]} else ∅, ?_, ?_⟩
    · intro w
      simp only [Accepted, List.length_eq_zero_iff]
      split_ifs with h
      · simp only [Finset.mem_singleton]
        constructor
        · rintro rfl
          exact ⟨rfl, fun a => by simp [h a], trivial⟩
        · rintro ⟨h1, _, _⟩
          exact h1
      · simp only [Finset.notMem_empty, false_iff]
        rintro ⟨rfl, h2, _⟩
        exact h (fun a => by simpa using (h2 a).symm)
    · simp only [enumerate]
      split_ifs <;> simp
  | succ n ih =>
    intro sep last c
    classical
    choose W hW hc using fun a : Fin m => ih sep (some a) (Lower c a)
    refine ⟨(Finset.univ.filter (fun a => 0 < c a ∧ Allowed sep last a)).biUnion
      (fun a => (W a).image (List.cons a)), ?_, ?_⟩
    · intro w
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨a, ⟨hca, hal⟩, t, ht, rfl⟩
        rw [hW] at ht
        obtain ⟨hl, hcnt, hsep⟩ := ht
        refine ⟨by simp [hl], fun b => ?_, ⟨hal, hsep⟩⟩
        have hb := hcnt b
        by_cases h : b = a
        · subst h
          simp only [Lower, if_true, ite_true] at hb
          simp [hb]
          omega
        · simp only [Lower, if_neg h] at hb
          simp [List.count_cons, hb, Ne.symm h]
      · rintro ⟨hl, hcnt, hsep⟩
        cases w with
        | nil => simp at hl
        | cons a t =>
          obtain ⟨hal, hsep'⟩ := hsep
          have hca : 0 < c a := by
            rw [← hcnt a]
            simp [List.count_cons]
          refine ⟨a, ⟨hca, hal⟩, t, ?_, rfl⟩
          rw [hW]
          refine ⟨by simpa using hl, fun b => ?_, hsep'⟩
          have hb := hcnt b
          by_cases h : b = a
          · subst h
            simp only [Lower, if_true, ite_true]
            simp at hb
            omega
          · simp only [Lower, if_neg h]
            simpa [List.count_cons, Ne.symm h] using hb
    · rw [Finset.card_biUnion]
      · rw [enumerate]
        apply Finset.sum_congr (by ext; simp)
        intro a _
        rw [Finset.card_image_of_injective _ (List.cons_injective), hc]
      · intro x _ y _ hxy
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro w hx hy
        simp only [Finset.mem_image] at hx hy
        obtain ⟨t, _, rfl⟩ := hx
        obtain ⟨s, _, hs⟩ := hy
        exact hxy (List.cons.inj hs).1.symm
