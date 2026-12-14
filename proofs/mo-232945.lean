import OMAStatements.S_mo_232945

open OMA.S_mo_232945

private def consEmb (w : V) : List V ↪ List V :=
  ⟨List.cons w, fun _ _ h => (List.cons.inj h).2⟩

private def paths (t : V) : ℕ → V → Finset V → Finset (List V)
  | 0, v, _ => if v = t then {[]} else ∅
  | k+1, v, S => (S.filter (fun w => adj v w = true)).biUnion
      (fun w => (paths t k w (S.erase w)).map (consEmb w))

private theorem paths_mem (t : V) (k : ℕ) (v : V) (S : Finset V) (l : List V) :
    l ∈ paths t k v S ↔ l.length = k ∧ l.Nodup ∧
      (∀ a ∈ l, a ∈ S) ∧ route t v l := by
  induction k generalizing v S l with
  | zero =>
    cases l <;> by_cases h : v = t <;> simp [paths, h, route]
  | succ k ih =>
    cases l with
    | nil => simp [paths, consEmb, Finset.mem_map]
    | cons w ws =>
      rw [paths, Finset.mem_biUnion]
      constructor
      · rintro ⟨a, ha, hmem⟩
        obtain ⟨xs, hxs, he⟩ := Finset.mem_map.mp hmem
        change a :: xs = w :: ws at he
        obtain ⟨rfl, rfl⟩ := List.cons.inj he
        obtain ⟨hw, hadj⟩ := Finset.mem_filter.mp ha
        obtain ⟨hl, hn, hs, hr⟩ := (ih _ _ _).mp hxs
        refine ⟨by simpa using hl, List.nodup_cons.mpr ⟨?_, hn⟩, ?_, hadj, hr⟩
        · intro hm
          exact (Finset.mem_erase.mp (hs _ hm)).1 rfl
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hw
          · exact (Finset.mem_erase.mp (hs _ hx)).2
      · rintro ⟨hl, hn, hs, hadj, hr⟩
        obtain ⟨hn, hn'⟩ := List.nodup_cons.mp hn
        refine ⟨w, Finset.mem_filter.mpr ⟨hs w (by simp), hadj⟩,
          Finset.mem_map.mpr ⟨ws, (ih _ _ _).mpr ⟨by simpa using hl, hn', ?_, hr⟩, rfl⟩⟩
        intro x hx
        exact Finset.mem_erase.mpr ⟨fun he => hn (he ▸ hx), hs x (List.mem_cons_of_mem _ hx)⟩

private theorem paths_card (t : V) (k : ℕ) (v : V) (S : Finset V) :
    (paths t k v S).card = count t k v S := by
  induction k generalizing v S with
  | zero => by_cases h : v = t <;> simp [paths, count, h]
  | succ k ih =>
    rw [paths, count, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro w hw
      rw [Finset.card_map, ih]
    · intro a ha b hb hab
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro l hl hl'
      obtain ⟨xs, _, hxs⟩ := Finset.mem_map.mp hl
      obtain ⟨ys, _, hys⟩ := Finset.mem_map.mp hl'
      exact hab (List.cons.inj (hxs.trans hys.symm)).1

theorem OMA.solution : type_of% @OMA.S_mo_232945.main := by
  intro s t
  rw [← paths_card]
  have h : {l : List V | l.length = 49 ∧ (s :: l).Nodup ∧ route t s l} =
      (paths t 49 s (Finset.univ.erase s) : Set (List V)) := by
    ext l
    simp only [Set.mem_setOf_eq, Finset.mem_coe, paths_mem, List.nodup_cons,
      Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨hl, ⟨hn, hn'⟩, hr⟩
      exact ⟨hl, hn', fun a ha he => hn (he ▸ ha), hr⟩
    · rintro ⟨hl, hn, hs, hr⟩
      exact ⟨hl, ⟨fun ha => hs s ha rfl, hn⟩, hr⟩
  rw [h, Set.ncard_coe_finset]
