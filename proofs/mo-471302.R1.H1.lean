import OMAReductions.R_mo_471302_R1

-- Credit: @bigdegenenergy

open OMA.S_mo_471302 (Cell Opening HasLine turn vacantInOpening stonesAfter CanForceWin)

private lemma gomoku_fresh (opening : Opening) (seen : List Cell) :
    ∃ c : Cell, vacantInOpening opening c ∧ c ∉ seen := by
  classical
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset
    (opening false ∪ opening true ∪ seen.toFinset)
  simp only [Finset.mem_union, List.mem_toFinset, not_or] at hc
  refine ⟨c, ?_, hc.2⟩
  intro b
  cases b
  · exact hc.1.1
  · exact hc.1.2

private lemma gomoku_segment (s : Set Cell) (a : Cell) (dx dy l : ℤ)
    (dir : (dx = 1 ∧ (dy = -1 ∨ dy = 0 ∨ dy = 1)) ∨ (dx = 0 ∧ dy = 1))
    (cover : ∀ k : ℤ, l ≤ k → k < l + 5 →
      (a.1 + k * dx, a.2 + k * dy) ∈ s) : HasLine 5 s := by
  refine ⟨(a.1 + l * dx, a.2 + l * dy), dx, dy, dir, ?_⟩
  intro j
  have hj : (j.val : ℤ) < 5 := by exact_mod_cast j.isLt
  change (a.1 + l * dx + (j.val : ℤ) * dx,
      a.2 + l * dy + (j.val : ℤ) * dy) ∈ s
  rw [show a.1 + l * dx + (j.val : ℤ) * dx = a.1 + (l + j.val) * dx by ring,
      show a.2 + l * dy + (j.val : ℤ) * dy = a.2 + (l + j.val) * dy by ring]
  exact cover (l + j.val) (by omega) (by omega)

theorem OMA.solution : OMA.R_mo_471302_R1.H1 := by
  classical
  intro opening first safe shape
  obtain ⟨start, dx, dy, dir, initial, freeLeft, freeExt, freeRight⟩ := shape
  let p (k : ℤ) : Cell := (start.1 + k * dx, start.2 + k * dy)
  change ∀ j : Fin 3, p (j.val : ℤ) ∈ opening first at initial
  change vacantInOpening opening (p (-1)) at freeLeft
  change vacantInOpening opening (p 3) at freeExt
  change vacantInOpening opening (p 4) at freeRight
  have p_inj : Function.Injective p := by
    intro i j h
    rcases dir with ⟨hx, _⟩ | ⟨_, hy⟩
    · have h' : start.1 + i * dx = start.1 + j * dx := congrArg Prod.fst h
      simpa [hx] using h'
    · have h' : start.2 + i * dy = start.2 + j * dy := congrArg Prod.snd h
      simpa [hy] using h'
  -- Extend the three on move zero. Thereafter prefer whichever endpoint is free.
  let preferred (seen : List Cell) : Cell :=
    if seen = [] then p 3 else if p (-1) ∈ seen then p 4 else p (-1)
  have preferred_vacant (seen : List Cell) : vacantInOpening opening (preferred seen) := by
    unfold preferred
    split
    · exact freeExt
    · split
      · exact freeRight
      · exact freeLeft
  let strategy (seen : List Cell) : Cell :=
    if preferred seen ∈ seen then (gomoku_fresh opening seen).choose else preferred seen
  refine ⟨strategy, ?_, ?_⟩
  · intro seen _ _ _
    unfold strategy
    split
    · exact (gomoku_fresh opening seen).choose_spec
    · exact ⟨preferred_vacant seen, by assumption⟩
  intro moves _ vacant follows
  have ext : moves 0 = p 3 := by
    have h := follows 0 (by simp [turn])
    change moves 0 = strategy [] at h
    simpa [strategy, preferred] using h
  have reply : moves 2 = strategy [moves 0, moves 1] := by
    have h := follows 2 (by norm_num [turn])
    change moves 2 = strategy [moves 0, moves 1] at h
    exact h
  let seen := [moves 0, moves 1]
  have right_free (blocked : p (-1) ∈ seen) : p 4 ∉ seen := by
    have left_ne_ext : p (-1) ≠ moves 0 := by
      rw [ext]
      exact fun h => (by decide : (-1 : ℤ) ≠ 3) (p_inj h)
    have right_ne_ext : p 4 ≠ moves 0 := by
      rw [ext]
      exact fun h => (by decide : (4 : ℤ) ≠ 3) (p_inj h)
    have blocked' : p (-1) = moves 1 := by
      simpa [seen, left_ne_ext] using blocked
    have right_ne_reply : p 4 ≠ moves 1 := by
      rw [← blocked']
      exact fun h => (by decide : (4 : ℤ) ≠ -1) (p_inj h)
    simp [seen, right_ne_ext, right_ne_reply]
  have endpoint : moves 2 = p (-1) ∨ moves 2 = p 4 := by
    change moves 2 = strategy seen at reply
    have nonempty : seen ≠ [] := by simp [seen]
    by_cases blocked : p (-1) ∈ seen
    · right
      simpa only [strategy, preferred, nonempty, blocked, right_free blocked, if_false,
        if_true] using reply
    · left
      simpa only [strategy, preferred, nonempty, blocked, if_false] using reply
  refine ⟨3, ?_, ?_⟩
  · let s := stonesAfter opening first moves 3 first
    have old (j : Fin 3) : p (j.val : ℤ) ∈ s := Or.inl (initial j)
    have extension : p 3 ∈ s := Or.inr ⟨0, by decide, by simp [turn], ext⟩
    have final : moves 2 ∈ s := Or.inr ⟨2, by decide, by norm_num [turn], rfl⟩
    change HasLine 5 s
    rcases endpoint with left | right
    · refine gomoku_segment s start dx dy (-1) dir ?_
      intro k lo hi
      change p k ∈ s
      interval_cases k
      · exact left ▸ final
      · exact old 0
      · exact old 1
      · exact old 2
      · exact extension
    · refine gomoku_segment s start dx dy 0 dir ?_
      intro k lo hi
      change p k ∈ s
      interval_cases k
      · exact old 0
      · exact old 1
      · exact old 2
      · exact extension
      · exact right ▸ final
  · intro m hm opponentLine
    apply safe (moves 1) (vacant 1)
    obtain ⟨a, u, v, direction, line⟩ := opponentLine
    refine ⟨a, u, v, direction, ?_⟩
    intro j
    rcases line j with old | ⟨i, hi, opp, eq⟩
    · exact Set.mem_insert_of_mem _ old
    · have hzero : i ≠ 0 := by
        intro hz
        subst i
        cases first <;> simp [turn] at opp
      have hid : i = 1 := by omega
      subst i
      rw [← eq]
      exact Set.mem_insert _ _
