import OMAReductions.R_oeis_a393031_R1

-- Credit: @longvvy

open OMA.S_oeis_a393031

private abbrev Term := ℕ × ℕ

private def weight (a : Term) : ℕ := a.1 ^ a.2

private def total (L : List Term) : ℕ := (L.map weight).sum

private def ordered (a b : Term) : Prop := a.1 < b.1 ∧ b.2 < a.2

-- With exponents at most two, the remainder is empty or is a single square.
private def squares (lo n : ℕ) : List (List Term) :=
  (if n = 0 then [[]] else []) ++
  (if lo < n.sqrt ∧ n.sqrt ^ 2 = n then [[(n.sqrt, 2)]] else [])

-- Below 1920 the only possible extra low-exponent term is a cube of base at most 12.
private def low (lo n : ℕ) : List (List Term) :=
  squares lo n ++ (List.range (12 - lo)).flatMap fun j =>
    let b := lo + 1 + j
    if b ^ 3 ≤ n then
      (squares b (n - b ^ 3)).map ((b, 3) :: ·)
    else []

-- Every term of exponent at least four has base at most six.
private def search : ℕ → ℕ → ℕ → ℕ → List (List Term)
  | 0, lo, _, n => low lo n
  | fuel + 1, lo, cap, n =>
    low lo n ++ (List.range (cap - 4)).flatMap fun j =>
      let e := j + 4
      (List.range (6 - lo)).flatMap fun i =>
        let b := lo + 1 + i
        if b ^ e ≤ n then (search fuel b e (n - b ^ e)).map ((b, e) :: ·) else []

private theorem squares_complete {lo n : ℕ} {L : List Term}
    (ho : L.Pairwise ordered) (hb : ∀ a ∈ L, lo < a.1 ∧ a.2 = 2)
    (ht : total L = n) : L ∈ squares lo n := by
  rcases L with _ | ⟨⟨b, e⟩, tail⟩
  · have : n = 0 := ht.symm
    simp [squares, this]
  · obtain ⟨hl, rfl⟩ := hb (b, e) (by simp)
    have hn : tail = [] := by
      cases tail with
      | nil => rfl
      | cons a s =>
        have h := (List.pairwise_cons.mp ho).1 a (by simp)
        have he := (hb a (by simp)).2
        exact ((show a.2 < 2 from h.2).ne he).elim
    subst tail
    have heq : b ^ 2 = n := ht
    rw [← heq, squares, Nat.sqrt_eq']
    simp [hl]

private theorem low_complete {lo n : ℕ} {L : List Term}
    (hn : n ≤ 1919) (ho : L.Pairwise ordered)
    (hb : ∀ a ∈ L, lo < a.1 ∧ 2 ≤ a.2 ∧ a.2 < 4)
    (ht : total L = n) : L ∈ low lo n := by
  rcases L with _ | ⟨⟨b, e⟩, tail⟩
  · exact List.mem_append_left _ (squares_complete ho (by simp) ht)
  · have hhead := hb (b, e) (by simp)
    rcases (show e = 2 ∨ e = 3 by have := hhead.2; omega) with rfl | rfl
    · apply List.mem_append_left
      apply squares_complete ho _ ht
      intro a ha
      refine ⟨(hb a ha).1, ?_⟩
      rcases List.mem_cons.mp ha with rfl | ha
      · rfl
      · have hlt := ((List.pairwise_cons.mp ho).1 a ha).2
        have hge := (hb a (by simp [ha])).2.1
        change a.2 < 2 at hlt
        omega
    · have hsum : b ^ 3 + total tail = n := ht
      have hsmall : b < 13 := by
        by_contra! h
        have hpow := Nat.pow_le_pow_left h 3
        norm_num at hpow
        omega
      apply List.mem_append_right
      apply List.mem_flatMap.mpr
      refine ⟨b - (lo + 1), List.mem_range.mpr (by have := hhead.1; omega), ?_⟩
      simp only [show lo + 1 + (b - (lo + 1)) = b by have := hhead.1; omega,
        if_pos (show b ^ 3 ≤ n by omega)]
      apply List.mem_map.mpr
      refine ⟨tail, squares_complete (List.pairwise_cons.mp ho).2 (fun a ha => ?_) (by omega), rfl⟩
      have had := (List.pairwise_cons.mp ho).1 a ha
      have hge := (hb a (by simp [ha])).2.1
      exact ⟨had.1, by have hh : a.2 < 3 := had.2; omega⟩

private theorem search_complete (fuel : ℕ) {lo cap n : ℕ} {L : List Term}
    (hc : cap ≤ fuel + 4) (hn : n ≤ 1919)
    (ho : L.Pairwise ordered) (hb : ∀ a ∈ L, lo < a.1 ∧ 2 ≤ a.2 ∧ a.2 < cap)
    (ht : total L = n) : L ∈ search fuel lo cap n := by
  induction fuel generalizing lo cap n L with
  | zero =>
    exact low_complete hn ho (fun a ha => ⟨(hb a ha).1, (hb a ha).2.1,
      lt_of_lt_of_le (hb a ha).2.2 hc⟩) ht
  | succ fuel ih =>
    rw [search]
    rcases L with _ | ⟨⟨b, e⟩, tail⟩
    · exact List.mem_append_left _ (low_complete hn ho (by simp) ht)
    · have hhead := hb (b, e) (by simp)
      by_cases he : e < 4
      · apply List.mem_append_left
        apply low_complete hn ho _ ht
        intro a ha
        refine ⟨(hb a ha).1, (hb a ha).2.1, ?_⟩
        rcases List.mem_cons.mp ha with rfl | ha
        · exact he
        · exact ((List.pairwise_cons.mp ho).1 a ha).2.trans he
      · have hsum : b ^ e + total tail = n := ht
        have hb7 : b < 7 := by
          by_contra! h
          have h₁ := Nat.pow_le_pow_left h 4
          have h₂ := Nat.pow_le_pow_right (show 0 < b by omega) (show 4 ≤ e by omega)
          norm_num at h₁
          omega
        apply List.mem_append_right
        apply List.mem_flatMap.mpr
        refine ⟨e - 4, List.mem_range.mpr (by have := hhead.2.2; omega), ?_⟩
        simp only [show e - 4 + 4 = e by omega]
        apply List.mem_flatMap.mpr
        refine ⟨b - (lo + 1), List.mem_range.mpr (by have := hhead.1; omega), ?_⟩
        simp only [show lo + 1 + (b - (lo + 1)) = b by have := hhead.1; omega,
          if_pos (show b ^ e ≤ n by omega)]
        apply List.mem_map.mpr
        refine ⟨tail, ih (by have := hhead.2.2; omega) (by omega) (List.pairwise_cons.mp ho).2 (fun a ha => ?_) (by omega), rfl⟩
        have had := (List.pairwise_cons.mp ho).1 a ha
        exact ⟨had.1, (hb a (by simp [ha])).2.1, had.2⟩

private theorem in_search {n : ℕ} {L : List Term} (hn : n ≤ 1919) (ht : total L = n)
    (ho : L.Pairwise ordered) (hb : ∀ a ∈ L, 1 < a.1 ∧ 1 < a.2) :
    L ∈ search 7 1 11 n := by
  apply search_complete 7 (by decide) hn ho _ ht
  intro a ha
  obtain ⟨hbase, hexp⟩ := hb a ha
  have hterm : a.1 ^ a.2 ≤ n := by
    rw [← ht]
    exact List.le_sum_of_mem (List.mem_map.mpr ⟨a, ha, rfl⟩)
  refine ⟨hbase, hexp, ?_⟩
  by_contra! hh
  have h := (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hh).trans
    (Nat.pow_le_pow_left hbase a.2)
  norm_num at h
  omega

private def reps : List (List Term) :=
  [[(2, 5), (3, 4), (5, 3), (41, 2)], [(3, 5), (10, 3), (26, 2)],
   [(2, 7), (3, 3), (42, 2)], [(2, 9), (3, 5), (5, 4), (7, 3), (14, 2)]]

private theorem noLeadingOne : search 7 1 11 1918 = [] := by decide +kernel

private theorem searchResult : search 7 1 11 1919 = reps := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a393031_R1.H1 := by
  change ways 1919 = 4
  have hset : {L : List Term | Rep 1919 L} = (↑reps.toFinset : Set (List Term)) := by
    ext L
    change Rep 1919 L ↔ L ∈ reps.toFinset
    rw [List.mem_toFinset]
    constructor
    · rintro ⟨hne, ho, hb, ht, -, -⟩
      change total L = 1919 at ht
      change L.Pairwise ordered at ho
      have hbase : ∀ a ∈ L, 1 < a.1 := by
        rcases L with _ | ⟨⟨b, e⟩, tail⟩
        · exact (hne rfl).elim
        have hpos := (hb (b, e) (by simp)).1
        by_cases h : b = 1
        · subst b
          have ht' : total tail = 1918 := by
            change 1 ^ e + total tail = 1919 at ht
            simp at ht
            omega
          have htail := in_search (by decide) ht' (List.pairwise_cons.mp ho).2 (fun a ha =>
            ⟨((List.pairwise_cons.mp ho).1 a ha).1, (hb a (by simp [ha])).2⟩)
          rw [noLeadingOne] at htail
          exact (List.not_mem_nil htail).elim
        · intro a ha
          rcases List.mem_cons.mp ha with rfl | ha
          · exact lt_of_le_of_ne hpos (Ne.symm h)
          · exact lt_of_le_of_lt hpos ((List.pairwise_cons.mp ho).1 a ha).1
      rw [← searchResult]
      exact in_search (by decide) ht ho (fun a ha => ⟨hbase a ha, (hb a ha).2⟩)
    · intro h
      simp only [reps, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl <;> norm_num [OMA.S_oeis_a393031.Rep, List.pairwise_cons] <;> decide
  rw [ways, hset, Set.ncard_coe_finset]
  decide
