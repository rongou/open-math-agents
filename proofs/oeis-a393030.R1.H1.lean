import OMAReductions.R_oeis_a393030_R1

-- Step oeis-a393030.R1.H1: hypothesis H1 of reduction oeis-a393030.R1
-- Credit: @sashaMSU
private def total (L : List (ℕ × ℕ)) : ℕ := (L.map fun a => a.1 ^ a.2).sum

/-- The third argument bounds the remaining exponents by one more than its value. -/
private def search (lo rem : ℕ) : ℕ → List (List (ℕ × ℕ))
  | 0 => if rem = 0 then [[]] else []
  | e + 1 =>
    search lo rem e ++ (List.range 43).flatMap fun b =>
      if lo < b ∧ b ^ (e + 2) ≤ rem then
        (search b (rem - b ^ (e + 2)) e).map ((b, e + 2) :: ·)
      else []

private lemma search_complete (e lo : ℕ) (L : List (ℕ × ℕ))
    (order : L.Pairwise (fun a b => a.1 < b.1 ∧ b.2 < a.2))
    (bounds : ∀ a ∈ L, lo < a.1 ∧ a.1 < 43 ∧ 2 ≤ a.2 ∧ a.2 ≤ e + 1) :
    L ∈ search lo (total L) e := by
  induction e generalizing lo L with
  | zero =>
    cases L with
    | nil => simp [search, total]
    | cons a tail =>
      have ha := bounds a (by simp)
      omega
  | succ e ih =>
    rw [search, List.mem_append]
    cases L with
    | nil => exact Or.inl (ih lo [] (by simp) (by simp))
    | cons a tail =>
      obtain ⟨headOrder, tailOrder⟩ := List.pairwise_cons.mp order
      obtain ⟨hlo, hbase, hexp, htop⟩ := bounds a (by simp)
      by_cases ht : a.2 = e + 2
      · apply Or.inr
        refine List.mem_flatMap.mpr ⟨a.1, List.mem_range.mpr hbase, ?_⟩
        have hpow : a.1 ^ (e + 2) ≤ total (a :: tail) := by
          simp [total, ht]
        rw [if_pos ⟨hlo, hpow⟩]
        refine List.mem_map.mpr ⟨tail, ?_, ?_⟩
        · have hrem : total (a :: tail) - a.1 ^ (e + 2) = total tail := by
            simp [total, ht]
          rw [hrem]
          apply ih a.1 tail tailOrder
          intro b hb
          obtain ⟨_, hbBase, hbExp, _⟩ := bounds b (List.mem_cons_of_mem _ hb)
          obtain ⟨hbLo, hbLt⟩ := headOrder b hb
          exact ⟨hbLo, hbBase, hbExp, by omega⟩
        · rw [← ht]
      · apply Or.inl
        apply ih lo (a :: tail) order
        intro b hb
        obtain ⟨hbLo, hbBase, hbExp, hbTop⟩ := bounds b hb
        refine ⟨hbLo, hbBase, hbExp, ?_⟩
        rcases List.mem_cons.mp hb with rfl | hb
        · omega
        · have := (headOrder b hb).2
          omega

private lemma power_bounds {a : ℕ × ℕ} (ha : 1 < a.1) (he : 1 < a.2)
    (hpow : a.1 ^ a.2 ≤ 1799) : a.1 < 43 ∧ a.2 ≤ 10 := by
  constructor
  · by_contra! hb
    have hlow := Nat.pow_le_pow_left hb 2
    have hhigh : a.1 ^ 2 ≤ a.1 ^ a.2 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · by_contra! hb
    have hlow : 2 ^ 11 ≤ a.1 ^ 11 := Nat.pow_le_pow_left (by omega) 11
    have hhigh : a.1 ^ 11 ≤ a.1 ^ a.2 := Nat.pow_le_pow_right (by omega) (by omega)
    omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private lemma checked_searches :
    search 1 1799 9 = [[(3, 5), (11, 3), (15, 2)], [(2, 6), (3, 5), (6, 4), (14, 2)]] ∧
    search 1 1798 9 = [[(2, 7), (3, 6), (5, 4), (6, 3), (10, 2)]] := by
  decide +kernel

private def expected : Finset (List (ℕ × ℕ)) :=
  {[(3, 5), (11, 3), (15, 2)], [(2, 6), (3, 5), (6, 4), (14, 2)],
    [(1, 8), (2, 7), (3, 6), (5, 4), (6, 3), (10, 2)]}

private lemma rep_mem_expected {L : List (ℕ × ℕ)} (hr : OMA.S_oeis_a393030.Rep 1799 L) :
    L ∈ expected := by
  obtain ⟨hne, horder, hpos, htotal, _, hfirst⟩ := hr
  change total L = 1799 at htotal
  have hbound (b : ℕ × ℕ) (hb : b ∈ L) (hbase : 1 < b.1) :
      1 < b.1 ∧ b.1 < 43 ∧ 2 ≤ b.2 ∧ b.2 ≤ 10 := by
    have hpower : b.1 ^ b.2 ≤ total L :=
      List.single_le_sum (fun x _ => Nat.zero_le x) _ (List.mem_map.mpr ⟨b, hb, rfl⟩)
    rw [htotal] at hpower
    have hexp := (hpos b hb).2
    obtain ⟨hb43, hbe⟩ := power_bounds hbase hexp hpower
    exact ⟨hbase, hb43, hexp, hbe⟩
  cases L with
  | nil => exact (hne rfl).elim
  | cons a tail =>
    obtain ⟨headOrder, tailOrder⟩ := List.pairwise_cons.mp horder
    by_cases ha : a.1 = 1
    · have htailTotal : total tail = 1798 := by
        simp [total, ha] at htotal ⊢
        omega
      have hmem := search_complete 9 1 tail tailOrder (fun b hb =>
        hbound b (List.mem_cons_of_mem _ hb) (by simpa only [ha] using (headOrder b hb).1))
      rw [htailTotal, checked_searches.2] at hmem
      have htail : tail = [(2, 7), (3, 6), (5, 4), (6, 3), (10, 2)] := by simpa using hmem
      have he := hfirst a.2 (2, 7) [(3, 6), (5, 4), (6, 3), (10, 2)] (by
        rw [htail]
        exact congrArg (· :: [(2, 7), (3, 6), (5, 4), (6, 3), (10, 2)]) (Prod.ext ha rfl))
      have hpair : a = (1, 8) := Prod.ext ha he
      simp [expected, hpair, htail]
    · have haPos := (hpos a (by simp)).1
      have hmem := search_complete 9 1 (a :: tail) horder (fun b hb => by
        apply hbound b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · omega
        · have := (headOrder b hb).1
          omega)
      rw [htotal, checked_searches.1] at hmem
      simp [expected] at hmem ⊢
      exact hmem.elim Or.inl (fun h => Or.inr (Or.inl h))

theorem OMA.solution : OMA.R_oeis_a393030_R1.H1 := by
  change Set.ncard {L | OMA.S_oeis_a393030.Rep 1799 L} = 3
  have hset : {L | OMA.S_oeis_a393030.Rep 1799 L} = (expected : Set (List (ℕ × ℕ))) := by
    ext L
    change OMA.S_oeis_a393030.Rep 1799 L ↔ L ∈ expected
    refine ⟨rep_mem_expected, fun h => ?_⟩
    simp [expected] at h
    rcases h with rfl | rfl | rfl <;>
      norm_num [OMA.S_oeis_a393030.Rep, List.pairwise_cons, List.cons_ne_nil]
  rw [hset, Set.ncard_coe_finset]
  decide

