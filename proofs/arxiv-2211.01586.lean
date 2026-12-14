import OMAStatements.S_arxiv_2211_01586

open OMA.S_arxiv_2211_01586

private def columnHeight {n : ℕ} (p : Nat.Partition n) (x : ℕ) : ℕ :=
  (p.parts.filter (fun k => x < k)).card

private theorem columnHeight_anti {n : ℕ} (p : Nat.Partition n) :
    Antitone (columnHeight p) := by
  intro x z hxz
  exact Multiset.card_le_card (Multiset.le_filter.mpr
    ⟨Multiset.filter_le _ _, fun k hk => hxz.trans_lt (Multiset.mem_filter.mp hk).2⟩)

private theorem columnHeight_drop {n : ℕ} (p : Nat.Partition n) (x : ℕ) :
    columnHeight p (x + 1) < columnHeight p x ↔ x + 1 ∈ p.parts := by
  have split := Multiset.filter_add_not (fun k : ℕ => x + 1 < k)
    (p.parts.filter (fun k => x < k))
  rw [Multiset.filter_filter, Multiset.filter_filter] at split
  have h₁ : (fun k : ℕ => x + 1 < k ∧ x < k) = (fun k => x + 1 < k) := by
    funext k
    exact propext (by omega)
  have h₂ : (fun k : ℕ => ¬ x + 1 < k ∧ x < k) = (fun k => x + 1 = k) := by
    funext k
    exact propext (by omega)
  simp only [h₁, h₂] at split
  have h := congrArg Multiset.card split
  rw [Multiset.card_add, ← Multiset.count_eq_card_filter_eq] at h
  change columnHeight p (x + 1) + p.parts.count (x + 1) = columnHeight p x at h
  rw [← Multiset.count_pos]
  omega

private theorem diagram_lower {n : ℕ} (p : Nat.Partition n) : IsLowerSet (diagram p) := by
  intro b a hab hb
  change b.2 < columnHeight p b.1 at hb
  change a.2 < columnHeight p a.1
  exact hab.2.trans_lt (hb.trans_le (columnHeight_anti p hab.1))

-- A new cell goes at the bottom of a column, either the first or one
-- whose preceding column is strictly taller.
private theorem mem_addable_iff {n x y : ℕ} (p : Nat.Partition n) :
    (x, y) ∈ addable p ↔ y = columnHeight p x ∧ (x = 0 ∨ x ∈ p.parts) := by
  change ((x, y) ∉ diagram p ∧ IsLowerSet (insert (x, y) (diagram p))) ↔ _
  constructor
  · rintro ⟨hout, hlow⟩
    change ¬ y < columnHeight p x at hout
    have hy : y = columnHeight p x := by
      by_contra hne
      have hle : (x, columnHeight p x) ≤ (x, y) := ⟨le_rfl, by omega⟩
      have hm := hlow hle (Set.mem_insert _ _)
      rcases Set.mem_insert_iff.mp hm with heq | hd
      · exact hne (congrArg Prod.snd heq).symm
      · exact (Nat.lt_irrefl _) hd
    refine ⟨hy, ?_⟩
    cases x with
    | zero => exact Or.inl rfl
    | succ z =>
      have hle : (z, y) ≤ (z + 1, y) := ⟨Nat.le_succ z, le_rfl⟩
      have hm := hlow hle (Set.mem_insert _ _)
      rcases Set.mem_insert_iff.mp hm with heq | hd
      · exact (Nat.succ_ne_self z (congrArg Prod.fst heq).symm).elim
      · exact Or.inr ((columnHeight_drop p z).mp (hy ▸ hd))
  · rintro ⟨rfl, hx⟩
    refine ⟨Nat.lt_irrefl _, ?_⟩
    intro b a hab hb
    rcases Set.mem_insert_iff.mp hb with rfl | hb
    · by_cases heq : a = (x, columnHeight p x)
      · exact Set.mem_insert_iff.mpr (Or.inl heq)
      · apply Set.mem_insert_of_mem
        change a.2 < columnHeight p a.1
        by_cases hy : a.2 < columnHeight p x
        · exact hy.trans_le (columnHeight_anti p hab.1)
        have hrow : a.2 = columnHeight p x := le_antisymm hab.2 (Nat.le_of_not_gt hy)
        have hcol : a.1 < x := by
          refine lt_of_le_of_ne hab.1 ?_
          intro h
          exact heq (Prod.ext h hrow)
        cases x with
        | zero => exact (Nat.not_lt_zero _ hcol).elim
        | succ z =>
          have hz : z + 1 ∈ p.parts := hx.resolve_left (Nat.succ_ne_zero z)
          rw [hrow]
          exact ((columnHeight_drop p z).mpr hz).trans_le
            (columnHeight_anti p (Nat.le_of_lt_succ hcol))
    · exact Set.mem_insert_of_mem _ (diagram_lower p hab hb)

-- A cell can be removed at the bottom of a column precisely when the
-- next column is strictly shorter.
private theorem mem_removable_iff {n x y : ℕ} (p : Nat.Partition n) :
    (x, y) ∈ removable p ↔ y + 1 = columnHeight p x ∧ x + 1 ∈ p.parts := by
  change ((x, y) ∈ diagram p ∧ IsLowerSet (diagram p \ {(x, y)})) ↔ _
  constructor
  · rintro ⟨hin, hlow⟩
    change y < columnHeight p x at hin
    have hnot {b : ℕ × ℕ} (hle : (x, y) ≤ b) (hne : b ≠ (x, y)) :
        b ∉ diagram p := by
      intro hb
      exact (hlow hle ⟨hb, hne⟩).2 (Set.mem_singleton _)
    have hbottom := hnot (b := (x, y + 1)) ⟨le_rfl, Nat.le_succ y⟩
      (fun h => Nat.succ_ne_self y (congrArg Prod.snd h))
    have hright := hnot (b := (x + 1, y)) ⟨Nat.le_succ x, le_rfl⟩
      (fun h => Nat.succ_ne_self x (congrArg Prod.fst h))
    change ¬ y + 1 < columnHeight p x at hbottom
    change ¬ y < columnHeight p (x + 1) at hright
    exact ⟨by omega, (columnHeight_drop p x).mp (by omega)⟩
  · rintro ⟨hy, hx⟩
    refine ⟨show y < columnHeight p x by omega, ?_⟩
    intro b a hab hb
    refine ⟨diagram_lower p hab hb.1, ?_⟩
    intro heq
    have ha : a = (x, y) := heq
    subst a
    have hbx : x ≤ b.1 := hab.1
    have hby : y ≤ b.2 := hab.2
    have hmem : b.2 < columnHeight p b.1 := hb.1
    have hdrop := (columnHeight_drop p x).mpr hx
    have hcol : b.1 = x := by
      by_contra hne
      have hle : x + 1 ≤ b.1 := by omega
      have := columnHeight_anti p hle
      omega
    have hrow : b.2 = y := by
      rw [hcol] at hmem
      omega
    exact hb.2 (Prod.ext hcol hrow)

private theorem addable_ncard {n : ℕ} (p : Nat.Partition n) :
    (addable p).ncard = p.parts.toFinset.card + 1 := by
  let f (x : ℕ) := (x, columnHeight p x)
  have heq : addable p = ↑((insert 0 p.parts.toFinset).image f) := by
    ext ⟨x, y⟩
    rw [mem_addable_iff, Finset.mem_coe, Finset.mem_image]
    simp only [Finset.mem_insert, Multiset.mem_toFinset, f, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, hx⟩
      exact ⟨x, hx, rfl, rfl⟩
    · rintro ⟨k, hk, rfl, rfl⟩
      exact ⟨rfl, hk⟩
  rw [heq, Set.ncard_coe_finset, Finset.card_image_of_injOn, Finset.card_insert_of_notMem]
  · simpa using fun h => (Nat.lt_irrefl 0) (p.parts_pos h)
  · intro a _ b _ hab
    exact congrArg Prod.fst hab

private theorem removable_ncard {n : ℕ} (p : Nat.Partition n) :
    (removable p).ncard = p.parts.toFinset.card := by
  let f (k : ℕ) := (k - 1, columnHeight p (k - 1) - 1)
  have heq : removable p = ↑(p.parts.toFinset.image f) := by
    ext ⟨x, y⟩
    rw [mem_removable_iff, Finset.mem_coe, Finset.mem_image]
    simp only [Multiset.mem_toFinset, f, Prod.mk.injEq]
    constructor
    · rintro ⟨hy, hx⟩
      exact ⟨x + 1, hx, by simp, by simp [← hy]⟩
    · rintro ⟨k, hk, rfl, rfl⟩
      have hpos := p.parts_pos hk
      have hk' : (k - 1) + 1 = k := by omega
      have hheight : 0 < columnHeight p (k - 1) :=
        Nat.zero_le _ |>.trans_lt ((columnHeight_drop p (k - 1)).mpr (hk' ▸ hk))
      exact ⟨by omega, hk' ▸ hk⟩
  rw [heq, Set.ncard_coe_finset, Finset.card_image_of_injOn]
  intro a ha b hb hab
  have ha' := p.parts_pos (Multiset.mem_toFinset.mp (Finset.mem_coe.mp ha))
  have hb' := p.parts_pos (Multiset.mem_toFinset.mp (Finset.mem_coe.mp hb))
  have hab' : a - 1 = b - 1 := congrArg Prod.fst hab
  omega

private theorem card_distinct_parts {n : ℕ} (p : Nat.Partition n) :
    p.parts.toFinset.card = ∑ x ∈ Finset.range n, if x + 1 ∈ p.parts then 1 else 0 := by
  rw [← Finset.card_filter]
  have heq :
      ((Finset.range n).filter (fun x => x + 1 ∈ p.parts)).image Nat.succ =
        p.parts.toFinset := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, Multiset.mem_toFinset]
    constructor
    · rintro ⟨x, ⟨_, hx⟩, rfl⟩
      exact hx
    · intro hk
      have hk₁ := p.parts_pos hk
      have hk₂ := p.le_of_mem_parts hk
      have he : (k - 1).succ = k := by omega
      exact ⟨k - 1, ⟨by omega, he ▸ hk⟩, he⟩
  rw [← heq, Finset.card_image_of_injective _ Nat.succ_injective]

-- Marking a distinct part of size x + 1 is equivalent to adjoining that
-- part to a partition of n - (x + 1).
private theorem sum_distinct_parts (n : ℕ) :
    (∑ p : Nat.Partition n, p.parts.toFinset.card) =
      ∑ l ∈ Finset.range n, Fintype.card (Nat.Partition l) := by
  classical
  simp only [card_distinct_parts]
  rw [Finset.sum_comm]
  calc
    (∑ x ∈ Finset.range n, ∑ p : Nat.Partition n, if x + 1 ∈ p.parts then 1 else 0) =
        ∑ x ∈ Finset.range n, Fintype.card (Nat.Partition (n - 1 - x)) := by
      apply Finset.sum_congr rfl
      intro x hx
      have hxn : x + 1 ≤ n := Nat.succ_le_of_lt (Finset.mem_range.mp hx)
      rw [← Finset.card_filter, ← Fintype.card_subtype]
      simpa only [Nat.sub_sub, Nat.add_comm 1 x] using
        Fintype.card_congr (Nat.Partition.partitionWithPartEquiv (Nat.succ_pos x) hxn)
    _ = _ := Finset.sum_range_reflect (fun l => Fintype.card (Nat.Partition l)) n

theorem OMA.solution : type_of% @OMA.S_arxiv_2211_01586.main := by
  intro n
  have hadd :
      (∑ p : Nat.Partition n, (addable p).ncard) =
        ∑ l ∈ Finset.range (n + 1), Fintype.card (Nat.Partition l) := by
    simp [addable_ncard, Finset.sum_add_distrib, sum_distinct_parts, Finset.sum_range_succ]
  have hrem :
      (∑ p : Nat.Partition (n + 1), (removable p).ncard) =
        ∑ l ∈ Finset.range (n + 1), Fintype.card (Nat.Partition l) := by
    simpa only [removable_ncard] using sum_distinct_parts (n + 1)
  exact ⟨hadd.symm, hadd.trans hrem.symm⟩
