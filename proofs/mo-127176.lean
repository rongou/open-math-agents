import OMAStatements.S_mo_127176

/-!
# Interval preferences in Hall's theorem

Credit: @gearashi

If a finite set of grooms contains a gap, each preference interval contained
in that set lies entirely on one side of the gap. Induction therefore extends
the proposed interval inequalities to arbitrary finite sets of grooms.
-/

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_127176.main := by
  intro n m lo hi _ no
  by_contra! tested
  let wants (S : Finset ℕ) := univ.filter (fun b : Fin m => Icc (lo b) (hi b) ⊆ S)
  have bound (S : Finset ℕ) : (wants S).card ≤ S.card := by
    induction S using Finset.strongInduction with
    | H S ih =>
      by_cases interval : ∃ a b, Icc a b = S
      · obtain ⟨a,b,rfl⟩ := interval
        exact (tested a b).trans (card_le_card inter_subset_left)
      have nonempty : S.Nonempty := by
        by_contra! e
        exact interval ⟨1,0,by simp [e]⟩
      let a := S.min' nonempty
      let b := S.max' nonempty
      have full : S ⊆ Icc a b := fun j hj => mem_Icc.mpr ⟨S.min'_le _ hj,S.le_max' _ hj⟩
      obtain ⟨z,hz,missing⟩ := not_subset.mp (fun h => interval ⟨a,b,Subset.antisymm h full⟩)
      obtain ⟨az,zb⟩ := mem_Icc.mp hz
      have az' : a < z := lt_of_le_of_ne az (fun eq => missing (eq ▸ S.min'_mem nonempty))
      let L := S.filter (· < z)
      let R := S.filter (¬ · < z)
      have left := ih L (filter_ssubset.mpr ⟨b,S.max'_mem nonempty,not_lt.mpr zb⟩)
      have right := ih R (filter_ssubset.mpr ⟨a,S.min'_mem nonempty,not_not.mpr az'⟩)
      have incl : wants S ⊆ wants L ∪ wants R := by
        intro i hiS
        have sub := (mem_filter.mp hiS).2
        by_cases before : hi i < z
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,fun j hj =>
            mem_filter.mpr ⟨sub hj,lt_of_le_of_lt (mem_Icc.mp hj).2 before⟩⟩)
        · have after : z < lo i := by
            by_contra! h
            exact missing (sub (mem_Icc.mpr ⟨h,le_of_not_gt before⟩))
          exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,fun j hj =>
            mem_filter.mpr ⟨sub hj,not_lt.mpr (after.le.trans (mem_Icc.mp hj).1)⟩⟩)
      have size := (card_le_card incl).trans (card_union_le _ _)
      exact size.trans ((Nat.add_le_add left right).trans_eq (card_filter_add_card_filter_not _))
  apply no
  apply (all_card_le_biUnion_card_iff_exists_injective (fun i => Icc (lo i) (hi i))).mp
  intro T
  apply le_trans (card_le_card (t := wants (T.biUnion (fun b => Icc (lo b) (hi b)))) ?_) (bound _)
  exact fun i hiT => mem_filter.mpr ⟨mem_univ _,fun j hj => mem_biUnion.mpr ⟨i,hiT,hj⟩⟩
