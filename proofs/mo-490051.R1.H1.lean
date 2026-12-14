import OMAReductions.R_mo_490051_R1

/-!
# Proof of mo-490051.R1.H1

Given `B ∈ F` and `k ∈ B` such that every `A ∈ F` with `k ∉ A` is disjoint from `B`,
the map `A ↦ A ∪ B` injects `F.filter (fun A => k ∉ A)` into `F.filter (fun A => k ∈ A)`
while increasing cardinality by `B.card ≥ 1`.
-/

theorem OMA.solution : OMA.R_mo_490051_R1.H1 := by
  intro n F _ _ hunion ⟨B, hBF, k, hkB, hdisj⟩
  refine ⟨k, ?_⟩
  let S0 := F.filter (fun A => k ∉ A)
  let S1 := F.filter (fun A => k ∈ A)
  let f : Finset (Fin n) → Finset (Fin n) := fun A => A ∪ B
  have hBcard : 1 ≤ B.card := Finset.card_pos.mpr ⟨k, hkB⟩
  have hmaps : S0.image f ⊆ S1 := by
    intro C hC
    rcases Finset.mem_image.mp hC with ⟨A, hA, rfl⟩
    have hAF : A ∈ F := (Finset.mem_filter.mp hA).1
    exact Finset.mem_filter.mpr ⟨hunion A hAF B hBF, Finset.mem_union_right A hkB⟩
  have hinj : Set.InjOn f (S0 : Set (Finset (Fin n))) := by
    intro A1 hA1 A2 hA2 hEq
    have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hA1)
    have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp hA2)
    have hd1 : Disjoint A1 B := hdisj A1 h1.1 h1.2
    have hd2 : Disjoint A2 B := hdisj A2 h2.1 h2.2
    calc A1 = (A1 ∪ B) \ B := (Finset.union_sdiff_cancel_right hd1).symm
      _ = (A2 ∪ B) \ B := congrArg (· \ B) hEq
      _ = A2 := Finset.union_sdiff_cancel_right hd2
  calc ∑ A ∈ S0, (A.card + 1)
      ≤ ∑ A ∈ S0, (f A).card := by
        apply Finset.sum_le_sum
        intro A hA
        have h := Finset.mem_filter.mp hA
        have hd : Disjoint A B := hdisj A h.1 h.2
        dsimp only [f]
        rw [Finset.card_union_of_disjoint hd]
        omega
    _ = ∑ C ∈ S0.image f, C.card := (Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)).symm
    _ ≤ ∑ C ∈ S1, C.card := Finset.sum_le_sum_of_subset hmaps
