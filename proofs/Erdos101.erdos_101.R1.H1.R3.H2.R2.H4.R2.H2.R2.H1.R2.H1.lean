import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H2_R2_H1_R2

open EuclideanGeometry Finset
open scoped Classical

private theorem lowFiberCard {α β : Type*} (W : Finset α) (f : α → β)
    (havg : W.card ≤ 2 * (W.image f).card) :
    W.card ≤ 4 * (W.filter fun p => (W.filter fun q => f q = f p).card ≤ 2).card := by
  let P := W.image f
  let fiber (b : β) := W.filter (fun p => f p = b)
  let G := P.filter (fun b => (fiber b).card ≤ 2)
  let B := P.filter (fun b => ¬ (fiber b).card ≤ 2)
  let W₀ := W.filter (fun p => (fiber (f p)).card ≤ 2)
  have hsum : W.card = ∑ b ∈ P, (fiber b).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ hx => Finset.mem_image_of_mem f hx)
  have hpartition : G.card + B.card = P.card := Finset.card_filter_add_card_filter_not (s := P) _
  have hsplit : (∑ b ∈ G, (fiber b).card) + (∑ b ∈ B, (fiber b).card) = W.card := by
    rw [hsum]
    exact Finset.sum_filter_add_sum_filter_not _ _ _
  have hG : G.card ≤ ∑ b ∈ G, (fiber b).card := by
    calc
      G.card = ∑ _ ∈ G, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun b hb => by
        obtain ⟨p, hp, hpb⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hb).1
        exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hpb⟩⟩
  have hB : 3 * B.card ≤ ∑ b ∈ B, (fiber b).card := by
    calc
      3 * B.card = ∑ _ ∈ B, 3 := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun b hb => by
        have hb' := (Finset.mem_filter.mp hb).2
        omega
  have hgood : G.card ≤ W₀.card := by
    calc
      _ ≤ (W₀.image f).card := by
        apply Finset.card_le_card
        intro b hb
        obtain ⟨hbP, hbG⟩ := Finset.mem_filter.mp hb
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hbP
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp, hbG⟩)
      _ ≤ _ := Finset.card_image_le
  change W.card ≤ 2 * P.card at havg
  change W.card ≤ 4 * W₀.card
  omega

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H2_R2_H1_R2.H1 := by
  classical
  intro S W q hWS hq hW havg
  let f (p : ℝ²) := line[ℝ, q, p]
  have hfilter (p : ℝ²) :
      W.filter (fun x => f x = f p) = W.filter (fun x => x ∈ f p) := by
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hx, he⟩
      exact ⟨hx, he ▸ right_mem_affineSpan_pair ℝ q x⟩
    · rintro ⟨hx, hxp⟩
      exact ⟨hx, affineSpan_pair_eq_of_mem_of_mem_of_ne
        (left_mem_affineSpan_pair ℝ q p) hxp (hW x hx).1.symm⟩
  let W₀ := W.filter (fun p => (W.filter (fun x => x ∈ f p)).card ≤ 2)
  refine ⟨W₀, Finset.filter_subset _ _, ?_, ?_⟩
  · have h := lowFiberCard W f havg
    simpa only [hfilter] using h
  · intro p hp
    obtain ⟨hpW, hp₂⟩ := Finset.mem_filter.mp hp
    refine ⟨hp₂, ?_⟩
    by_contra h
    push Not at h
    have hsub : S.filter (fun x => x ∈ f p) ⊆ insert q (W.filter (fun x => x ∈ f p)) := by
      intro x hx
      obtain ⟨hxS, hxp⟩ := Finset.mem_filter.mp hx
      by_cases hxq : x = q
      · exact Finset.mem_insert.mpr (Or.inl hxq)
      · have hxW : x ∈ W := by
          by_contra hxW
          exact h x (Finset.mem_sdiff.mpr ⟨hxS, hxW⟩) hxq hxp
        exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hxW, hxp⟩)
    have h4 : (S.filter (fun x => x ∈ f p)).card = 4 :=
      OMA.R_Erdos101_erdos_101_R1.four_points (hW p hpW).2
    have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    omega
