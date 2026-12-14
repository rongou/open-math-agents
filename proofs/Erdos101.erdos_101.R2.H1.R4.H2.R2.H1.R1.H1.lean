import OMAReductions.R_Erdos101_erdos_101_R2_H1_R4_H2_R2_H1_R1

theorem OMA.aux_cs_nat {α β : Type} [DecidableEq α] [DecidableEq β] (T : Finset α) (f : α → β) :
    T.card ^ 2 ≤ (T.image f).card *
      ((T.offDiag.filter (fun p => f p.1 = f p.2)).card + T.card) := by
  have h1 : T.card = ∑ y ∈ T.image f, (T.filter (fun a => f a = y)).card :=
    Finset.card_eq_sum_card_image f T
  have hP : ((T ×ˢ T).filter (fun p => f p.1 = f p.2)).card =
      ∑ y ∈ T.image f, (T.filter (fun a => f a = y)).card ^ 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p : α × α => f p.1) (t := T.image f)
      (fun p hp => Finset.mem_image_of_mem f (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)]
    apply Finset.sum_congr rfl
    intro y _
    rw [sq, ← Finset.card_product]
    congr 1
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨ha, hb⟩, hab⟩, hy⟩
      exact ⟨⟨ha, hy⟩, ⟨hb, by rw [← hab]; exact hy⟩⟩
    · rintro ⟨⟨ha, hay⟩, ⟨hb, hby⟩⟩
      exact ⟨⟨⟨ha, hb⟩, by rw [hay, hby]⟩, hay⟩
  have hsplit : ((T ×ˢ T).filter (fun p => f p.1 = f p.2)).card =
      (T.offDiag.filter (fun p => f p.1 = f p.2)).card + T.card := by
    rw [← Finset.diag_union_offDiag, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter (Finset.disjoint_diag_offDiag T)),
      add_comm]
    congr 1
    rw [Finset.filter_true_of_mem, Finset.diag_card]
    intro p hp
    rw [Finset.mem_diag] at hp
    rw [hp.2]
  have hcs := sq_sum_le_card_mul_sum_sq (s := T.image f)
    (f := fun y => (T.filter (fun a => f a = y)).card)
  rw [← h1, ← hP, hsplit] at hcs
  exact hcs

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R4_H2_R2_H1_R1.H1 := by
  intro α β i1 i2 T f
  have h := OMA.aux_cs_nat T f
  have h2 : ((T.card ^ 2 : ℕ) : ℝ) ≤ (((T.image f).card *
      ((T.offDiag.filter (fun p => f p.1 = f p.2)).card + T.card) : ℕ) : ℝ) := by
    exact_mod_cast h
  push_cast at h2
  convert h2 using 2
