import OMAReductions.R_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs_R3

/-!
# Vizing's conjecture, reduction R3, step H1

Credit: @bigdegenenergy

If one factor has domination number at most one, project a dominating set of `G □ H`
onto the other factor.
-/

open OMA.S_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs

theorem vz_empty_zero {V : Type} (G : SimpleGraph V) (hV : ¬ Nonempty V) :
    dominationNumber G = 0 :=
  Nat.le_zero.mp (Nat.sInf_le ⟨∅, rfl, fun v => (hV ⟨v⟩).elim⟩)

theorem vz_proj_snd {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (hV : Nonempty V) : dominationNumber H ≤ dominationNumber (G □ H) := by
  classical
  have hne : {n : ℕ | ∃ S : Finset (V × W), S.card = n ∧
      IsDominatingSet (G □ H) (S : Set (V × W))}.Nonempty :=
    ⟨_, Finset.univ, rfl, fun v => Or.inl (by simp)⟩
  have key : dominationNumber (G □ H) ∈ {n : ℕ | ∃ S : Finset (V × W), S.card = n ∧
      IsDominatingSet (G □ H) (S : Set (V × W))} := Nat.sInf_mem hne
  obtain ⟨S, hS, hdom⟩ := key
  rw [← hS]
  have h2 : dominationNumber H ≤ (S.image Prod.snd).card := by
    refine Nat.sInf_le ⟨S.image Prod.snd, rfl, ?_⟩
    intro w
    obtain ⟨v⟩ := hV
    rcases hdom (v, w) with h | ⟨s, hs, hadj⟩
    · left
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
      exact ⟨(v, w), h, rfl⟩
    · rw [SimpleGraph.boxProd_adj] at hadj
      rcases hadj with ⟨_, h⟩ | ⟨h, _⟩
      · left
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
        exact ⟨s, hs, h.symm⟩
      · right
        refine ⟨s.2, ?_, h⟩
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
        exact ⟨s, hs, rfl⟩
  exact h2.trans Finset.card_image_le

theorem vz_proj_fst {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (hW : Nonempty W) : dominationNumber G ≤ dominationNumber (G □ H) := by
  classical
  have hne : {n : ℕ | ∃ S : Finset (V × W), S.card = n ∧
      IsDominatingSet (G □ H) (S : Set (V × W))}.Nonempty :=
    ⟨_, Finset.univ, rfl, fun v => Or.inl (by simp)⟩
  have key : dominationNumber (G □ H) ∈ {n : ℕ | ∃ S : Finset (V × W), S.card = n ∧
      IsDominatingSet (G □ H) (S : Set (V × W))} := Nat.sInf_mem hne
  obtain ⟨S, hS, hdom⟩ := key
  rw [← hS]
  have h2 : dominationNumber G ≤ (S.image Prod.fst).card := by
    refine Nat.sInf_le ⟨S.image Prod.fst, rfl, ?_⟩
    intro v
    obtain ⟨w⟩ := hW
    rcases hdom (v, w) with h | ⟨s, hs, hadj⟩
    · left
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
      exact ⟨(v, w), h, rfl⟩
    · rw [SimpleGraph.boxProd_adj] at hadj
      rcases hadj with ⟨h, _⟩ | ⟨_, h⟩
      · right
        refine ⟨s.1, ?_, h⟩
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
        exact ⟨s, hs, rfl⟩
      · left
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
        exact ⟨s, hs, h.symm⟩
  exact h2.trans Finset.card_image_le

theorem OMA.solution :
    OMA.R_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs_R3.H1 := by
  intro V W _ _ G H h
  rcases h with h | h
  · by_cases hV : Nonempty V
    · have h1 := vz_proj_snd G H hV
      calc dominationNumber G * dominationNumber H ≤ 1 * dominationNumber H :=
            Nat.mul_le_mul_right _ h
        _ ≤ _ := by simpa using h1
    · rw [vz_empty_zero G hV]; simp
  · by_cases hW : Nonempty W
    · have h1 := vz_proj_fst G H hW
      calc dominationNumber G * dominationNumber H ≤ dominationNumber G * 1 :=
            Nat.mul_le_mul_left _ h
        _ ≤ _ := by simpa using h1
    · rw [vz_empty_zero H hW]; simp
