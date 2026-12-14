import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1_H3_R3_H2_R3

open Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1_H3_R3_H2_R3.H3 := by
  intro η hη
  refine ⟨η ^ 2 / 4, by positivity, ⌈2 / η ^ 2⌉₊ + 1, ?_⟩
  intro n X Y E hN hX hY hE hEc
  obtain ⟨d, hd⟩ : ∃ d : EuclideanSpace ℝ (Fin 2) → ℕ, ∀ t, d t = (X.filter (fun x => (x, t) ∈ E)).card :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨cod, hcod⟩ : ∃ cod : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℕ,
      ∀ c, cod c = (Y.filter (fun t => (c.1, t) ∈ E ∧ (c.2, t) ∈ E)).card := ⟨_, fun _ => rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)), T = (X ×ˢ X).filter (fun c => c.1 ≠ c.2) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (n : ℝ) := ⟨_, rfl⟩
  simp only [← hcod]
  rw [← hm] at hEc ⊢
  rw [← Finset.filter_filter, ← hT]
  have hm1 : (1 : ℝ) ≤ m := by
    rw [hm]; exact_mod_cast (by omega : 1 ≤ n)
  have hm0 : (0 : ℝ) < m := by linarith
  have hmN : 2 ≤ η ^ 2 * m := by
    have h1 : 2 / η ^ 2 ≤ ((⌈2 / η ^ 2⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have h2 : ((⌈2 / η ^ 2⌉₊ : ℕ) : ℝ) ≤ m := by
      rw [hm]; exact_mod_cast (by omega : ⌈2 / η ^ 2⌉₊ ≤ n)
    have h3 : 2 / η ^ 2 ≤ m := le_trans h1 h2
    have hη2 : 0 < η ^ 2 := by positivity
    rw [div_le_iff₀ hη2] at h3; linarith
  have hXm : (X.card : ℝ) ≤ m := by rw [hm]; exact_mod_cast hX
  have hYm : (Y.card : ℝ) ≤ m := by rw [hm]; exact_mod_cast hY
  have hEsum : E.card = ∑ t ∈ Y, d t := by
    have hE' : E = (X ×ˢ Y).filter (fun z => z ∈ E) := by
      ext z; simp only [mem_filter]; exact ⟨fun h => ⟨hE h, h⟩, fun h => h.2⟩
    rw [hE', card_filter, sum_product, sum_comm]
    refine sum_congr rfl (fun t _ => ?_)
    rw [hd, card_filter]
  have hoff : ∀ t, (X.filter (fun x => (x, t) ∈ E)).offDiag
      = T.filter (fun c => (c.1, t) ∈ E ∧ (c.2, t) ∈ E) := by
    intro t; ext c; simp only [mem_offDiag, mem_filter, hT, mem_product]; tauto
  have hpairN : ∑ t ∈ Y, (X.filter (fun x => (x, t) ∈ E)).offDiag.card = ∑ c ∈ T, cod c := by
    simp only [hoff, card_filter, hcod]
    exact sum_comm
  have hpair : ∑ t ∈ Y, ((d t : ℝ) ^ 2 - d t) = ∑ c ∈ T, (cod c : ℝ) := by
    have h1 : ∀ t, ((d t : ℝ) ^ 2 - d t)
        = (((X.filter (fun x => (x, t) ∈ E)).offDiag.card : ℕ) : ℝ) := by
      intro t
      rw [offDiag_card, ← hd t, Nat.cast_sub (Nat.le_mul_self _)]
      push_cast; ring
    simp only [h1]
    exact_mod_cast hpairN
  obtain ⟨S1, hS1⟩ : ∃ S1 : ℝ, S1 = ∑ t ∈ Y, (d t : ℝ) := ⟨_, rfl⟩
  obtain ⟨S2, hS2⟩ : ∃ S2 : ℝ, S2 = ∑ t ∈ Y, (d t : ℝ) ^ 2 := ⟨_, rfl⟩
  have hS1E : S1 = (E.card : ℝ) := by rw [hS1, hEsum]; push_cast; rfl
  have hP : ∑ c ∈ T, (cod c : ℝ) = S2 - S1 := by
    rw [← hpair, sum_sub_distrib, hS1, hS2]
  have hCS : S1 ^ 2 ≤ m * S2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := Y) (f := fun t => (d t : ℝ))
    have hS2nn : 0 ≤ S2 := by rw [hS2]; positivity
    rw [← hS1, ← hS2] at h
    calc S1 ^ 2 ≤ (Y.card : ℝ) * S2 := h
      _ ≤ m * S2 := mul_le_mul_of_nonneg_right hYm hS2nn
  have hS1lo : η * m ^ 2 ≤ S1 := by rw [hS1E]; exact hEc
  have hS1hi : S1 ≤ m ^ 2 := by
    rw [hS1E]
    have h1 : E.card ≤ X.card * Y.card := by
      rw [← card_product]; exact card_le_card hE
    have h2 : (E.card : ℝ) ≤ (X.card : ℝ) * Y.card := by exact_mod_cast h1
    have h3 : (X.card : ℝ) * Y.card ≤ m * m :=
      mul_le_mul hXm hYm (Nat.cast_nonneg _) hm0.le
    nlinarith
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = ((T.filter (fun c => η ^ 2 / 4 * m ≤ (cod c : ℝ))).card : ℝ) :=
    ⟨_, rfl⟩
  rw [← hg]
  have hTcard : (T.card : ℝ) ≤ m ^ 2 := by
    have h1 : T.card ≤ X.card * X.card := by
      rw [hT, ← card_product]; exact card_filter_le _ _
    have h2 : (T.card : ℝ) ≤ (X.card : ℝ) * X.card := by exact_mod_cast h1
    have h3 : (X.card : ℝ) * X.card ≤ m * m :=
      mul_le_mul hXm hXm (Nat.cast_nonneg _) hm0.le
    nlinarith
  have hcodY : ∀ c, (cod c : ℝ) ≤ m := by
    intro c; rw [hcod]
    exact le_trans (by exact_mod_cast card_filter_le _ _) hYm
  have hPup : ∑ c ∈ T, (cod c : ℝ) ≤ g * m + (η ^ 2 / 4 * m) * m ^ 2 := by
    rw [← sum_filter_add_sum_filter_not T (fun c => η ^ 2 / 4 * m ≤ (cod c : ℝ))]
    have hA : ∑ c ∈ T.filter (fun c => η ^ 2 / 4 * m ≤ (cod c : ℝ)), (cod c : ℝ) ≤ g * m := by
      rw [hg]
      calc _ ≤ ∑ c ∈ T.filter (fun c => η ^ 2 / 4 * m ≤ (cod c : ℝ)), m :=
            sum_le_sum (fun c _ => hcodY c)
        _ = _ := by rw [sum_const, nsmul_eq_mul]
    have hB : ∑ c ∈ T.filter (fun c => ¬ η ^ 2 / 4 * m ≤ (cod c : ℝ)), (cod c : ℝ)
        ≤ (η ^ 2 / 4 * m) * m ^ 2 := by
      calc _ ≤ ∑ c ∈ T.filter (fun c => ¬ η ^ 2 / 4 * m ≤ (cod c : ℝ)), η ^ 2 / 4 * m :=
            sum_le_sum (fun c hc => le_of_lt (not_le.mp (mem_filter.mp hc).2))
        _ = ((T.filter (fun c => ¬ η ^ 2 / 4 * m ≤ (cod c : ℝ))).card : ℝ) * (η ^ 2 / 4 * m) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ (T.card : ℝ) * (η ^ 2 / 4 * m) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast card_filter_le _ _
        _ ≤ m ^ 2 * (η ^ 2 / 4 * m) := mul_le_mul_of_nonneg_right hTcard (by positivity)
        _ = _ := by ring
    linarith
  have hsq : (η * m ^ 2) ^ 2 ≤ S1 ^ 2 := pow_le_pow_left₀ (by positivity) hS1lo 2
  have hmS1 : m * S1 ≤ m * m ^ 2 := mul_le_mul_of_nonneg_left hS1hi hm0.le
  have hmP : m * (S2 - S1) ≤ m * (g * m + (η ^ 2 / 4 * m) * m ^ 2) := by
    rw [← hP]; exact mul_le_mul_of_nonneg_left hPup hm0.le
  have hm3 : 2 * m ^ 3 ≤ η ^ 2 * m * m ^ 3 :=
    mul_le_mul_of_nonneg_right hmN (by positivity)
  have hm2 : 0 < m ^ 2 := by positivity
  have key : η ^ 2 / 4 * m ^ 2 * m ^ 2 ≤ g * m ^ 2 := by linarith
  exact le_of_mul_le_mul_right key hm2
