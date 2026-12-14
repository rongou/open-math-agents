import OMAStatements.S_mo_261026
open Finset

namespace MO261026

def G : SimpleGraph (Fin 8) where
  Adj u v := u ≠ v ∧ (u.val < 4 ↔ v.val < 4)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel G.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ (u.val < 4 ↔ v.val < 4)))

lemma deg_eq_three : ∀ v : Fin 8, G.degree v = 3 := by
  decide

lemma walk_lt_four {u v : Fin 8} (p : G.Walk u v) (hu : u.val < 4) :
    ∀ w ∈ p.support, w.val < 4 := by
  induction p with
  | nil =>
    intro w hw
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
    simpa [hw] using hu
  | @cons a b c hab p ih =>
    intro w hw
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact hu
    · exact ih (hab.2.mp hu) w hw

lemma not_ham : ¬ G.IsHamiltonian := by
  intro h
  obtain ⟨p, hp⟩ := h.exists_isHamiltonianCycle (0 : Fin 8)
  have hmem : (4 : Fin 8) ∈ p.support := hp.mem_support (4 : Fin 8)
  have hlt := walk_lt_four p (by decide) (4 : Fin 8) hmem
  exact absurd hlt (by decide)

lemma half_card_eq_two (c : Fin 8 → Bool) (hu : OMA.S_mo_261026.Unfriendly G c)
    (P : Fin 8 → Bool)
    (hP_adj : ∀ u v : Fin 8, P u = true → (G.Adj u v ↔ u ≠ v ∧ P v = true))
    (hP_card : (univ.filter (fun v : Fin 8 => P v = true)).card = 4) :
    (univ.filter (fun v : Fin 8 => P v = true ∧ c v = true)).card = 2 := by
  set S := univ.filter (fun v : Fin 8 => P v = true)
  set T := univ.filter (fun v : Fin 8 => P v = true ∧ c v = true)
  set F := univ.filter (fun v : Fin 8 => P v = true ∧ c v = false)
  have hTF : T.card + F.card = 4 := by
    have hdisj : Disjoint T F := by
      rw [disjoint_left]
      intro x hxT hxF
      simp only [T, F, mem_filter, mem_univ, true_and] at hxT hxF
      rw [hxT.2] at hxF
      exact Bool.noConfusion hxF.2
    have hunion : T ∪ F = S := by
      ext x
      simp only [T, F, S, mem_union, mem_filter, mem_univ, true_and]
      cases c x <;> simp
    rw [← card_union_of_disjoint hdisj, hunion, hP_card]
  have hle : T.card ≤ 2 := by
    by_contra hgt
    push_neg at hgt
    have hne : T.Nonempty := card_pos.mp (by omega)
    obtain ⟨v, hv⟩ := hne
    simp only [T, mem_filter, mem_univ, true_and] at hv
    have hv_u := hu v
    have hsame : univ.filter (fun w => G.Adj v w ∧ c w = c v) = T.erase v := by
      ext w
      simp only [T, mem_erase, mem_filter, mem_univ, true_and,
        hP_adj v w hv.1, hv.2]
      tauto
    have hdiff : univ.filter (fun w => G.Adj v w ∧ c w ≠ c v) = F := by
      ext w
      simp only [F, mem_filter, mem_univ, true_and, hP_adj v w hv.1, hv.2]
      constructor
      · rintro ⟨⟨_, hPw⟩, hcw⟩
        exact ⟨hPw, by cases h : c w <;> simp_all⟩
      · rintro ⟨hPw, hcw⟩
        refine ⟨⟨?_, hPw⟩, by simp [hcw]⟩
        intro heq; subst heq; rw [hv.2] at hcw; exact Bool.noConfusion hcw
    rw [hsame, hdiff, card_erase_of_mem (by simp [T, hv])] at hv_u
    omega
  have hge : 2 ≤ T.card := by
    by_contra hlt
    push_neg at hlt
    have hFgt : 2 < F.card := by omega
    have hne : F.Nonempty := card_pos.mp (by omega)
    obtain ⟨v, hv⟩ := hne
    simp only [F, mem_filter, mem_univ, true_and] at hv
    have hv_u := hu v
    have hsame : univ.filter (fun w => G.Adj v w ∧ c w = c v) = F.erase v := by
      ext w
      simp only [F, mem_erase, mem_filter, mem_univ, true_and,
        hP_adj v w hv.1, hv.2]
      tauto
    have hdiff : univ.filter (fun w => G.Adj v w ∧ c w ≠ c v) = T := by
      ext w
      simp only [T, mem_filter, mem_univ, true_and, hP_adj v w hv.1, hv.2]
      constructor
      · rintro ⟨⟨_, hPw⟩, hcw⟩
        exact ⟨hPw, by cases h : c w <;> simp_all⟩
      · rintro ⟨hPw, hcw⟩
        refine ⟨⟨?_, hPw⟩, by simp [hcw]⟩
        intro heq; subst heq; rw [hv.2] at hcw; exact Bool.noConfusion hcw
    rw [hsame, hdiff, card_erase_of_mem (by simp [F, hv])] at hv_u
    omega
  omega

lemma not_imbalanced : ¬ OMA.S_mo_261026.Imbalanced G := by
  rintro ⟨c, hu, hne⟩
  have h1 : (univ.filter (fun v : Fin 8 => decide (v.val < 4) = true ∧ c v = true)).card = 2 := by
    apply half_card_eq_two c hu (fun v => decide (v.val < 4))
    · intro u v hu4
      simp only [decide_eq_true_eq] at hu4 ⊢
      simp [G, hu4]
    · decide
  have h2 : (univ.filter (fun v : Fin 8 => decide (4 ≤ v.val) = true ∧ c v = true)).card = 2 := by
    apply half_card_eq_two c hu (fun v => decide (4 ≤ v.val))
    · intro u v hu4
      simp only [decide_eq_true_eq] at hu4 ⊢
      have hnu : ¬ u.val < 4 := by omega
      simp only [G, hnu, false_iff, not_lt]
    · decide
  have hT : (univ.filter (fun v : Fin 8 => c v = true)).card = 4 := by
    set A := univ.filter (fun v : Fin 8 => decide (v.val < 4) = true ∧ c v = true)
    set B := univ.filter (fun v : Fin 8 => decide (4 ≤ v.val) = true ∧ c v = true)
    have hdisj : Disjoint A B := by
      rw [disjoint_left]
      intro x hxA hxB
      simp only [A, B, mem_filter, mem_univ, true_and, decide_eq_true_eq] at hxA hxB
      omega
    have hunion : A ∪ B = univ.filter (fun v : Fin 8 => c v = true) := by
      ext x
      simp only [A, B, mem_union, mem_filter, mem_univ, true_and,
        decide_eq_true_eq]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      · intro h
        by_cases hx : x.val < 4
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨by omega, h⟩
    rw [← hunion, card_union_of_disjoint hdisj, h1, h2]
  have hTF : (univ.filter (fun v : Fin 8 => c v = true)).card +
      (univ.filter (fun v : Fin 8 => c v = false)).card = 8 := by
    have hdisj : Disjoint (univ.filter (fun v : Fin 8 => c v = true))
        (univ.filter (fun v : Fin 8 => c v = false)) := by
      rw [disjoint_left]
      intro x h1 h2
      simp only [mem_filter, mem_univ, true_and] at h1 h2
      rw [h1] at h2
      exact Bool.noConfusion h2
    have hunion : univ.filter (fun v : Fin 8 => c v = true) ∪
        univ.filter (fun v : Fin 8 => c v = false) = univ := by
      ext x
      simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
      cases c x <;> simp
    rw [← card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fin]
  omega

end MO261026

theorem OMA.solution : type_of% @OMA.S_mo_261026.main := by
  intro h
  exact MO261026.not_imbalanced (h 8 MO261026.G MO261026.deg_eq_three MO261026.not_ham)
