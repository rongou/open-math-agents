import OMAStatements.S_arxiv_1904_04628
import Mathlib

-- Problem: arxiv-1904.04628
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_04628.main := by
  intro S G _ eval
  rintro ⟨w0, hw0, htree⟩ ⟨order, hord⟩
  letI := order
  have hmul : ∀ (a : G) {b c : G}, b < c → a * b < a * c := hord
  have claim : ∀ (pos : G → Prop), (∀ a b, pos a → pos b → pos (a * b)) → ¬ pos 1 →
      (∀ g : G, g ≠ 1 → pos g ∨ pos g⁻¹) →
      ∀ path, OMA.S_arxiv_1904_04628.NonorderingSubtree eval path → (∀ w ∈ path, pos (eval w)) → False := by
    intro pos hpm hp1 hpd path h
    induction h with
    | leaf word hne hon hrel =>
      intro hall
      have hprod : ∀ l : List (FreeGroup S), l ≠ [] → (∀ w ∈ l, pos (eval w))
          → pos (eval l.prod) := by
        intro l
        induction l with
        | nil =>
          intro h
          exact absurd rfl h
        | cons a t ih =>
          intro _ hl
          by_cases ht : t = []
          · subst ht
            simpa using hl a (by simp)
          · rw [List.prod_cons, map_mul]
            exact hpm _ _ (hl a (by simp)) (ih ht (fun w hw => hl w (by simp [hw])))
      have h5 := hprod word hne (fun w hw => hall w (hon w hw))
      rw [hrel] at h5
      exact hp1 h5
    | branch w hnt _ _ ihl ihr =>
      intro hall
      rcases hpd (eval w) hnt with h1 | h1
      · refine ihl (fun v hv => ?_)
        rcases List.mem_cons.1 hv with rfl | hv
        · exact h1
        · exact hall v hv
      · refine ihr (fun v hv => ?_)
        rcases List.mem_cons.1 hv with rfl | hv
        · rw [map_inv]
          exact h1
        · exact hall v hv
  rcases lt_trichotomy (eval w0) 1 with h | h | h
  · refine claim (fun g => g < 1) ?_ (lt_irrefl 1) ?_ [w0] htree (by simpa using h)
    · intro a b ha hb
      have h6 := hmul a hb
      rw [mul_one] at h6
      exact lt_trans h6 ha
    · intro g hg
      rcases lt_trichotomy g 1 with h1 | h1 | h1
      · exact Or.inl h1
      · exact absurd h1 hg
      · right
        have h6 := hmul g⁻¹ h1
        rwa [mul_one, inv_mul_cancel] at h6
  · exact hw0 h
  · refine claim (fun g => 1 < g) ?_ (lt_irrefl 1) ?_ [w0] htree (by simpa using h)
    · intro a b ha hb
      have h6 := hmul a hb
      rw [mul_one] at h6
      exact lt_trans ha h6
    · intro g hg
      rcases lt_trichotomy g 1 with h1 | h1 | h1
      · right
        have h6 := hmul g⁻¹ h1
        rwa [mul_one, inv_mul_cancel] at h6
      · exact absurd h1 hg
      · exact Or.inl h1
