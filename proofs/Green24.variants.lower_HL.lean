import FormalConjectures.GreensOpenProblems.«24»

/-! Original proof by @Deldor14 (PR #162). Uses the interval construction from @jacklarmer’s proof. -/
open Green24 Green24.variants Filter Finset

theorem OMA.solution : type_of% @Green24.variants.lower_HL := by
  apply le_limsup_of_frequently_le _ ⟨1, eventually_map.2 (.of_forall fun n =>
    div_le_one_of_le₀ (mod_cast upper_trivial) (by positivity))⟩
  apply frequently_atTop.mpr
  intro n
  let m := n + 1
  refine ⟨6 * m, by omega, ?_⟩
  let A : Finset ℤ := Ico 0 (6 * m)
  have h : 3 * m * m ≤ max013AffineTranslates (6 * m) := by
    -- Count these parameter pairs directly against the supremum.
    unfold max013AffineTranslates
    refine le_csSup_of_le ⟨(6 * m) * (6 * m), ?_⟩ ⟨A, by simp [A, Int.card_Ico]; omega, rfl⟩ ?_
    · rintro _ ⟨B, hb, rfl⟩
      exact (card_filter_le ..).trans_eq (by simp [hb])
    · let f (u : Fin (3 * m) × Fin m) : ℤ × ℤ := (u.1, (u.1 : ℤ) + u.2 + 1)
      simpa using card_le_card_of_injOn (s := univ) f
        (fun u _ => by have := u.1.isLt; have := u.2.isLt; simp [f, A]; omega)
        (fun u _ v _ h => by simp [f, Prod.ext_iff] at h ⊢; omega)
  push_cast
  have : (3 : ℝ) * m * m ≤ max013AffineTranslates (6 * m) := mod_cast h
  apply (le_div_iff₀ (by positivity)).2
  linarith
