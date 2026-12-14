import OMAStatements.S_mo_71128

open OMA.S_mo_71128

theorem OMA.solution : type_of% @OMA.S_mo_71128.main := by
  classical
  intro S Op s₀ step time size f C D h
  have hr (s : S) (l : List Op) (o : Op) :
      run step s (l ++ [o]) = step (run step s l) o := by
    induction l generalizing s with
    | nil => rfl
    | cons a l ih => exact ih (step s a)
  have ht (s : S) (l : List Op) (o : Op) :
      totalTime step time s (l ++ [o]) =
        totalTime step time s l + time (run step s l) o := by
    induction l generalizing s with
    | nil => simp [totalTime, run]
    | cons a l ih =>
      simp only [List.cons_append, totalTime, run, ih, add_assoc]
  have hb (s : S) (l : List Op) (o : Op) :
      totalBound step size f s (l ++ [o]) =
        totalBound step size f s l + f o (size (run step s l)) := by
    induction l generalizing s with
    | nil => simp [totalBound, run]
    | cons a l ih =>
      simp only [List.cons_append, totalBound, run, ih, add_assoc]
  let credit (l : List Op) : ℝ :=
    C * totalBound step size f s₀ l + D - totalTime step time s₀ l
  let A (s : S) : Set ℝ := {x | ∃ l, run step s₀ l = s ∧ credit l = x}
  have hn (s : S) (x : ℝ) (hx : x ∈ A s) : 0 ≤ x := by
    obtain ⟨l, _, rfl⟩ := hx
    exact sub_nonneg.mpr (h l)
  have hbd (s : S) : BddBelow (A s) := ⟨0, hn s⟩
  have hm (l : List Op) : credit l ∈ A (run step s₀ l) :=
    ⟨l, rfl, rfl⟩
  let Φ (s : S) : ℝ := if (A s).Nonempty then sInf (A s) else 0
  have he (s : S) (hs : (A s).Nonempty) : Φ s = sInf (A s) := if_pos hs
  have hle (l : List Op) : Φ (run step s₀ l) ≤ credit l := by
    rw [he _ ⟨_, hm l⟩]
    exact csInf_le (hbd _) (hm l)
  refine ⟨Φ, ?_, ?_, ?_⟩
  · intro s
    by_cases hs : (A s).Nonempty
    · rw [he _ hs]
      exact le_csInf hs (hn s)
    · simp [Φ, hs]
  · simpa [run, credit, totalTime, totalBound] using hle []
  · intro ops o
    have hs : (A (run step s₀ ops)).Nonempty := ⟨_, hm ops⟩
    have hi : Φ (step (run step s₀ ops) o) +
        time (run step s₀ ops) o - C * f o (size (run step s₀ ops))
        ≤ sInf (A (run step s₀ ops)) := by
      apply le_csInf hs
      intro x hx
      obtain ⟨l, hl, rfl⟩ := hx
      have hp := hle (l ++ [o])
      rw [hr, hl] at hp
      have hc : credit (l ++ [o]) =
          credit l + C * f o (size (run step s₀ ops)) -
            time (run step s₀ ops) o := by
        dsimp [credit]
        rw [ht, hb, hl]
        ring
      rw [hc] at hp
      linarith
    rw [← he _ hs] at hi
    linarith
