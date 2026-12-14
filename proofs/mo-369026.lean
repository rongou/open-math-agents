import OMAStatements.S_mo_369026
import Mathlib.Data.Int.Interval

open OMA.S_mo_369026

theorem OMA.solution : type_of% @OMA.S_mo_369026.main := by
  intro L _
  constructor
  · intro u
    constructor
    · refine ⟨toLex ((ofLex u).1, (ofLex u).2 + 1), ?_, ?_⟩
      · rw [Prod.Lex.lt_iff]
        exact Or.inr ⟨rfl, by simp⟩
      · intro w hw
        rw [Prod.Lex.lt_iff] at hw
        rw [Prod.Lex.le_iff]
        simp only [ofLex_toLex]
        rcases hw with hlt | ⟨heq, hlt⟩
        · exact Or.inl hlt
        · exact Or.inr ⟨heq, by omega⟩
    · refine ⟨toLex ((ofLex u).1, (ofLex u).2 - 1), ?_, ?_⟩
      · rw [Prod.Lex.lt_iff]
        exact Or.inr ⟨rfl, by simp⟩
      · intro w hw
        rw [Prod.Lex.lt_iff] at hw
        rw [Prod.Lex.le_iff]
        simp only [ofLex_toLex]
        rcases hw with hlt | ⟨heq, hlt⟩
        · exact Or.inl hlt
        · exact Or.inr ⟨heq, by omega⟩
  · intro u v
    constructor
    · intro hfin
      by_contra hne
      have hinf : ∀ (a b : L ×ₗ ℤ), (ofLex a).1 < (ofLex b).1 →
          (Set.Icc a b).Infinite := by
        intro a b hab
        refine Set.infinite_of_injective_forall_mem
          (f := fun t : ℕ => toLex ((ofLex a).1, (ofLex a).2 + (t : ℤ))) ?_ ?_
        · intro t₁ t₂ ht
          have h2 : (ofLex a).2 + (t₁ : ℤ) = (ofLex a).2 + (t₂ : ℤ) :=
            congrArg (fun p => (ofLex p).2) ht
          omega
        · intro t
          refine ⟨?_, ?_⟩
          · rw [Prod.Lex.le_iff]
            simp only [ofLex_toLex]
            exact Or.inr ⟨trivial, by omega⟩
          · rw [Prod.Lex.le_iff]
            simp only [ofLex_toLex]
            exact Or.inl hab
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : u ≤ v := Prod.Lex.le_iff.mpr (Or.inl hlt)
        rw [min_eq_left hle, max_eq_right hle] at hfin
        exact hinf u v hlt hfin
      · have hle : v ≤ u := Prod.Lex.le_iff.mpr (Or.inl hgt)
        rw [min_eq_right hle, max_eq_left hle] at hfin
        exact hinf v u hgt hfin
    · intro hxy
      set x := (ofLex u).1
      set m := (ofLex u).2
      set n := (ofLex v).2
      have hsub : Set.Icc (min u v) (max u v) ⊆
          (fun k : ℤ => toLex (x, k)) '' Set.Icc (min m n) (max m n) := by
        intro w ⟨hlo, hhi⟩
        have hlo' : toLex (x, min m n) ≤ w := by
          rcases le_total m n with hmn | hmn
          · have huv : u ≤ v := Prod.Lex.le_iff.mpr (Or.inr ⟨hxy, hmn⟩)
            rw [min_eq_left hmn]
            rw [min_eq_left huv] at hlo
            have hu : toLex (x, m) = u := by
              apply ofLex.injective
              simp [x, m]
            rwa [hu]
          · have hvu : v ≤ u := Prod.Lex.le_iff.mpr (Or.inr ⟨hxy.symm, hmn⟩)
            rw [min_eq_right hmn]
            rw [min_eq_right hvu] at hlo
            have hv : toLex (x, n) = v := by
              apply ofLex.injective
              simp [x, n, hxy]
            rwa [hv]
        have hhi' : w ≤ toLex (x, max m n) := by
          rcases le_total m n with hmn | hmn
          · have huv : u ≤ v := Prod.Lex.le_iff.mpr (Or.inr ⟨hxy, hmn⟩)
            rw [max_eq_right hmn]
            rw [max_eq_right huv] at hhi
            have hv : toLex (x, n) = v := by
              apply ofLex.injective
              simp [x, n, hxy]
            rwa [hv]
          · have hvu : v ≤ u := Prod.Lex.le_iff.mpr (Or.inr ⟨hxy.symm, hmn⟩)
            rw [max_eq_left hmn]
            rw [max_eq_left hvu] at hhi
            have hu : toLex (x, m) = u := by
              apply ofLex.injective
              simp [x, m]
            rwa [hu]
        rw [Prod.Lex.le_iff] at hlo' hhi'
        simp only [ofLex_toLex] at hlo' hhi'
        have hxw : x = (ofLex w).1 := by
          rcases hlo' with h1 | ⟨h1, _⟩
          · rcases hhi' with h2 | ⟨h2, _⟩
            · exact absurd (lt_trans h1 h2) (lt_irrefl x)
            · rw [h2] at h1
              exact absurd h1 (lt_irrefl x)
          · exact h1
        refine ⟨(ofLex w).2, ⟨?_, ?_⟩, ?_⟩
        · rcases hlo' with h1 | ⟨_, h2⟩
          · rw [← hxw] at h1
            exact absurd h1 (lt_irrefl x)
          · exact h2
        · rcases hhi' with h1 | ⟨_, h2⟩
          · rw [← hxw] at h1
            exact absurd h1 (lt_irrefl x)
          · exact h2
        · apply ofLex.injective
          simp [hxw]
      exact ((Set.finite_Icc (min m n) (max m n)).image _).subset hsub
