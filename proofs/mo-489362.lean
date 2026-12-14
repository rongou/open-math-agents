import OMAStatements.S_mo_489362
import Mathlib
open OMA.S_mo_489362
theorem OMA.solution : type_of% @OMA.S_mo_489362.main := by
  classical
  refine ⟨fun c q => ⟨fun ⟨x, h⟩ => ?_, ?_⟩, ⟨fun b => if b then (0,1) else (1,0), fun T => ⟨fun ⟨a, ha⟩ => ⟨0, by unfold indicator; rw [if_pos ⟨a, fun n => by simp [ha n]⟩]; norm_num⟩, fun ⟨x, hx⟩ => ?_⟩⟩⟩
  · unfold indicator at h; split at h
    · obtain ⟨a, ha⟩ := ‹member c x›; exact .inr ⟨by exact_mod_cast h, a, fun i j => by exact_mod_cast (ha i).1.trans (ha j).2⟩
    · exact .inl (by exact_mod_cast h)
  · rintro (hq | ⟨hq, a, ha⟩)
    · have : (q : ℝ) < 0 := by exact_mod_cast hq
      exact ⟨0, by unfold indicator; split <;> linarith⟩
    · have h i j : ((c (seg a i)).1 : ℝ) ≤ (c (seg a j)).2 := by exact_mod_cast ha i j
      have hb : BddAbove (Set.range fun i => ((c (seg a i)).1 : ℝ)) := ⟨_, by rintro _ ⟨i, rfl⟩; exact h i 0⟩
      exact ⟨_, by rw [indicator, if_pos ⟨a, fun n => ⟨le_csSup hb ⟨n, rfl⟩, csSup_le (Set.range_nonempty _) (by rintro _ ⟨i, rfl⟩; exact h i n)⟩⟩]; exact_mod_cast hq⟩
  · unfold indicator at hx; split at hx
    · obtain ⟨a, ha⟩ := ‹member _ x›
      exact ⟨a, fun n => by cases e : T (seg a n) <;> [(have := ha n; simp [e] at this; linarith); rfl]⟩
    · linarith
