import OMAStatements.S_mo_455897
import Mathlib
open OMA.S_mo_455897 Set Metric

theorem OMA.solution : type_of% @OMA.S_mo_455897.main := by
  rintro D hD hi w hw hDw ⟨F,hF,hd,hl⟩
  classical
  have hn : F D w ≠ 0 := fun h => ((hF D hD hi).2 w hw).mp h hDw
  have hs : ∀ x, D x ≠ 0 → insertPoint D w x ≠ 0 := by
    intro x hx
    unfold insertPoint
    split <;> omega
  have he' (w : ℂ) (hw : w ∈ disk) : Divisor (insertPoint D w) := by
    constructor
    · intro z hz
      have hne : z ≠ w := fun h => hz (h ▸ hw)
      simp [insertPoint,hne,hD.1 z hz]
    · intro r hr
      apply ((hD.2 r hr).insert w).subset
      rintro x ⟨hx,hx'⟩
      by_cases h : x = w
      · exact Or.inl h
      · exact Or.inr ⟨hx,by simpa [insertPoint,h] using hx'⟩
  have hz : F (insertPoint D w) w = 0 := ((hF _ (he' w hw) (hi.mono (fun x hx => hs x hx))).2 w hw).mpr (by simp [insertPoint])
  have hp := norm_pos_iff.mpr hn
  obtain ⟨r,hr,hb⟩ := hl (‖F D w‖ / 2) (by positivity)
  have hw' : ‖w‖ < 1 := by simpa [disk,mem_ball,dist_zero_right] using hw
  obtain ⟨s,hs1,hs2⟩ := exists_between (max_lt hr hw')
  have hws : ‖w‖ < s := lt_of_le_of_lt (le_max_right _ _) hs1
  have hsp : 0 < s := lt_of_le_of_lt (norm_nonneg _) hws
  let g := fun z => F (insertPoint D z) w - F D w
  have hg : DifferentiableOn ℂ g disk := hd.sub (differentiableOn_const _)
  have hsub : closure (ball (0:ℂ) s) ⊆ disk := by
    rw [closure_ball 0 hsp.ne']
    intro x hx
    exact lt_of_le_of_lt hx hs2
  have hdc : DiffContOnCl ℂ g (ball 0 s) := ⟨hg.mono (Subset.trans subset_closure hsub),hg.continuousOn.mono hsub⟩
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le (f := g) (isBounded_ball (x := (0:ℂ)) (r := s)) hdc (C := ‖F D w‖ / 2) (by
    intro z h
    rw [frontier_ball 0 hsp.ne'] at h
    have heq : ‖z‖ = s := by simpa [mem_sphere,dist_zero_right] using h
    apply le_of_lt (hb _ (he' z (by simpa [disk,mem_ball,dist_zero_right,heq] using hs2)) _ _)
    · apply hi.mono
      intro x hx
      change D x ≠ 0 at hx
      change insertPoint D z x ≠ 0
      unfold insertPoint
      split <;> omega
    · intro x hx
      have hne : x ≠ z := by
        rintro rfl
        linarith [le_max_left r ‖w‖]
      simp [insertPoint,hne]) (z := w) (subset_closure (by simpa [mem_ball,dist_zero_right] using hws))
  simp [g,hz] at hmax
  linarith
