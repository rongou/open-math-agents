import OMAStatements.S_mo_436062
import Mathlib

open Set

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_436062.main) := by
  intro h
  have mnz {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) : max a b ≠ 0 := by
    rcases le_total a b with h' | h' <;> [rwa [max_eq_right h']; rwa [max_eq_left h']]
  let sg : AddSemigroup ℝ := { add := max, add_assoc := max_assoc }
  let _ : Add ℝ := sg.toAdd
  have hc : SeparatelyContinuousAdd ℝ := by
    constructor <;> intro a
    · exact continuous_const.max continuous_id
    · exact continuous_id.max continuous_const
  let S : AddSubsemigroup ℝ := { carrier := {x | x ≠ 0}, add_mem' := fun ha hb => mnz ha hb }
  let E : AddSubsemigroup (ℝ × ℝ) :=
    { carrier := {q | q.1 ≠ 0 ∧ q.2 ≠ 0 ∧ (0 ≤ q.1 ∨ 1 ≤ q.2)}
      add_mem' := @fun a b ha hb => ⟨mnz ha.1 hb.1, mnz ha.2.1 hb.2.1, by
        change 0 ≤ max a.1 b.1 ∨ 1 ≤ max a.2 b.2
        by_cases hp : 0 ≤ max a.1 b.1
        · exact .inl hp
        · exact .inr ((ha.2.2.resolve_left fun h0 => hp (h0.trans (le_max_left _ _))).trans (le_max_left _ _))⟩ }
  have h0 : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by simp [closure_Ioi]
  have hd : Continuous fun x : ℝ => (x, x) := continuous_id.prodMk continuous_id
  have hE0 : ((0, 0) : ℝ × ℝ) ∈ closure (E : Set (ℝ × ℝ)) :=
    closure_mono (s := (fun x : ℝ => (x, x)) '' Ioi 0)
      (by rintro _ ⟨x, hx : 0 < x, rfl⟩; exact ⟨hx.ne', hx.ne', .inl hx.le⟩)
      (mem_closure_image (f := fun x : ℝ => (x, x)) (x := 0) hd.continuousAt h0)
  have hr := @h ℝ inferInstance sg hc S 0 (max_self 0) (fun hn => hn rfl)
    (closure_mono (fun _ hx => ne_of_gt hx) h0) E (fun _ hq => ⟨hq.1, hq.2.1⟩) hE0
    (Iio 0) (fun x hx => ⟨(x, 1), show (x, (1 : ℝ)) ∈ E from ⟨ne_of_lt hx, one_ne_zero, .inr le_rfl⟩, rfl⟩)
    (by simp [closure_Iio])
  have hc0 : (1 : ℝ) ≤ ((0, 0) : ℝ × ℝ).2 := closure_minimal (s := (Iio 0 ×ˢ (S : Set ℝ)) ∩ E) (t := {q : ℝ × ℝ | 1 ≤ q.2})
    (fun q (hq : q ∈ (Iio (0 : ℝ) ×ˢ (S : Set ℝ)) ∩ (E : Set (ℝ × ℝ))) => hq.2.2.2.resolve_left (not_le_of_gt hq.1.1))
    (isClosed_le continuous_const continuous_snd) hr
  norm_num at hc0
