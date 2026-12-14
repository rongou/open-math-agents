import OMAReductions.R_oeis_a284027_R2

/-! Rule 782 central overlap: the unbounded exterior support condition implies
the exact H2 conclusion once the finite generation-25/29 certificate is fixed.
The conditional argument is adapted from the Lean-verified replay in note
#1914246; the finite certificate is separated as H1. -/

namespace OMA.R_oeis_a284027_R2_H2_R1

open OMA.S_oeis_a284027 OMA.R_oeis_a284027_R2

private theorem quietStep (t : Nat) (h : (cell 782 t 2 0 = false ∧ cell 782 t 2 1 = true ∧ cell 782 t 2 2 = false ∧ cell 782 t 3 1 = false ∧ cell 782 t 3 2 = false ∧ cell 782 t 3 3 = false ∧ cell 782 t 4 1 = true ∧ cell 782 t 4 2 = false)) (axis3 : cell 782 t 3 0 = false)
    (axis4 : cell 782 t 4 0 = false) (support : (cell 782 t 5 2 = true ∨ cell 782 t 4 3 = true)) : (cell 782 (t+1) 2 0 = false ∧ cell 782 (t+1) 2 1 = true ∧ cell 782 (t+1) 2 2 = false ∧ cell 782 (t+1) 3 1 = false ∧ cell 782 (t+1) 3 2 = false ∧ cell 782 (t+1) 3 3 = false ∧ cell 782 (t+1) 4 1 = true ∧ cell 782 (t+1) 4 2 = false) := by
  have h2m : cell 782 t 2 (-1) = cell 782 t 2 1 := cell_neg_j t 2 1
  have h12 : cell 782 t 1 2 = cell 782 t 2 1 := cell_swap t 2 1
  have h23 : cell 782 t 2 3 = cell 782 t 3 2 := cell_swap t 3 2
  have h34 : cell 782 t 3 4 = cell 782 t 4 3 := cell_swap t 4 3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [cell_succ, Int.reduceAdd, Int.reduceSub]
  · rw [h.1, axis3, h.2.1, h2m, h.2.1]
    cases cell 782 t 1 0 <;> rfl
  · rw [h.2.1, h.2.2.2.1, h.2.2.1, h.1]
    cases cell 782 t 1 1 <;> rfl
  · rw [h.2.2.1, h.2.2.2.2.1, h12, h23, h.2.2.2.2.1, h.2.1]
    rfl
  · rw [h.2.2.2.1, h.2.2.2.2.2.2.1, h.2.1, h.2.2.2.2.1, axis3]
    rfl
  · rw [h.2.2.2.2.1, h.2.2.2.2.2.2.2, h.2.2.1, h.2.2.2.2.2.1, h.2.2.2.1]
    rfl
  · rw [h.2.2.2.2.2.1, h23, h.2.2.2.2.1, h34]
    cases cell 782 t 4 3 <;> rfl
  · rw [h.2.2.2.2.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2.2, axis4]
    cases cell 782 t 5 1 <;> rfl
  · rw [h.2.2.2.2.2.2.2, h.2.2.2.2.1, h.2.2.2.2.2.2.1]
    rcases support with he | hn
    · rw [he]
      cases cell 782 t 4 3 <;> rfl
    · rw [hn]
      cases cell 782 t 5 2 <;> rfl

theorem outerSupport_of_quiet_steps (t : Nat) (h : (cell 782 t 2 0 = false ∧ cell 782 t 2 1 = true ∧ cell 782 t 2 2 = false ∧ cell 782 t 3 1 = false ∧ cell 782 t 3 2 = false ∧ cell 782 t 3 3 = false ∧ cell 782 t 4 1 = true ∧ cell 782 t 4 2 = false)) (h' : (cell 782 (t+1) 2 0 = false ∧ cell 782 (t+1) 2 1 = true ∧ cell 782 (t+1) 2 2 = false ∧ cell 782 (t+1) 3 1 = false ∧ cell 782 (t+1) 3 2 = false ∧ cell 782 (t+1) 3 3 = false ∧ cell 782 (t+1) 4 1 = true ∧ cell 782 (t+1) 4 2 = false)) :
    (cell 782 t 5 2 = true ∨ cell 782 t 4 3 = true) := by
  by_contra! hbad
  have h0 : cell 782 t 5 2 = false := by simpa using hbad.1
  have h1 : cell 782 t 4 3 = false := by simpa using hbad.2
  have h42 := h'.2.2.2.2.2.2.2
  simp only [cell_succ, Int.reduceAdd, Int.reduceSub, h.2.2.2.2.2.2.2, h0, h.2.2.2.2.1, h1, h.2.2.2.2.2.2.1] at h42
  change true = false at h42
  contradiction

private theorem quietOrbit {Edge : Nat → Prop}
    (edgeBase : Edge 22)
    (edgeStep : ∀ t, 22 ≤ t → Edge t → Edge (t+1))
    (midStep : ∀ t, Edge t → (∀ x : ℕ, 3 ≤ x → x+17 ≤ t+1 → cell 782 t x 0 = false) → cell 782 t 2 0 = false → (∀ x : ℕ, 3 ≤ x → x+17 ≤ (t+1)+1 → cell 782 (t+1) x 0 = false))
    (mid29 : ∀ x : ℕ, 3 ≤ x → x+17 ≤ 30 → cell 782 29 x 0 = false) (quiet29 : cell 782 29 2 0 = false ∧ cell 782 29 2 1 = true ∧ cell 782 29 2 2 = false ∧ cell 782 29 3 1 = false ∧ cell 782 29 3 2 = false ∧ cell 782 29 3 3 = false ∧ cell 782 29 4 1 = true ∧ cell 782 29 4 2 = false)
    (support : ∀ t, 29 ≤ t → (cell 782 t 5 2 = true ∨ cell 782 t 4 3 = true)) :
    ∀ t, 29 ≤ t → (cell 782 t 2 0 = false ∧ cell 782 t 2 1 = true ∧ cell 782 t 2 2 = false ∧ cell 782 t 3 1 = false ∧ cell 782 t 3 2 = false ∧ cell 782 t 3 3 = false ∧ cell 782 t 4 1 = true ∧ cell 782 t 4 2 = false) := by
  have edge29 : Edge 29 := Nat.le_induction edgeBase edgeStep 29 (by decide)
  intro t ht
  have hall : Edge t ∧ (∀ x : ℕ, 3 ≤ x → x+17 ≤ t+1 → cell 782 t x 0 = false) ∧ (cell 782 t 2 0 = false ∧ cell 782 t 2 1 = true ∧ cell 782 t 2 2 = false ∧ cell 782 t 3 1 = false ∧ cell 782 t 3 2 = false ∧ cell 782 t 3 3 = false ∧ cell 782 t 4 1 = true ∧ cell 782 t 4 2 = false) := by
    induction t, ht using Nat.le_induction with
    | base => exact ⟨edge29, mid29, quiet29⟩
    | succ t ht ih =>
      obtain ⟨he, hm, hq⟩ := ih
      exact ⟨edgeStep t (by omega) he, midStep t he hm hq.1,
        quietStep t hq (hm 3 (by decide) (by omega)) (hm 4 (by decide) (by omega))
          (support t ht)⟩
  exact hall.2.2

theorem quiet_of_outer_support (mid29 : ∀ x : ℕ, 3 ≤ x → x+17 ≤ 30 → cell 782 29 x 0 = false) (quiet29 : cell 782 29 2 0 = false ∧ cell 782 29 2 1 = true ∧ cell 782 29 2 2 = false ∧ cell 782 29 3 1 = false ∧ cell 782 29 3 2 = false ∧ cell 782 29 3 3 = false ∧ cell 782 29 4 1 = true ∧ cell 782 29 4 2 = false)
    (support : ∀ t, 29 ≤ t → (cell 782 t 5 2 = true ∨ cell 782 t 4 3 = true)) :
    ∀ t, 29 ≤ t → (cell 782 t 2 0 = false ∧ cell 782 t 2 1 = true ∧ cell 782 t 2 2 = false ∧ cell 782 t 3 1 = false ∧ cell 782 t 3 2 = false ∧ cell 782 t 3 3 = false ∧ cell 782 t 4 1 = true ∧ cell 782 t 4 2 = false) :=
  quietOrbit inv_base inv_step mid_step mid29 quiet29 support


def H1 : Prop :=
  cell 782 25 3 1 = false ∧ (∀ x : ℕ, 3 ≤ x → x+17 ≤ 30 → cell 782 29 x 0 = false) ∧ (cell 782 29 2 0 = false ∧ cell 782 29 2 1 = true ∧ cell 782 29 2 2 = false ∧ cell 782 29 3 1 = false ∧ cell 782 29 3 2 = false ∧ cell 782 29 3 3 = false ∧ cell 782 29 4 1 = true ∧ cell 782 29 4 2 = false)
def H2 : Prop := ∀ t : ℕ, 29 ≤ t → (cell 782 t 5 2 = true ∨ cell 782 t 4 3 = true)

theorem main : H1 → H2 → OMA.R_oeis_a284027_R2.H2 := by
  rintro ⟨h25, hmid29, hquiet29⟩ hsupport
  intro t h22 hphase hboth
  by_cases ht : 29 ≤ t
  · have hq := quiet_of_outer_support hmid29 hquiet29 hsupport t ht
    rw [hq.2.2.2.1] at hboth
    cases hboth.2
  · have heq : t = 25 := by omega
    subst t
    rw [h25] at hboth
    cases hboth.2

end OMA.R_oeis_a284027_R2_H2_R1
