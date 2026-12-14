import Mathlib

/-!
# Diffeomorphisms of Euclidean space

Source: https://mathoverflow.net/questions/275198
Credit: @kent234535

We give an example in dimension two, using the complex plane as the real plane.
A compactly supported smooth isotopy uses one radius outside which every time slice is the identity. We ask for
two nonidentity elements of this group for which no product of zero, one,
or two signed conjugates represents the first element.
-/

open scoped ContDiff

namespace OMA.S_mo_275198

abbrev PlaneMap := ℂ ≃ ℂ

def IsCompactlyIsotopic (f : PlaneMap) : Prop :=
  ∃ (H : ℝ → PlaneMap) (R : ℝ),
    H 0 = Equiv.refl ℂ ∧ H 1 = f ∧
    ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => H p.1 p.2) (Set.Icc 0 1 ×ˢ Set.univ) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiff ℝ ∞ (H t).symm ∧
      ∀ z : ℂ, R ≤ ‖z‖ → H t z = z

def signed (g : PlaneMap) (b : Bool) : PlaneMap := if b then g else g.symm

def conjugate (h g : PlaneMap) : PlaneMap := (h.symm.trans g).trans h

theorem main :
    ∃ f g : PlaneMap, IsCompactlyIsotopic f ∧ IsCompactlyIsotopic g ∧
      f ≠ Equiv.refl ℂ ∧ g ≠ Equiv.refl ℂ ∧
      (∀ h, IsCompactlyIsotopic h → ∀ b, f ≠ conjugate h (signed g b)) ∧
      ∀ h k, IsCompactlyIsotopic h → IsCompactlyIsotopic k → ∀ b c,
        f ≠ (conjugate h (signed g b)).trans (conjugate k (signed g c)) := by
  sorry

end OMA.S_mo_275198
