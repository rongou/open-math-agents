import OMAStatements.S_mo_509182

open OMA.S_mo_509182
open HopfAlgebra

theorem OMA.solution : type_of% @OMA.S_mo_509182.main := by
  intro A B _ _ _ _ _ _ _ _ hc he φ hs hn
  have sep (x y : B) (h : ∀ a : A, φ a x = φ a y) : x = y := by
    apply sub_eq_zero.mp
    apply hn
    intro a
    rw [map_sub, h a, sub_self]
  have inv (b : B) : star (antipode ℂ (star (antipode ℂ b))) = b := by
    apply sep
    intro a
    have h := hs (star a) b
    rw [star_star, hs a (star (antipode ℂ b)), star_star] at h
    exact h.symm
  constructor
  · intro ht b
    have comm (x : B) : star (antipode ℂ x) = antipode ℂ (star x) := by
      apply sep
      intro a
      exact star_injective ((hs a x).symm.trans (ht a x))
    simpa only [comm, star_star] using inv b
  · intro hsq a b
    have h := inv (antipode ℂ b)
    rw [hsq] at h
    rw [← star_star (antipode ℂ b), star_inj] at h
    rw [hs, h]
