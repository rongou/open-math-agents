import OMAStatements.S_mo_248407
import Mathlib
open OMA.S_mo_248407 TrivSqZeroExt

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_248407.main) := by
  intro h
  let f : ℤ →+* ZMod 2 := Int.castRingHom _
  have ht : ∀ (R) [CommRing R], Lifts f (fstHom R R R).toRingHom := by
    intro R _ a b hab
    refine ⟨(inlHom R R).comp b, ⟨rfl, Subsingleton.elim _ _⟩, ?_⟩
    · intro c hc
      ext1 x
      obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x
      simp
  let p : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide) _
  have hp : Function.Surjective p := by
    intro x
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x
    exact ⟨n, map_intCast p n⟩
  have hk : RingHom.ker p ^ 2 = ⊥ := by
    rw [pow_two, eq_bot_iff, Ideal.mul_le]
    change ∀ x, p x = 0 → ∀ y, p y = 0 → x * y = 0
    decide
  obtain ⟨c, hc, _⟩ := (h f).mp ht p hp ⟨2,hk⟩ (Int.castRingHom _) (RingHom.id _) (Subsingleton.elim _ _)
  have hh := congrArg c (show (2 : ZMod 2) = 0 by decide)
  rw [map_ofNat, map_zero] at hh
  exact (by decide : (2 : ZMod 4) ≠ 0) hh

