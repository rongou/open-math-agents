import OMAStatements.S_mo_414381
import Mathlib

open OMA.S_mo_414381

theorem OMA.solution : type_of% @OMA.S_mo_414381.main := by
  intro k M _ _ _
  dsimp only
  rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis M k)]
  have hk (n : ℕ) : KilledBy k M n ↔ ∀ m : M, m ^ n = 1 := by
    constructor
    · intro h m
      let f : M →* (MonoidAlgebra k M)ˣ :=
        (MonoidAlgebra.of k M).toHomUnits
      have e := congrArg (fun g : M →* (MonoidAlgebra k M)ˣ =>
        ((g m : (MonoidAlgebra k M)ˣ) : MonoidAlgebra k M))
        (h (MonoidAlgebra k M) f)
      apply MonoidAlgebra.of_injective (R := k)
      rw [map_pow, map_one]
      exact e
    · intro h R _ _ χ
      apply MonoidHom.ext
      intro m
      simpa using
        congrArg χ (h m)
  simp only [hk]
  rw [← Nat.card_eq_fintype_card]
  have he : 0 < Monoid.exponent M := Nat.pos_of_neZero _
  constructor
  · rintro ⟨_, h, hmin⟩
    have hd : Monoid.exponent M ∣ Nat.card M := Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr h
    apply IsCyclic.of_exponent_eq_card
    exact le_antisymm (Nat.le_of_dvd Nat.card_pos hd)
        (hmin _ he (Monoid.pow_exponent_eq_one (G := M)))
  · intro h
    rw [← IsCyclic.exponent_eq_card (α := M)]
    refine ⟨he, Monoid.pow_exponent_eq_one, ?_⟩
    intro n hn hkill
    exact Nat.le_of_dvd hn (Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr hkill)
