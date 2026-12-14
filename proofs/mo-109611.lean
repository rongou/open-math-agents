import OMAStatements.S_mo_109611
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_109611.main := by
  intro G _ _ _
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (Nat.card G + 1)
  refine ⟨p, hp, ?_⟩
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
  refine ⟨P, ?_⟩
  have hndvd : ¬ p ∣ Nat.card G := by
    intro h
    have := Nat.le_of_dvd Nat.card_pos h
    omega
  have hc : Nat.card P = 1 := by
    rw [Sylow.card_eq_multiplicity, Nat.factorization_eq_zero_of_not_dvd hndvd, pow_zero]
  have : Subsingleton P := (Nat.card_eq_one_iff_unique.mp hc).1
  infer_instance
