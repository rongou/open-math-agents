import OMAStatements.S_oeis_a007645
import Mathlib

open Polynomial OMA.S_oeis_a007645 in
theorem OMA.solution : type_of% @OMA.S_oeis_a007645.main := by
  intro p
  have a (j : p.Prime) :
      (p % 3 = 0 ∨ p % 3 = 1) ↔ ∃ k : ℕ, p ∣ k ^ 2 + k + 1 := by
    by_cases b : p = 3
    · subst p
      exact iff_of_true (Or.inl rfl) ⟨1, by decide⟩
    let : Fact p.Prime := ⟨j⟩
    let : NeZero (3 : ZMod p) := ⟨fun k =>
      b ((Nat.prime_dvd_prime_iff_eq j Nat.prime_three).1
        ((ZMod.natCast_eq_zero_iff 3 p).1 k))⟩
    -- Away from characteristic three, roots of X² + X + 1 have order three.
    have c (k : ℕ) : p ∣ k ^ 2 + k + 1 ↔ IsPrimitiveRoot (k : ZMod p) 3 := by
      rw [← isRoot_cyclotomic_iff, cyclotomic_three]
      simp only [IsRoot, eval_add, eval_pow, eval_X, eval_one]
      exact_mod_cast (ZMod.natCast_eq_zero_iff (k ^ 2 + k + 1) p).symm
    have d : p % 3 ≠ 0 := fun h =>
      b ((Nat.prime_dvd_prime_iff_eq Nat.prime_three j).1 (Nat.dvd_of_mod_eq_zero h)).symm
    have := j.two_le
    simp only [d, false_or]
    constructor
    · intro h
      obtain ⟨u, f⟩ := exists_prime_orderOf_dvd_card (G := (ZMod p)ˣ) 3 (by rw [ZMod.card_units]; omega)
      refine ⟨(u : ZMod p).val, (c _).2 ?_⟩
      rw [ZMod.natCast_zmod_val, IsPrimitiveRoot.coe_units_iff]
      exact IsPrimitiveRoot.iff_orderOf.2 f
    · rintro ⟨k, g⟩
      have h := (c k).1 g
      have i := ZMod.orderOf_dvd_card_sub_one (h.ne_zero (by omega))
      rw [← h.eq_orderOf] at i
      omega
  constructor
  · rintro ⟨j, h⟩
    by_cases l : IsA002383 p
    · exact Or.inl l
    · exact Or.inr ⟨⟨j, (a j).1 h⟩, l⟩
  · rintro (⟨j, k, rfl⟩ | ⟨⟨j, h⟩, _⟩)
    · exact ⟨j, (a j).2 ⟨k, dvd_rfl⟩⟩
    · exact ⟨j, (a j).2 h⟩

