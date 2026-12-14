import OMAStatements.S_mo_455180
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_455180.main := fun p hp => ⟨fun ⟨q, s, h⟩ => by
    obtain ⟨a, ha⟩ := s 1; obtain ⟨b, hb⟩ := s (-1)
    have e := Finite.injective_iff_surjective.2 s (show q (2*a) = q (2*b) by rw [← h, ← h, ha, hb]; ring)
    by_contra n
    have t : (2 : ZMod p) ≠ 0 := fun z => n <| (Nat.prime_dvd_prime_iff_eq hp.1 Nat.prime_two).1 <| (ZMod.natCast_eq_zero_iff 2 p).1 z
    obtain rfl := mul_left_cancel₀ t e
    exact t (by linear_combination -ha + hb),
  by rintro rfl; exact ⟨(· + 1), fun y => ⟨y - 1, by simp⟩, by decide +revert⟩⟩

