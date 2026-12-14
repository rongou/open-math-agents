import OMAStatements.S_oeis_a382617
import Mathlib

-- p^2 + k^2 divides p^2 k^2 + p^4 = (p^2 + k^2) p^2, hence divides p^4, so it is p^e with e at most 4.
-- Then e = 2 gives k = 0, e = 3 gives k = m p, and the other exponents are ruled out by nlinarith.
theorem OMA.solution : type_of% @OMA.S_oeis_a382617.main := by
  intro m p hm hp
  have := hp.two_le
  refine ⟨by cases m <;> simp_all, fun k => ⟨fun h => ?_, fun hk => ⟨k*m, by obtain rfl | rfl := hk <;> subst hm <;> ring⟩⟩⟩
  obtain ⟨e, he, h2⟩ := (Nat.dvd_prime_pow hp (m := 4)).1 ((Nat.dvd_add_right h).1 ⟨p^2, by ring⟩)
  interval_cases e <;> try by_cases h : k < p^2 <;> nlinarith
  · simp_all
  · exact .inr (Nat.mul_self_inj.1 (by subst hm; linarith))

