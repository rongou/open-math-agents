import OMAStatements.S_oeis_a006972
import Mathlib

open OMA.S_oeis_a006972

theorem OMA.solution : type_of% @OMA.S_oeis_a006972.main := by
  intro p q r a b c d e f g _ _ _ o i j k l m _ n
  have := e.two_le; have := f.two_le; have := g.two_le
  have h : 1 < p * q := by nlinarith
  refine ⟨?_, by nlinarith, Nat.not_prime_mul h.ne' g.one_lt.ne', fun s hs hsd => ?_⟩
  · rw [Nat.squarefree_mul_iff, Nat.squarefree_mul_iff]
    exact ⟨((Nat.coprime_primes e g).2 i).mul_left ((Nat.coprime_primes f g).2 j), ⟨(Nat.coprime_primes e f).2 o, e.squarefree, f.squarefree⟩, g.squarefree⟩
  · rw [hs.dvd_mul, hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs e, Nat.prime_dvd_prime_iff_eq hs f, Nat.prime_dvd_prime_iff_eq hs g] at hsd
    rcases hsd with (rfl | rfl) | rfl <;> refine dvd_trans ?_ n <;> simp only [k, l, m]
      <;> [exact ⟨b * c, by ring⟩; exact ⟨a * c, by ring⟩; exact ⟨a * b, by ring⟩]

