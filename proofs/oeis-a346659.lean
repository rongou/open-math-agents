import OMAStatements.S_oeis_a346659
open OMA.S_oeis_a346659
theorem OMA.solution : type_of% @OMA.S_oeis_a346659.main := by
  have k {q p r : ℕ} (hq : q.Prime) (hp : p.Prime) (hr : r.Prime) (h : q*q ∣ p*r) : p*r = q*q := by
    rcases hq.dvd_mul.1 (dvd_of_mul_left_dvd h) with a | a <;> obtain rfl := (Nat.prime_dvd_prime_iff_eq hq ‹_›).1 a <;> simp_all [Nat.mul_dvd_mul_iff_left, Nat.mul_dvd_mul_iff_right, hq.pos, Nat.prime_dvd_prime_iff_eq]
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨r, h, hr, m⟩ := Nat.forall_exists_prime_gt_and_modEq N (q := 225) (a := 173) (by decide) (by decide)
  refine ⟨r, ⟨hr, ?_⟩, h⟩
  change r % 225 = 173 at m
  rintro ⟨p, q, hp, hq, e | e⟩
  · have := k Nat.prime_three hp hq (by omega); omega
  · have := k Nat.prime_five hp hq (by omega); omega
