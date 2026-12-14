import OMAStatements.S_oeis_a209203

open OMA.S_oeis_a209203

private def X1 (i : Fin 3) : ℤ := (i.val : ℤ) + 1

private def X0 (i : Fin 3) : ℤ := 5 * 5 ^ (i.val + 1)

private theorem a209203Admissible :
    ∀ p : ℕ, p.Prime → ∃ n : ℤ,
      ¬ ((p : ℤ) ∣ ∏ i, (X1 i * n + X0 i)) := by
  intro p hp
  by_contra! divides_every_product
  -- A fixed prime divisor would divide the coprime products at 1 and 2.
  have divides_gcd := Int.dvd_gcd (divides_every_product 1) (divides_every_product 2)
  have product_one : (∏ i, (X1 i * 1 + X0 i)) = 2073656 := by
    norm_num [Fin.prod_univ_succ, X1, X0]
  have product_two : (∏ i, (X1 i * 2 + X0 i)) = 2197773 := by
    norm_num [Fin.prod_univ_succ, X1, X0]
  rw [product_one, product_two, show Int.gcd 2073656 2197773 = 1 by decide] at divides_gcd
  exact hp.not_dvd_one divides_gcd

theorem OMA.solution : type_of% @OMA.S_oeis_a209203.main := by
  intro dickson
  have slope_pos (i : Fin 3) : 0 < X1 i := by
    unfold X1
    positivity
  refine (dickson 3 X1 X0 slope_pos a209203Admissible).mono ?_
  rintro d ⟨hd, hprime⟩
  refine ⟨hd, fun j => Fin.cases ?_ (fun i => ?_) j⟩
  · simpa using (by decide : Nat.Prime 5)
  · change Nat.Prime (5 * 5 ^ (i.val + 1) + (i.val + 1) * d)
    have cast_term : X1 i * (d : ℤ) + X0 i =
        ((5 * 5 ^ (i.val + 1) + (i.val + 1) * d : ℕ) : ℤ) := by
      unfold X1 X0
      push_cast
      exact add_comm _ _
    simpa only [cast_term, Int.toNat_natCast] using hprime i
