import OMAStatements.S_oeis_a237495

open OMA.S_oeis_a237495

theorem OMA.solution : type_of% @OMA.S_oeis_a237495.main := by
  intro d
  refine (d (Fin 5 × Bool) (2 ^ ·.1.val) (fun j => 2 ^ j.1.val + if j.2 then 1 else -1) (by intro; positivity) fun q hq => ⟨q - 1, by have := hq.one_lt; omega, fun ⟨k, s⟩ h => ?_⟩).mono fun p hp i => ?_
  · dsimp only at h
    push_cast [hq.one_lt.le] at h
    rw [show (2 : ℤ) ^ k.val * (q - 1) + (2 ^ k.val + if s then 1 else -1) = 2 ^ k.val * q + if s then 1 else -1 by ring, dvd_add_right (dvd_mul_left _ _)] at h
    exact hq.not_dvd_one (by cases s <;> exact Int.natAbs_dvd_natAbs.2 h)
  · have e : (chainTerm p i : ℤ) = 2 ^ i.val * p + (2 ^ i.val + -1) := by
      rw [chainTerm, Nat.cast_sub (by positivity : 0 < 2 ^ i.val * (p + 1))]
      push_cast
      ring
    exact ⟨by convert hp.2 (i, false) using 2; rw [← Int.toNat_natCast (chainTerm _ _)]; simp [e], by convert hp.2 (i, true) using 2; rw [← Int.toNat_natCast (_ + 2)]; congr 1; simp [e]; ring⟩
