import OMAStatements.S_oeis_a000364

-- Credit the published modulus-27 counterexample and prior formalization
-- in incumbent blob 6e170e15f4cf41db0003841cbcfda417aa1bc0ab.
open OMA.S_oeis_a000364 Finset

private def residue (n : ℕ) : ZMod 27 :=
  (([1,1,5,7,8,4,11,1,14,25,17,22,20,19,23,16,26,13,2,10] : List ℕ)[n]?.getD 0 : ℕ)

-- The table is checked against the recurrence in the finite ring, not trusted.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem step (n : ℕ) (hn : n < 19) :
    residue (n+1) = ∑ j : Fin (n+1),
      (-1 : ZMod 27) ^ (j.val+2) * ((2*(n+1)).choose (2*(j.val+1)) : ZMod 27) * residue (n-j.val) := by
  interval_cases n <;> decide +kernel

private theorem correct (n : ℕ) (hn : n ≤ 19) : (secantNumber n : ZMod 27) = residue n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [secantNumber]; decide
    | succ n =>
      rw [secantNumber, step n (by omega), Int.cast_sum]
      push_cast
      exact sum_congr rfl fun j _ => by rw [ih _ (by omega) (by omega)]

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a000364.main) := by
  intro h
  obtain ⟨p,hp,hd,hper⟩ := h 27 (by decide)
  rw [show Nat.totient 27 = 18 by decide] at hd
  obtain ⟨m,hm⟩ := hd
  have multiple (k : ℕ) : Int.ModEq 27 (secantNumber (1+p*k)) (secantNumber 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact (hper (1+p*k) (by omega)).trans ih
  have bad := multiple m
  rw [← hm] at bad
  have e := (ZMod.intCast_eq_intCast_iff _ _ 27).2 bad
  rw [correct _ (by decide), correct _ (by decide)] at e
  exact (by decide : residue 19 ≠ residue 1) e
