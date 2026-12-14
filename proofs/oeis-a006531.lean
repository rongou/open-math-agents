import OMAStatements.S_oeis_a006531

/-! Bala's conjecture on labelled semiorders (OEIS A006531). The finite-difference
identity is from the first proof, PR #14991 and notes #62803 and #63512; see also
the subsequent proofs in PRs #43222 and #141548. For each prime power dividing the modulus, a nonunit power vanishes
as soon as its exponent reaches that prime-power exponent. The resulting bound
holds simultaneously for all Stirling columns, including columns past the shorter row. -/
open OMA.S_oeis_a006531 Finset

variable {R : Type*} [CommRing R]

private def q0 (f : ℕ → R) : ℕ → ℕ → R
  | 0,t => f t
  | k+1,t => q0 f k (t+1) - q0 f k t

private theorem q1 (f : ℕ → R) (k t : ℕ) :
    q0 (fun i => (i : R) * f i) (k+1) t =
    ((t : R) + k + 1) * q0 f (k+1) t + ((k : R) + 1) * q0 f k t := by
  induction k generalizing t with
  | zero => simp [q0]; ring
  | succ k ih =>
    change q0 _ (k+1) (t+1) - q0 _ (k+1) t = _
    rw [ih,ih]
    simp only [q0,Nat.cast_succ]
    ring

private theorem q2 (k t : ℕ) :
    q0 (fun _ => (1:R)) (k+1) t=0 := by
  induction k generalizing t with
  | zero => simp [q0]
  | succ k ih => rw [q0,ih,ih,sub_self]

private theorem q3 (n k : ℕ) :
    q0 (fun i : ℕ => (i:R)^n) k 0 = (k.factorial:R)*(stirling2 n k:R) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [q0, stirling2]
    | succ k => simpa only [pow_zero,stirling2,Nat.cast_zero,mul_zero] using q2 (R:=R) k 0
  | succ n ih =>
    cases k with
    | zero => simp [q0,stirling2]
    | succ k =>
      simp only [pow_succ']
      rw [q1,ih,ih,stirling2,Nat.factorial_succ]
      push_cast
      ring

private theorem q4 (m n : ℕ)
    (hn : ∀ p e : ℕ, p.Prime → p ^ e ∣ m → e ≤ n) (x : ℕ) :
    (x : ZMod m) ^ (n + m.totient) = (x : ZMod m) ^ n := by
  rw [← Nat.cast_pow, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff, Nat.modEq_iff_dvd,
    Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hd
  rw [← Int.natCast_dvd, ← Nat.modEq_iff_dvd]
  by_cases h : p ∣ x
  · have z : p ^ e ∣ x ^ n := (pow_dvd_pow_of_dvd h e).trans (pow_dvd_pow x (hn p e hp hd))
    exact (z.trans (pow_dvd_pow x (by omega))).modEq_zero_nat.trans z.modEq_zero_nat.symm
  · obtain ⟨k, hk⟩ := Nat.totient_dvd_of_dvd hd
    have u := (Nat.ModEq.pow_totient ((hp.coprime_iff_not_dvd.mpr h).symm.pow_right e)).pow k
    simpa [hk, pow_add, pow_mul] using u.mul_left (x ^ n)

private theorem q5 (n k : ℕ) (h : n < k) : stirling2 n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> simp_all [stirling2]
  | succ n ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp [stirling2, ih k (by omega), ih (k+1) (by omega)]

theorem OMA.semiorder_period_of_prime_powers (m n : ℕ)
    (hn : ∀ p e : ℕ, p.Prime → p ^ e ∣ m → e ≤ n) : a (n + m.totient) ≡ a n [ZMOD m] := by
  apply (ZMod.intCast_eq_intCast_iff _ _ m).mp
  have same := funext (q4 m n hn)
  have sign : (-1 : ZMod m) ^ m.totient = 1 :=
    congrArg (fun u : (ZMod m)ˣ => (u : ZMod m)) (ZMod.pow_totient (-(1 : (ZMod m)ˣ)))
  unfold a
  push_cast
  simp only [mul_assoc, ← q3, same, show ∀ k, n + m.totient + k = (n+k)+m.totient by omega,
    pow_add (a := (-1 : ZMod m)) (n := m.totient), sign, mul_one]
  symm
  apply sum_subset (range_mono (by omega))
  intro k _ hk
  rw [q3, q5 n k (by simpa using hk)]
  simp

/-- At modulus eight the index bound three is attained, since a(6) − a(2) = 38700. -/
theorem OMA.semiorder_eight_boundary : ¬ a (2 + Nat.totient 8) ≡ a 2 [ZMOD 8] := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a006531.main := by
  intro m hm
  refine ⟨m.totient, Nat.log 2 m, Nat.totient_pos.mpr hm, dvd_rfl, fun n hn =>
    OMA.semiorder_period_of_prime_powers m n ?_⟩
  intro p e hp hd
  exact (Nat.le_log_of_pow_le (by decide : 1 < 2)
    ((Nat.pow_le_pow_left hp.two_le e).trans (Nat.le_of_dvd hm hd))).trans hn
