import OMAStatements.S_mo_62145

namespace OMA.S_mo_62145

private noncomputable def q0 : R →+* ℂ :=
  LaurentPolynomial.eval₂ (RingHom.id ℂ) 1

@[simp] private theorem evaluate_tPower (n : ℤ) : q0 (tPower n) = 1 := by
  simp [q0, tPower, LaurentPolynomial.eval₂_T]

private noncomputable def q1 (weight : Exponent → ℂ) : Operator →+ ℂ :=
  Finsupp.liftAddHom fun i => (AddMonoidHom.mulLeft (weight i)).comp q0.toAddMonoidHom

@[simp] private theorem moment_single (weight : Exponent → ℂ) (i : Exponent) (c : R) :
    q1 weight (Finsupp.single i c) = weight i * q0 c := by
  simp [q1]

private noncomputable abbrev q2 := q1 (fun _ => 1)
private noncomputable abbrev q3 := q1 (fun i => (i.2 : ℂ))

/-- Reflection reverses the first q1 in the `M` exponent. -/
private theorem q4 (p : Operator) :
    q3 (reflection p) = -q3 p := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp [hp, hq, add_comm]
  | single i c =>
    simp [reflection, Finsupp.smul_single, smul_eq_mul]

private theorem q5 (c : R) (i : Exponent) (p : Operator) :
    q3 (leftMonomial c i p) =
      q0 c * (q3 p + (i.2 : ℂ) * q2 p) := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp [hp, hq]; ring
  | single j d =>
    simp [leftMonomial, Finsupp.smul_single, smul_eq_mul, Int.cast_add]
    ring

private theorem q6 (f : Sequence)
    (hf : ∀ n, q0 (f n) = (n : ℂ)) (p : Operator) (hp : Annihilates f p) :
    q2 p = 0 := by
  have calculate (q : Operator) :
      q0 (applyAt f 1 q) - q0 (applyAt f 0 q) = q2 q := by
    induction q using Finsupp.induction_linear with
    | zero => simp
    | add p q hp hq =>
      simp only [map_add]
      linear_combination hp + hq
    -- After specialization the values at two consecutive indices differ by one.
    | single i c => simp [applyAt, smul_eq_mul, hf, Int.cast_add]; ring
  rw [← calculate, hp 1, hp 0, map_zero, sub_self]

private theorem q7 (f : Sequence)
    (hf : ∀ n, q0 (f n) = (n : ℂ)) (p : Operator) (hp : p ∈ symmetricGenerated f) :
    q3 p = 0 := by
  have contained : symmetricGenerated f ≤ q3.ker := by
    apply (AddSubgroup.closure_le _).2
    rintro _ ⟨c, i, q, hs, ha, rfl⟩
    change q3 (leftMonomial c i q) = 0
    have h := q4 q
    rw [hs] at h
    have hz : q3 q = 0 := by linear_combination h / 2
    rw [q5, hz, q6 f hf q ha]
    simp
  exact contained hp

/-- The nonnegative half of an odd solution of the q13. -/
private noncomputable def q8 : ℕ → R
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3 + (tPower 1 - tPower (-1))
  | k + 4 =>
      q8 k + 2 * q8 (k + 3) - 2 * q8 (k + 1) +
        (tPower ((k : ℤ) + 2) - tPower (-((k : ℤ) + 2))) * q8 (k + 2)

private noncomputable def q9 : Sequence
  | .ofNat n => q8 n
  | .negSucc n => -q8 (n + 1)

private theorem q10 (n : ℤ) : q9 (-n) = -q9 n := by
  cases n with
  | ofNat k =>
    cases k with
    | zero => simp [q9, q8]
    | succ k =>
      rw [show -(Int.ofNat (k + 1)) = Int.negSucc k by
        simp [Int.negSucc_eq, Nat.cast_add]]
      rfl
  | negSucc k =>
    rw [show -(Int.negSucc k) = Int.ofNat (k + 1) by
      simp [Int.negSucc_eq, Nat.cast_add]]
    simp [q9]

private theorem q11 : ∀ k : ℕ, q0 (q8 k) = (k : ℂ)
  | 0 => by simp [q8]
  | 1 => by simp [q8]
  | 2 => by norm_num [q8, map_ofNat]
  | 3 => by norm_num [q8, map_ofNat]
  | k + 4 => by
      rw [q8]
      simp [q11 k, q11 (k + 3), q11 (k + 1), Nat.cast_add, map_ofNat]
      ring

private theorem q12 (n : ℤ) : q0 (q9 n) = (n : ℂ) := by
  cases n <;> simp [q9, q11, Int.cast_negSucc]

private noncomputable def q13 (n : ℤ) : R :=
  q9 (n + 2) - q9 (n - 2) - 2 * q9 (n + 1) + 2 * q9 (n - 1) -
    (tPower n - tPower (-n)) * q9 n

private theorem q14 (n : ℤ) : q13 (-n) = q13 n := by
  unfold q13
  rw [show -n + 2 = -(n - 2) by omega, show -n - 2 = -(n + 2) by omega,
    show -n + 1 = -(n - 1) by omega, show -n - 1 = -(n + 1) by omega]
  simp only [q10, neg_neg]
  ring

private theorem q15 (n : ℕ) : q13 (n : ℤ) = 0 := by
  match n with
  | 0 =>
    change q9 2 - q9 (-2) - 2 * q9 1 + 2 * q9 (-1) -
      (tPower 0 - tPower 0) * q9 0 = 0
    rw [q10 2, q10 1]
    norm_num [q9, q8]
  | 1 =>
    change q9 3 - q9 (-1) - 2 * q9 2 + 2 * q9 0 -
      (tPower 1 - tPower (-1)) * q9 1 = 0
    rw [q10 1]
    norm_num [q9, q8]
    ring
  | k + 2 =>
    have h0 : ((k + 2 : ℕ) : ℤ) - 2 = (k : ℤ) := by omega
    have h1 : ((k + 2 : ℕ) : ℤ) - 1 = ((k + 1 : ℕ) : ℤ) := by omega
    have h3 : ((k + 2 : ℕ) : ℤ) + 1 = ((k + 3 : ℕ) : ℤ) := by omega
    have h4 : ((k + 2 : ℕ) : ℤ) + 2 = ((k + 4 : ℕ) : ℤ) := by omega
    unfold q13
    rw [h0, h1, h3, h4]
    change q8 (k + 4) - q8 k - 2 * q8 (k + 3) + 2 * q8 (k + 1) -
      (tPower ((k : ℤ) + 2) - tPower (-((k : ℤ) + 2))) * q8 (k + 2) = 0
    rw [q8]
    ring

private theorem q16 (n : ℤ) : q13 n = 0 := by
  cases n with
  | ofNat k => exact q15 k
  | negSucc k =>
    rw [Int.negSucc_eq, q14]
    exact q15 (k + 1)

/-- The annihilator with a nonzero first q1 in the `M` variable. -/
private noncomputable def q17 : Operator :=
  Finsupp.single (2, 0) 1 - Finsupp.single (-2, 0) 1 - Finsupp.single (1, 0) 2 +
    Finsupp.single (-1, 0) 2 - Finsupp.single (0, 1) 1 + Finsupp.single (0, -1) 1

private theorem q18 : Annihilates q9 q17 := by
  intro n
  have one : tPower 0 = 1 := LaurentPolynomial.T_zero
  simp [q17, applyAt, smul_eq_mul, one, ← sub_eq_add_neg]
  convert q16 n using 1
  unfold q13
  ring

private theorem q19 : q3 q17 = -2 := by
  norm_num [q17]

theorem q20 : ¬ (∀ f : Sequence, (∀ n, f (-n) = -f n) →
    ∀ p : Operator, Annihilates f p → p ∈ symmetricGenerated f) := by
  intro h
  have hm := q7 q9 q12 q17
    (h q9 q10 q17 q18)
  rw [q19] at hm
  norm_num at hm

end OMA.S_mo_62145

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_62145.main) :=
  OMA.S_mo_62145.q20
