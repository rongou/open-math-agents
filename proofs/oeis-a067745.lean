import OMAStatements.S_oeis_a067745

-- Problem: A067745, the numerator of (3n-2)/(n^(2n-1)(2n-1)4^(n-1)) is the odd part of 3n-2.
-- First Lean proof: ShoQo (#23984).
-- Proof (after Robert Israel's sketch in the entry): write 3n-2 = 2^v * o with o odd.
-- o is coprime to n (a common factor divides 3n - (3n-2) = 2), to 2n-1 (since
-- 3(2n-1) - 2(3n-2) = 1) and to 4, and 2^v <= 3n-2 <= 4^(n-1), so 2^v cancels into the
-- denominator and o / (D / 2^v) is already in lowest terms.

open OMA.S_oeis_a067745 in
theorem OMA.solution : type_of% @OMA.S_oeis_a067745.main := by
  intro n hn
  set N := 3 * n - 2 with hNdef
  set v := N.factorization 2
  set o := N / 2 ^ v
  have hN : 2 ≤ 3 * n := by omega
  have hm : 1 ≤ 2 * n := by omega
  have hNo : 2 ^ v * o = N := Nat.ordProj_mul_ordCompl_eq_self N 2
  have ho2 : Nat.Coprime 2 o := Nat.coprime_ordCompl Nat.prime_two (by omega)
  have hodvd : o ∣ N := ⟨2 ^ v, by rw [mul_comm]; exact hNo.symm⟩
  -- the odd part is coprime to each factor of the denominator
  have hcop_n : Nat.Coprime o n := by
    have h : Nat.Coprime o (N + 2) := (Nat.coprime_add_iff_right hodvd).2 ho2.symm
    rw [show N + 2 = 3 * n by omega] at h
    exact Nat.Coprime.coprime_dvd_right (dvd_mul_left n 3) h
  have hcop_m : Nat.Coprime o (2 * n - 1) := by
    refine Nat.Coprime.coprime_dvd_left hodvd (Nat.isCoprime_iff_coprime.mp ⟨-2, 3, ?_⟩)
    push_cast [hNdef, Nat.cast_sub hN, Nat.cast_sub hm]
    omega
  have hcop_4 : Nat.Coprime o 4 := ho2.symm.pow_right 2
  set D := n ^ (2 * n - 1) * (2 * n - 1) * 4 ^ (n - 1)
  have hcopD : Nat.Coprime o D :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ hcop_n) hcop_m)
      (Nat.Coprime.pow_right _ hcop_4)
  -- 2^v ≤ N ≤ 4^(n-1), so 2^v divides 4^(n-1)
  have hgrow : ∀ m : ℕ, 3 * m + 1 ≤ 4 ^ m := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [pow_succ]; omega
  have hvle : 2 ^ v ≤ 4 ^ (n - 1) :=
    (Nat.le_of_dvd (by omega) ⟨o, hNo.symm⟩).trans (by have := hgrow (n - 1); omega)
  have hvdvd : 2 ^ v ∣ D := by
    refine Dvd.dvd.mul_left ?_ _
    rw [← show (2 : ℕ) ^ 2 = 4 from rfl, ← pow_mul] at hvle ⊢
    exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mpr
      ((Nat.pow_le_pow_iff_right (by norm_num)).mp hvle)
  obtain ⟨D', hD'⟩ := hvdvd
  have hDpos : 0 < D :=
    Nat.mul_pos (Nat.mul_pos (pow_pos (by omega) _) (by omega)) (pow_pos (by decide) _)
  have hD'pos : 0 < D' := pos_of_mul_pos_right (hD' ▸ hDpos) (Nat.zero_le _)
  have hcopD' := hcopD.coprime_dvd_right (show D' ∣ D from ⟨2 ^ v, by rw [hD', mul_comm]⟩)
  have cancel : Rat.divInt (N : ℤ) (D : ℤ) = Rat.divInt (o : ℤ) (D' : ℤ) := by
    rw [← hNo, hD']
    push_cast
    exact Rat.divInt_mul_left (by positivity)
  calc
    a n = (Rat.divInt (N : ℤ) (D : ℤ)).num := by
      rw [a, Rat.divInt_eq_div]
      push_cast [hNdef, D, Nat.cast_sub hN, Nat.cast_sub hm]
      rfl
    _ = _ := by
      rw [cancel, Rat.divInt_eq_div, Rat.num_div_eq_of_coprime (by exact_mod_cast hD'pos)
        (by simpa using hcopD')]
      rfl
