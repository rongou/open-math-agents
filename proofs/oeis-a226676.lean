import OMAStatements.S_oeis_a226676

open OMA.S_oeis_a226676

theorem OMA.solution : type_of% @OMA.S_oeis_a226676.main := by
  intro n hn
  let r := n - 1
  have hr : 2 ≤ r := by dsimp [r]; omega
  have hn' : n = r + 1 := by dsimp [r]; omega
  let k : ℤ := 3 ^ r - 2 * 2 ^ r
  let x : ℤ := k + 2 ^ r
  -- The initial r steps use the odd branch, and the r-th iterate is 2x.
  let y (i : ℕ) : ℤ := k + 3 ^ i * 2 ^ (r - i)
  have hk : 0 < k := by
    have he : r = (r - 2) + 2 := by omega
    have hp : (2 : ℤ) ^ (r - 2) ≤ 3 ^ (r - 2) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hpos : 0 < (2 : ℤ) ^ (r - 2) := by positivity
    dsimp [k]
    conv_rhs => rw [he, pow_add, pow_add]
    norm_num
    linarith
  have hkodd : Odd k := by
    obtain ⟨a, ha⟩ := (show Odd (3 : ℤ) by decide).pow (n := r)
    exact ⟨a - 2 ^ r, by dsimp [k]; omega⟩
  have hyodd (i : ℕ) (hi : i < r) : ¬ 2 ∣ y i := by
    have he : r - i = (r - (i + 1)) + 1 := by omega
    obtain ⟨a, ha⟩ := hkodd
    dsimp [y]
    rw [he, pow_succ, ← mul_assoc]
    omega
  have hy0 : y 0 = x := by simp [y, x]
  have hxodd : ¬ 2 ∣ x := hy0 ▸ hyodd 0 (by omega)
  have hyr : y r = 2 * x := by simp [y, x, k]; ring
  have horbit (i : ℕ) (hi : i ≤ r) : (T k)^[i] x = y i := by
    induction i with
    | zero => simpa using hy0.symm
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih (by omega), T, if_neg (hyodd i (by omega))]
      have he : r - i = (r - (i + 1)) + 1 := by omega
      have hstep : 3 * y i - k = 2 * y (i + 1) := by
        simp only [y, he, pow_succ]
        ring
      rw [hstep]
      omega
  have hcycle : (T k)^[n] x = x := by
    rw [hn', Function.iterate_succ_apply', horbit r le_rfl, hyr, T,
      if_pos (dvd_mul_right 2 x)]
    omega
  have hpos (i : ℕ) : 0 < (T k)^[i] x := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases hi : i < n
      · rw [horbit i (by omega)]
        exact add_pos hk (by positivity)
      · have he : i - n + n = i := by omega
        rw [← he, Function.iterate_add_apply, hcycle]
        exact ih (i - n) (by omega)
  refine ⟨k, hk, hkodd, x, hpos 0, hcycle, ?_, hpos, ?_⟩
  · intro m hm hmn hreturn
    have hsame : (T k)^[r] x = (T k)^[r - m] x := by
      have he : r - m + m = r := by omega
      calc
        (T k)^[r] x = (T k)^[r - m + m] x := by rw [he]
        _ = (T k)^[r - m] x := by rw [Function.iterate_add_apply, hreturn]
    rw [horbit r le_rfl, hyr, horbit (r - m) (by omega)] at hsame
    exact hyodd (r - m) (by omega) (hsame ▸ dvd_mul_right 2 x)
  · let g := (Finset.range n).gcd (fun i => (T k)^[i] x)
    change g = 1
    have hg0 : g ∣ x := by
      simpa [g] using (Finset.gcd_dvd (f := fun i => (T k)^[i] x)
        (Finset.mem_range.mpr (show 0 < n by omega)))
    have hg1 : g ∣ y 1 := by
      rw [← horbit 1 (by omega)]
      exact Finset.gcd_dvd (Finset.mem_range.mpr (by omega))
    have hdiff : y 1 - x = 2 ^ (r - 1) := by
      have he : (2 : ℤ) ^ r = 2 ^ (r - 1) * 2 := by
        rw [← pow_succ]
        congr 1
        omega
      simp only [y, x, pow_one, he]
      ring
    have hgd : g ∣ (2 : ℤ) ^ (r - 1) := hdiff ▸ dvd_sub hg1 hg0
    rcases Int.isUnit_iff.1 (((Int.prime_two.coprime_iff_not_dvd).2 hxodd).pow_left.isUnit_of_dvd' hgd hg0) with h | h
    · exact h
    · have : |g| = g := by rw [Int.abs_eq_normalize]; exact Finset.normalize_gcd
      rw [h] at this
      norm_num at this
