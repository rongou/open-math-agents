import OMAStatements.S_mo_345832

open Filter Asymptotics Finset OMA.S_mo_345832

private theorem sum_bound (n m : ℕ) (b : ℝ) (hb : 1 ≤ b) (hn : (n : ℝ) ≤ 2 * b) :
    (∑ i ∈ range (m+1), (n.choose i : ℝ)) ≤ b^m * Real.exp 2 := by
  calc
    _ ≤ ∑ i ∈ range (m+1), b^m * (2^i / (i.factorial : ℝ)) := by
      apply sum_le_sum
      intro i hi
      have h : i ≤ m := by simpa using hi
      calc
        _ ≤ (n : ℝ)^i / i.factorial := Nat.choose_le_pow_div i n
        _ ≤ (2*b)^i / i.factorial := by gcongr
        _ ≤ 2^i*b^m / i.factorial := by
          rw [mul_pow]
          gcongr
        _ = _ := by ring
    _ = _ := (mul_sum ..).symm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (by norm_num) _)
      positivity

theorem OMA.solution : type_of% @OMA.S_mo_345832.main := by
  intro k hk
  suffices h : IsLittleO atTop (fun n : ℕ => (f k n : ℝ))
      (fun n : ℕ => (2 : ℝ)^(Nat.clog 2 n ^ (k+1))) by
    refine ⟨h, fun ht => ht.2.not_isLittleO ?_ h⟩
    exact .of_forall (fun _ => by positivity)
  apply isLittleO_iff.mpr
  intro c hc
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (Real.exp 2 / c) (show 1 < (2 : ℝ) by norm_num)
  filter_upwards [eventually_ge_atTop (2^N+1 : ℕ)] with n hn
  let L := Nat.clog 2 n
  let m := L^k
  have hL : N < L := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).2 (by omega)
  have hm : N ≤ m := hL.le.trans (le_self_pow₀ (by omega : 1 ≤ L) hk.ne')
  let b := (2 : ℝ)^L / 2
  have htwo : (2 : ℝ) ≤ 2^L := le_self_pow₀ (by norm_num) (by omega)
  have hb : 1 ≤ b := by dsimp [b]; linarith
  have hnb : (n : ℝ) ≤ 2 * b := by
    have h' : (n : ℝ) ≤ (2 : ℝ)^L := by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n
    dsimp [b]; linarith
  have he : Real.exp 2 ≤ c * (2:ℝ)^m := by
    have h' := (div_lt_iff₀ hc).1 hN
    calc
      _ ≤ c * (2:ℝ)^N := by linarith
      _ ≤ _ := by gcongr <;> norm_num
  have hsum : (f k n : ℝ) ≤ b^m * Real.exp 2 := by
    simpa [f,m,L] using sum_bound n m b hb hnb
  simp
  calc
    _ ≤ b^m * Real.exp 2 := hsum
    _ ≤ b^m * (c * (2:ℝ)^m) := by gcongr
    _ = c * (2:ℝ)^(Nat.clog 2 n ^ (k+1)) := by
      rw [show b^m * (c * (2:ℝ)^m) = c*((2*b)^m) by rw [mul_pow]; ring]
      dsimp [b]
      rw [show 2 * ((2:ℝ)^L / 2) = 2^L by ring, ← pow_mul]
      rw [pow_succ]
      simp [m,L,Nat.mul_comm]
