import OMAReductions.R_oeis_a072105_R2

-- Credit: @thesky1231
/-!
At time 2k subtract the affine solution 4k - 4. Until the next division by
four the resulting update is affine. Its residue and k modulo four suffice
to determine the number of remaining steps. The table below is verified
at each of its transitions.
-/

open OMA.S_oeis_a072105

namespace A072105Return

private def shifted (x : ℤ) (n : ℕ) : ℤ := cSeq x n - (2 * (n : ℤ) - 4)

private theorem seq_succ (x : ℤ) (n : ℕ) (hn : 1 ≤ n) :
    cSeq x (n + 1) =
      if Even (cSeq x n) then cSeq x n / 2 + (n : ℤ)
      else 2 * cSeq x n - (n : ℤ) := by
  cases n with
  | zero => omega
  | succ n => rfl

private theorem shifted_succ (x : ℤ) (n : ℕ) (hn : 1 ≤ n) :
    shifted x (n + 1) =
      if shifted x n % 2 = 0 then shifted x n / 2
      else 2 * shifted x n + (n : ℤ) - 6 := by
  unfold shifted
  rw [seq_succ x n hn]
  simp only [Int.even_iff, Nat.cast_add, Nat.cast_one]
  split_ifs <;> omega

private def folded (x : ℤ) (k : ℕ) : ℤ := shifted x (2 * k)

private theorem folded_succ (x : ℤ) (k : ℕ) (hk : 1 ≤ k) :
    folded x (k + 1) =
      if folded x k % 4 = 0 then folded x k / 4
      else if folded x k % 4 = 2 then folded x k + 2 * (k : ℤ) - 5
      else folded x k + (k : ℤ) - 3 := by
  unfold folded
  rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
    shifted_succ x (2 * k + 1) (by omega), shifted_succ x (2 * k) (by omega)]
  push_cast
  split_ifs <;> omega

/-- Number of folded steps to the next division, from the two residues modulo four. -/
private def divisionDistance : ℤ → ℤ → ℕ
  | 0, 1 => 5
  | 0, 2 => 5
  | 0, 3 => 1
  | 1, 1 => 4
  | 1, 2 => 4
  | 1, 3 => 2
  | 2, 1 => 1
  | 2, 2 => 7
  | 2, 3 => 3
  | 3, 1 => 6
  | 3, 2 => 2
  | 3, 3 => 2
  | _, _ => 0

private theorem divisionDistance_le (k r : ℤ) (hk₀ : 0 ≤ k) (hk₁ : k < 4)
    (hr₀ : 0 ≤ r) (hr₁ : r < 4) : divisionDistance k r ≤ 7 := by
  interval_cases k <;> interval_cases r <;> decide

private theorem divisionDistance_step (k r : ℤ) (hk₀ : 0 ≤ k) (hk₁ : k < 4)
    (hr₀ : 1 ≤ r) (hr₁ : r < 4) :
    divisionDistance ((k + 1) % 4) ((r + if r = 2 then 2 * k - 5 else k - 3) % 4) + 1 =
      divisionDistance k r := by
  interval_cases k <;> interval_cases r <;> decide

private theorem residue_step (x : ℤ) (k : ℕ) (hk : 1 ≤ k) (h : folded x k % 4 ≠ 0) :
    let u := (k : ℤ) % 4
    let r := folded x k % 4
    folded x (k + 1) % 4 = (r + if r = 2 then 2 * u - 5 else u - 3) % 4 := by
  dsimp
  rw [folded_succ x k hk, if_neg h]
  split_ifs <;> omega

private theorem reach_division (x : ℤ) (budget : ℕ) :
    ∀ k : ℕ, 1 ≤ k →
      divisionDistance ((k : ℤ) % 4) (folded x k % 4) ≤ budget →
      ∃ j ≤ budget, folded x (k + j) % 4 = 0 := by
  induction budget with
  | zero =>
    intro k hk bound
    by_cases cut : folded x k % 4 = 0
    · exact ⟨0, by omega, by simpa using cut⟩
    · have step := divisionDistance_step ((k : ℤ) % 4) (folded x k % 4)
        (by omega) (by omega) (by omega) (by omega)
      omega
  | succ budget ih =>
    intro k hk bound
    by_cases cut : folded x k % 4 = 0
    · exact ⟨0, by omega, by simpa using cut⟩
    · have step := divisionDistance_step ((k : ℤ) % 4) (folded x k % 4)
        (by omega) (by omega) (by omega) (by omega)
      have nextK : ((k + 1 : ℕ) : ℤ) % 4 = (((k : ℤ) % 4) + 1) % 4 := by
        push_cast
        omega
      have nextBudget : divisionDistance (((k + 1 : ℕ) : ℤ) % 4)
          (folded x (k + 1) % 4) ≤ budget := by
        rw [nextK, residue_step x k hk cut]
        omega
      obtain ⟨j, jle, hit⟩ := ih (k + 1) (by omega) nextBudget
      exact ⟨j + 1, by omega, by rwa [show k + (j + 1) = k + 1 + j by omega]⟩

/-- Among any eight consecutive terms with positive even indices, at least one is
divisible by four, uniformly over the starting value. -/
theorem return_in_eight (x : ℤ) (k : ℕ) (hk : 1 ≤ k) :
    ∃ j ≤ 7, cSeq x (2 * (k + j)) % 4 = 0 := by
  obtain ⟨j, hj, reset⟩ := reach_division x 7 k hk
    (divisionDistance_le _ _ (by omega) (by omega) (by omega) (by omega))
  unfold folded shifted at reset
  push_cast at reset
  exact ⟨j, hj, by omega⟩

/- The table is expressed in forty-eighths and is the shifted form of the
   cap table in minimumnz's PR #130863. The positive-part error measured
   against it decreases by a factor of four at each division. -/
private def slope : ℤ → ℤ → ℤ
  | 0, 0 => 52
  | 0, 1 => 304
  | 0, 2 => 52
  | 0, 3 => 592
  | 1, 0 => 640
  | 1, 1 => 148
  | 1, 2 => 352
  | 1, 3 => 13
  | 2, 3 => 448
  | 2, _ => 160
  | 3, 0 => 208
  | 3, 1 => 256
  | 3, 2 => 496
  | 3, 3 => 40
  | _, _ => 0

private theorem slope_bounds (u r : ℤ) (hu₀ : 0 ≤ u) (hu₁ : u < 4) (hr₀ : 0 ≤ r) (hr₁ : r < 4) :
    0 ≤ slope u r ∧ slope u r ≤ 640 := by
  interval_cases u <;> interval_cases r <;> decide

private theorem slope_odd_bound (u r : ℤ) (hu₀ : 0 ≤ u) (hu₁ : u < 4) (hr : r = 1 ∨ r = 3) :
    slope u r ≤ 592 := by
  interval_cases u <;> rcases hr with h | h <;> subst r <;> decide

private theorem slope_div (u r : ℤ) (hu₀ : 0 ≤ u) (hu₁ : u < 4) (hr₀ : 0 ≤ r) (hr₁ : r < 4) :
    slope u 0 ≤ 4 * slope ((u + 1) % 4) r := by
  interval_cases u <;> interval_cases r <;> decide

private theorem slope_add (u r : ℤ) (hu₀ : 0 ≤ u) (hu₁ : u < 4) (hr₀ : 1 ≤ r) (hr₁ : r < 4) :
    slope u r + (if r = 2 then 96 else 48) ≤
      slope ((u + 1) % 4) ((r + if r = 2 then 2 * u - 5 else u - 3) % 4) := by
  interval_cases u <;> interval_cases r <;> decide

private def cuts (x : ℤ) : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | k + 2 => cuts x (k + 1) + if folded x (k + 1) % 4 = 0 then 1 else 0

private theorem cuts_succ (x : ℤ) (k : ℕ) (hk : 1 ≤ k) :
    cuts x (k + 1) = cuts x k + if folded x k % 4 = 0 then 1 else 0 := by
  cases k with
  | zero => omega
  | succ k => rfl

private theorem cuts_mono (x : ℤ) : Monotone (cuts x) := by
  apply monotone_nat_of_le_succ
  intro k
  by_cases h : 1 ≤ k
  · rw [cuts_succ x k h]
    omega
  · have hk : k = 0 := by omega
    subst k
    exact Nat.zero_le _

private theorem cuts_blocks (x : ℤ) (b : ℕ) : b ≤ cuts x (8 * b + 1) := by
  induction b with
  | zero => exact Nat.zero_le _
  | succ b ih =>
    let k := 8 * b + 1
    have hk : 1 ≤ k := by dsimp [k]; omega
    obtain ⟨j, hj, hit⟩ := reach_division x 7 k hk
      (divisionDistance_le _ _ (by omega) (by omega) (by omega) (by omega))
    have hadvance := cuts_succ x (k + j) (by omega)
    rw [if_pos hit] at hadvance
    have ha := cuts_mono x (show k ≤ k + j by omega)
    have hb := cuts_mono x (show k + j + 1 ≤ 8 * (b + 1) + 1 by dsimp [k]; omega)
    change b ≤ cuts x k at ih
    omega

private theorem cuts_lower (x : ℤ) (k : ℕ) (hk : 1 ≤ k) : (k - 1) / 8 ≤ cuts x k := by
  have h := cuts_blocks x ((k - 1) / 8)
  exact h.trans (cuts_mono x (by omega))

private theorem scaled_step (x : ℤ) (k : ℕ) (hk : 1 ≤ k) :
    (4 : ℤ) ^ cuts x (k + 1) *
      (48 * folded x (k + 1) - slope (((k + 1 : ℕ) : ℤ) % 4) (folded x (k + 1) % 4) * ((k + 1 : ℕ) : ℤ))
      ≤ (4 : ℤ) ^ cuts x k * (48 * folded x k - slope ((k : ℤ) % 4) (folded x k % 4) * (k : ℤ)) := by
  let u := (k : ℤ) % 4
  let r := folded x k % 4
  let w := slope ((u + 1) % 4) (folded x (k + 1) % 4)
  have hu : (k : ℤ) % 4 = u := rfl
  have hr : folded x k % 4 = r := rfl
  have hnext : ((k + 1 : ℕ) : ℤ) % 4 = (u + 1) % 4 := by push_cast; omega
  have hw : 0 ≤ w := (slope_bounds _ _ (by omega) (by omega) (by omega) (by omega)).1
  have hkn : 0 ≤ (k : ℤ) := Int.natCast_nonneg k
  rw [hnext, hu, hr]
  push_cast
  change (4 : ℤ) ^ cuts x (k + 1) * (48 * folded x (k + 1) - w * ((k : ℤ) + 1)) ≤
    (4 : ℤ) ^ cuts x k * (48 * folded x k - slope u r * (k : ℤ))
  rw [cuts_succ x k hk, hr]
  by_cases h : r = 0
  · rw [if_pos h, pow_succ]
    have he : folded x (k + 1) = folded x k / 4 := by rw [folded_succ x k hk, hr, if_pos h]
    have hExact : 4 * folded x (k + 1) = folded x k := by omega
    have hsl : slope u r ≤ 4 * w := by
      rw [h]
      exact slope_div _ _ (by omega) (by omega) (by omega) (by omega)
    have hp := mul_le_mul_of_nonneg_right hsl hkn
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith
  · rw [if_neg h, Nat.add_zero]
    have hres := residue_step x k hk (by omega)
    dsimp only at hres
    have hsl : slope u r + (if r = 2 then 96 else 48) ≤ w := by
      dsimp [w]
      rw [hres]
      exact slope_add _ _ (by omega) (by omega) (by omega) (by omega)
    have hp := mul_le_mul_of_nonneg_right hsl hkn
    have he := folded_succ x k hk
    rw [hr, if_neg h] at he
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    by_cases hz : r = 2
    · rw [if_pos hz] at he hp
      nlinarith
    · rw [if_neg hz] at he hp
      nlinarith

private theorem scaled_uniform (x : ℕ) (hx : 1 ≤ x) (k : ℕ) (hk : 1 ≤ k) :
    (4 : ℤ) ^ cuts (x : ℤ) k *
      (48 * folded (x : ℤ) k - slope ((k : ℤ) % 4) (folded (x : ℤ) k % 4) * (k : ℤ)) ≤ 96 * (x : ℤ) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk₀ : k = 0
    · subst k
      have hfold : folded (x : ℤ) 1 ≤ 2 * (x : ℤ) := by
        change shifted (x : ℤ) 2 ≤ _
        unfold shifted
        rw [seq_succ (x : ℤ) 1 (by decide)]
        change (if Even (x : ℤ) then (x : ℤ) / 2 + 1 else 2 * (x : ℤ) - 1) - 0 ≤ _
        split_ifs <;> omega
      have hw := (slope_bounds 1 (folded (x : ℤ) 1 % 4) (by decide) (by decide) (by omega) (by omega)).1
      change (4 : ℤ) ^ 0 * (48 * folded (x : ℤ) 1 - slope 1 (folded (x : ℤ) 1 % 4) * 1) ≤ _
      omega
    · exact (scaled_step (x : ℤ) k (by omega)).trans (ih (by omega))

private noncomputable def transient (x k : ℕ) : ℝ := 2 * (x : ℝ) / (4 : ℝ) ^ ((k - 1) / 8)

private theorem folded_estimate (x : ℕ) (hx : 1 ≤ x) (k : ℕ) (hk : 1 ≤ k) :
    (folded (x : ℤ) k : ℝ) ≤
      (slope ((k : ℤ) % 4) (folded (x : ℤ) k % 4) : ℝ) * (k : ℝ) / 48 + transient x k := by
  let a : ℝ := (4 : ℝ) ^ cuts (x : ℤ) k
  let b : ℝ := (4 : ℝ) ^ ((k - 1) / 8)
  let v : ℝ := (folded (x : ℤ) k : ℝ)
  let w : ℝ := (slope ((k : ℤ) % 4) (folded (x : ℤ) k % 4) : ℝ)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hba : b ≤ a := pow_le_pow_right₀ (by norm_num) (cuts_lower (x : ℤ) k hk)
  have hI := scaled_uniform x hx k hk
  have hR : a * (48 * v - w * (k : ℝ)) ≤ 96 * (x : ℝ) := by
    dsimp [a, v, w]
    exact_mod_cast hI
  have hQ : 48 * v - w * (k : ℝ) ≤ 96 * (x : ℝ) / a :=
    (le_div_iff₀ ha).2 (by rwa [mul_comm])
  have hDiv : 96 * (x : ℝ) / a ≤ 96 * (x : ℝ) / b :=
    div_le_div_of_nonneg_left (by positivity) hb hba
  have hQ' := hQ.trans hDiv
  have haEq : 96 * (x : ℝ) / b = 48 * transient x k := by dsimp [transient, b]; ring
  rw [haEq] at hQ'
  change v ≤ w * (k : ℝ) / 48 + transient x k
  linarith

private theorem folded_coarse_real (x : ℕ) (hx : 1 ≤ x) (k : ℕ) (hk : 1 ≤ k) :
    (folded (x : ℤ) k : ℝ) ≤ (40 / 3 : ℝ) * (k : ℝ) + transient x k := by
  have hb := folded_estimate x hx k hk
  have hi := (slope_bounds ((k : ℤ) % 4) (folded (x : ℤ) k % 4)
    (by omega) (by omega) (by omega) (by omega)).2
  have hR : (slope ((k : ℤ) % 4) (folded (x : ℤ) k % 4) : ℝ) ≤ 640 := by exact_mod_cast hi
  have hm := mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg k)
  linarith

private theorem folded_odd_real (x : ℕ) (hx : 1 ≤ x) (k : ℕ) (hk : 1 ≤ k)
    (hOdd : folded (x : ℤ) k % 2 ≠ 0) :
    (folded (x : ℤ) k : ℝ) ≤ (37 / 3 : ℝ) * (k : ℝ) + transient x k := by
  have hb := folded_estimate x hx k hk
  have hi := slope_odd_bound ((k : ℤ) % 4) (folded (x : ℤ) k % 4) (by omega) (by omega) (by omega)
  have hR : (slope ((k : ℤ) % 4) (folded (x : ℤ) k % 4) : ℝ) ≤ 592 := by exact_mod_cast hi
  have hm := mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg k)
  linarith

private theorem paired_even_bound (x : ℕ) (hx : 1 ≤ x) (k : ℕ) (hk : 1 ≤ k) :
    (cSeq (x : ℤ) (2 * k) : ℝ) ≤ (46 / 3 : ℝ) * ((2 * k : ℕ) : ℝ) + 2 * transient x k - 4 := by
  have h := folded_coarse_real x hx k hk
  have hNonneg : 0 ≤ transient x k := by unfold transient; positivity
  have hkNonneg : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  unfold folded shifted at h
  push_cast at h ⊢
  linarith

private theorem paired_odd_bound (x : ℕ) (hx : 1 ≤ x) (k : ℕ) (hk : 1 ≤ k) :
    (cSeq (x : ℤ) (2 * k + 1) : ℝ) ≤ (46 / 3 : ℝ) * ((2 * k + 1 : ℕ) : ℝ) + 2 * transient x k - 4 := by
  have h := shifted_succ (x : ℤ) (2 * k) (by omega)
  change shifted (x : ℤ) (2 * k + 1) =
    (if folded (x : ℤ) k % 2 = 0 then folded (x : ℤ) k / 2
      else 2 * folded (x : ℤ) k + ((2 * k : ℕ) : ℤ) - 6) at h
  have hNonneg : 0 ≤ transient x k := by unfold transient; positivity
  have hkNonneg : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  by_cases hEven : folded (x : ℤ) k % 2 = 0
  · rw [if_pos hEven] at h
    have hCoarse := folded_coarse_real x hx k hk
    have heq : 2 * shifted (x : ℤ) (2 * k + 1) = folded (x : ℤ) k := by omega
    have heqR : 2 * (shifted (x : ℤ) (2 * k + 1) : ℝ) = (folded (x : ℤ) k : ℝ) := by exact_mod_cast heq
    unfold shifted at heqR
    push_cast at heqR ⊢
    linarith
  · rw [if_neg hEven] at h
    have hOdd := folded_odd_real x hx k hk hEven
    have heqR : (shifted (x : ℤ) (2 * k + 1) : ℝ) =
        2 * (folded (x : ℤ) k : ℝ) + ((2 * k : ℕ) : ℝ) - 6 := by exact_mod_cast h
    unfold shifted at heqR
    push_cast at heqR ⊢
    linarith

/-- Uniform slope and a start-dependent term that decays exponentially in the time index. -/
theorem uniform_exponential (x n : ℕ) (hx : 1 ≤ x) (hn : 2 ≤ n) :
    (cSeq (x : ℤ) n : ℝ) ≤ (46 / 3 : ℝ) * (n : ℝ) +
      4 * (x : ℝ) / (4 : ℝ) ^ ((n / 2 - 1) / 8) - 4 := by
  let k := n / 2
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hf : 2 * transient x k = 4 * (x : ℝ) / (4 : ℝ) ^ ((n / 2 - 1) / 8) := by
    dsimp [transient, k]
    ring
  by_cases hEven : n % 2 = 0
  · have hn' : 2 * k = n := by dsimp [k]; omega
    have h := paired_even_bound x hx k hk
    rw [hf, hn'] at h
    exact h
  · have hn' : 2 * k + 1 = n := by dsimp [k]; omega
    have h := paired_odd_bound x hx k hk
    rw [hf, hn'] at h
    exact h

/-- The dependence on the starting value disappears after a logarithmic burn-in. -/
theorem uniform_strict_after (x n : ℕ) (hx : 1 ≤ x)
    (hn : 16 * (Nat.log 4 x + 1) + 2 ≤ n) :
    (cSeq (x : ℤ) n : ℝ) < (46 / 3 : ℝ) * (n : ℝ) := by
  have hpow : x < (4 : ℕ) ^ ((n / 2 - 1) / 8) :=
    (Nat.lt_pow_succ_log_self (by decide) x).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hReal : (x : ℝ) < (4 : ℝ) ^ ((n / 2 - 1) / 8) := by exact_mod_cast hpow
  have hErr : 4 * (x : ℝ) / (4 : ℝ) ^ ((n / 2 - 1) / 8) < 4 :=
    (div_lt_iff₀ (by positivity)).2 (mul_lt_mul_of_pos_left hReal (by norm_num))
  have h := uniform_exponential x n hx (by omega)
  linarith

end A072105Return

theorem OMA.solution : OMA.R_oeis_a072105_R2.H1 :=
  A072105Return.return_in_eight
