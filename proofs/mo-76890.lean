import OMAStatements.S_mo_76890

theorem OMA.solution : type_of% @OMA.S_mo_76890.main := by
  intro V hV Λ hpos hlow hhigh
  let a : ℕ → ℝ := fun n => if n = 0 then 0 else Real.log (Λ n) + V
  let b : ℕ → ℝ := fun n => if n = 0 then 0 else V - Real.log (Λ n)
  have ha : Subadditive a := by
    intro m n
    by_cases hm : m = 0
    · subst hm; simp [a]
    · by_cases hn : n = 0
      · subst hn; simp [a]
      · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
        have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
        have hmn : m + n ≠ 0 := by omega
        simp only [a, hm, hn, hmn, ↓reduceIte]
        have h1 : 0 < Λ m := hpos m hm1
        have h2 : 0 < Λ n := hpos n hn1
        have h3 : 0 < Λ (m + n) := hpos (m + n) (by omega)
        have hlog := Real.log_le_log h3 (hhigh m n hm1 hn1)
        rw [Real.log_mul (by positivity) (ne_of_gt h2),
            Real.log_mul (ne_of_gt (Real.exp_pos V)) (ne_of_gt h1),
            Real.log_exp] at hlog
        linarith
  have hb : Subadditive b := by
    intro m n
    by_cases hm : m = 0
    · subst hm; simp [b]
    · by_cases hn : n = 0
      · subst hn; simp [b]
      · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
        have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
        have hmn : m + n ≠ 0 := by omega
        simp only [b, hm, hn, hmn, ↓reduceIte]
        have h1 : 0 < Λ m := hpos m hm1
        have h2 : 0 < Λ n := hpos n hn1
        have hlog := Real.log_le_log (by positivity) (hlow m n hm1 hn1)
        rw [Real.log_mul (by positivity) (ne_of_gt h2),
            Real.log_mul (ne_of_gt (Real.exp_pos (-V))) (ne_of_gt h1),
            Real.log_exp] at hlog
        linarith
  have hle_mul : ∀ (u : ℕ → ℝ), Subadditive u → u 0 = 0 → ∀ n : ℕ, u n ≤ (n : ℝ) * u 1 := by
    intro u hu hu0 n
    induction n with
    | zero => simp [hu0]
    | succ k ih =>
      have := hu k 1
      push_cast
      linarith
  have ha0 : a 0 = 0 := by simp [a]
  have hb0 : b 0 = 0 := by simp [b]
  have hbdd_a : BddBelow (Set.range fun n : ℕ => a n / (n : ℝ)) := by
    refine ⟨min 0 (-b 1), ?_⟩
    rintro _ ⟨n, rfl⟩
    by_cases hn : n = 0
    · subst hn; simp
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hbn : b n ≤ (n : ℝ) * b 1 := hle_mul b hb hb0 n
      have hab : a n + b n = 2 * V := by simp [a, b, hn]; ring
      have hge : -(b 1) ≤ a n / (n : ℝ) := by
        rw [le_div_iff₀ hn_pos]
        linarith
      exact le_trans (min_le_right _ _) hge
  have hbdd_b : BddBelow (Set.range fun n : ℕ => b n / (n : ℝ)) := by
    refine ⟨min 0 (-a 1), ?_⟩
    rintro _ ⟨n, rfl⟩
    by_cases hn : n = 0
    · subst hn; simp
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have han : a n ≤ (n : ℝ) * a 1 := hle_mul a ha ha0 n
      have hab : a n + b n = 2 * V := by simp [a, b, hn]; ring
      have hge : -(a 1) ≤ b n / (n : ℝ) := by
        rw [le_div_iff₀ hn_pos]
        linarith
      exact le_trans (min_le_right _ _) hge
  have htend_a : Filter.Tendsto (fun n : ℕ => a n / (n : ℝ)) Filter.atTop (nhds ha.lim) :=
    ha.tendsto_lim hbdd_a
  have htend_b : Filter.Tendsto (fun n : ℕ => b n / (n : ℝ)) Filter.atTop (nhds hb.lim) :=
    hb.tendsto_lim hbdd_b
  have hzero : Filter.Tendsto (fun n : ℕ => (2 * V) / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsum_tend : Filter.Tendsto (fun n : ℕ => a n / (n : ℝ) + b n / (n : ℝ)) Filter.atTop
      (nhds (ha.lim + hb.lim)) := htend_a.add htend_b
  have hsum_eq : (fun n : ℕ => a n / (n : ℝ) + b n / (n : ℝ)) =ᶠ[Filter.atTop]
      (fun n : ℕ => (2 * V) / (n : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : n ≠ 0 := by omega
    simp only [a, b, hn0, ↓reduceIte]
    ring
  have hlim_sum : ha.lim + hb.lim = 0 :=
    tendsto_nhds_unique hsum_tend (hzero.congr' hsum_eq.symm)
  refine ⟨ha.lim, ?_, ?_⟩
  · have hVzero : Filter.Tendsto (fun n : ℕ => V / (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hsub := htend_a.sub hVzero
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : n ≠ 0 := by omega
    simp only [a, hn0, ↓reduceIte]
    ring
  · intro n hn
    have hn0 : n ≠ 0 := by omega
    have h1 : ha.lim ≤ a n / (n : ℝ) := ha.lim_le_div hbdd_a hn0
    have h2 : hb.lim ≤ b n / (n : ℝ) := hb.lim_le_div hbdd_b hn0
    simp only [a, b, hn0, ↓reduceIte] at h1 h2
    have h1' : (Real.log (Λ n) + V) / (n : ℝ) = (1 / (n : ℝ)) * Real.log (Λ n) + V / (n : ℝ) := by
      ring
    have h2' : (V - Real.log (Λ n)) / (n : ℝ) = V / (n : ℝ) - (1 / (n : ℝ)) * Real.log (Λ n) := by
      ring
    rw [abs_le]
    constructor <;> linarith
