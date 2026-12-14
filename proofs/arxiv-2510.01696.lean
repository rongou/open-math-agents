import OMAStatements.S_arxiv_2510_01696

open OMA.S_arxiv_2510_01696
open scoped Matrix.Norms.L2Operator

private theorem roundInt (z : ℤ) : near (z : ℝ) = z := by
  unfold near
  simp

private theorem roundSmall (p : ℕ) (x : ℝ) (z : ℤ)
    (hx : 1 ≤ |x|) (hy : |x| < 2)
    (hz : x * 2 ^ p = (z : ℝ)) : fl p x = x := by
  have hpos : 0 < |x| := by linarith
  have hlo := (Int.zpow_le_iff_le_log (b := 2) (x := 0) (by decide) hpos).mp
    (by simpa using hx)
  have hhi := (Int.lt_zpow_iff_log_lt (b := 2) (x := 1) (by decide) hpos).mp
    (by simpa using hy)
  have hlog : Int.log 2 |x| = 0 := by omega
  have hn : x ≠ 0 := by intro h; simp [h] at hx; linarith
  unfold fl
  rw [if_neg hn, hlog]
  simp only [zpow_zero]
  have hq : (2 : ℝ)^p ≠ 0 := by positivity
  have he : x / (1 / 2 ^ p) = (z : ℝ) := by
    rw [div_div_eq_mul_div, div_one, hz]
  rw [he, roundInt, ← hz]
  field_simp

private theorem normSingleton (M : Mat 1) : ‖M‖ = |M 0 0| := by
  have h : M = Matrix.diagonal (fun _ => M 0 0) := by
    ext i j
    fin_cases i
    fin_cases j
    simp
  conv_lhs => rw [h]
  rw [Matrix.l2_opNorm_diagonal, pi_norm_const, Real.norm_eq_abs]

private theorem condSingleton (M : Mat 1) (h : IsUnit M.det) :
    spectralCond M = 1 := by
  have hm := congrArg (fun N : Mat 1 => N 0 0) (Matrix.mul_nonsing_inv M h)
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] at hm
  unfold spectralCond
  rw [normSingleton, normSingleton, ← abs_mul, hm, abs_one]

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2510_01696.main) := by
  intro h
  obtain ⟨C,d,hC,hN⟩ := h 2 (by norm_num)
  obtain ⟨γ,hγ,hγ1,hp⟩ := hN 1 (by decide)
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one hγ (show (1/2 : ℝ) < 1 by norm_num)
  let p := m + 1
  let q : ℝ := 2 ^ p
  have hq : 0 < q := by dsimp [q]; positivity
  have hq2 : 2 ≤ q := by
    dsimp [q,p]
    rw [pow_succ]
    have : 1 ≤ (2 : ℝ)^m := one_le_pow₀ (by norm_num)
    linarith
  have hsmall : q⁻¹ ≤ γ := by
    dsimp [q,p]
    rw [← inv_pow, pow_succ]
    norm_num at hm ⊢
    have hx : 0 ≤ (2⁻¹ : ℝ)^m := by positivity
    linarith
  have hf1 : fl p 1 = 1 := by
    apply roundSmall p 1 ((2:ℤ)^p) <;> norm_num
  have hfm : fl p (-1) = -1 := by
    apply roundSmall p (-1) (-((2:ℤ)^p)) <;> norm_num
  have hu : fl p (1+q⁻¹) = 1+q⁻¹ := by
    have hi : 0 < q⁻¹ := inv_pos.mpr hq
    have hil : q⁻¹ ≤ 1/2 := by
      rw [← one_div, div_le_div_iff₀ hq (by norm_num)]
      linarith
    apply roundSmall p _ ((2:ℤ)^p+1)
    · rw [abs_of_pos (by linarith)]
      linarith
    · rw [abs_of_pos (by linarith)]
      linarith
    · push_cast
      change (1+q⁻¹)*q = q+1
      field_simp
  have hf0 : fl p 0 = 0 := by simp [fl]
  let A : Mat 1 := 1
  let u : Vec 1 := fun _ => 1+q⁻¹
  let v : Vec 1 := fun _ => -1
  let b : Vec 1 := 0
  let solve : Vec 1 → Vec 1 := fun r => if r = u then fun _ => 1 else r
  have hA : IsUnit A.det := by simp [A]
  have hU : IsUnit (updated A u v).det := by
    rw [Matrix.det_fin_one, isUnit_iff_ne_zero]
    simp [updated,A,u,v]
    exact hq.ne'
  have hround : unitRoundoff p = q⁻¹ / 2 := by
    unfold unitRoundoff
    rw [pow_succ]
    change (q * 2)⁻¹ = _
    field_simp
  have hcnd : unitRoundoff p * max (spectralCond A)
      (spectralCond (updated A u v)) ≤ γ := by
    rw [condSingleton A hA, condSingleton _ hU, max_self, mul_one, hround]
    have : 0 < q⁻¹ := inv_pos.mpr hq
    linarith
  have hsolve : ∀ r : Vec 1, (∀ i, fl p (r i) = r i) →
      (∀ i, fl p (solve r i) = solve r i) ∧
        backward (2 * unitRoundoff p) A (solve r) r := by
    intro r hr
    by_cases he : r = u
    · subst r
      simp only [solve, if_pos rfl]
      refine ⟨fun _ => hf1, q⁻¹ • (1 : Mat 1), ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hq), hround]
        simp [A]
        ring_nf
        rfl
      · ext i
        fin_cases i
        simp [A, u, Matrix.mulVec, dotProduct, Fin.sum_univ_one]
    · simp only [solve, if_neg he]
      refine ⟨hr, 0, ?_, ?_⟩
      · rw [norm_zero, hround]
        exact mul_nonneg (by positivity) (norm_nonneg _)
      · simp [A]
  obtain ⟨hb,_⟩ := hp p A u v b solve (by dsimp [p]; omega)
    (by intro i j; fin_cases i; fin_cases j; simpa [A] using hf1)
    (by intro i; exact ⟨hu,hfm,hf0⟩)
    hA hU hcnd hsolve
  apply hb
  simp [beta,dot,v,solve,hfm,hf0,List.finRange]
