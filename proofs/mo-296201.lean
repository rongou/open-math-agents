import OMAStatements.S_mo_296201

section

open OMA.S_mo_296201

private lemma lp_single_smul (k : ℕ+) (a : ℂ) :
    (lp.single 2 k a : BostConnesSpace) = a • (lp.single 2 k (1 : ℂ) : BostConnesSpace) := by
  ext m
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.coeFn_single]
  by_cases h : m = k
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

private lemma eval_e_apply
    (e : ℚ → (BostConnesSpace →L[ℂ] BostConnesSpace))
    (he : ∀ (q : ℚ) (k : ℕ+),
      e q (lp.single 2 k (1 : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (q : ℂ)) • lp.single 2 k (1 : ℂ))
    (q : ℚ) (y : BostConnesSpace) (m : ℕ+) :
    (e q y) m = Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (q : ℂ)) * y m := by
  have hsum : HasSum (fun k : ℕ+ => (lp.single 2 k (y k) : BostConnesSpace)) y :=
    lp.hasSum_single (by norm_num) y
  have hsum1 : HasSum (fun k : ℕ+ => e q (lp.single 2 k (y k))) (e q y) :=
    hsum.map (e q).toLinearMap.toAddMonoidHom (e q).continuous
  let evalLM : BostConnesSpace →ₗ[ℂ] ℂ :=
    { toFun := fun z => z m
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let evalCLM : BostConnesSpace →L[ℂ] ℂ :=
    evalLM.mkContinuous 1 (fun z => by
      change ‖z m‖ ≤ 1 * ‖z‖
      simpa using lp.norm_apply_le_norm (by norm_num) z m)
  have hsum2 : HasSum (fun k : ℕ+ => (e q (lp.single 2 k (y k))) m) ((e q y) m) :=
    hsum1.map evalCLM.toLinearMap.toAddMonoidHom evalCLM.continuous
  have hterm : ∀ k : ℕ+,
      (e q (lp.single 2 k (y k))) m =
        if k = m then Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (q : ℂ)) * y m else 0 := by
    intro k
    rw [lp_single_smul, map_smul, he q k]
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.coeFn_single]
    by_cases hk : k = m
    · subst hk; simp [mul_comm]
    · simp [hk]
  simp_rw [hterm] at hsum2
  exact hsum2.unique (hasSum_ite_eq m _)

private lemma exp_ne_of_pnat_ne {m : ℕ+} (hm : m ≠ 1) :
    let q : ℚ := (1 : ℚ) / ((m : ℚ) + 1)
    Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (q : ℂ)) ≠
      Complex.exp (2 * Real.pi * Complex.I * ((1 : ℕ+) : ℂ) * (q : ℂ)) := by
  intro q h
  rw [Complex.exp_eq_exp_iff_exists_int] at h
  rcases h with ⟨n, hn⟩
  simp only [PNat.val_ofNat, Nat.cast_one] at hn
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h1 : (2 * Real.pi * Complex.I : ℂ) * (((m : ℂ) - 1) * (q : ℂ)) =
      (2 * Real.pi * Complex.I : ℂ) * (n : ℂ) := by
    linear_combination hn
  have h2 : ((m : ℂ) - 1) * (q : ℂ) = (n : ℂ) := mul_left_cancel₀ hpi h1
  have hq_cast : (q : ℂ) = (1 : ℂ) / ((m : ℂ) + 1) := by
    simp [q]
  rw [hq_cast] at h2
  have h2r : ((m : ℝ) - 1) / ((m : ℝ) + 1) = (n : ℝ) := by
    have h2c : ((((m : ℝ) - 1) / ((m : ℝ) + 1) : ℝ) : ℂ) = ((n : ℝ) : ℂ) := by
      push_cast
      simpa [div_eq_mul_inv] using h2
    exact Complex.ofReal_inj.mp h2c
  have hm_gt : (1 : ℝ) < (m : ℝ) := by
    have : 1 < (m : ℕ) := lt_of_le_of_ne m.pos (by intro heq; exact hm (Subtype.ext heq.symm))
    exact_mod_cast this
  have hlt1 : ((m : ℝ) - 1) / ((m : ℝ) + 1) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hgt0 : (0 : ℝ) < ((m : ℝ) - 1) / ((m : ℝ) + 1) :=
    div_pos (by linarith) (by linarith)
  rw [h2r] at hlt1 hgt0
  have hn_pos : (0 : ℤ) < n := by exact_mod_cast hgt0
  have hn_lt : n < 1 := by exact_mod_cast hlt1
  omega

theorem OMA.solution : type_of% @OMA.S_mo_296201.main := by
  intro μ e hμ he T hTμ hTe
  set y : BostConnesSpace := T (lp.single 2 1 (1 : ℂ))
  have hy_zero : ∀ m : ℕ+, m ≠ 1 → y m = 0 := by
    intro m hm
    let q : ℚ := (1 : ℚ) / ((m : ℚ) + 1)
    have hcomm : e q y = T (e q (lp.single 2 1 (1 : ℂ))) := by
      have := ContinuousLinearMap.ext_iff.mp (hTe q) (lp.single 2 1 (1 : ℂ))
      simpa [y] using this.symm
    have hlhs : (e q y) m = Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (q : ℂ)) * y m :=
      eval_e_apply e he q y m
    have hrhs : (e q y) m = Complex.exp (2 * Real.pi * Complex.I * ((1 : ℕ+) : ℂ) * (q : ℂ)) * y m := by
      rw [hcomm, he q 1, map_smul]
      simp [y]
    have heq : (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (q : ℂ)) -
        Complex.exp (2 * Real.pi * Complex.I * ((1 : ℕ+) : ℂ) * (q : ℂ))) * y m = 0 := by
      linear_combination hlhs.symm.trans hrhs
    rcases mul_eq_zero.mp heq with hdiff | hzm
    · exfalso
      exact exp_ne_of_pnat_ne hm (sub_eq_zero.mp hdiff)
    · exact hzm
  have hy_eq : y = y 1 • (lp.single 2 (1 : ℕ+) (1 : ℂ) : BostConnesSpace) := by
    ext m
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.coeFn_single]
    by_cases hm : m = 1
    · subst hm; simp
    · simp [hy_zero m hm, Pi.single_eq_of_ne hm]
  refine ⟨y 1, ?_⟩
  ext x
  have hbasis : ∀ k : ℕ+, T (lp.single 2 k (1 : ℂ)) = y 1 • lp.single 2 k (1 : ℂ) := by
    intro k
    have hk : (lp.single 2 k (1 : ℂ) : BostConnesSpace) = μ k (lp.single 2 1 (1 : ℂ)) := by
      rw [hμ k 1, mul_one]
    have hcomm := ContinuousLinearMap.ext_iff.mp (hTμ k) (lp.single 2 1 (1 : ℂ))
    calc T (lp.single 2 k (1 : ℂ))
        = T (μ k (lp.single 2 1 (1 : ℂ))) := by rw [hk]
      _ = μ k (T (lp.single 2 1 (1 : ℂ))) := by simpa using hcomm
      _ = μ k (y 1 • lp.single 2 1 (1 : ℂ)) := by rw [← hy_eq]
      _ = y 1 • μ k (lp.single 2 1 (1 : ℂ)) := map_smul (μ k) _ _
      _ = y 1 • lp.single 2 k (1 : ℂ) := by rw [← hk]
  have hsum : HasSum (fun k : ℕ+ => (lp.single 2 k (x k) : BostConnesSpace)) x :=
    lp.hasSum_single (by norm_num) x
  have hsumT : HasSum (fun k : ℕ+ => T (lp.single 2 k (x k))) (T x) :=
    hsum.map T.toLinearMap.toAddMonoidHom T.continuous
  have hsumS : HasSum (fun k : ℕ+ => (y 1 • ContinuousLinearMap.id ℂ BostConnesSpace)
      (lp.single 2 k (x k)))
      ((y 1 • ContinuousLinearMap.id ℂ BostConnesSpace) x) :=
    hsum.map (y 1 • ContinuousLinearMap.id ℂ BostConnesSpace).toLinearMap.toAddMonoidHom
      (y 1 • ContinuousLinearMap.id ℂ BostConnesSpace).continuous
  have hterm : ∀ k : ℕ+,
      T (lp.single 2 k (x k)) =
        (y 1 • ContinuousLinearMap.id ℂ BostConnesSpace) (lp.single 2 k (x k)) := by
    intro k
    rw [lp_single_smul, map_smul, hbasis k]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply]
    rw [smul_comm]
  simp_rw [hterm] at hsumT
  exact congrArg (fun z : BostConnesSpace => z _) (hsumT.unique hsumS)

end
