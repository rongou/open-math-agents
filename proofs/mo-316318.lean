import OMAStatements.S_mo_316318

open OMA.S_mo_316318

private noncomputable def genT : NodalRing :=
  ⟨(0, Polynomial.X), by change (0 : Polynomial ℚ).eval 0 = Polynomial.X.eval 0; simp⟩

private lemma genT_mem : genT ∈ compIdeal := rfl

private lemma mem_compIdeal_snd_eval_zero {x : NodalRing} (hx : x ∈ compIdeal) :
    x.1.2.eval 0 = 0 := by
  have h : x.1.1.eval 0 = x.1.2.eval 0 := x.2
  change x.1.1 = 0 at hx
  rw [hx, Polynomial.eval_zero] at h
  exact h.symm

private noncomputable def witnessPhi : NodalRing →ₗ[Polynomial ℚ] Polynomial ℚ where
  toFun x := Polynomial.divX (x.1.2 - x.1.1)
  map_add' x y := by
    change Polynomial.divX ((x.1.2 + y.1.2) - (x.1.1 + y.1.1)) =
      Polynomial.divX (x.1.2 - x.1.1) + Polynomial.divX (y.1.2 - y.1.1)
    have h : (x.1.2 + y.1.2) - (x.1.1 + y.1.1) = (x.1.2 - x.1.1) + (y.1.2 - y.1.1) := by ring
    rw [h]
    ext n
    simp [Polynomial.coeff_divX]
  map_smul' r x := by
    change Polynomial.divX (r * x.1.2 - r * x.1.1) = r * Polynomial.divX (x.1.2 - x.1.1)
    have h : r * x.1.2 - r * x.1.1 = r * (x.1.2 - x.1.1) := by ring
    rw [h]
    have hx0 : (x.1.2 - x.1.1).coeff 0 = 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_sub]
      have hx : x.1.1.eval 0 = x.1.2.eval 0 := x.2
      rw [hx, sub_self]
    have hdecomp : x.1.2 - x.1.1 = Polynomial.X * Polynomial.divX (x.1.2 - x.1.1) := by
      have h1 := Polynomial.X_mul_divX_add (x.1.2 - x.1.1)
      rw [hx0, map_zero, add_zero] at h1
      exact h1.symm
    conv_lhs => rw [hdecomp]
    have hcomm : r * (Polynomial.X * Polynomial.divX (x.1.2 - x.1.1)) =
        (r * Polynomial.divX (x.1.2 - x.1.1)) * Polynomial.X := by ring
    rw [hcomm]
    ext n
    simp [Polynomial.coeff_divX, Polynomial.coeff_mul_X]

theorem OMA.solution : type_of% @OMA.S_mo_316318.main := by
  refine ⟨witnessPhi, fun ψ hψ n a φs hEq => ?_⟩
  have hT := hEq genT
  have h1 : witnessPhi genT = 1 := by
    change Polynomial.divX (Polynomial.X - 0) = 1
    rw [sub_zero]
    ext n
    simp [Polynomial.coeff_divX, Polynomial.coeff_X, Polynomial.coeff_one]
  have h2 : ψ genT = 0 := hψ genT genT_mem
  rw [h1, h2, zero_add] at hT
  have heval := congrArg (Polynomial.eval (0 : ℚ)) hT
  rw [Polynomial.eval_one, Polynomial.eval_finsetSum] at heval
  have hsum : ∑ i : Fin n, (φs i ((a i : NodalRing) * genT)).eval 0 = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have ha_eq : (a i : NodalRing) * genT = (a i : NodalRing).1.2 • genT := by
      apply Subtype.ext
      apply Prod.ext
      · change (a i : NodalRing).1.1 * 0 = (a i : NodalRing).1.2 * 0
        simp
      · rfl
    rw [ha_eq, LinearMap.map_smul, smul_eq_mul, Polynomial.eval_mul,
      mem_compIdeal_snd_eval_zero (a i).2, zero_mul]
  rw [hsum] at heval
  norm_num at heval
