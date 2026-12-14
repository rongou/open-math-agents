import OMAStatements.S_mo_397485

open OMA.S_mo_397485 Matrix
open scoped ComplexOrder ComplexConjugate

theorem OMA.solution : type_of% @OMA.S_mo_397485.main := by
  classical
  intro H _ _ _ n z a
  let G : Matrix (Fin n) (Fin n) ℂ := (1/2 : ℝ) • Matrix.gram ℂ z
  have g (i j : Fin n) : G i j = inner ℂ (z i) (z j) / 2 := by
    simp [G, Matrix.gram_apply, Complex.real_smul]; ring
  have hg : G.PosSemidef := (Matrix.posSemidef_gram ℂ z).smul (by norm_num : 0 ≤ (1/2 : ℝ))
  let P (m : ℕ) : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => (G i j)^m
  have hP (m : ℕ) : (P m).PosSemidef := by
    induction m with
    | zero =>
      have he : P 0 = Matrix.gram ℂ (fun _ : Fin n => (1 : ℂ)) := by
        ext; simp [P, Matrix.gram_apply]
      rw [he]
      exact Matrix.posSemidef_gram _ _
    | succ m ih =>
      have he : P (m+1) = (P m).hadamard G := by
        ext; simp [P, Matrix.hadamard_apply, pow_succ]
      rw [he]
      exact ih.hadamard hg
  let d (i : Fin n) : ℝ := Real.exp (-(‖z i‖^2) / 4)
  let b (i : Fin n) : ℂ := (d i : ℂ) * a i
  have factor (i j : Fin n) :
      vacuum (z j - z i) * phase (z j) (z i) =
        (d i : ℂ) * Complex.exp (G i j) * (d j : ℂ) := by
    rw [vacuum, phase, g, norm_sub_rev, norm_sub_sq (𝕜 := ℂ)]
    simp only [d, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    apply Complex.ext <;> simp <;> ring
  have hsum : HasSum
      (fun m : ℕ => ∑ i, ∑ j, conj (b i) * ((G i j)^m / m.factorial) * b j)
      (∑ i, ∑ j, conj (b i) * Complex.exp (G i j) * b j) := by
    apply hasSum_sum
    intro i _
    apply hasSum_sum
    intro j _
    rw [Complex.exp_eq_exp_ℂ]
    exact ((NormedSpace.expSeries_div_hasSum_exp (G i j)).mul_left _).mul_right _
  have hn (m : ℕ) : 0 ≤ ∑ i, ∑ j, conj (b i) * ((G i j)^m / m.factorial) * b j := by
    have hv := (hP m).dotProduct_mulVec_nonneg b
    have he : (∑ i, ∑ j, conj (b i) * ((G i j)^m / m.factorial) * b j) =
        (star b ⬝ᵥ ((P m) *ᵥ b)) / m.factorial := by
      simp only [dotProduct, Matrix.mulVec, P, Matrix.of_apply,
        Finset.mul_sum, Finset.sum_div, Pi.star_apply, Complex.star_def]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      ring
    rw [he]
    exact div_nonneg hv (by positivity)
  have hpos : 0 ≤ ∑ i, ∑ j, conj (b i) * Complex.exp (G i j) * b j :=
    hsum.tsum_eq ▸ tsum_nonneg hn
  rw [Finset.sum_comm]
  convert hpos using 1
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [factor]
  simp [b, mul_comm, mul_left_comm, mul_assoc]
