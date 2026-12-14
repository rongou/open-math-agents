import OMAStatements.S_mo_200503

open OMA.S_mo_200503

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_200503.main := by
  classical
  intro Ω _ μ _ X l u I d b p a t ε e
  dsimp only
  let m := ∫ ω, X 0 ω ∂μ
  let j : Fin p → ℤ := fun i => t - (i.val : ℤ) - 1
  let Y : Ω → ℝ := fun ω => ∑ i, a i * X (j i) ω
  let Z : Ω → ℝ := fun ω => ∑ i, a i * (X (j i) ω - m)
  let c : Fin p → NNReal := fun i => ⟨(a i)^2, sq_nonneg _⟩ * (‖u-l‖₊ / 2)^2
  have hi : Function.Injective j := by
    intro x y h
    apply Fin.ext
    dsimp [j] at h
    omega
  have K := (I.precomp hi).comp (fun i z => a i * (z - m)) (fun _ => by fun_prop)
  have Q (i : Fin p) : HasSubgaussianMGF (fun ω => a i * (X (j i) ω - m)) (c i) μ := by
    have h := (hasSubgaussianMGF_of_mem_Icc (d (j i)).aemeasurable_fst (b (j i))).const_mul (a i)
    simpa only [(d (j i)).integral_eq, c, m] using h
  have G : HasSubgaussianMGF Z (∑ i, c i) μ :=
    HasSubgaussianMGF.sum_of_iIndepFun K (fun i _ => Q i)
  have H : ((∑ i, c i : NNReal) : ℝ) =
      (∑ i, (a i)^2) * ((u-l)^2 / 4) := by
    rw [NNReal.coe_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    change (a i)^2 * (‖u-l‖ / 2)^2 = (a i)^2 * ((u-l)^2/4)
    rw [Real.norm_eq_abs, div_pow]
    norm_num
  have E : -ε^2 / (2 * ((∑ i, c i : NNReal) : ℝ)) =
      -2 * ε^2 / ((u-l)^2 * ∑ i, (a i)^2) := by
    rw [H, show 2 * ((∑ i, (a i)^2) * ((u-l)^2 / 4)) = ((u-l)^2 * ∑ i, (a i)^2) / 2 by ring,
      div_div_eq_mul_div]
    ring
  have P (ω : Ω) : Y ω - m = Z ω + ((∑ i, a i)-1)*m := by
    simp [Y, Z, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, sub_mul]
  let U := {ω | ε ≤ Z ω}
  let D := {ω | ε ≤ -Z ω}
  have J : {ω | ε + |((∑ i, a i) - 1) * m| ≤ |Y ω - m|} ⊆ U ∪ D := by
    intro ω h
    change ε + _ ≤ |Y ω - m| at h
    rw [P] at h
    have k : ε ≤ |Z ω| := by linarith [abs_add_le (Z ω) (((∑ i, a i)-1)*m)]
    exact le_max_iff.mp (by simpa [abs_eq_max_neg] using k)
  calc
    _ ≤ μ.real (U ∪ D) := measureReal_mono J
    _ ≤ μ.real U + μ.real D := measureReal_union_le _ _
    _ ≤ _ := by
      have q := G.measure_ge_le e
      have r := G.neg.measure_ge_le e
      rw [E] at q r
      change μ.real U ≤ _ at q
      change μ.real D ≤ _ at r
      linarith

