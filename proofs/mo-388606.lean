import OMAStatements.S_mo_388606

-- Problem: Asymptotic lower and upper bounds for the eigenvalues of hadamard product $W \circ W$, where $W$ is a large Wishart matrix
-- Upstream: formal-conjectures statements/mo-388606.lean:0 (declaration OMA.S_mo_388606.main)
-- Credit: @magician-blue

namespace OMA.P_mo_388606

open Matrix MeasureTheory Filter
open OMA.S_mo_388606 (ConvergesInProbability eigenvalues)
open scoped Topology BoundedContinuousFunction ENNReal

private theorem abs_sum_sub_div_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (values : ι → ℝ) (center : ℝ) :
    |(∑ i, values i) / (Fintype.card ι : ℝ) - center| ≤
      (∑ i, |values i - center|) / (Fintype.card ι : ℝ) := by
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have heq : (∑ i, (values i - center)) = (∑ i, values i) - Fintype.card ι * center := by
    simp [Finset.sum_sub_distrib, nsmul_eq_mul]
  rw [div_sub' hcard.ne', ← heq, abs_div, abs_of_pos hcard]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hcard.le

private theorem test_average_le (f : ℝ →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (ι : Type) [Fintype ι] [Nonempty ι] (values : ι → ℝ),
      (∑ i, |values i - 1|) / (Fintype.card ι : ℝ) ≤ δ →
      |(∑ i, f (values i)) / (Fintype.card ι : ℝ) - f 1| ≤ ε := by
  obtain ⟨r, hr, hf⟩ := Metric.continuousAt_iff.mp f.continuous.continuousAt (ε / 2) (by positivity)
  let scale : ℝ := (2 * ‖f‖ + 1) / r
  have hscale : 0 < scale := by dsimp [scale]; positivity
  refine ⟨(ε / 2) / scale, by positivity, ?_⟩
  intro ι _ _ values hvalues
  have hpoint (t : ℝ) : |f t - f 1| ≤ ε / 2 + scale * |t - 1| := by
    by_cases ht : |t - 1| < r
    · have hd := hf (show dist t 1 < r by simpa [Real.dist_eq] using ht)
      rw [Real.dist_eq] at hd
      linarith [mul_nonneg hscale.le (abs_nonneg (t - 1))]
    · have hd : |f t - f 1| ≤ 2 * ‖f‖ := by
        simpa [Real.dist_eq] using f.dist_le_two_norm t 1
      have hm := mul_le_mul_of_nonneg_left (le_of_not_gt ht) hscale.le
      have hs : scale * r = 2 * ‖f‖ + 1 := div_mul_cancel₀ _ hr.ne'
      linarith
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  apply (abs_sum_sub_div_le (fun i ↦ f (values i)) (f 1)).trans
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hpoint (values i))
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum] at hsum
  apply (div_le_div_of_nonneg_right hsum hcard.le).trans
  have hbound : scale * ((∑ i, |values i - 1|) / (Fintype.card ι : ℝ)) ≤ ε / 2 :=
    by simpa only [mul_comm scale] using (le_div_iff₀ hscale).mp hvalues
  calc
    _ = ε / 2 + scale * ((∑ i, |values i - 1|) / (Fintype.card ι : ℝ)) := by
      field_simp
    _ ≤ ε := by linarith

private theorem average_abs_sub_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (values : ι → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hmin : ∀ i, 1 - r ≤ values i)
    (hmean : (∑ i, values i) / (Fintype.card ι : ℝ) ≤ 1 + r) :
    (∑ i, |values i - 1|) / (Fintype.card ι : ℝ) ≤ 3 * r := by
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hpoint (i : ι) : |values i - 1| ≤ values i - 1 + 2 * r := by
    exact abs_le.mpr ⟨by linarith [hmin i], by linarith⟩
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hpoint i)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hsum
  apply (div_le_iff₀ hcard).mpr
  have hmean' := (div_le_iff₀ hcard).mp hmean
  linarith

private theorem inf_close_of_avg_and_lower {ι : Type*} [Fintype ι] [Nonempty ι]
    (values : ι → ℝ) {r : ℝ} (hmin : ∀ i, 1 - r ≤ values i)
    (hmean : (∑ i, values i) / (Fintype.card ι : ℝ) ≤ 1 + r) :
    |sInf (Set.range values) - 1| ≤ r := by
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hb : 1 - r ∈ lowerBounds (Set.range values) := by rintro _ ⟨i, rfl⟩; exact hmin i
  have hbd : BddBelow (Set.range values) := ⟨1 - r, hb⟩
  have hlo : 1 - r ≤ sInf (Set.range values) := le_csInf (Set.range_nonempty _) hb
  have hsum : (Fintype.card ι : ℝ) * sInf (Set.range values) ≤ ∑ i, values i := by
    simpa [nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ csInf_le hbd (Set.mem_range_self i))
  have hhi := (div_le_iff₀ hcard).mp hmean
  have hupper : sInf (Set.range values) ≤ 1 + r := by
    apply le_of_mul_le_mul_right _ hcard
    simpa [mul_comm] using hsum.trans hhi
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem limits_of_spectral_good_events {n d : ℕ → ℕ}
    (hn : ∀ k, 0 < n k) (μ : ∀ k, Measure (Fin (d k) → ℝ))
    (hgood : ∀ r : ℝ, 0 < r →
      Tendsto (fun k => (Measure.pi fun _ : Fin (n k) => μ k)
        {X | (∃ i, eigenvalues X i < 1 - r) ∨
             1 + r < (∑ i, eigenvalues X i) / (n k : ℝ)}) atTop (𝓝 0)) :
    (∀ f : ℝ →ᵇ ℝ, ConvergesInProbability (n := n) μ
      (fun k X => (∑ i, f (eigenvalues X i)) / (n k : ℝ)) (f 1)) ∧
    ConvergesInProbability (n := n) μ (fun _ X => sInf (Set.range (eigenvalues X))) 1 := by
  constructor
  · intro f ε hε
    obtain ⟨δ, hδ, htest⟩ := test_average_le f hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hgood (δ / 3) (by positivity)) (fun _ ↦ bot_le) (fun k ↦ measure_mono ?_)
    intro X hX
    change (∃ i, eigenvalues X i < 1 - δ / 3) ∨ _
    by_contra hbad
    push Not at hbad
    have : Nonempty (Fin (n k)) := ⟨⟨0, hn k⟩⟩
    have hdev := average_abs_sub_le (eigenvalues X) (show 0 ≤ δ / 3 by positivity) hbad.1
      (by simpa using hbad.2)
    have hdev' := hdev.trans_eq (show 3 * (δ / 3) = δ by ring)
    have hsmall := htest (Fin (n k)) (eigenvalues X) hdev'
    exact (not_lt_of_ge (by simpa using hsmall)) hX
  · intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hgood ε hε) (fun _ ↦ bot_le) (fun k ↦ measure_mono ?_)
    intro X hX
    change (∃ i, eigenvalues X i < 1 - ε) ∨ _
    by_contra hbad
    push Not at hbad
    have : Nonempty (Fin (n k)) := ⟨⟨0, hn k⟩⟩
    exact (not_lt_of_ge (inf_close_of_avg_and_lower (eigenvalues X) hbad.1 (by simpa using hbad.2))) hX

private theorem posSemidef_sub_scalar_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (c : ℝ) :
    (A - c • (1 : Matrix ι ι ℝ)).PosSemidef ↔ ∀ i, c ≤ hA.eigenvalues i := by
  let U := Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) hA.eigenvectorUnitary
  have hdiag : U (diagonal hA.eigenvalues) = A := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using hA.spectral_theorem.symm
  have hshift : U (diagonal fun i ↦ hA.eigenvalues i - c) = A - c • (1 : Matrix ι ι ℝ) := by
    rw [← diagonal_sub hA.eigenvalues (fun _ ↦ c), ← Matrix.smul_one_eq_diagonal c,
      map_sub, map_smul, map_one, hdiag]
  rw [← hshift]
  change (((hA.eigenvectorUnitary : Matrix ι ι ℝ) * diagonal _ *
    star (hA.eigenvectorUnitary : Matrix ι ι ℝ)).PosSemidef ↔ _)
  rw [Unitary.isUnit_coe.posSemidef_star_right_conjugate_iff, posSemidef_diagonal_iff]
  simp [sub_nonneg]

-- Source: https://github.com/openai/math/blob/main/lean/OAI/Probability/LogConcave/TensorGraphs/Vertex.lean#L235
private theorem trace_pow_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (p : ℕ) :
    (A ^ p).trace = ∑ i, (hA.eigenvalues i) ^ p := by
  have heq : A ^ p = Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary
      (diagonal (hA.eigenvalues ^ p)) := by
    calc
      A ^ p = (Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary
        (diagonal (RCLike.ofReal ∘ hA.eigenvalues))) ^ p :=
        congrArg (fun B => B ^ p) hA.spectral_theorem
      _ = Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary
        ((diagonal (RCLike.ofReal ∘ hA.eigenvalues)) ^ p) := (map_pow _ _ _).symm
      _ = _ := by simp only [RCLike.ofReal_real_eq_id, Function.id_comp, diagonal_pow]
  rw [heq]
  simp only [Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self,
    one_mul, trace_diagonal, Pi.pow_apply]

private theorem fourth_trace_lower {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {r : ℝ} (hr : 0 ≤ r)
    (htrace : (A ^ 4).trace ≤ r ^ 4) :
    (A - (-r) • (1 : Matrix ι ι ℝ)).PosSemidef := by
  rw [posSemidef_sub_scalar_iff hA]
  intro i
  rw [trace_pow_eq_sum hA] at htrace
  have hpow : hA.eigenvalues i ^ 4 ≤ r ^ 4 :=
    (Finset.single_le_sum (fun j _ ↦ by positivity) (Finset.mem_univ i)).trans htrace
  have habs : |hA.eigenvalues i| ≤ r := by
    apply le_of_not_gt
    intro hlt
    have hlt' := pow_lt_pow_left₀ hlt hr (by decide : (4 : ℕ) ≠ 0)
    rw [← abs_pow, abs_of_nonneg (by positivity)] at hlt'
    exact hlt'.not_ge hpow
  exact (abs_le.mp habs).1

noncomputable def rowEnergy {d : ℕ} (x : Fin d → ℝ) : ℝ := ∑ j, x j ^ 2

noncomputable def liftRow {d : ℕ} (x : Fin d → ℝ) (p : Fin d × Fin d) : ℝ :=
  x p.1 * x p.2 - if p.1 = p.2 then rowEnergy x / (d : ℝ) else 0

noncomputable def squareGram {n d : ℕ} (X : Fin n → Fin d → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let W := Matrix.of X * (Matrix.of X).conjTranspose
  W.hadamard W

private theorem squareGram_isHermitian {n d : ℕ} (X : Fin n → Fin d → ℝ) :
    (squareGram X).IsHermitian :=
  (isHermitian_mul_conjTranspose_self (Matrix.of X)).hadamard
    (isHermitian_mul_conjTranspose_self (Matrix.of X))

private theorem squareGram_apply {n d : ℕ} (X : Fin n → Fin d → ℝ) (i j : Fin n) :
    squareGram X i j = (∑ u, X i u * X j u) ^ 2 := by
  simp [squareGram, Matrix.hadamard_apply, Matrix.mul_apply, pow_two]

private theorem liftRow_dot {d : ℕ} (hd : 0 < d) (x y : Fin d → ℝ) :
    (∑ p, liftRow x p * liftRow y p) =
      (∑ i, x i * y i) ^ 2 - rowEnergy x * rowEnergy y / (d : ℝ) := by
  have hcast : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  let dx : ℝ := rowEnergy x / d
  let dy : ℝ := rowEnergy y / d
  change (∑ p : Fin d × Fin d,
    (x p.1 * x p.2 - if p.1 = p.2 then dx else 0) *
    (y p.1 * y p.2 - if p.1 = p.2 then dy else 0)) = _
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
  have hplain : (∑ p : Fin d × Fin d, (x p.1 * x p.2) * (y p.1 * y p.2)) =
      (∑ i, x i * y i) ^ 2 := by
    rw [pow_two, Finset.sum_mul_sum, Fintype.sum_prod_type]
    simp_rw [mul_mul_mul_comm]
  have hleft : (∑ p : Fin d × Fin d, x p.1 * x p.2 * (if p.1 = p.2 then dy else 0)) =
      rowEnergy x * dy := by
    rw [Fintype.sum_prod_type]
    simp [mul_ite, Finset.sum_ite_eq, rowEnergy, pow_two, Finset.sum_mul]
  have hright : (∑ p : Fin d × Fin d, (if p.1 = p.2 then dx else 0) * (y p.1 * y p.2)) =
      dx * rowEnergy y := by
    rw [Fintype.sum_prod_type]
    simp [ite_mul, Finset.sum_ite_eq, rowEnergy, pow_two, Finset.mul_sum]
  have hboth : (∑ p : Fin d × Fin d, (if p.1 = p.2 then dx else 0) *
      (if p.1 = p.2 then dy else 0)) = (d : ℝ) * (dx * dy) := by
    rw [Fintype.sum_prod_type]
    simp [ite_mul, Finset.sum_ite_eq, nsmul_eq_mul]
  rw [hplain, hleft, hright, hboth]
  dsimp [dx, dy]
  field_simp
  ring

noncomputable def offDiagLiftGram {n d : ℕ} (X : Fin n → Fin d → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else ∑ p, liftRow (X i) p * liftRow (X j) p

noncomputable def liftDiagonal {d : ℕ} (x : Fin d → ℝ) : ℝ := ∑ p, liftRow x p ^ 2

private theorem offDiagLiftGram_isHermitian {n d : ℕ} (X : Fin n → Fin d → ℝ) :
    (offDiagLiftGram X).IsHermitian := by
  apply IsHermitian.ext
  intro i j
  simp [offDiagLiftGram, eq_comm, mul_comm]

theorem liftDiagonal_eq {d : ℕ} (hd : 0 < d) (x : Fin d → ℝ) :
    liftDiagonal x = (1 - 1 / (d : ℝ)) * rowEnergy x ^ 2 := by
  have heq := liftRow_dot hd x x
  simp only [← pow_two] at heq
  rw [liftDiagonal, heq]
  change rowEnergy x ^ 2 - rowEnergy x ^ 2 / (d : ℝ) = _
  ring

private theorem squareGram_decompose {n d : ℕ} (hd : 0 < d) (X : Fin n → Fin d → ℝ) :
    squareGram X = offDiagLiftGram X + diagonal (fun i ↦ liftDiagonal (X i)) +
      (1 / (d : ℝ)) • vecMulVec (fun i ↦ rowEnergy (X i)) (fun i ↦ rowEnergy (X i)) := by
  ext i j
  have heq := liftRow_dot hd (X i) (X j)
  rw [squareGram_apply]
  by_cases hij : i = j
  · subst j
    simp [offDiagLiftGram, vecMulVec, ← pow_two, liftDiagonal_eq hd, rowEnergy]
    ring
  · simp [offDiagLiftGram, hij, heq, vecMulVec]
    ring

theorem sum_eigenvalues_eq {n d : ℕ} (X : Fin n → Fin d → ℝ) :
    ∑ i, eigenvalues X i = ∑ i, rowEnergy (X i) ^ 2 := by
  have htrace := (squareGram_isHermitian X).trace_eq_sum_eigenvalues
  change (squareGram X).trace = ∑ i, eigenvalues X i at htrace
  rw [← htrace, Matrix.trace]
  simp only [Matrix.diag_apply, squareGram_apply, ← pow_two, rowEnergy]

theorem eigenvalues_lower_of_lift {n d : ℕ} (hd : 0 < d) (X : Fin n → Fin d → ℝ)
    {r : ℝ} (hr : 0 ≤ r)
    (htrace : (offDiagLiftGram X ^ 4).trace ≤ r ^ 4)
    (hdiag : ∀ i, 1 - r ≤ liftDiagonal (X i)) :
    ∀ i, 1 - 2 * r ≤ eigenvalues X i := by
  change ∀ i, 1 - 2 * r ≤ (squareGram_isHermitian X).eigenvalues i
  apply (posSemidef_sub_scalar_iff (squareGram_isHermitian X) _).mp
  have hoff := fourth_trace_lower (offDiagLiftGram_isHermitian X) hr htrace
  have hdpos : (diagonal (fun i ↦ liftDiagonal (X i)) -
      (1 - r) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
    rw [Matrix.smul_one_eq_diagonal, diagonal_sub, posSemidef_diagonal_iff]
    intro i
    exact sub_nonneg.mpr (hdiag i)
  let energy : Fin n → ℝ := fun i ↦ rowEnergy (X i)
  have he : (vecMulVec energy energy).PosSemidef := by
    simpa using posSemidef_vecMulVec_self_star energy
  have hpos := (hoff.add hdpos).add (he.smul (show 0 ≤ 1 / (d : ℝ) by positivity))
  convert hpos using 1
  rw [squareGram_decompose hd]
  module

theorem limits_of_lift_onesided_events {n d : ℕ → ℕ}
    (hdim : ∀ k, 0 < n k ∧ 0 < d k) (μ : ∀ k, Measure (Fin (d k) → ℝ))
    (htrace : ∀ r : ℝ, 0 < r →
      Tendsto (fun k => (Measure.pi fun _ : Fin (n k) => μ k)
        {X | r ^ 4 < (offDiagLiftGram X ^ 4).trace}) atTop (𝓝 0))
    (hrows : ∀ r : ℝ, 0 < r →
      Tendsto (fun k => (Measure.pi fun _ : Fin (n k) => μ k)
        {X | ∃ i, rowEnergy (X i) ^ 2 < 1 - r}) atTop (𝓝 0))
    (havg : ∀ r : ℝ, 0 < r →
      Tendsto (fun k => (Measure.pi fun _ : Fin (n k) => μ k)
        {X | 1 + r < (∑ i, rowEnergy (X i) ^ 2) / (n k : ℝ)}) atTop (𝓝 0))
    (hd : Tendsto d atTop atTop) :
    (∀ f : ℝ →ᵇ ℝ, ConvergesInProbability (n := n) μ
      (fun k X => (∑ i, f (eigenvalues X i)) / (n k : ℝ)) (f 1)) ∧
    ConvergesInProbability (n := n) μ (fun _ X => sInf (Set.range (eigenvalues X))) 1 := by
  apply limits_of_spectral_good_events (fun k ↦ (hdim k).1) μ
  intro r hr
  have hquarter : 0 < r / 4 := by positivity
  have hhalf : 0 < r / 2 := by positivity
  have hdim' : ∀ᶠ k in atTop, 1 / (d k : ℝ) < r / 4 := by
    have ht : Tendsto (fun k ↦ (1 : ℝ) / (d k : ℝ)) atTop (𝓝 0) := by
      simpa [one_div, Function.comp_def] using (tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hd))
    exact (tendsto_order.mp ht).2 _ hquarter
  have hunion := ((htrace (r / 2) hhalf).add (hrows (r / 4) hquarter)).add (havg r hr)
  simp only [zero_add] at hunion
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hunion
    (.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hdim'] with k hk
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    (add_le_add (measure_union_le _ _) le_rfl))
  intro X hX
  change ((r / 2) ^ 4 < (offDiagLiftGram X ^ 4).trace ∨ (∃ i, rowEnergy (X i) ^ 2 < 1 - r / 4)) ∨
    1 + r < (∑ i, rowEnergy (X i) ^ 2) / (n k : ℝ)
  by_contra hbad
  push Not at hbad
  have hden : (1 : ℝ) ≤ d k := by exact_mod_cast (hdim k).2
  have hfactor : 0 ≤ 1 - 1 / (d k : ℝ) := sub_nonneg.mpr
    ((div_le_one (by positivity : (0 : ℝ) < d k)).mpr hden)
  have hdiag (i : Fin (n k)) : 1 - r / 2 ≤ liftDiagonal (X i) := by
    rw [liftDiagonal_eq (hdim k).2]
    have hsample := hbad.1.2 i
    have hmul := mul_le_mul_of_nonneg_left hsample hfactor
    nlinarith [mul_nonneg (le_of_lt hquarter) (show 0 ≤ (1 : ℝ) / d k by positivity)]
  have hlow := eigenvalues_lower_of_lift (hdim k).2 X hhalf.le hbad.1.1 hdiag
  change (∃ i, eigenvalues X i < 1 - r) ∨ _ at hX
  rcases hX with ⟨i, hi⟩ | hmean
  · linarith [hlow i]
  · rw [sum_eigenvalues_eq] at hmean
    exact (not_lt_of_ge hbad.2) hmean

theorem limits_of_lift_events {n d : ℕ → ℕ}
    (hdim : ∀ k, 0 < n k ∧ 0 < d k) (μ : ∀ k, Measure (Fin (d k) → ℝ))
    (htrace : ∀ r : ℝ, 0 < r →
      Tendsto (fun k => (Measure.pi fun _ : Fin (n k) => μ k)
        {X | r ^ 4 < (offDiagLiftGram X ^ 4).trace}) atTop (𝓝 0))
    (hrows : ∀ r : ℝ, 0 < r →
      Tendsto (fun k => (Measure.pi fun _ : Fin (n k) => μ k)
        {X | ∃ i, r < |rowEnergy (X i) ^ 2 - 1|}) atTop (𝓝 0))
    (hd : Tendsto d atTop atTop) :
    (∀ f : ℝ →ᵇ ℝ, ConvergesInProbability (n := n) μ
      (fun k X => (∑ i, f (eigenvalues X i)) / (n k : ℝ)) (f 1)) ∧
    ConvergesInProbability (n := n) μ (fun _ X => sInf (Set.range (eigenvalues X))) 1 := by
  apply limits_of_lift_onesided_events hdim μ htrace ?_ ?_ hd
  · intro r hr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hrows r hr) (fun _ ↦ bot_le) ?_
    intro k
    apply measure_mono
    rintro X ⟨i, hi⟩
    exact ⟨i, (show r < -(rowEnergy (X i) ^ 2 - 1) by linarith).trans_le (neg_le_abs _)⟩
  · intro r hr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hrows r hr) (fun _ ↦ bot_le) ?_
    intro k
    apply measure_mono
    intro X hX
    by_contra hbad
    change ¬ ∃ i, r < |rowEnergy (X i) ^ 2 - 1| at hbad
    push Not at hbad
    have hcard : (0 : ℝ) < n k := by exact_mod_cast (hdim k).1
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i (_ : i ∈ Finset.univ) ↦
      show rowEnergy (X i) ^ 2 ≤ 1 + r by linarith [(abs_le.mp (hbad i)).2])
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hs : (∑ i, rowEnergy (X i) ^ 2) / (n k : ℝ) ≤ 1 + r :=
      (div_le_iff₀ hcard).mpr (by simpa only [mul_comm] using hsum)
    exact (not_lt_of_ge hs) hX

theorem rowEnergy_integral {d : ℕ} {μ : Measure (Fin d → ℝ)} (hd : 0 < d)
    (hμ : OMA.S_mo_388606.RowLaw μ) :
    Integrable rowEnergy μ ∧ (∫ x, rowEnergy x ∂μ) = 1 := by
  have hs (i : Fin d) : Integrable (fun x : Fin d → ℝ ↦ x i ^ 2) μ := by
    simpa [pow_two] using (hμ.2.2.2 i i).1
  have hsd : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  refine ⟨integrable_finsetSum _ (fun i _ ↦ hs i), ?_⟩
  unfold rowEnergy
  rw [integral_finsetSum _ (fun i _ ↦ hs i)]
  simp [pow_two, fun i : Fin d ↦ (hμ.2.2.2 i i).2, nsmul_eq_mul, hsd]

theorem liftRow_centered {d : ℕ} {μ : Measure (Fin d → ℝ)} (hd : 0 < d)
    (hμ : OMA.S_mo_388606.RowLaw μ) (p : Fin d × Fin d) :
    Integrable (fun x ↦ liftRow x p) μ ∧ (∫ x, liftRow x p ∂μ) = 0 := by
  have he := rowEnergy_integral hd hμ
  by_cases hp : p.1 = p.2
  · have hi := (hμ.2.2.2 p.2 p.2).1
    have hj := he.1.div_const (d : ℝ)
    simp only [liftRow, hp, if_true]
    refine ⟨hi.sub hj, ?_⟩
    rw [integral_sub hi hj, integral_div, he.2, (hμ.2.2.2 p.2 p.2).2, if_pos rfl, sub_self]
  · simpa [liftRow, hp] using hμ.2.2.2 p.1 p.2

private theorem measure_gt_le_ofReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {stat : Ω → ℝ} {a E : ℝ}
    (ha : 0 < a) (hstat : Integrable stat P) (hnon : ∀ x, 0 ≤ stat x)
    (hE : (∫ x, stat x ∂P) ≤ E) : P {x | a < stat x} ≤ ENNReal.ofReal (E / a) := by
  have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hnon) hstat a
  have hreal := (le_div_iff₀ ha).mpr (by simpa [mul_comm] using h.trans hE)
  calc
    P {x | a < stat x} ≤ P {x | a ≤ stat x} := by
      apply measure_mono
      intro x hx
      exact show a ≤ stat x from le_of_lt (show a < stat x from hx)
    _ = ENNReal.ofReal (P.real {x | a ≤ stat x}) :=
      (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal

theorem lift_tail_of_trace_moment {n d : ℕ → ℕ}
    (μ : ∀ k, Measure (Fin (d k) → ℝ)) [∀ k, IsProbabilityMeasure (μ k)]
    (hInt : ∀ k, Integrable (fun X : Fin (n k) → Fin (d k) → ℝ ↦ (offDiagLiftGram X ^ 4).trace)
      (Measure.pi fun _ : Fin (n k) ↦ μ k))
    {bound : ℕ → ℝ} (hBound : ∀ k, (∫ X : Fin (n k) → Fin (d k) → ℝ,
      (offDiagLiftGram X ^ 4).trace ∂(Measure.pi fun _ : Fin (n k) ↦ μ k)) ≤ bound k)
    (hlim : Tendsto bound atTop (𝓝 0)) :
    ∀ r : ℝ, 0 < r → Tendsto (fun k => (Measure.pi fun _ : Fin (n k) => μ k)
        {X | r ^ 4 < (offDiagLiftGram X ^ 4).trace}) atTop (𝓝 0) := by
  intro r hr
  have hdiv : Tendsto (fun k ↦ bound k / r ^ 4) atTop (𝓝 0) := by
    simpa using hlim.div_const (r ^ 4)
  have hlim' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hdiv
  simp only [ENNReal.ofReal_zero, Function.comp_def] at hlim'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim'
    (fun _ ↦ bot_le) (fun k ↦ measure_gt_le_ofReal (pow_pos hr _) (hInt k) ?_ (hBound k))
  intro X
  rw [trace_pow_eq_sum (offDiagLiftGram_isHermitian X)]
  positivity

private theorem rows_tail_of_moment {n d : ℕ → ℕ}
    (μ : ∀ k, Measure (Fin (d k) → ℝ)) [∀ k, IsProbabilityMeasure (μ k)]
    (stat : ∀ k, (Fin (d k) → ℝ) → ℝ) (hMeas : ∀ k, Measurable (stat k))
    {p : ℕ} (hp : 0 < p)
    (hInt : ∀ k, Integrable (fun x ↦ |stat k x - 1| ^ p) (μ k))
    {bound : ℕ → ℝ}
    (hBound : ∀ k, (n k : ℝ) * (∫ x, |stat k x - 1| ^ p ∂μ k) ≤ bound k)
    (hlim : Tendsto bound atTop (𝓝 0)) :
    ∀ r : ℝ, 0 < r → Tendsto (fun k => (Measure.pi fun _ : Fin (n k) => μ k)
        {X | ∃ i, r < |stat k (X i) - 1|}) atTop (𝓝 0) := by
  intro r hr
  have hdiv : Tendsto (fun k ↦ bound k / r ^ p) atTop (𝓝 0) := by
    simpa using hlim.div_const (r ^ p)
  have hlim' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hdiv
  simp only [ENNReal.ofReal_zero, Function.comp_def] at hlim'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim'
    (fun _ ↦ bot_le) (fun k ↦ ?_)
  let P := Measure.pi fun _ : Fin (n k) ↦ μ k
  let bad : Set (Fin (d k) → ℝ) := {x | r < |stat k x - 1|}
  have hbad : MeasurableSet bad := by
    unfold bad
    exact measurableSet_lt measurable_const ((hMeas k).sub measurable_const).abs
  have hcover : {X : Fin (n k) → Fin (d k) → ℝ | ∃ i, r < |stat k (X i) - 1|} =
      ⋃ i : Fin (n k), (fun X : Fin (n k) → Fin (d k) → ℝ ↦ X i) ⁻¹' bad := by
    ext X
    simp [bad]
  have hm : (μ k) bad ≤ ENNReal.ofReal ((∫ x, |stat k x - 1| ^ p ∂μ k) / r ^ p) := by
    apply (measure_mono (μ := μ k) (s := bad) (t := {x | r ^ p < |stat k x - 1| ^ p}) ?_).trans
      (measure_gt_le_ofReal (pow_pos hr _) (hInt k) (fun _ ↦ by positivity) le_rfl)
    exact fun x hx ↦ pow_lt_pow_left₀ hx hr.le hp.ne'
  have hmult : (n k : ℝ≥0∞) * (μ k) bad ≤ ENNReal.ofReal (bound k / r ^ p) := by
    refine (mul_le_mul_right hm (n k : ℝ≥0∞)).trans ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← mul_div_assoc]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hBound k) (by positivity))
  change P _ ≤ _
  rw [hcover]
  refine (measure_iUnion_le _).trans ?_
  rw [tsum_fintype]
  have hpre (i : Fin (n k)) : P ((fun X : Fin (n k) → Fin (d k) → ℝ ↦ X i) ⁻¹' bad) = (μ k) bad :=
    (measurePreserving_eval (fun _ : Fin (n k) ↦ μ k) i).measure_preimage hbad.nullMeasurableSet
  simpa only [hpre, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hmult

def cycleTerm {ι : Type*} (A : Matrix ι ι ℝ) (a b c e : ι) : ℝ :=
  A a b * (A b c * (A c e * A e a))

theorem trace_four_eq_cycle_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    (A ^ 4).trace = ∑ a, ∑ b, ∑ c, ∑ e, cycleTerm A a b c e := by
  rw [show A ^ 4 = A * (A * (A * A)) by noncomm_ring]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum, cycleTerm]

private theorem integrable_integral_four_sums {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) (f : ι → ι → ι → ι → Ω → ℝ)
    (hInt : ∀ a b c e, Integrable (f a b c e) P) :
    Integrable (fun x ↦ ∑ a, ∑ b, ∑ c, ∑ e, f a b c e x) P ∧
      (∫ x, ∑ a, ∑ b, ∑ c, ∑ e, f a b c e x ∂P) =
        ∑ a, ∑ b, ∑ c, ∑ e, ∫ x, f a b c e x ∂P := by
  have hc (a b c : ι) : Integrable (fun x ↦ ∑ e, f a b c e x) P :=
    integrable_finsetSum _ (fun e _ ↦ hInt a b c e)
  have hb (a b : ι) : Integrable (fun x ↦ ∑ c, ∑ e, f a b c e x) P :=
    integrable_finsetSum _ (fun c _ ↦ hc a b c)
  have ha (a : ι) : Integrable (fun x ↦ ∑ b, ∑ c, ∑ e, f a b c e x) P :=
    integrable_finsetSum _ (fun b _ ↦ hb a b)
  refine ⟨integrable_finsetSum _ (fun a _ ↦ ha a), ?_⟩
  simp_rw [integral_finsetSum _ (fun a _ ↦ ha a), integral_finsetSum _ (fun b _ ↦ hb _ b),
    integral_finsetSum _ (fun c _ ↦ hc _ _ c), integral_finsetSum _ (fun e _ ↦ hInt _ _ _ e)]

theorem trace_four_integral_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (P : Measure Ω) (A : Ω → Matrix ι ι ℝ) (hdiag : ∀ x i, A x i i = 0)
    (hInt : ∀ a b c e, Integrable (fun x ↦ cycleTerm (A x) a b c e) P)
    {bound₂ bound₃ bound₄ : ℝ} (h₂ : 0 ≤ bound₂) (h₃ : 0 ≤ bound₃) (h₄ : 0 ≤ bound₄)
    (two : ∀ a b, a ≠ b → (∫ x, cycleTerm (A x) a b a b ∂P) ≤ bound₂)
    (three₁ : ∀ a b e, a ≠ b → b ≠ e → e ≠ a →
      (∫ x, cycleTerm (A x) a b a e ∂P) ≤ bound₃)
    (three₂ : ∀ a b c, a ≠ b → b ≠ c → c ≠ a →
      (∫ x, cycleTerm (A x) a b c b ∂P) ≤ bound₃)
    (four : ∀ a b c e, a ≠ b → b ≠ c → c ≠ e → e ≠ a → a ≠ c → b ≠ e →
      (∫ x, cycleTerm (A x) a b c e ∂P) ≤ bound₄) :
    Integrable (fun x ↦ (A x ^ 4).trace) P ∧
      (∫ x, (A x ^ 4).trace ∂P) ≤ (Fintype.card ι : ℝ) ^ 4 * bound₄ +
        2 * (Fintype.card ι : ℝ) ^ 3 * bound₃ + (Fintype.card ι : ℝ) ^ 2 * bound₂ := by
  simp only [trace_four_eq_cycle_sum]
  obtain ⟨hi, hsum⟩ := integrable_integral_four_sums P (fun a b c e x ↦ cycleTerm (A x) a b c e) hInt
  refine ⟨hi, ?_⟩
  rw [hsum]
  let weight (a b c e : ι) := bound₄ + (if a = c then bound₃ else 0) +
    (if b = e then bound₃ else 0) + (if a = c then if b = e then bound₂ else 0 else 0)
  have hweight (a b c e : ι) : 0 ≤ weight a b c e := by
    dsimp [weight]
    split_ifs <;> positivity
  have hle (a b c e : ι) : (∫ x, cycleTerm (A x) a b c e ∂P) ≤ weight a b c e := by
    by_cases hadj : a = b ∨ b = c ∨ c = e ∨ e = a
    · have hz : (fun x ↦ cycleTerm (A x) a b c e) = fun _ ↦ 0 := by
        funext x
        rcases hadj with hab | hbc | hce | hea <;> simp [cycleTerm, *]
      rw [hz, integral_zero]
      exact hweight a b c e
    push Not at hadj
    obtain ⟨hab, hbc, hce, hea⟩ := hadj
    by_cases hac : a = c <;> by_cases hbe : b = e
    · subst c; subst e
      exact (two a b hab).trans (by simp [weight]; linarith)
    · subst c
      exact (three₁ a b e hab hbe hea).trans (by simp [weight, hbe]; linarith)
    · subst e
      exact (three₂ a b c hab hbc (Ne.symm hac)).trans (by simp [weight, hac]; linarith)
    · exact (four a b c e hab hbc hce hea hac hbe).trans (by simp [weight, hac, hbe])
  refine (Finset.sum_le_sum (fun a _ ↦ Finset.sum_le_sum (fun b _ ↦
    Finset.sum_le_sum (fun c _ ↦ Finset.sum_le_sum (fun e _ ↦ hle a b c e))))).trans ?_
  simp [weight, Finset.sum_add_distrib, Finset.sum_ite_eq, nsmul_eq_mul]
  ring_nf
  rfl

-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/MeasureTheory/DyadicAvoidance/SelectedCoordinateLaw.lean#L13
private theorem measurePreserving_injective_coordinates
    {I K B : Type*} [Fintype I] [Fintype K] [MeasurableSpace B]
    (ν : Measure B) [IsProbabilityMeasure ν]
    (addr : I → K) (hinj : Function.Injective addr) :
    MeasurePreserving (fun ω : K → B => fun i => ω (addr i))
      (Measure.pi (fun _ : K => ν)) (Measure.pi (fun _ : I => ν)) := by
  have hind : ProbabilityTheory.iIndepFun (fun k (ω : K → B) => ω k)
      (Measure.pi (fun _ : K => ν)) :=
    ProbabilityTheory.iIndepFun_pi (fun _ => measurable_id.aemeasurable)
  refine ⟨measurable_pi_iff.mpr (fun i => measurable_pi_apply (addr i)), ?_⟩
  have h := (hind.precomp hinj).map_fun_eq_pi_map
    (fun i => (measurable_pi_apply (addr i)).aemeasurable)
  rw [h]
  congr 1
  funext i
  exact (measurePreserving_eval (fun _ : K => ν) (addr i)).map_eq

noncomputable def gramKernel {Ω J : Type*} [Fintype J] (Y : Ω → J → ℝ) (x y : Ω) : ℝ :=
  ∑ p, Y x p * Y y p

noncomputable def secondMomentMatrix {Ω J : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Y : Ω → J → ℝ) : Matrix J J ℝ :=
  Matrix.of fun p q ↦ ∫ x, Y x p * Y x q ∂μ

private theorem secondMomentMatrix_comm {Ω J : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Y : Ω → J → ℝ) (p q : J) : secondMomentMatrix μ Y p q = secondMomentMatrix μ Y q p := by
  simp only [secondMomentMatrix, Matrix.of_apply, mul_comm]

private theorem gramKernel_cycle_expand {Ω J : Type*} [Fintype J] (Y : Ω → J → ℝ) (a b c e : Ω) :
    gramKernel Y a b * (gramKernel Y b c * (gramKernel Y c e * gramKernel Y e a)) =
      ∑ p, ∑ q, ∑ r, ∑ s, (Y a p * Y a s) * ((Y b p * Y b q) * ((Y c q * Y c r) * (Y e r * Y e s))) := by
  simp only [gramKernel]
  rw [Finset.sum_mul]
  congr 1
  funext p
  rw [Finset.sum_mul, Finset.mul_sum]
  congr 1
  funext q
  rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
  congr 1
  funext r
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  congr 1
  funext s
  ring

theorem integral_four_cycle_iid {Ω J : Type*} [MeasurableSpace Ω] [Fintype J] [DecidableEq J]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → J → ℝ)
    (hPair : ∀ p q, Integrable (fun x ↦ Y x p * Y x q) μ) :
    Integrable (fun X : Fin 4 → Ω ↦
      gramKernel Y (X 0) (X 1) * (gramKernel Y (X 1) (X 2) *
        (gramKernel Y (X 2) (X 3) * gramKernel Y (X 3) (X 0)))) (Measure.pi fun _ : Fin 4 ↦ μ) ∧
    (∫ X : Fin 4 → Ω, gramKernel Y (X 0) (X 1) * (gramKernel Y (X 1) (X 2) *
        (gramKernel Y (X 2) (X 3) * gramKernel Y (X 3) (X 0))) ∂(Measure.pi fun _ : Fin 4 ↦ μ)) =
      (secondMomentMatrix μ Y ^ 4).trace := by
  let g (p q r s : J) : Fin 4 → Ω → ℝ :=
    ![fun x ↦ Y x p * Y x s, fun x ↦ Y x p * Y x q, fun x ↦ Y x q * Y x r, fun x ↦ Y x r * Y x s]
  have hi (p q r s : J) (i : Fin 4) : Integrable (g p q r s i) μ := by
    fin_cases i <;> exact hPair _ _
  have hInt (p q r s : J) : Integrable (fun X : Fin 4 → Ω ↦ ∏ i, g p q r s i (X i))
      (Measure.pi fun _ : Fin 4 ↦ μ) := Integrable.fintype_prod (hi p q r s)
  simp_rw [gramKernel_cycle_expand]
  have hfactor (p q r s : J) (X : Fin 4 → Ω) :
      (Y (X 0) p * Y (X 0) s) * ((Y (X 1) p * Y (X 1) q) *
        ((Y (X 2) q * Y (X 2) r) * (Y (X 3) r * Y (X 3) s))) = ∏ i, g p q r s i (X i) := by
    simp [Fin.prod_univ_four, g, mul_assoc]
  simp_rw [hfactor]
  obtain ⟨hI, heq⟩ := integrable_integral_four_sums (Measure.pi fun _ : Fin 4 ↦ μ)
    (fun p q r s X ↦ ∏ i, g p q r s i (X i)) hInt
  refine ⟨hI, ?_⟩
  rw [heq, trace_four_eq_cycle_sum]
  simp_rw [integral_fintype_prod_eq_prod]
  simp only [Fin.prod_univ_four, g, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, cycleTerm]
  congr 1
  funext p
  congr 1
  funext q
  congr 1
  funext r
  congr 1
  funext s
  change ((secondMomentMatrix μ Y p s * secondMomentMatrix μ Y p q) *
    secondMomentMatrix μ Y q r) * secondMomentMatrix μ Y r s = _
  rw [secondMomentMatrix_comm μ Y p s]
  ring

noncomputable def featureQuad {J : Type*} [Fintype J] (C : Matrix J J ℝ) (v : J → ℝ) : ℝ :=
  ∑ p, ∑ q, (v p * v q) * C p q

private theorem featureQuad_sq_expand {J : Type*} [Fintype J] (C : Matrix J J ℝ) (v : J → ℝ) :
    featureQuad C v ^ 2 = ∑ p, ∑ q, ∑ r, ∑ s, ((v p * v s) * (v q * v r)) * (C p q * C r s) := by
  rw [featureQuad, pow_two, Finset.sum_mul_sum]
  simp only [Finset.sum_mul_sum]
  congr 1
  funext p
  rw [Finset.sum_comm]
  congr 1
  funext q
  congr 1
  funext r
  congr 1
  funext s
  ring

theorem integral_three_cycle_iid {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → J → ℝ)
    (hPair : ∀ p q, Integrable (fun x ↦ Y x p * Y x q) μ)
    (hFour : ∀ p q r s, Integrable (fun x ↦ (Y x p * Y x q) * (Y x r * Y x s)) μ) :
    Integrable (fun X : Fin 3 → Ω ↦
      gramKernel Y (X 0) (X 1) * (gramKernel Y (X 1) (X 0) *
        (gramKernel Y (X 0) (X 2) * gramKernel Y (X 2) (X 0)))) (Measure.pi fun _ : Fin 3 ↦ μ) ∧
    (∫ X : Fin 3 → Ω, gramKernel Y (X 0) (X 1) * (gramKernel Y (X 1) (X 0) *
        (gramKernel Y (X 0) (X 2) * gramKernel Y (X 2) (X 0))) ∂(Measure.pi fun _ : Fin 3 ↦ μ)) =
      ∫ x, featureQuad (secondMomentMatrix μ Y) (Y x) ^ 2 ∂μ := by
  let C := secondMomentMatrix μ Y
  let g (p q r s : J) : Fin 3 → Ω → ℝ :=
    ![fun x ↦ (Y x p * Y x s) * (Y x q * Y x r), fun x ↦ Y x p * Y x q, fun x ↦ Y x r * Y x s]
  have hi (p q r s : J) (i : Fin 3) : Integrable (g p q r s i) μ := by
    fin_cases i
    · exact hFour _ _ _ _
    · exact hPair _ _
    · exact hPair _ _
  have hInt (p q r s : J) : Integrable (fun X : Fin 3 → Ω ↦ ∏ i, g p q r s i (X i))
      (Measure.pi fun _ : Fin 3 ↦ μ) := Integrable.fintype_prod (hi p q r s)
  simp_rw [gramKernel_cycle_expand]
  have hfactor (p q r s : J) (X : Fin 3 → Ω) :
      (Y (X 0) p * Y (X 0) s) * ((Y (X 1) p * Y (X 1) q) *
        ((Y (X 0) q * Y (X 0) r) * (Y (X 2) r * Y (X 2) s))) = ∏ i, g p q r s i (X i) := by
    rw [Fin.prod_univ_three]
    change _ = ((Y (X 0) p * Y (X 0) s) * (Y (X 0) q * Y (X 0) r)) *
      (Y (X 1) p * Y (X 1) q) * (Y (X 2) r * Y (X 2) s)
    ring
  simp_rw [hfactor]
  obtain ⟨hI, heq⟩ := integrable_integral_four_sums (Measure.pi fun _ : Fin 3 ↦ μ)
    (fun p q r s X ↦ ∏ i, g p q r s i (X i)) hInt
  refine ⟨hI, ?_⟩
  rw [heq]
  simp_rw [integral_fintype_prod_eq_prod, featureQuad_sq_expand]
  rw [(integrable_integral_four_sums μ
    (fun p q r s x ↦ ((Y x p * Y x s) * (Y x q * Y x r)) * (C p q * C r s))
    (fun p q r s ↦ (hFour p s q r).mul_const _)).2]
  simp_rw [Fin.prod_univ_three, integral_mul_const]
  congr 1
  funext p
  congr 1
  funext q
  congr 1
  funext r
  congr 1
  funext s
  change (∫ x, (Y x p * Y x s) * (Y x q * Y x r) ∂μ) * C p q * C r s =
    (∫ x, (Y x p * Y x s) * (Y x q * Y x r) ∂μ) * (C p q * C r s)
  ring

private theorem iid_projection_integral {Ω I K : Type*} [MeasurableSpace Ω] [Fintype I] [Fintype K]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (addr : I → K) (hinj : Function.Injective addr)
    {f : (I → Ω) → ℝ} (hf : Integrable f (Measure.pi fun _ : I ↦ μ)) :
    Integrable (fun X : K → Ω ↦ f (fun i ↦ X (addr i))) (Measure.pi fun _ : K ↦ μ) ∧
    (∫ X : K → Ω, f (fun i ↦ X (addr i)) ∂(Measure.pi fun _ : K ↦ μ)) =
      ∫ x, f x ∂(Measure.pi fun _ : I ↦ μ) := by
  have h := measurePreserving_injective_coordinates μ addr hinj
  refine ⟨(h.integrable_comp hf.aestronglyMeasurable).mpr hf, ?_⟩
  have hm := hf.aestronglyMeasurable
  rw [← h.map_eq] at hm
  rw [← integral_map h.aemeasurable hm, h.map_eq]

private theorem gramKernel_comm {Ω J : Type*} [Fintype J] (Y : Ω → J → ℝ) (x y : Ω) :
    gramKernel Y x y = gramKernel Y y x := by
  simp only [gramKernel, mul_comm]

noncomputable def iidOffDiagGram {Ω I J : Type*} [DecidableEq I] [Fintype J]
    (Y : Ω → J → ℝ) (X : I → Ω) : Matrix I I ℝ :=
  Matrix.of fun a b ↦ if a = b then 0 else gramKernel Y (X a) (X b)

set_option maxHeartbeats 800000 in
theorem iid_trace_four_le {Ω I J : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → J → ℝ)
    (hPair : ∀ p q, Integrable (fun x ↦ Y x p * Y x q) μ)
    (hFour : ∀ p q r s, Integrable (fun x ↦ (Y x p * Y x q) * (Y x r * Y x s)) μ)
    (hTwo : Integrable (fun X : Fin 2 → Ω ↦ gramKernel Y (X 0) (X 1) ^ 4)
      (Measure.pi fun _ : Fin 2 ↦ μ)) {bound₂ bound₃ bound₄ : ℝ}
    (h₂ : 0 ≤ bound₂) (h₃ : 0 ≤ bound₃) (h₄ : 0 ≤ bound₄)
    (two : (∫ X : Fin 2 → Ω, gramKernel Y (X 0) (X 1) ^ 4 ∂(Measure.pi fun _ : Fin 2 ↦ μ)) ≤ bound₂)
    (three : (∫ x, featureQuad (secondMomentMatrix μ Y) (Y x) ^ 2 ∂μ) ≤ bound₃)
    (four : (secondMomentMatrix μ Y ^ 4).trace ≤ bound₄) :
    Integrable (fun X : I → Ω ↦ (iidOffDiagGram Y X ^ 4).trace) (Measure.pi fun _ : I ↦ μ) ∧
      (∫ X : I → Ω, (iidOffDiagGram Y X ^ 4).trace ∂(Measure.pi fun _ : I ↦ μ)) ≤
        (Fintype.card I : ℝ) ^ 4 * bound₄ + 2 * (Fintype.card I : ℝ) ^ 3 * bound₃ +
          (Fintype.card I : ℝ) ^ 2 * bound₂ := by
  let P := Measure.pi fun _ : I ↦ μ
  let term (a b c e : I) := fun X : I → Ω ↦ cycleTerm (iidOffDiagGram Y X) a b c e
  have p₂ (a b : I) (hab : a ≠ b) : Integrable (term a b a b) P ∧
      (∫ X, term a b a b X ∂P) ≤ bound₂ := by
    let addr : Fin 2 → I := ![a, b]
    have hinj : Function.Injective addr := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | rfl | exact (hab hij).elim | exact (hab hij.symm).elim
    have h := iid_projection_integral μ addr hinj hTwo
    have heq : term a b a b = fun X ↦ gramKernel Y (X a) (X b) ^ 4 := by
      funext X
      simp only [term, cycleTerm, iidOffDiagGram, Matrix.of_apply, if_neg hab, if_neg hab.symm]
      rw [gramKernel_comm Y (X b) (X a)]
      ring
    rw [heq]
    exact ⟨h.1, h.2.le.trans two⟩
  have p₃ (a b e : I) (hab : a ≠ b) (hbe : b ≠ e) (hea : e ≠ a) : Integrable (term a b a e) P ∧
      (∫ X, term a b a e X ∂P) ≤ bound₃ := by
    let addr : Fin 3 → I := ![a, b, e]
    have hinj : Function.Injective addr := by
      intro i j hij
      fin_cases i <;> fin_cases j
      all_goals first
        | rfl
        | exact (hab hij).elim
        | exact (hab hij.symm).elim
        | exact (hbe hij).elim
        | exact (hbe hij.symm).elim
        | exact (hea hij).elim
        | exact (hea hij.symm).elim
    obtain ⟨hI, heq⟩ := integral_three_cycle_iid μ Y hPair hFour
    have h := iid_projection_integral μ addr hinj hI
    have hterm : term a b a e = fun X ↦ gramKernel Y (X (addr 0)) (X (addr 1)) *
        (gramKernel Y (X (addr 1)) (X (addr 0)) *
          (gramKernel Y (X (addr 0)) (X (addr 2)) * gramKernel Y (X (addr 2)) (X (addr 0)))) := by
      funext X
      simp only [term, cycleTerm, iidOffDiagGram, Matrix.of_apply,
        if_neg hab, if_neg hab.symm, if_neg hea, if_neg hea.symm]
      rfl
    rw [hterm]
    exact ⟨h.1, (h.2.trans heq).le.trans three⟩
  have p₃' (a b c : I) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) : Integrable (term a b c b) P ∧
      (∫ X, term a b c b X ∂P) ≤ bound₃ := by
    have heq : term a b c b = term b c b a := by
      funext X
      dsimp [term, cycleTerm]
      ring
    rw [heq]
    exact p₃ b c a hbc hca hab
  have p₄ (a b c e : I) (hab : a ≠ b) (hbc : b ≠ c) (hce : c ≠ e) (hea : e ≠ a)
      (hac : a ≠ c) (hbe : b ≠ e) : Integrable (term a b c e) P ∧
      (∫ X, term a b c e X ∂P) ≤ bound₄ := by
    let addr : Fin 4 → I := ![a, b, c, e]
    have hinj : Function.Injective addr := by
      intro i j hij
      fin_cases i <;> fin_cases j
      all_goals first
        | rfl
        | exact (hab hij).elim
        | exact (hab hij.symm).elim
        | exact (hbc hij).elim
        | exact (hbc hij.symm).elim
        | exact (hce hij).elim
        | exact (hce hij.symm).elim
        | exact (hea hij).elim
        | exact (hea hij.symm).elim
        | exact (hac hij).elim
        | exact (hac hij.symm).elim
        | exact (hbe hij).elim
        | exact (hbe hij.symm).elim
    obtain ⟨hI, heq⟩ := integral_four_cycle_iid μ Y hPair
    have h := iid_projection_integral μ addr hinj hI
    have hterm : term a b c e = fun X ↦ gramKernel Y (X (addr 0)) (X (addr 1)) *
        (gramKernel Y (X (addr 1)) (X (addr 2)) *
          (gramKernel Y (X (addr 2)) (X (addr 3)) * gramKernel Y (X (addr 3)) (X (addr 0)))) := by
      funext X
      simp only [term, cycleTerm, iidOffDiagGram, Matrix.of_apply,
        if_neg hab, if_neg hbc, if_neg hce, if_neg hea]
      rfl
    rw [hterm]
    exact ⟨h.1, (h.2.trans heq).le.trans four⟩
  refine trace_four_integral_le P (iidOffDiagGram Y) (fun _ i ↦ by simp [iidOffDiagGram]) ?_
    h₂ h₃ h₄ (fun a b hab ↦ (p₂ a b hab).2) (fun a b e hab hbe hea ↦ (p₃ a b e hab hbe hea).2)
    (fun a b c hab hbc hca ↦ (p₃' a b c hab hbc hca).2) (fun a b c e hab hbc hce hea hac hbe ↦
      (p₄ a b c e hab hbc hce hea hac hbe).2)
  intro a b c e
  by_cases hadj : a = b ∨ b = c ∨ c = e ∨ e = a
  · have hz : term a b c e = fun _ ↦ 0 := by
      funext X
      rcases hadj with hab | hbc | hce | hea <;> simp [term, cycleTerm, iidOffDiagGram, *]
    change Integrable (term a b c e) P
    simp [hz]
  push Not at hadj
  obtain ⟨hab, hbc, hce, hea⟩ := hadj
  by_cases hac : a = c <;> by_cases hbe : b = e
  · subst c; subst e
    exact (p₂ a b hab).1
  · subst c
    exact (p₃ a b e hab hbe hea).1
  · subst e
    exact (p₃' a b c hab hbc (Ne.symm hac)).1
  · exact (p₄ a b c e hab hbc hce hea hac hbe).1

private theorem featureQuad_eq_integral {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (μ : Measure Ω) (Y : Ω → J → ℝ)
    (hPair : ∀ p q, Integrable (fun x ↦ Y x p * Y x q) μ) (v : J → ℝ) :
    featureQuad (secondMomentMatrix μ Y) v = ∫ x, (∑ p, v p * Y x p) ^ 2 ∂μ := by
  have hi (p : J) : Integrable (fun x ↦ ∑ q, (v p * v q) * (Y x p * Y x q)) μ :=
    integrable_finsetSum _ (fun q _ ↦ (hPair p q).const_mul _)
  have heq (x : Ω) : (∑ p, v p * Y x p) ^ 2 = ∑ p, ∑ q, (v p * v q) * (Y x p * Y x q) := by
    rw [pow_two, Finset.sum_mul_sum]
    simp only [mul_mul_mul_comm]
  simp_rw [heq, integral_finsetSum _ (fun p _ ↦ hi p),
    integral_finsetSum _ (fun q _ ↦ (hPair _ q).const_mul _), integral_const_mul]
  rfl

private theorem featureQuad_eq_mulVec {J : Type*} [Fintype J]
    (C : Matrix J J ℝ) (v : J → ℝ) : featureQuad C v = v ⬝ᵥ (C *ᵥ v) := by
  simp only [featureQuad, dotProduct, mulVec, Finset.mul_sum]
  congr 1
  funext p
  congr 1
  funext q
  ring

private theorem secondMomentMatrix_posSemidef {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (μ : Measure Ω) (Y : Ω → J → ℝ)
    (hPair : ∀ p q, Integrable (fun x ↦ Y x p * Y x q) μ) :
    (secondMomentMatrix μ Y).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · apply IsHermitian.ext
    exact fun p q ↦ secondMomentMatrix_comm μ Y q p
  · intro v
    simp only [star_trivial]
    rw [← featureQuad_eq_mulVec, featureQuad_eq_integral μ Y hPair]
    exact integral_nonneg fun _ ↦ sq_nonneg _

private theorem scalar_sub_posSemidef_iff {J : Type*} [Fintype J] [DecidableEq J]
    {C : Matrix J J ℝ} (hC : C.IsHermitian) (β : ℝ) :
    (β • (1 : Matrix J J ℝ) - C).PosSemidef ↔ ∀ i, hC.eigenvalues i ≤ β := by
  let U := Unitary.conjStarAlgAut ℝ (Matrix J J ℝ) hC.eigenvectorUnitary
  have hdiag : U (diagonal hC.eigenvalues) = C := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using hC.spectral_theorem.symm
  have hshift : U (diagonal fun i ↦ β - hC.eigenvalues i) = β • (1 : Matrix J J ℝ) - C := by
    rw [← diagonal_sub (fun _ ↦ β) hC.eigenvalues, ← Matrix.smul_one_eq_diagonal β,
      map_sub, map_smul, map_one, hdiag]
  rw [← hshift]
  change (((hC.eigenvectorUnitary : Matrix J J ℝ) * diagonal _ *
    star (hC.eigenvectorUnitary : Matrix J J ℝ)).PosSemidef ↔ _)
  rw [Unitary.isUnit_coe.posSemidef_star_right_conjugate_iff, posSemidef_diagonal_iff]
  exact forall_congr' fun _ ↦ sub_nonneg

theorem secondMoment_trace_four_le {Ω J : Type*} [MeasurableSpace Ω] [Fintype J] [DecidableEq J]
    (μ : Measure Ω) (Y : Ω → J → ℝ)
    (hPair : ∀ p q, Integrable (fun x ↦ Y x p * Y x q) μ) {β : ℝ}
    (hQuad : ∀ v, featureQuad (secondMomentMatrix μ Y) v ≤ β * ∑ p, v p ^ 2) :
    (secondMomentMatrix μ Y ^ 4).trace ≤ β ^ 3 * (secondMomentMatrix μ Y).trace := by
  let C := secondMomentMatrix μ Y
  have hC : C.PosSemidef := secondMomentMatrix_posSemidef μ Y hPair
  have hle : (β • (1 : Matrix J J ℝ) - C).PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · exact (isHermitian_one.smul (by simp : star β = β)).sub hC.1
    · intro v
      simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, ← featureQuad_eq_mulVec]
      exact sub_nonneg.mpr (by simpa only [dotProduct, ← pow_two] using hQuad v)
  have hupper := (scalar_sub_posSemidef_iff hC.1 β).mp hle
  change (C ^ 4).trace ≤ _
  rw [trace_pow_eq_sum hC.1, show (secondMomentMatrix μ Y).trace = C.trace by rfl,
    hC.1.trace_eq_sum_eigenvalues, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hC.eigenvalues_nonneg i) (hupper i) 3)
    (hC.eigenvalues_nonneg i)

theorem secondMoment_trace_four_le_mul_trace_sq {Ω J : Type*} [MeasurableSpace Ω]
    [Fintype J] [DecidableEq J] (μ : Measure Ω) (Y : Ω → J → ℝ)
    (hPair : ∀ p q, Integrable (fun x ↦ Y x p * Y x q) μ) {β : ℝ}
    (hQuad : ∀ v, featureQuad (secondMomentMatrix μ Y) v ≤ β * ∑ p, v p ^ 2) :
    (secondMomentMatrix μ Y ^ 4).trace ≤ β ^ 2 * (secondMomentMatrix μ Y ^ 2).trace := by
  let C := secondMomentMatrix μ Y
  have hC : C.PosSemidef := secondMomentMatrix_posSemidef μ Y hPair
  have hle : (β • (1 : Matrix J J ℝ) - C).PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · exact (isHermitian_one.smul (by simp : star β = β)).sub hC.1
    · intro v
      simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, ← featureQuad_eq_mulVec]
      exact sub_nonneg.mpr (by simpa only [dotProduct, ← pow_two] using hQuad v)
  have hupper := (scalar_sub_posSemidef_iff hC.1 β).mp hle
  change (C ^ 4).trace ≤ β ^ 2 * (C ^ 2).trace
  rw [trace_pow_eq_sum hC.1, trace_pow_eq_sum hC.1, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h := pow_le_pow_left₀ (hC.eigenvalues_nonneg i) (hupper i) 2
  rw [show (4 : ℕ) = 2 + 2 by decide, pow_add]
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

private theorem sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} (hSq : Integrable (fun x ↦ f x ^ 2) P)
    (hf : AEStronglyMeasurable f P) : (∫ x, f x ∂P) ^ 2 ≤ ∫ x, f x ^ 2 ∂P := by
  have h := ProbabilityTheory.variance_nonneg f P
  rw [ProbabilityTheory.variance_eq_sub ((memLp_two_iff_integrable_sq hf).mpr hSq)] at h
  exact sub_nonneg.mp h

theorem kernel_fourth_controls_cycle_moments {Ω J : Type*} [MeasurableSpace Ω]
    [Fintype J] [DecidableEq J] (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → J → ℝ)
    (hPair : ∀ p q, Integrable (fun x ↦ Y x p * Y x q) μ)
    (hTwo : Integrable (fun X : Fin 2 → Ω ↦ gramKernel Y (X 0) (X 1) ^ 4)
      (Measure.pi fun _ : Fin 2 ↦ μ)) :
    let moment := ∫ X : Fin 2 → Ω, gramKernel Y (X 0) (X 1) ^ 4 ∂(Measure.pi fun _ : Fin 2 ↦ μ)
    (∫ x, featureQuad (secondMomentMatrix μ Y) (Y x) ^ 2 ∂μ) ≤ moment ∧
      ((secondMomentMatrix μ Y ^ 2).trace) ^ 2 ≤ moment := by
  let G (xy : Ω × Ω) : ℝ := gramKernel Y xy.1 xy.2 ^ 2
  let C := secondMomentMatrix μ Y
  have hG (xy : Ω × Ω) : G xy = ∑ p, ∑ q, (Y xy.1 p * Y xy.1 q) * (Y xy.2 p * Y xy.2 q) := by
    simp only [G, gramKernel, pow_two, Finset.sum_mul_sum, mul_mul_mul_comm]
  have hI : Integrable G (μ.prod μ) := by
    simp_rw [show G = _ from funext hG]
    exact integrable_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦
      (hPair p q).mul_prod (hPair p q)
  have hInner (x : Ω) : Integrable (fun y ↦ G (x, y)) μ := by
    simp_rw [hG]
    exact integrable_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦
      (hPair p q).const_mul _
  have hSlice (x : Ω) : (∫ y, G (x, y) ∂μ) = featureQuad C (Y x) :=
    (featureQuad_eq_integral μ Y hPair (Y x)).symm
  have hInt : (∫ xy, G xy ∂μ.prod μ) = (C ^ 2).trace := by
    rw [integral_prod G hI]
    simp_rw [hSlice, featureQuad, integral_finsetSum _ (fun p _ ↦
      integrable_finsetSum _ fun q _ ↦ (hPair p q).mul_const (C p q)),
      integral_finsetSum _ (fun q _ ↦ (hPair _ q).mul_const (C _ q)), integral_mul_const]
    simp only [pow_two, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    change C p q * C p q = C p q * C q p
    rw [show C q p = C p q from secondMomentMatrix_comm μ Y q p]
  let e : (Fin 2 → Ω) ≃ᵐ Ω × Ω := MeasurableEquiv.finTwoArrow
  have hmp : MeasurePreserving e (Measure.pi fun _ : Fin 2 ↦ μ) (μ.prod μ) :=
    measurePreserving_finTwoArrow μ
  have hComp (X : Fin 2 → Ω) : G (e X) ^ 2 = gramKernel Y (X 0) (X 1) ^ 4 := by
    change (gramKernel Y (X 0) (X 1) ^ 2) ^ 2 = _
    ring
  have hFourth : Integrable (fun xy ↦ G xy ^ 2) (μ.prod μ) := by
    apply (hmp.integrable_comp_emb e.measurableEmbedding).mp
    simpa only [Function.comp_def, hComp] using hTwo
  have hEq := hmp.integral_comp' (fun xy ↦ G xy ^ 2)
  simp only [hComp] at hEq
  dsimp only
  rw [hEq]
  refine ⟨?_, ?_⟩
  · rw [integral_prod _ hFourth]
    have hJ : ∀ᵐ x ∂μ, (∫ y, G (x, y) ∂μ) ^ 2 ≤ ∫ y, G (x, y) ^ 2 ∂μ := by
      filter_upwards [hFourth.prod_right_ae] with x hx
      exact sq_integral_le_integral_sq hx (hInner x).aestronglyMeasurable
    have hSq : Integrable (fun x ↦ (∫ y, G (x, y) ∂μ) ^ 2) μ := by
      apply hFourth.integral_prod_left.mono' (hI.integral_prod_left.aestronglyMeasurable.pow 2)
      filter_upwards [hJ] with x hx
      change ‖(∫ y, G (x, y) ∂μ) ^ 2‖ ≤ _
      rwa [Real.norm_of_nonneg (sq_nonneg _)]
    calc
      _ = ∫ x, (∫ y, G (x, y) ∂μ) ^ 2 ∂μ := integral_congr_ae (ae_of_all _ fun x ↦
        congrArg (· ^ 2) (hSlice x).symm)
      _ ≤ _ := integral_mono_ae hSq hFourth.integral_prod_left hJ
  · rw [← hInt]
    exact sq_integral_le_integral_sq hFourth hI.aestronglyMeasurable

private theorem rowEnergy_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ rowEnergy x := by
  unfold rowEnergy
  positivity

private theorem rowEnergy_continuous {d : ℕ} : Continuous (rowEnergy (d := d)) := by
  unfold rowEnergy
  fun_prop

private theorem rows_tail_of_energy_moment {n d : ℕ → ℕ}
    (μ : ∀ k, Measure (Fin (d k) → ℝ)) [∀ k, IsProbabilityMeasure (μ k)]
    (hInt : ∀ k, Integrable (fun x ↦ |rowEnergy x - 1| ^ 4) (μ k)) {bound : ℕ → ℝ}
    (hBound : ∀ k, (n k : ℝ) * (∫ x, |rowEnergy x - 1| ^ 4 ∂μ k) ≤ bound k)
    (hlim : Tendsto bound atTop (𝓝 0)) :
    ∀ r : ℝ, 0 < r → Tendsto (fun k => (Measure.pi fun _ : Fin (n k) => μ k)
        {X | ∃ i, r < |rowEnergy (X i) ^ 2 - 1|}) atTop (𝓝 0) := by
  intro r hr
  let t := min 1 (r / 3)
  have ht : 0 < t := lt_min (by norm_num) (by positivity)
  have hle : t ≤ 1 := min_le_left _ _
  have htr : t ≤ r / 3 := min_le_right _ _
  have h := rows_tail_of_moment μ (fun _ ↦ rowEnergy) (fun _ ↦ rowEnergy_continuous.measurable)
    (by decide : 0 < 4) hInt hBound hlim t ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ bot_le) (fun k ↦ ?_)
  apply measure_mono
  rintro X ⟨i, hi⟩
  refine ⟨i, ?_⟩
  by_contra! hsmall
  have hu : rowEnergy (X i) + 1 ≤ 3 := by linarith [(abs_le.mp hsmall).2]
  have hnon := rowEnergy_nonneg (X i)
  have hi' : r < |(rowEnergy (X i) - 1) * (rowEnergy (X i) + 1)| := by
    convert hi using 2
    ring
  rw [abs_mul, abs_of_nonneg (show 0 ≤ rowEnergy (X i) + 1 by linarith)] at hi'
  have hb := mul_le_mul hsmall hu (by positivity : 0 ≤ rowEnergy (X i) + 1) ht.le
  linarith

private theorem liftDiagonal_le {d : ℕ} (hd : 0 < d) (x : Fin d → ℝ) :
    liftDiagonal x ≤ rowEnergy x ^ 2 := by
  rw [liftDiagonal_eq hd]
  have h : 0 ≤ (1 / (d : ℝ)) * rowEnergy x ^ 2 := by positivity
  linarith

private theorem liftRow_abs_le {d : ℕ} (hd : 0 < d) (x : Fin d → ℝ) (p : Fin d × Fin d) :
    |liftRow x p| ≤ rowEnergy x := by
  apply (sq_le_sq₀ (abs_nonneg _) (rowEnergy_nonneg x)).mp
  rw [sq_abs]
  exact (Finset.single_le_sum (fun q _ ↦ sq_nonneg (liftRow x q)) (Finset.mem_univ p)).trans
    (liftDiagonal_le hd x)

private theorem liftRow_continuous {d : ℕ} (p : Fin d × Fin d) :
    Continuous (fun x : Fin d → ℝ ↦ liftRow x p) := by
  unfold liftRow rowEnergy
  split_ifs <;> fun_prop

private theorem liftRow_pair_integrable {d : ℕ} (hd : 0 < d) (μ : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ] (hNorm : Integrable (fun x ↦ rowEnergy x ^ 4) μ) (p q : Fin d × Fin d) :
    Integrable (fun x ↦ liftRow x p * liftRow x q) μ := by
  have hP : Continuous (fun x : Fin d → ℝ ↦ liftRow x p * liftRow x q) :=
    (liftRow_continuous p).mul (liftRow_continuous q)
  apply ((integrable_const (1 : ℝ)).add hNorm).mono' hP.aestronglyMeasurable
  refine ae_of_all _ fun x ↦ ?_
  simp only [Real.norm_eq_abs, abs_mul, Pi.add_apply]
  have h := mul_le_mul (liftRow_abs_le hd x p) (liftRow_abs_le hd x q) (abs_nonneg _)
    (rowEnergy_nonneg x)
  nlinarith [sq_nonneg (rowEnergy x ^ 2 - 1)]

private theorem liftRow_four_integrable {d : ℕ} (hd : 0 < d) (μ : Measure (Fin d → ℝ))
    (hNorm : Integrable (fun x ↦ rowEnergy x ^ 4) μ) (p q r s : Fin d × Fin d) :
    Integrable (fun x ↦ (liftRow x p * liftRow x q) * (liftRow x r * liftRow x s)) μ := by
  have hP := ((liftRow_continuous p).mul (liftRow_continuous q)).mul
    ((liftRow_continuous r).mul (liftRow_continuous s))
  apply hNorm.mono' hP.aestronglyMeasurable
  refine ae_of_all _ fun x ↦ ?_
  change |(liftRow x p * liftRow x q) * (liftRow x r * liftRow x s)| ≤ rowEnergy x ^ 4
  simp only [abs_mul]
  have hnon := rowEnergy_nonneg x
  have hpair (a b : Fin d × Fin d) : |liftRow x a| * |liftRow x b| ≤ rowEnergy x * rowEnergy x :=
    mul_le_mul (liftRow_abs_le hd x a) (liftRow_abs_le hd x b) (abs_nonneg _) hnon
  calc
    _ ≤ (rowEnergy x * rowEnergy x) * (rowEnergy x * rowEnergy x) :=
      mul_le_mul (hpair p q) (hpair r s) (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg hnon hnon)
    _ = _ := by ring

private theorem trace_lift_moment_le {d : ℕ} (hd : 0 < d) (μ : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ] (hNorm : Integrable (fun x ↦ rowEnergy x ^ 4) μ)
    {L : ℝ} (hL : (∫ x, rowEnergy x ^ 4 ∂μ) ≤ L) :
    (secondMomentMatrix μ (liftRow (d := d))).trace ≤ 1 + L := by
  have hPair := liftRow_pair_integrable hd μ hNorm
  change (∑ p : Fin d × Fin d, ∫ x, liftRow x p * liftRow x p ∂μ) ≤ _
  rw [← integral_finsetSum _ (fun p _ ↦ hPair p p)]
  have hi : Integrable (fun x ↦ ∑ p, liftRow x p * liftRow x p) μ :=
    integrable_finsetSum _ (fun p _ ↦ hPair p p)
  have hi' := (integrable_const (1 : ℝ)).add hNorm
  have hb (x : Fin d → ℝ) : (∑ p, liftRow x p * liftRow x p) ≤ 1 + rowEnergy x ^ 4 := by
    simp only [← pow_two]
    have h := liftDiagonal_le hd x
    dsimp [liftDiagonal] at h
    nlinarith [sq_nonneg (rowEnergy x ^ 2 - 1)]
  calc
    _ ≤ ∫ x, 1 + rowEnergy x ^ 4 ∂μ := integral_mono hi hi' hb
    _ ≤ _ := by
      rw [integral_add (integrable_const _) hNorm, integral_const]
      simpa using add_le_add_left hL 1

private theorem fourth_lift_moment_le {d : ℕ} (hd : 0 < d) (μ : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ] (hNorm : Integrable (fun x ↦ rowEnergy x ^ 4) μ)
    {L β : ℝ} (hL : (∫ x, rowEnergy x ^ 4 ∂μ) ≤ L) (hβ : 0 ≤ β)
    (hQuad : ∀ v, featureQuad (secondMomentMatrix μ (liftRow (d := d))) v ≤ β * ∑ p, v p ^ 2) :
    (∫ x, featureQuad (secondMomentMatrix μ (liftRow (d := d))) (liftRow x) ^ 2 ∂μ) ≤ β ^ 2 * L := by
  let C := secondMomentMatrix μ (liftRow (d := d))
  have hI : Integrable (fun x ↦ featureQuad C (liftRow x) ^ 2) μ := by
    simp_rw [featureQuad_sq_expand]
    exact (integrable_integral_four_sums μ
      (fun p q r s x ↦ ((liftRow x p * liftRow x s) * (liftRow x q * liftRow x r)) * (C p q * C r s))
      (fun p q r s ↦ (liftRow_four_integrable hd μ hNorm p s q r).mul_const _)).1
  have hb : ∀ x, featureQuad C (liftRow x) ^ 2 ≤ β ^ 2 * rowEnergy x ^ 4 := by
    intro x
    have hnon : 0 ≤ featureQuad C (liftRow x) := by
      rw [featureQuad_eq_integral μ _ (liftRow_pair_integrable hd μ hNorm)]
      exact integral_nonneg (fun _ ↦ sq_nonneg _)
    have h := (hQuad (liftRow x)).trans (mul_le_mul_of_nonneg_left (liftDiagonal_le hd x) hβ)
    simpa only [mul_pow, ← pow_mul, show 2 * 2 = 4 by decide] using pow_le_pow_left₀ hnon h 2
  calc
    _ ≤ ∫ x, β ^ 2 * rowEnergy x ^ 4 ∂μ := integral_mono hI (hNorm.const_mul _) hb
    _ ≤ β ^ 2 * L := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hL (sq_nonneg _)

private theorem mixed_rate_tendsto {n d : ℕ → ℕ} {γ : ℝ} (hd : Tendsto d atTop atTop)
    (hRatio : Tendsto (fun k ↦ (n k : ℝ) / (d k : ℝ)) atTop (𝓝 γ))
    (C : ℝ) (p s : ℕ) (hs : s ≠ 0) :
    Tendsto (fun k ↦ (n k : ℝ) ^ p * (C / (d k : ℝ) ^ (p + s))) atTop (𝓝 0) := by
  have hinv : Tendsto (fun k ↦ (1 : ℝ) / (d k : ℝ)) atTop (𝓝 0) := by
    simpa [one_div, Function.comp_def] using (tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hd))
  have h := ((hRatio.pow p).mul (hinv.pow s)).const_mul C
  have heq (k : ℕ) : C * (((n k : ℝ) / (d k : ℝ)) ^ p * ((1 : ℝ) / (d k : ℝ)) ^ s) =
      (n k : ℝ) ^ p * (C / (d k : ℝ) ^ (p + s)) := by
    simp only [div_pow, one_pow, div_mul_div_comm, mul_one, ← pow_add]
    ring
  simpa only [zero_pow hs, mul_zero, heq] using h

theorem lift_events_of_moment_rates {n d : ℕ → ℕ} {γ : ℝ}
    (hdim : ∀ k, 0 < n k ∧ 0 < d k) (hd : Tendsto d atTop atTop)
    (hRatio : Tendsto (fun k ↦ (n k : ℝ) / (d k : ℝ)) atTop (𝓝 γ))
    (μ : ∀ k, Measure (Fin (d k) → ℝ)) [∀ k, IsProbabilityMeasure (μ k)]
    {L Q B : ℝ} (hL : 0 ≤ L) (hQ : 0 ≤ Q) (hB : 0 ≤ B)
    (hNorm : ∀ k, Integrable (fun x ↦ rowEnergy x ^ 4) (μ k) ∧
      (∫ x, rowEnergy x ^ 4 ∂μ k) ≤ L)
    (hCov : ∀ k (v : (Fin (d k) × Fin (d k)) → ℝ),
      (∫ x, (∑ p, v p * liftRow x p) ^ 2 ∂μ k) ≤ (Q / (d k : ℝ) ^ 2) * ∑ p, v p ^ 2)
    (hTwo : ∀ k, Integrable (fun X : Fin 2 → Fin (d k) → ℝ ↦
      gramKernel liftRow (X 0) (X 1) ^ 4) (Measure.pi fun _ : Fin 2 ↦ μ k) ∧
      (∫ X : Fin 2 → Fin (d k) → ℝ, gramKernel liftRow (X 0) (X 1) ^ 4
        ∂(Measure.pi fun _ : Fin 2 ↦ μ k)) ≤ B / (d k : ℝ) ^ 4) :
    ∀ r : ℝ, 0 < r → Tendsto (fun k => (Measure.pi fun _ : Fin (n k) => μ k)
      {X | r ^ 4 < (offDiagLiftGram X ^ 4).trace}) atTop (𝓝 0) := by
  · let bound (k : ℕ) := (n k : ℝ) ^ 4 * (Q ^ 3 * (1 + L) / (d k : ℝ) ^ 6) +
        2 * ((n k : ℝ) ^ 3 * (Q ^ 2 * L / (d k : ℝ) ^ 4)) +
        (n k : ℝ) ^ 2 * (B / (d k : ℝ) ^ 4)
    have hbound : Tendsto bound atTop (𝓝 0) := by
      have hfour := mixed_rate_tendsto hd hRatio (Q ^ 3 * (1 + L)) 4 2 (by decide)
      have hthree := (mixed_rate_tendsto hd hRatio (Q ^ 2 * L) 3 1 (by decide)).const_mul (2 : ℝ)
      have htwo := mixed_rate_tendsto hd hRatio B 2 2 (by decide)
      simpa only [bound, Nat.reduceAdd, mul_zero, add_zero] using (hfour.add hthree).add htwo
    have hEst (k : ℕ) : Integrable (fun X : Fin (n k) → Fin (d k) → ℝ ↦ (offDiagLiftGram X ^ 4).trace)
        (Measure.pi fun _ : Fin (n k) ↦ μ k) ∧
        (∫ X : Fin (n k) → Fin (d k) → ℝ, (offDiagLiftGram X ^ 4).trace
          ∂(Measure.pi fun _ : Fin (n k) ↦ μ k)) ≤ bound k := by
      let β : ℝ := Q / (d k : ℝ) ^ 2
      have hβ : 0 ≤ β := div_nonneg hQ (by positivity)
      have hPair := liftRow_pair_integrable (hdim k).2 (μ k) (hNorm k).1
      have hFour := liftRow_four_integrable (hdim k).2 (μ k) (hNorm k).1
      have hQuad v : featureQuad (secondMomentMatrix (μ k) liftRow) v ≤ β * ∑ p, v p ^ 2 := by
        rw [featureQuad_eq_integral (μ k) _ hPair]
        exact hCov k v
      have htrace := (secondMoment_trace_four_le (μ k) liftRow hPair hQuad).trans
        (mul_le_mul_of_nonneg_left (trace_lift_moment_le (hdim k).2 (μ k) (hNorm k).1 (hNorm k).2)
          (pow_nonneg hβ 3))
      have hthree := fourth_lift_moment_le (hdim k).2 (μ k) (hNorm k).1 (hNorm k).2 hβ hQuad
      have heft := @iid_trace_four_le _ (Fin (n k)) _ _ _ _ _ _ (μ k) _ liftRow hPair hFour
        (hTwo k).1 _ _ _ (by positivity) (mul_nonneg (sq_nonneg β) hL)
        (mul_nonneg (pow_nonneg hβ 3) (by linarith)) (hTwo k).2 hthree htrace
      have hreal (X : Fin (n k) → Fin (d k) → ℝ) : iidOffDiagGram liftRow X = offDiagLiftGram X := rfl
      simp only [hreal, Fintype.card_fin] at heft
      convert heft using 1
      dsimp [bound, β]
      simp only [div_pow, ← pow_mul, show (2 : ℕ) * 3 = 6 by decide, show (2 : ℕ) * 2 = 4 by decide,
        div_mul_eq_mul_div]
      ring_nf
    exact lift_tail_of_trace_moment μ (fun k ↦ (hEst k).1) (fun k ↦ (hEst k).2) hbound

theorem lift_events_of_covariance_rate {n d : ℕ → ℕ} {γ : ℝ}
    (hdim : ∀ k, 0 < n k ∧ 0 < d k) (hd : Tendsto d atTop atTop)
    (hRatio : Tendsto (fun k ↦ (n k : ℝ) / (d k : ℝ)) atTop (𝓝 γ))
    (μ : ∀ k, Measure (Fin (d k) → ℝ)) [∀ k, IsProbabilityMeasure (μ k)]
    {β : ℕ → ℝ} (hβ : Tendsto (fun k ↦ (d k : ℝ) * β k) atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hNorm : ∀ k, Integrable (fun x ↦ rowEnergy x ^ 4) (μ k))
    (hCov : ∀ k (v : (Fin (d k) × Fin (d k)) → ℝ),
      (∫ x, (∑ p, v p * liftRow x p) ^ 2 ∂μ k) ≤ β k * ∑ p, v p ^ 2)
    (hTwo : ∀ k, Integrable (fun X : Fin 2 → Fin (d k) → ℝ ↦
      gramKernel liftRow (X 0) (X 1) ^ 4) (Measure.pi fun _ : Fin 2 ↦ μ k) ∧
      (∫ X : Fin 2 → Fin (d k) → ℝ, gramKernel liftRow (X 0) (X 1) ^ 4
        ∂(Measure.pi fun _ : Fin 2 ↦ μ k)) ≤ B / (d k : ℝ) ^ 4) :
    ∀ r : ℝ, 0 < r → Tendsto (fun k => (Measure.pi fun _ : Fin (n k) => μ k)
      {X | r ^ 4 < (offDiagLiftGram X ^ 4).trace}) atTop (𝓝 0) := by
  let bound (k : ℕ) := (n k : ℝ) ^ 4 * (β k ^ 2 * (Real.sqrt B / (d k : ℝ) ^ 2)) +
    2 * ((n k : ℝ) ^ 3 * (B / (d k : ℝ) ^ 4)) + (n k : ℝ) ^ 2 * (B / (d k : ℝ) ^ 4)
  have hfour : Tendsto (fun k ↦ (n k : ℝ) ^ 4 * (β k ^ 2 * (Real.sqrt B / (d k : ℝ) ^ 2)))
      atTop (𝓝 0) := by
    have h := (((hRatio.pow 4).mul (hβ.pow 2)).mul_const (Real.sqrt B))
    have he (k : ℕ) : ((n k : ℝ) / (d k : ℝ)) ^ 4 * ((d k : ℝ) * β k) ^ 2 * Real.sqrt B =
        (n k : ℝ) ^ 4 * (β k ^ 2 * (Real.sqrt B / (d k : ℝ) ^ 2)) := by
      have hdk : (d k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hdim k).2 : (0 : ℝ) < d k).ne'
      field_simp
    simpa only [he, zero_pow (show (2 : ℕ) ≠ 0 by decide), mul_zero, zero_mul] using h
  have hthree := (mixed_rate_tendsto hd hRatio B 3 1 (by decide)).const_mul (2 : ℝ)
  have htwo := mixed_rate_tendsto hd hRatio B 2 2 (by decide)
  have hbound : Tendsto bound atTop (𝓝 0) := by
    simpa only [bound, Nat.reduceAdd, mul_zero, add_zero] using (hfour.add hthree).add htwo
  have hEst (k : ℕ) : Integrable (fun X : Fin (n k) → Fin (d k) → ℝ ↦ (offDiagLiftGram X ^ 4).trace)
      (Measure.pi fun _ : Fin (n k) ↦ μ k) ∧
      (∫ X : Fin (n k) → Fin (d k) → ℝ, (offDiagLiftGram X ^ 4).trace
        ∂(Measure.pi fun _ : Fin (n k) ↦ μ k)) ≤ bound k := by
    let C := secondMomentMatrix (μ k) liftRow
    have hPair := liftRow_pair_integrable (hdim k).2 (μ k) (hNorm k)
    have hFour := liftRow_four_integrable (hdim k).2 (μ k) (hNorm k)
    have hQuad v : featureQuad C v ≤ β k * ∑ p, v p ^ 2 := by
      rw [featureQuad_eq_integral (μ k) _ hPair]
      exact hCov k v
    obtain ⟨hThree, hSq⟩ := kernel_fourth_controls_cycle_moments (μ k) liftRow hPair (hTwo k).1
    have hSq' : (C ^ 2).trace ≤ Real.sqrt B / (d k : ℝ) ^ 2 := by
      rw [← Real.sqrt_sq (show 0 ≤ (d k : ℝ) ^ 2 by positivity), ← Real.sqrt_div hB, ← pow_mul]
      exact Real.le_sqrt_of_sq_le (hSq.trans (hTwo k).2)
    have hTrace := (secondMoment_trace_four_le_mul_trace_sq (μ k) liftRow hPair hQuad).trans
      (mul_le_mul_of_nonneg_left hSq' (sq_nonneg (β k)))
    have h := @iid_trace_four_le _ (Fin (n k)) _ _ _ _ _ _ (μ k) _ liftRow hPair hFour
      (hTwo k).1 _ _ _ (by positivity) (by positivity) (by positivity)
      (hTwo k).2 (hThree.trans (hTwo k).2) hTrace
    have he (X : Fin (n k) → Fin (d k) → ℝ) : iidOffDiagGram liftRow X = offDiagLiftGram X := rfl
    simpa only [bound, he, Fintype.card_fin, mul_assoc] using h
  exact lift_tail_of_trace_moment μ (fun k ↦ (hEst k).1) (fun k ↦ (hEst k).2) hbound

theorem limits_of_lift_moment_rates {n d : ℕ → ℕ} {γ : ℝ}
    (hdim : ∀ k, 0 < n k ∧ 0 < d k) (hd : Tendsto d atTop atTop)
    (hRatio : Tendsto (fun k ↦ (n k : ℝ) / (d k : ℝ)) atTop (𝓝 γ))
    (μ : ∀ k, Measure (Fin (d k) → ℝ)) [∀ k, IsProbabilityMeasure (μ k)]
    {L Q B D : ℝ} (hL : 0 ≤ L) (hQ : 0 ≤ Q) (hB : 0 ≤ B)
    (hNorm : ∀ k, Integrable (fun x ↦ rowEnergy x ^ 4) (μ k) ∧
      (∫ x, rowEnergy x ^ 4 ∂μ k) ≤ L)
    (hCov : ∀ k (v : (Fin (d k) × Fin (d k)) → ℝ),
      (∫ x, (∑ p, v p * liftRow x p) ^ 2 ∂μ k) ≤ (Q / (d k : ℝ) ^ 2) * ∑ p, v p ^ 2)
    (hTwo : ∀ k, Integrable (fun X : Fin 2 → Fin (d k) → ℝ ↦
      gramKernel liftRow (X 0) (X 1) ^ 4) (Measure.pi fun _ : Fin 2 ↦ μ k) ∧
      (∫ X : Fin 2 → Fin (d k) → ℝ, gramKernel liftRow (X 0) (X 1) ^ 4
        ∂(Measure.pi fun _ : Fin 2 ↦ μ k)) ≤ B / (d k : ℝ) ^ 4)
    (hEnergy : ∀ k, Integrable (fun x ↦ |rowEnergy x - 1| ^ 4) (μ k) ∧
      (∫ x, |rowEnergy x - 1| ^ 4 ∂μ k) ≤ D / (d k : ℝ) ^ 2) :
    (∀ f : ℝ →ᵇ ℝ, ConvergesInProbability (n := n) μ
      (fun k X => (∑ i, f (eigenvalues X i)) / (n k : ℝ)) (f 1)) ∧
    ConvergesInProbability (n := n) μ (fun _ X => sInf (Set.range (eigenvalues X))) 1 := by
  apply limits_of_lift_events hdim μ
    (lift_events_of_moment_rates hdim hd hRatio μ hL hQ hB hNorm hCov hTwo) ?_ hd
  apply rows_tail_of_energy_moment μ (fun k ↦ (hEnergy k).1)
    (bound := fun k ↦ (n k : ℝ) * (D / (d k : ℝ) ^ 2))
  · exact fun k ↦ mul_le_mul_of_nonneg_left (hEnergy k).2 (Nat.cast_nonneg _)
  · simpa only [pow_one] using mixed_rate_tendsto hd hRatio D 1 1 (by decide)

private theorem sum_sq_le_card_mul_sum_sq {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    (∑ i, v i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, v i ^ 2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι ↦ (1 : ℝ)) v

theorem eighth_norm_of_linear_eighth {d : ℕ} (hd : 0 < d) (μ : Measure (Fin d → ℝ))
    {K : ℝ} (hLin : ∀ v : Fin d → ℝ, Integrable (fun x ↦ (∑ i, v i * x i) ^ 8) μ ∧
      (∫ x, (∑ i, v i * x i) ^ 8 ∂μ) ≤ K * rowEnergy v ^ 4 / (d : ℝ) ^ 4) :
    Integrable (fun x ↦ rowEnergy x ^ 4) μ ∧ (∫ x, rowEnergy x ^ 4 ∂μ) ≤ K := by
  classical
  have hc (i : Fin d) : Integrable (fun x : Fin d → ℝ ↦ x i ^ 8) μ ∧
      (∫ x : Fin d → ℝ, x i ^ 8 ∂μ) ≤ K / (d : ℝ) ^ 4 := by
    let v : Fin d → ℝ := fun j ↦ if j = i then 1 else 0
    simpa [v, rowEnergy, ite_mul, apply_ite] using hLin v
  have hi : Integrable (fun x : Fin d → ℝ ↦ (d : ℝ) ^ 3 * ∑ i, x i ^ 8) μ :=
    (integrable_finsetSum _ (fun i _ ↦ (hc i).1)).const_mul _
  have hpt (x : Fin d → ℝ) : rowEnergy x ^ 4 ≤ (d : ℝ) ^ 3 * ∑ i, x i ^ 8 := by
    have h₁ := sum_sq_le_card_mul_sum_sq (fun i : Fin d ↦ x i ^ 2)
    have h₂ := sum_sq_le_card_mul_sum_sq (fun i : Fin d ↦ x i ^ 4)
    simp only [Fintype.card_fin, ← pow_mul] at h₁ h₂
    have h₁' := pow_le_pow_left₀ (sq_nonneg _) h₁ 2
    norm_num [mul_pow, ← pow_mul] at h₁' h₂
    unfold rowEnergy
    calc
      _ ≤ (d : ℝ) ^ 2 * (∑ i, x i ^ 4) ^ 2 := h₁'
      _ ≤ (d : ℝ) ^ 2 * ((d : ℝ) * ∑ i, x i ^ 8) :=
        mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ = _ := by ring
  have hcont : Continuous (fun x : Fin d → ℝ ↦ rowEnergy x ^ 4) := rowEnergy_continuous.pow 4
  have hI := hi.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ by
    simpa only [Real.norm_of_nonneg (pow_nonneg (rowEnergy_nonneg x) 4)] using hpt x)
  refine ⟨hI, (integral_mono hI hi hpt).trans ?_⟩
  rw [integral_const_mul, integral_finsetSum _ (fun i _ ↦ (hc i).1)]
  have hsum : (∑ i : Fin d, ∫ x : Fin d → ℝ, x i ^ 8 ∂μ) ≤ ∑ _i : Fin d, K / (d : ℝ) ^ 4 :=
    Finset.sum_le_sum (fun i _ ↦ (hc i).2)
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  apply le_of_eq
  field_simp

private theorem difference_four_le (a b : ℝ) : (a - b) ^ 4 ≤ 16 * (a ^ 4 + b ^ 4) := by
  have hm : |a - b| ≤ 2 * max |a| |b| := by
    have ha := le_max_left |a| |b|
    have hb := le_max_right |a| |b|
    have hab : |a - b| ≤ |a| + |b| := abs_sub _ _
    linarith
  have hpow := pow_le_pow_left₀ (abs_nonneg _) hm 4
  rw [mul_pow, ← abs_pow, abs_of_nonneg (by positivity)] at hpow
  apply hpow.trans
  norm_num
  rcases le_total |a| |b| with h | h
  · rw [max_eq_right h, ← abs_pow, abs_of_nonneg (by positivity)]
    linarith [show 0 ≤ a ^ 4 by positivity]
  · rw [max_eq_left h, ← abs_pow, abs_of_nonneg (by positivity)]
    linarith [show 0 ≤ b ^ 4 by positivity]

theorem lift_pair_fourth_of_linear_eighth {d : ℕ} (hd : 0 < d) (μ : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ] {K : ℝ}
    (hLin : ∀ v : Fin d → ℝ, Integrable (fun x ↦ (∑ i, v i * x i) ^ 8) μ ∧
      (∫ x, (∑ i, v i * x i) ^ 8 ∂μ) ≤ K * rowEnergy v ^ 4 / (d : ℝ) ^ 4) :
    Integrable (fun X : Fin 2 → Fin d → ℝ ↦ gramKernel liftRow (X 0) (X 1) ^ 4)
      (Measure.pi fun _ : Fin 2 ↦ μ) ∧
    (∫ X : Fin 2 → Fin d → ℝ, gramKernel liftRow (X 0) (X 1) ^ 4
      ∂(Measure.pi fun _ : Fin 2 ↦ μ)) ≤ (32 * K ^ 2) / (d : ℝ) ^ 4 := by
  let point := Fin d → ℝ
  let pureDot (z : point × point) : ℝ := (∑ i, z.1 i * z.2 i) ^ 8
  let normProd (z : point × point) : ℝ := rowEnergy z.1 ^ 4 * rowEnergy z.2 ^ 4
  let lifted (z : point × point) : ℝ := gramKernel liftRow z.1 z.2 ^ 4
  have hK : 0 ≤ K := (integral_nonneg (fun x ↦ pow_nonneg (rowEnergy_nonneg x) 4)).trans
    (eighth_norm_of_linear_eighth hd μ hLin).2
  obtain ⟨hN, hE⟩ := eighth_norm_of_linear_eighth hd μ hLin
  have hNP : Integrable normProd (μ.prod μ) := hN.mul_prod hN
  have hD : Integrable pureDot (μ.prod μ) := by
    have hcont : Continuous pureDot := by unfold pureDot; fun_prop
    apply hNP.mono' hcont.aestronglyMeasurable
    refine ae_of_all _ fun z ↦ ?_
    change |(∑ i, z.1 i * z.2 i) ^ 8| ≤ _
    rw [abs_of_nonneg (by positivity)]
    simpa only [normProd, ← pow_mul, mul_pow, rowEnergy, show (2 : ℕ) * 4 = 8 by decide] using
      pow_le_pow_left₀ (sq_nonneg _) (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ z.1 z.2) 4
  have hDE : (∫ z, pureDot z ∂(μ.prod μ)) ≤ K ^ 2 / (d : ℝ) ^ 4 := by
    rw [integral_prod _ hD]
    have hInt : Integrable (fun x : point ↦ (K / (d : ℝ) ^ 4) * rowEnergy x ^ 4) μ := hN.const_mul _
    calc
      _ ≤ ∫ x : point, (K / (d : ℝ) ^ 4) * rowEnergy x ^ 4 ∂μ := by
        apply integral_mono hD.integral_prod_left hInt
        intro v
        simpa only [pureDot, div_mul_eq_mul_div] using (hLin v).2
      _ ≤ _ := by
        rw [integral_const_mul, div_mul_eq_mul_div, pow_two K]
        apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hE hK) (by positivity)
  have hNPE : (∫ z, normProd z ∂(μ.prod μ)) ≤ K ^ 2 := by
    rw [integral_prod _ hNP]
    simp only [normProd, integral_const_mul, integral_mul_const, ← pow_two]
    exact pow_le_pow_left₀ (integral_nonneg (fun x ↦ pow_nonneg (rowEnergy_nonneg x) 4)) hE 2
  have hdom (z : point × point) : lifted z ≤ 16 * (pureDot z + normProd z / (d : ℝ) ^ 4) := by
    change (∑ p, liftRow z.1 p * liftRow z.2 p) ^ 4 ≤ _
    rw [liftRow_dot hd]
    have h := difference_four_le ((∑ i, z.1 i * z.2 i) ^ 2) (rowEnergy z.1 * rowEnergy z.2 / (d : ℝ))
    rw [show ((∑ i, z.1 i * z.2 i) ^ 2) ^ 4 = (∑ i, z.1 i * z.2 i) ^ 8 by ring,
      div_pow, mul_pow] at h
    exact h
  have hDomI : Integrable (fun z ↦ 16 * (pureDot z + normProd z / (d : ℝ) ^ 4)) (μ.prod μ) :=
    (hD.add (hNP.div_const _)).const_mul _
  have hLI : Integrable lifted (μ.prod μ) := by
    have hcont : Continuous lifted := by
      dsimp only [lifted, gramKernel]
      exact (continuous_finsetSum _ (fun p _ ↦ ((liftRow_continuous p).comp continuous_fst).mul
        ((liftRow_continuous p).comp continuous_snd))).pow 4
    exact hDomI.mono' hcont.aestronglyMeasurable (ae_of_all _ fun z ↦ by
      simpa only [Real.norm_of_nonneg (show 0 ≤ lifted z by unfold lifted; positivity)] using hdom z)
  have hp := measurePreserving_finTwoArrow μ
  refine ⟨(hp.integrable_comp hLI.aestronglyMeasurable).mpr hLI, ?_⟩
  change (∫ X, lifted (MeasurableEquiv.finTwoArrow X) ∂(Measure.pi fun _ : Fin 2 ↦ μ)) ≤ _
  rw [hp.integral_comp']
  apply (integral_mono hLI hDomI hdom).trans
  rw [integral_const_mul, integral_add hD (hNP.div_const _), integral_div]
  have hsum := add_le_add hDE (div_le_div_of_nonneg_right hNPE (by positivity : 0 ≤ (d : ℝ) ^ 4))
  calc
    _ ≤ 16 * (K ^ 2 / (d : ℝ) ^ 4 + K ^ 2 / (d : ℝ) ^ 4) :=
      mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = _ := by ring

theorem limits_of_linear_and_quadratic_moments {n d : ℕ → ℕ} {γ : ℝ}
    (hdim : ∀ k, 0 < n k ∧ 0 < d k) (hd : Tendsto d atTop atTop)
    (hRatio : Tendsto (fun k ↦ (n k : ℝ) / (d k : ℝ)) atTop (𝓝 γ))
    (μ : ∀ k, Measure (Fin (d k) → ℝ)) [∀ k, IsProbabilityMeasure (μ k)]
    {K Q D : ℝ} (hQ : 0 ≤ Q)
    (hLinear : ∀ k (v : Fin (d k) → ℝ), Integrable (fun x ↦ (∑ i, v i * x i) ^ 8) (μ k) ∧
      (∫ x, (∑ i, v i * x i) ^ 8 ∂μ k) ≤ K * rowEnergy v ^ 4 / (d k : ℝ) ^ 4)
    (hCov : ∀ k (v : (Fin (d k) × Fin (d k)) → ℝ),
      (∫ x, (∑ p, v p * liftRow x p) ^ 2 ∂μ k) ≤ (Q / (d k : ℝ) ^ 2) * ∑ p, v p ^ 2)
    (hEnergy : ∀ k, Integrable (fun x ↦ |rowEnergy x - 1| ^ 4) (μ k) ∧
      (∫ x, |rowEnergy x - 1| ^ 4 ∂μ k) ≤ D / (d k : ℝ) ^ 2) :
    (∀ f : ℝ →ᵇ ℝ, ConvergesInProbability (n := n) μ
      (fun k X => (∑ i, f (eigenvalues X i)) / (n k : ℝ)) (f 1)) ∧
    ConvergesInProbability (n := n) μ (fun _ X => sInf (Set.range (eigenvalues X))) 1 := by
  have hNorm k := eighth_norm_of_linear_eighth (hdim k).2 (μ k) (hLinear k)
  have hK : 0 ≤ K := (integral_nonneg (fun x ↦ pow_nonneg (rowEnergy_nonneg x) 4)).trans (hNorm 0).2
  exact limits_of_lift_moment_rates hdim hd hRatio μ hK hQ (by positivity)
    hNorm hCov (fun k ↦ lift_pair_fourth_of_linear_eighth (hdim k).2 (μ k) (hLinear k)) hEnergy

open scoped Pointwise

def CompactLogConcave {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    (μ : Measure E) : Prop :=
  ∀ (S T : Set E), IsCompact S → IsCompact T → ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
    μ S ^ a * μ T ^ b ≤ μ (a • S + b • T)

theorem compactLogConcave_of_rowLaw {d : ℕ} (μ : Measure (Fin d → ℝ))
    (hμ : OMA.S_mo_388606.RowLaw μ) : CompactLogConcave μ := by
  let : IsProbabilityMeasure μ := hμ.1
  intro S T hS hT a b ha hb hab
  have h := ENNReal.ofReal_le_ofReal (hμ.2.1 S T hS hT a b ha hb hab)
  rw [Measure.real, Measure.real, Measure.real, ENNReal.ofReal_mul (Real.rpow_nonneg ENNReal.toReal_nonneg _),
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg ha.le,
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hb.le,
    ENNReal.ofReal_toReal (measure_ne_top μ S), ENNReal.ofReal_toReal (measure_ne_top μ T),
    ENNReal.ofReal_toReal (measure_ne_top μ _)] at h
  exact h

-- Source: https://github.com/LeanPool/lean-pool/blob/HEAD/LeanPool/KLS/FunctionalInequalities/KLS/LogConcave/Borel.lean
theorem compactLogConcave_measure_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {μ : Measure E} [μ.InnerRegular] (hμ : CompactLogConcave μ)
    {S T U : Set E} (hS : MeasurableSet S) (hT : MeasurableSet T)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (hU : a • S + b • T ⊆ U) :
    μ S ^ a * μ T ^ b ≤ μ U := by
  rw [hS.measure_eq_iSup_isCompact, hT.measure_eq_iSup_isCompact]
  simp_rw (config := { congrConsts := false }) [← ENNReal.orderIsoRpow_apply a ha,
    ← ENNReal.orderIsoRpow_apply b hb]
  simp_rw (config := { congrConsts := false }) [(ENNReal.orderIsoRpow _ ha).map_iSup _,
    (ENNReal.orderIsoRpow _ hb).map_iSup _, ENNReal.iSup_mul, ENNReal.mul_iSup]
  refine iSup₂_le fun K hK ↦ iSup_le fun hcK ↦ iSup₂_le fun L hL ↦ iSup_le fun hcL ↦ ?_
  refine (hμ K L hcK hcL a b ha hb hab).trans (measure_mono ?_)
  exact (Set.add_subset_add (Set.smul_set_mono hK) (Set.smul_set_mono hL)).trans hU

theorem CompactLogConcave.map_affine {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] {μ : Measure E} [μ.InnerRegular]
    (hμ : CompactLogConcave μ) (f : E →L[ℝ] F) (z : F) :
    CompactLogConcave (μ.map (fun x ↦ f x + z)) := by
  have hf : Measurable (fun x ↦ f x + z) := (f.continuous.add continuous_const).measurable
  intro S T hS hT a b ha hb hab
  have hM : IsCompact (a • S + b • T) := (hS.smul a).add (hT.smul b)
  rw [Measure.map_apply hf hS.measurableSet, Measure.map_apply hf hT.measurableSet,
    Measure.map_apply hf hM.measurableSet]
  apply compactLogConcave_measure_le hμ (hf hS.measurableSet) (hf hT.measurableSet) ha hb hab
  rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
  change f (a • x + b • y) + z ∈ a • S + b • T
  rw [show f (a • x + b • y) + z = a • (f x + z) + b • (f y + z) by
    simp only [map_add, map_smul, smul_add]
    rw [add_add_add_comm, ← add_smul, hab, one_smul]]
  exact Set.add_mem_add (Set.smul_mem_smul_set hx) (Set.smul_mem_smul_set hy)

theorem CompactLogConcave.map {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] {μ : Measure E} [μ.InnerRegular]
    (hμ : CompactLogConcave μ) (f : E →L[ℝ] F) : CompactLogConcave (μ.map f) := by
  simpa only [add_zero] using hμ.map_affine f 0

-- Source: https://github.com/LeanPool/lean-pool/blob/HEAD/LeanPool/KLS/FunctionalInequalities/KLS/LogConcave/Transport.lean#L297
theorem CompactLogConcave.cond {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasure μ]
    (hμ : CompactLogConcave μ) {B : Set E} (hB : Convex ℝ B) (hBc : IsClosed B) (hBpos : μ B ≠ 0) :
    CompactLogConcave (ProbabilityTheory.cond μ B) := by
  intro S T hS hT a b ha hb hab
  have hM := (hS.smul a).add (hT.smul b)
  simp only [ProbabilityTheory.cond, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply hS.measurableSet, Measure.restrict_apply hT.measurableSet,
    Measure.restrict_apply hM.measurableSet]
  have hSubset : a • (S ∩ B) + b • (T ∩ B) ⊆ (a • S + b • T) ∩ B := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨Set.add_mem_add (Set.smul_mem_smul_set hx.1) (Set.smul_mem_smul_set hy.1),
      hB hx.2 hy.2 ha.le hb.le hab⟩
  have hPow : (μ B)⁻¹ ^ a * (μ B)⁻¹ ^ b = (μ B)⁻¹ := by
    rw [← ENNReal.rpow_add _ _ (by simp [measure_ne_top μ B]) (by simp [hBpos]), hab, ENNReal.rpow_one]
  rw [ENNReal.mul_rpow_of_nonneg _ _ ha.le, ENNReal.mul_rpow_of_nonneg _ _ hb.le,
    mul_mul_mul_comm, hPow]
  gcongr
  exact (hμ _ _ (hS.inter_right hBc) (hT.inter_right hBc) a b ha hb hab).trans (measure_mono hSubset)

theorem tendsto_closedBall_mass {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] :
    Tendsto (fun R : ℕ ↦ μ (Metric.closedBall 0 (R : ℝ))) atTop (𝓝 1) := by
  have hmono : Monotone (fun R : ℕ ↦ Metric.closedBall (0 : E) (R : ℝ)) := fun _ _ h ↦
    Metric.closedBall_subset_closedBall (Nat.cast_le.mpr h)
  simpa [Metric.iUnion_closedBall_nat, Function.comp_def] using tendsto_measure_iUnion_atTop (μ := μ) hmono

-- Source: https://github.com/LeanPool/lean-pool/blob/HEAD/LeanPool/KLS/FunctionalInequalities/Probability/Conditioning.lean#L218
theorem tendsto_integral_cond_closedBall_of_dominated
    {E G : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (μ : Measure E) [IsProbabilityMeasure μ]
    {F : ℕ → E → G} {f : E → G} (bound : E → ℝ) (hbound : Integrable bound μ)
    (hF : ∀ᶠ R in atTop, AEStronglyMeasurable (F R) μ)
    (hdom : ∀ᶠ R in atTop, ∀ᵐ x ∂μ, ‖F R x‖ ≤ bound x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun R ↦ F R x) atTop (𝓝 (f x))) :
    Tendsto (fun R : ℕ ↦ ∫ x, F R x ∂(ProbabilityTheory.cond μ (Metric.closedBall 0 (R : ℝ))))
      atTop (𝓝 (∫ x, f x ∂μ)) := by
  let B (R : ℕ) := Metric.closedBall (0 : E) (R : ℝ)
  have hB (R : ℕ) : MeasurableSet (B R) := Metric.isClosed_closedBall.measurableSet
  have hinv : Tendsto (fun R ↦ ((μ (B R))⁻¹).toReal) atTop (𝓝 (1 : ℝ)) := by
    have h := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp (tendsto_closedBall_mass μ)
    simpa only [Function.comp_def, ENNReal.toReal_one, ENNReal.toReal_inv, inv_one] using h.inv₀ (by simp)
  have hint : Tendsto (fun R ↦ ∫ x in B R, F R x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
    simp only [← integral_indicator (hB _)]
    apply tendsto_integral_filter_of_dominated_convergence bound
    · exact hF.mono fun R h ↦ h.indicator (hB R)
    · filter_upwards [hdom] with R hR
      filter_upwards [hR] with x hx
      by_cases hxB : x ∈ B R
      · simpa only [Set.indicator_of_mem hxB] using hx
      · simpa only [Set.indicator_of_notMem hxB, norm_zero] using (norm_nonneg (F R x)).trans hx
    · exact hbound
    · filter_upwards [hlim] with x hx
      apply hx.congr'
      obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
      filter_upwards [eventually_ge_atTop N] with R hR
      exact (Set.indicator_of_mem (mem_closedBall_zero_iff.mpr (hN.trans (Nat.cast_le.mpr hR))) _).symm
  simpa only [one_smul, ProbabilityTheory.cond, integral_smul_measure] using hinv.smul hint

theorem tendsto_integral_cond_closedBall {E G : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (μ : Measure E) [IsProbabilityMeasure μ] {f : E → G} (hf : Integrable f μ) :
    Tendsto (fun R : ℕ ↦ ∫ x, f x ∂(ProbabilityTheory.cond μ (Metric.closedBall 0 (R : ℝ))))
      atTop (𝓝 (∫ x, f x ∂μ)) :=
  tendsto_integral_cond_closedBall_of_dominated μ (fun x ↦ ‖f x‖) hf.norm
    (Eventually.of_forall fun _ ↦ hf.aestronglyMeasurable)
    (Eventually.of_forall fun _ ↦ ae_of_all _ fun _ ↦ le_rfl)
    (ae_of_all _ fun _ ↦ tendsto_const_nhds)

theorem rowEnergy_lower_tail_of_variance_power {d : ℕ} (μ : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ] (hLC : CompactLogConcave μ) {p : ℕ} (hp : 1 < p)
    {V r : ℝ} (hr : 0 < r) (hInt : Integrable (fun x ↦ (rowEnergy x - 1) ^ 2) μ)
    (hVar : (∫ x, (rowEnergy x - 1) ^ 2 ∂μ) ≤ V)
    (hSmall : 2 * V ≤ (r / (2 * ((p : ℝ) - 1))) ^ 2) :
    μ {x | rowEnergy x ≤ 1 - r} ≤ ENNReal.ofReal ((8 * (p : ℝ) ^ 2 * V / r ^ 2) ^ p) := by
  let a := 1 / (p : ℝ)
  let b := 1 - a
  let δ := r / (2 * ((p : ℝ) - 1))
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have hp₀ : (0 : ℝ) < p := by linarith
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := sub_pos.mpr ((div_lt_one hp₀).mpr hp')
  have hab : a + b = 1 := by dsimp [b]; ring
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have haδ : b * δ = (a * r) / 2 := by
    have hne : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hp'.ne'
    dsimp [a, b, δ]
    field_simp
  let s (t : ℝ) : Set (Fin d → ℝ) := {x | rowEnergy x ≤ t}
  let F (t : ℝ) := μ.real (s t)
  have hs (t : ℝ) : MeasurableSet (s t) :=
    measurableSet_le rowEnergy_continuous.measurable measurable_const
  have hCheb {A : Set (Fin d → ℝ)} {t : ℝ} (ht : 0 < t)
      (hAt : ∀ x ∈ A, t ≤ |rowEnergy x - 1|) : μ.real A ≤ V / t ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos ht)).mpr
    have hsub : A ⊆ {x | t ^ 2 ≤ (rowEnergy x - 1) ^ 2} := by
      intro x hx
      change t ^ 2 ≤ (rowEnergy x - 1) ^ 2
      rw [← sq_abs (rowEnergy x - 1)]
      exact pow_le_pow_left₀ ht.le (hAt x hx) _
    have hm := mul_le_mul_of_nonneg_left (measureReal_mono (μ := μ) hsub) (sq_nonneg t)
    have hMarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x ↦ sq_nonneg (rowEnergy x - 1))
      hInt (t ^ 2)
    simpa only [mul_comm] using hm.trans (hMarkov.trans hVar)
  have hmiddle : F (1 - a * r / 2) ≤ 4 * (p : ℝ) ^ 2 * V / r ^ 2 := by
    have h := hCheb (A := s (1 - a * r / 2)) (show 0 < a * r / 2 by positivity) (fun x hx ↦ by
      change rowEnergy x ≤ 1 - a * r / 2 at hx
      linarith [neg_le_abs (rowEnergy x - 1)])
    refine h.trans_eq ?_
    dsimp [a]
    field_simp
    ring
  have hhigh : 1 / 2 ≤ F (1 + δ) := by
    have h := hCheb (A := (s (1 + δ))ᶜ) hδ (fun x hx ↦ by
      change ¬rowEnergy x ≤ 1 + δ at hx
      linarith [le_abs_self (rowEnergy x - 1), lt_of_not_ge hx])
    rw [measureReal_compl (hs _), probReal_univ] at h
    have hsmall' : V / δ ^ 2 ≤ 1 / 2 := by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith only [hSmall]
    dsimp [F]
    linarith only [h, hsmall']
  have hsets : a • s (1 - r) + b • s (1 + δ) ⊆ s (1 - a * r / 2) := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    change rowEnergy x ≤ 1 - r at hx
    change rowEnergy y ≤ 1 + δ at hy
    change rowEnergy (a • x + b • y) ≤ 1 - a * r / 2
    have hconv : rowEnergy (a • x + b • y) ≤ a * rowEnergy x + b * rowEnergy y := by
      unfold rowEnergy
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have he : a * x i ^ 2 + b * y i ^ 2 - (a * x i + b * y i) ^ 2 = a * b * (x i - y i) ^ 2 := by
        dsimp only [b]
        ring
      exact sub_nonneg.mp (he ▸ (show 0 ≤ a * b * (x i - y i) ^ 2 by positivity))
    have hx' := mul_le_mul_of_nonneg_left hx ha.le
    have hy' := mul_le_mul_of_nonneg_left hy hb.le
    linarith only [hconv, hx', hy', hab, haδ]
  have hm := compactLogConcave_measure_le hLC (hs _) (hs _) ha hb hab hsets
  have hhalf := ENNReal.toReal_mono (measure_ne_top μ _) hm
  simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at hhalf
  change F (1 - r) ^ a * F (1 + δ) ^ b ≤ F (1 - a * r / 2) at hhalf
  have hnonlow : 0 ≤ F (1 - r) := measureReal_nonneg
  have hnonhigh : 0 ≤ F (1 + δ) := measureReal_nonneg
  have hhi_le : F (1 + δ) ≤ 1 := by
    dsimp [F]
    rw [← probReal_univ (μ := μ)]
    exact measureReal_mono (Set.subset_univ _)
  have hhi_pow : F (1 + δ) ≤ F (1 + δ) ^ b := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' hnonhigh hhi_le hb.le
      (show b ≤ 1 by linarith only [hab, ha])
  have hleft := (mul_le_mul_of_nonneg_left (hhigh.trans hhi_pow) (Real.rpow_nonneg hnonlow a)).trans hhalf
  have hroot : F (1 - r) ^ a ≤ 8 * (p : ℝ) ^ 2 * V / r ^ 2 := by
    have h := hleft.trans hmiddle
    rw [show 8 * (p : ℝ) ^ 2 * V / r ^ 2 = 2 * (4 * (p : ℝ) ^ 2 * V / r ^ 2) by ring]
    linarith only [h]
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hnonlow a) hroot p
  have hap : a * (p : ℝ) = 1 := by dsimp [a]; field_simp
  rw [← Real.rpow_natCast (F (1 - r) ^ a) p, ← Real.rpow_mul hnonlow, hap, Real.rpow_one] at hpow
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ {x | rowEnergy x ≤ 1 - r})]
  exact ENNReal.ofReal_le_ofReal hpow

theorem rows_lower_tail_of_variance_rate {n d : ℕ → ℕ} {V : ℕ → ℝ} {p : ℕ} (hp : 1 < p)
    (hV : Tendsto V atTop (𝓝 0))
    (hVP : Tendsto (fun k ↦ (n k : ℝ) * V k ^ p) atTop (𝓝 0))
    (μ : ∀ k, Measure (Fin (d k) → ℝ)) [∀ k, IsProbabilityMeasure (μ k)]
    (hLC : ∀ k, CompactLogConcave (μ k))
    (hVar : ∀ k, Integrable (fun x ↦ (rowEnergy x - 1) ^ 2) (μ k) ∧
      (∫ x, (rowEnergy x - 1) ^ 2 ∂μ k) ≤ V k) :
    ∀ r : ℝ, 0 < r → Tendsto (fun k => (Measure.pi fun _ : Fin (n k) => μ k)
      {X | ∃ i, rowEnergy (X i) ^ 2 < 1 - r}) atTop (𝓝 0) := by
  intro r hr
  let t := r / 2
  have ht : 0 < t := by dsimp [t]; positivity
  let C := (8 * (p : ℝ) ^ 2 / t ^ 2) ^ p
  have hboundR : Tendsto (fun k ↦ (n k : ℝ) * V k ^ p * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using hVP.mul_const C
  have hbound : Tendsto (fun k ↦ ENNReal.ofReal ((n k : ℝ) * V k ^ p * C)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hboundR
  have htend : Tendsto (fun k ↦ 2 * V k) atTop (𝓝 0) := by simpa using hV.const_mul (2 : ℝ)
  have hδ : 0 < t / (2 * ((p : ℝ) - 1)) := by
    have hp' : (1 : ℝ) < p := by exact_mod_cast hp
    positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [(tendsto_order.mp htend).2 _ (sq_pos_of_pos hδ)] with k hk
  let S : Set (Fin (d k) → ℝ) := {x | rowEnergy x ≤ 1 - t}
  have hS : MeasurableSet S := measurableSet_le rowEnergy_continuous.measurable measurable_const
  have hsingle := rowEnergy_lower_tail_of_variance_power (μ k) (hLC k) hp ht (hVar k).1 (hVar k).2 hk.le
  have hsub : {X : Fin (n k) → Fin (d k) → ℝ | ∃ i, rowEnergy (X i) ^ 2 < 1 - r} ⊆
      ⋃ i : Fin (n k), (fun X : Fin (n k) → Fin (d k) → ℝ ↦ X i) ⁻¹' S := by
    rintro X ⟨i, hi⟩
    apply Set.mem_iUnion.mpr
    refine ⟨i, ?_⟩
    change rowEnergy (X i) ≤ 1 - t
    dsimp [t]
    nlinarith only [hi, sq_nonneg (rowEnergy (X i) - 1)]
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
  have hpre (i : Fin (n k)) : (Measure.pi fun _ : Fin (n k) ↦ μ k)
      ((fun X : Fin (n k) → Fin (d k) → ℝ ↦ X i) ⁻¹' S) = (μ k) S :=
    (measurePreserving_eval (fun _ : Fin (n k) ↦ μ k) i).measure_preimage hS.nullMeasurableSet
  rw [tsum_fintype]
  simp only [hpre, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine (mul_le_mul_right hsingle (n k : ℝ≥0∞)).trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_eq
  rw [show 8 * (p : ℝ) ^ 2 * V k / t ^ 2 = V k * (8 * (p : ℝ) ^ 2 / t ^ 2) by ring, mul_pow, mul_assoc]

theorem rows_average_upper_tail_of_variance_rate {n d : ℕ → ℕ} {V : ℕ → ℝ}
    (hn : ∀ k, 0 < n k) (hV : Tendsto V atTop (𝓝 0))
    (μ : ∀ k, Measure (Fin (d k) → ℝ)) [∀ k, IsProbabilityMeasure (μ k)]
    (hVar : ∀ k, Integrable (fun x ↦ (rowEnergy x - 1) ^ 2) (μ k) ∧
      (∫ x, (rowEnergy x - 1) ^ 2 ∂μ k) ≤ V k) :
    ∀ r : ℝ, 0 < r → Tendsto (fun k => (Measure.pi fun _ : Fin (n k) => μ k)
      {X | 1 + r < (∑ i, rowEnergy (X i) ^ 2) / (n k : ℝ)}) atTop (𝓝 0) := by
  intro r hr
  let t := r / 2
  have ht : 0 < t := by dsimp [t]; positivity
  let c := t ^ 2 / (t + 1)
  have hc : 0 < c := by dsimp [c]; positivity
  have hlim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hV.div_const c)
  simp only [Function.comp_def, zero_div, ENNReal.ofReal_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ bot_le) ?_
  intro k
  let P := Measure.pi fun _ : Fin (n k) ↦ μ k
  let stat (X : Fin (n k) → Fin (d k) → ℝ) := (∑ i, (rowEnergy (X i) - 1) ^ 2) / (n k : ℝ)
  have hcard : (0 : ℝ) < n k := Nat.cast_pos.mpr (hn k)
  have hint (i : Fin (n k)) : Integrable (fun X : Fin (n k) → Fin (d k) → ℝ ↦ (rowEnergy (X i) - 1) ^ 2) P :=
    integrable_comp_eval (μ := fun _ : Fin (n k) ↦ μ k) (i := i) (hVar k).1
  have hI : Integrable stat P := (integrable_finsetSum _ fun i _ ↦ hint i).div_const _
  have hE : (∫ X, stat X ∂P) ≤ V k := by
    unfold stat
    rw [integral_div, integral_finsetSum _ (fun i _ ↦ hint i)]
    have he (i : Fin (n k)) : (∫ X : Fin (n k) → Fin (d k) → ℝ, (rowEnergy (X i) - 1) ^ 2 ∂P) =
        ∫ x, (rowEnergy x - 1) ^ 2 ∂μ k :=
      integral_comp_eval (μ := fun _ : Fin (n k) ↦ μ k) (i := i) (hVar k).1.aestronglyMeasurable
    simp_rw [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel_left₀ _ hcard.ne']
    exact (hVar k).2
  refine (measure_mono (t := {X | c < stat X}) ?_).trans
    (measure_gt_le_ofReal hc hI (fun X ↦ by dsimp [stat]; positivity) hE)
  intro X hX
  by_contra! hsmall
  have hpoint (i : Fin (n k)) : t * rowEnergy (X i) ^ 2 ≤
      t + t ^ 2 + (t + 1) * (rowEnergy (X i) - 1) ^ 2 := by
    nlinarith only [sq_nonneg (rowEnergy (X i) - 1 - t)]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hpoint i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum] at hsum
  have hsmall' : (t + 1) * stat X ≤ t ^ 2 := by
    change ¬ c < stat X at hsmall
    simpa only [mul_comm] using (le_div_iff₀ (by positivity : 0 < t + 1)).mp (le_of_not_gt hsmall)
  have hbound := div_le_div_of_nonneg_right hsum hcard.le
  rw [add_div, add_div, mul_div_cancel_left₀ _ hcard.ne', mul_div_cancel_left₀ _ hcard.ne',
    mul_div_assoc, mul_div_assoc] at hbound
  change t * ((∑ i, rowEnergy (X i) ^ 2) / (n k : ℝ)) ≤ t + t ^ 2 + (t + 1) * stat X at hbound
  have hupper : (∑ i, rowEnergy (X i) ^ 2) / (n k : ℝ) ≤ 1 + 2 * t := by
    apply le_of_mul_le_mul_left _ ht
    nlinarith only [hsmall', hbound]
  rw [show 2 * t = r by dsimp [t]; ring] at hupper
  exact (not_lt_of_ge hupper) hX

-- Source: https://github.com/LeanPool/lean-pool/blob/HEAD/LeanPool/KLS/FunctionalInequalities/KLS/LogConcave/Density/BorellRepresentation/Moments.lean
theorem CompactLogConcave.measure_norm_ge_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.InnerRegular] [IsProbabilityMeasure μ] (hμ : CompactLogConcave μ)
    {R : ℝ} (hball : ENNReal.ofReal (3 / 4) ≤ μ (Metric.ball 0 R))
    (k : ℕ) (hk : 0 < k) :
    μ {x | ((2 : ℝ) * k + 1) * R ≤ ‖x‖} ≤ ENNReal.ofReal (1 / 3) ^ (k + 1) := by
  let t : ℝ := 1 / ((k : ℝ) + 1)
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have ht : 0 < t := by positivity
  have ht' : 0 < 1 - t := by dsimp [t]; rw [sub_pos, div_lt_one (by positivity)]; linarith
  have htk : t * ((k : ℝ) + 1) = 1 := div_mul_cancel₀ _ (by positivity)
  let A : Set E := {x | ((2 : ℝ) * k + 1) * R ≤ ‖x‖}
  have hA : MeasurableSet A := (isClosed_le continuous_const continuous_norm).measurableSet
  have hB : MeasurableSet (Metric.ball (0 : E) R) := measurableSet_ball
  have hsub : t • A + (1 - t) • Metric.ball (0 : E) R ⊆ (Metric.ball (0 : E) R)ᶜ := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    have hx' : ((2 : ℝ) * k + 1) * R ≤ ‖x‖ := hx
    have hy' : ‖y‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hy
    have htri := norm_le_add_norm_add (t • x) ((1 - t) • y)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht,
      abs_of_pos ht'] at htri
    have hlow := mul_le_mul_of_nonneg_left hx' ht.le
    have hhigh := mul_lt_mul_of_pos_left hy' ht'
    have hcalc : t * (((2 : ℝ) * k + 1) * R) - (1 - t) * R = R := by
      linear_combination 2 * R * htk
    simp only [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt]
    linarith
  have hcompl : μ (Metric.ball (0 : E) R)ᶜ ≤ ENNReal.ofReal (1 / 4) := by
    rw [prob_compl_eq_one_sub hB]
    calc
      _ ≤ 1 - ENNReal.ofReal (3 / 4) := tsub_le_tsub_left hball 1
      _ = ENNReal.ofReal (1 / 4) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
        norm_num
  have hmass : ENNReal.ofReal (3 / 4) ≤ μ (Metric.ball (0 : E) R) ^ (1 - t) := by
    calc
      _ = ENNReal.ofReal (3 / 4) ^ (1 : ℝ) := (ENNReal.rpow_one _).symm
      _ ≤ ENNReal.ofReal (3 / 4) ^ (1 - t) :=
        ENNReal.rpow_le_rpow_of_exponent_ge (ENNReal.ofReal_le_one.mpr (by norm_num)) (by linarith)
      _ ≤ _ := ENNReal.rpow_le_rpow hball ht'.le
  have hmain := (mul_le_mul' (le_refl (μ A ^ t)) hmass).trans
    ((compactLogConcave_measure_le hμ hA hB ht ht' (by ring) hsub).trans hcompl)
  have hpow : μ A ^ t ≤ ENNReal.ofReal (1 / 3) := by
    have h := (ENNReal.le_div_iff_mul_le
      (Or.inl (show ENNReal.ofReal (3 / 4) ≠ 0 by simp)) (Or.inl ENNReal.ofReal_ne_top)).mpr hmain
    rwa [← ENNReal.ofReal_div_of_pos (by norm_num), show (1 / 4 : ℝ) / (3 / 4) = 1 / 3 by norm_num] at h
  have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
  change μ A ≤ _
  calc
    μ A = (μ A ^ t) ^ ((k + 1 : ℕ) : ℝ) := by rw [← ENNReal.rpow_mul, hcast, htk, ENNReal.rpow_one]
    _ ≤ ENNReal.ofReal (1 / 3) ^ ((k + 1 : ℕ) : ℝ) := ENNReal.rpow_le_rpow hpow (by positivity)
    _ = _ := ENNReal.rpow_natCast _ _

-- Source: https://github.com/LeanPool/lean-pool/blob/HEAD/LeanPool/KLS/FunctionalInequalities/KLS/LogConcave/Density/BorellRepresentation/Moments.lean
theorem CompactLogConcave.uniform_moments (p : ℕ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], CompactLogConcave ν →
      Integrable (fun x ↦ x ^ 2) ν → (∫ x, x ^ 2 ∂ν) ≤ 1 →
      Integrable (fun x ↦ ‖x‖ ^ p) ν ∧ (∫ x, ‖x‖ ^ p ∂ν) ≤ K := by
  let c : ℕ → ℝ := fun k ↦ (((k : ℝ) + 1) * 6) ^ p
  let b : ℕ → ℝ := fun k ↦ (1 / 3 : ℝ) ^ k
  have hc (k : ℕ) : 0 ≤ c k := by dsimp [c]; positivity
  have hb (k : ℕ) : 0 ≤ b k := by dsimp [b]; positivity
  have hsum : Summable (fun k ↦ c k * b k) := by
    have hbase := summable_pow_mul_geometric_of_norm_lt_one p (r := (1 / 3 : ℝ))
      (by norm_num [Real.norm_eq_abs])
    have hshift := (summable_nat_add_iff 1).2 hbase
    apply (hshift.mul_left (3 * (6 : ℝ) ^ p)).congr
    intro k
    simp only [c, b, Nat.cast_add, Nat.cast_one, pow_succ (1 / 3 : ℝ) k, mul_pow]
    ring
  refine ⟨∑' k, c k * b k, tsum_nonneg fun k ↦ mul_nonneg (hc k) (hb k), ?_⟩
  intro ν _ hν hI hM
  let A : ℕ → Set ℝ := fun k ↦ {x | (k : ℝ) * 6 ≤ ‖x‖}
  have hA (k : ℕ) : MeasurableSet (A k) := (isClosed_le continuous_const continuous_norm).measurableSet
  let f : ℕ → ℝ → ℝ≥0∞ := fun k ↦ (A k).indicator fun _ ↦ ENNReal.ofReal (c k)
  let O : Set ℝ := {x | (2 : ℝ) ≤ ‖x‖}
  have hO : MeasurableSet O := (isClosed_le continuous_const continuous_norm).measurableSet
  have hOeq : {x : ℝ | (4 : ℝ) ≤ x ^ 2} = O := by
    ext x
    change 4 ≤ x ^ 2 ↔ 2 ≤ ‖x‖
    rw [← sq_abs x, Real.norm_eq_abs]
    simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using
      (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg x))
  have hm := mul_meas_ge_le_integral_of_nonneg (μ := ν) (ae_of_all _ fun x ↦ sq_nonneg x) hI 4
  rw [hOeq] at hm
  have hOc : Oᶜ = Metric.ball (0 : ℝ) 2 := by
    ext x
    simp [O, Metric.mem_ball]
  have hcompl := probReal_compl_eq_one_sub (μ := ν) hO
  rw [hOc] at hcompl
  have hball : ENNReal.ofReal (3 / 4) ≤ ν (Metric.ball 0 2) := by
    apply (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (measure_ne_top _ _)).mp
    rw [ENNReal.toReal_ofReal (by norm_num), ← Measure.real]
    linarith
  have htail (k : ℕ) : ν (A k) ≤ ENNReal.ofReal (b k) := by
    by_cases hk : k = 0
    · subst k
      simpa [b] using (measure_mono (μ := ν) (Set.subset_univ (A 0)))
    · have hkp : 0 < k := Nat.pos_of_ne_zero hk
      have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hkp
      calc
        _ ≤ ν {x | ((2 : ℝ) * k + 1) * 2 ≤ ‖x‖} := measure_mono fun x hx ↦ by
          change (k : ℝ) * 6 ≤ ‖x‖ at hx
          change (2 * (k : ℝ) + 1) * 2 ≤ ‖x‖
          linarith
        _ ≤ ENNReal.ofReal (1 / 3) ^ (k + 1) := hν.measure_norm_ge_le hball k hkp
        _ ≤ ENNReal.ofReal (1 / 3) ^ k := by
          rw [pow_succ]
          exact mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr (by norm_num))
        _ = _ := (ENNReal.ofReal_pow (by norm_num) _).symm
  have hpt (x : ℝ) : ENNReal.ofReal (‖x‖ ^ p) ≤ ∑' k, f k x := by
    let m : ℕ := ⌊‖x‖ / 6⌋₊
    have hmlo : (m : ℝ) ≤ ‖x‖ / 6 := Nat.floor_le (by positivity)
    have hmhi : ‖x‖ / 6 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hmem : x ∈ A m := (le_div_iff₀ (by norm_num)).mp hmlo
    calc
      _ ≤ ENNReal.ofReal (c m) := ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
        ((div_lt_iff₀ (by norm_num)).mp hmhi).le _)
      _ = f m x := (Set.indicator_of_mem hmem (fun _ : ℝ ↦ ENNReal.ofReal (c m))).symm
      _ ≤ _ := ENNReal.le_tsum m
  have hbound : ∫⁻ x, ENNReal.ofReal (‖x‖ ^ p) ∂ν ≤ ENNReal.ofReal (∑' k, c k * b k) := by
    calc
      _ ≤ ∫⁻ x, ∑' k, f k x ∂ν := lintegral_mono hpt
      _ = ∑' k, ∫⁻ x, f k x ∂ν := lintegral_tsum fun k ↦ (measurable_const.indicator (hA k)).aemeasurable
      _ = ∑' k, ENNReal.ofReal (c k) * ν (A k) := by
        congr 1; ext k; exact lintegral_indicator_const (hA k) _
      _ ≤ ∑' k, ENNReal.ofReal (c k) * ENNReal.ofReal (b k) :=
        ENNReal.tsum_le_tsum fun k ↦ mul_le_mul' le_rfl (htail k)
      _ = _ := by
        simp_rw [← ENNReal.ofReal_mul (hc _)]
        exact (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (hc k) (hb k)) hsum).symm
  have hp (x : ℝ) : 0 ≤ ‖x‖ ^ p := pow_nonneg (norm_nonneg _) _
  have hint : Integrable (fun x : ℝ ↦ ‖x‖ ^ p) ν := by
    refine ⟨(continuous_norm.pow p).aestronglyMeasurable, ?_⟩
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ hp)).2 (hbound.trans_lt ENNReal.ofReal_lt_top)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hp)] at hbound
  exact ⟨hint, (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun k ↦ mul_nonneg (hc k) (hb k))).1 hbound⟩

theorem directional_secondMoment {d : ℕ} (μ : Measure (Fin d → ℝ))
    (hμ : OMA.S_mo_388606.RowLaw μ) (v : Fin d → ℝ) :
    Integrable (fun x ↦ (∑ i, v i * x i) ^ 2) μ ∧
      (∫ x, (∑ i, v i * x i) ^ 2 ∂μ) = rowEnergy v / (d : ℝ) := by
  have hPair (i j : Fin d) : Integrable (fun x ↦ (v i * v j) * (x i * x j)) μ :=
    (hμ.2.2.2 i j).1.const_mul _
  have hSum (i : Fin d) := integrable_finsetSum Finset.univ (fun j _ ↦ hPair i j)
  have heq (x : Fin d → ℝ) : (∑ i, v i * x i) ^ 2 = ∑ i, ∑ j, (v i * v j) * (x i * x j) := by
    rw [pow_two, Finset.sum_mul_sum]
    simp only [mul_mul_mul_comm]
  simp_rw [heq]
  refine ⟨integrable_finsetSum _ (fun i _ ↦ hSum i), ?_⟩
  simp_rw [integral_finsetSum _ (fun i _ ↦ hSum i), integral_finsetSum _ (fun j _ ↦ hPair _ j),
    integral_const_mul, fun i j ↦ (hμ.2.2.2 i j).2]
  simp [mul_ite, Finset.sum_ite_eq, rowEnergy, pow_two, div_eq_mul_inv, Finset.sum_mul]

private theorem directional_crossMoment {d : ℕ} (μ : Measure (Fin d → ℝ))
    (hμ : OMA.S_mo_388606.RowLaw μ) (v w : Fin d → ℝ) :
    Integrable (fun x ↦ (∑ i, v i * x i) * (∑ j, w j * x j)) μ ∧
      (∫ x, (∑ i, v i * x i) * (∑ j, w j * x j) ∂μ) = (∑ i, v i * w i) / (d : ℝ) := by
  have hPair (i j : Fin d) : Integrable (fun x ↦ (v i * w j) * (x i * x j)) μ :=
    (hμ.2.2.2 i j).1.const_mul _
  have hSum (i : Fin d) := integrable_finsetSum Finset.univ (fun j _ ↦ hPair i j)
  have heq (x : Fin d → ℝ) : (∑ i, v i * x i) * (∑ j, w j * x j) =
      ∑ i, ∑ j, (v i * w j) * (x i * x j) := by
    rw [Finset.sum_mul_sum]
    simp only [mul_mul_mul_comm]
  simp_rw [heq]
  refine ⟨integrable_finsetSum _ (fun i _ ↦ hSum i), ?_⟩
  simp_rw [integral_finsetSum _ (fun i _ ↦ hSum i), integral_finsetSum _ (fun j _ ↦ hPair _ j),
    integral_const_mul, fun i j ↦ (hμ.2.2.2 i j).2]
  simp [mul_ite, Finset.sum_ite_eq, div_eq_mul_inv, Finset.sum_mul]

noncomputable def normalizedProjection {d m : ℕ} (u : Fin m → Fin d → ℝ) :
    (Fin d → ℝ) →L[ℝ] (Fin m → ℝ) :=
  ContinuousLinearMap.pi (fun i ↦ Real.sqrt ((d : ℝ) / (m : ℝ)) •
    (∑ j, u i j • ContinuousLinearMap.proj j))

theorem normalizedProjection_apply {d m : ℕ} (u : Fin m → Fin d → ℝ) (x : Fin d → ℝ) (i : Fin m) :
    normalizedProjection u x i = Real.sqrt ((d : ℝ) / (m : ℝ)) * ∑ j, u i j * x j := by
  simp [normalizedProjection, smul_eq_mul]

theorem rowLaw_normalizedProjection {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (μ : Measure (Fin d → ℝ)) (hμ : OMA.S_mo_388606.RowLaw μ) (u : Fin m → Fin d → ℝ)
    (hu : ∀ i j, (∑ l, u i l * u j l) = if i = j then 1 else 0) :
    OMA.S_mo_388606.RowLaw (μ.map (normalizedProjection u)) := by
  let : IsProbabilityMeasure μ := hμ.1
  let f := normalizedProjection u
  have hf := f.continuous.measurable.aemeasurable (μ := μ)
  let : IsProbabilityMeasure (μ.map f) := Measure.isProbabilityMeasure_map hf
  have hLC := (compactLogConcave_of_rowLaw μ hμ).map f
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · intro S T hS hT a b ha hb hab
    have h := ENNReal.toReal_mono (measure_ne_top (μ.map f) _) (hLC S T hS hT a b ha hb hab)
    simpa only [Measure.real, ENNReal.toReal_mul, ← ENNReal.toReal_rpow] using h
  · intro i
    have hmeas : AEStronglyMeasurable (fun y : Fin m → ℝ ↦ y i) (μ.map f) :=
      (continuous_apply i).aestronglyMeasurable
    have hi (j : Fin d) := (hμ.2.2.1 j).1.const_mul (u i j)
    refine ⟨(integrable_map_measure hmeas hf).mpr ?_, ?_⟩
    · change Integrable (fun x ↦ normalizedProjection u x i) μ
      simp_rw [normalizedProjection_apply]
      exact (integrable_finsetSum _ fun j _ ↦ hi j).const_mul _
    · rw [integral_map hf hmeas]
      change (∫ x, normalizedProjection u x i ∂μ) = 0
      simp_rw [normalizedProjection_apply, integral_const_mul, integral_finsetSum _ (fun j _ ↦ hi j)]
      have hzero (j : Fin d) : (∫ x, x j ∂μ) = 0 := (hμ.2.2.1 j).2
      have hi' (j : Fin d) : (∫ x, u i j * x j ∂μ) = 0 := by rw [integral_const_mul, hzero, mul_zero]
      simp [hi']
  · intro i j
    have hmeas : AEStronglyMeasurable (fun y : Fin m → ℝ ↦ y i * y j) (μ.map f) :=
      ((continuous_apply i).mul (continuous_apply j)).aestronglyMeasurable
    have hprod (x : Fin d → ℝ) : f x i * f x j =
        ((d : ℝ) / (m : ℝ)) * ((∑ l, u i l * x l) * (∑ l, u j l * x l)) := by
      dsimp [f]
      rw [normalizedProjection_apply, normalizedProjection_apply, mul_mul_mul_comm, ← pow_two,
        Real.sq_sqrt (by positivity)]
    obtain ⟨hI, hInt⟩ := directional_crossMoment μ hμ (u i) (u j)
    refine ⟨(integrable_map_measure hmeas hf).mpr ?_, ?_⟩
    · change Integrable (fun x ↦ f x i * f x j) μ
      simp_rw [hprod]
      exact hI.const_mul _
    · rw [integral_map hf hmeas]
      simp_rw [hprod, integral_const_mul, hInt, hu]
      have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
      have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
      split
      · field_simp
      · simp

theorem rowLaw_uniform_directional_eighth : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {d : ℕ} (_hd : 0 < d) (μ : Measure (Fin d → ℝ)), OMA.S_mo_388606.RowLaw μ →
      ∀ v : Fin d → ℝ, Integrable (fun x ↦ (∑ i, v i * x i) ^ 8) μ ∧
        (∫ x, (∑ i, v i * x i) ^ 8 ∂μ) ≤ K * rowEnergy v ^ 4 / (d : ℝ) ^ 4 := by
  obtain ⟨K, hK, hMoment⟩ := CompactLogConcave.uniform_moments 8
  refine ⟨K, hK, ?_⟩
  intro d hd μ hμ v
  let : IsProbabilityMeasure μ := hμ.1
  by_cases hZero : rowEnergy v = 0
  · have hv : ∀ i, v i = 0 := by
      intro i
      have hsq := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (v j))).mp
        hZero i (Finset.mem_univ i)
      by_contra hne
      exact pow_ne_zero _ hne hsq
    simp [hv, hZero]
  let σ := Real.sqrt (rowEnergy v / (d : ℝ))
  have hσsq : σ ^ 2 = rowEnergy v / (d : ℝ) :=
    Real.sq_sqrt (div_nonneg (rowEnergy_nonneg v) (Nat.cast_nonneg d))
  have hσ : 0 < σ := Real.sqrt_pos.2
    (div_pos (lt_of_le_of_ne (rowEnergy_nonneg v) (Ne.symm hZero)) (Nat.cast_pos.2 hd))
  let f : (Fin d → ℝ) →L[ℝ] ℝ := σ⁻¹ • (∑ i, v i • ContinuousLinearMap.proj i)
  have hf (x : Fin d → ℝ) : f x = σ⁻¹ * ∑ i, v i * x i := by
    simp [f, smul_eq_mul]
  let : IsProbabilityMeasure (μ.map f) := Measure.isProbabilityMeasure_map f.continuous.measurable.aemeasurable
  have hMap := (compactLogConcave_of_rowLaw μ hμ).map f
  have hSecond := directional_secondMoment μ hμ v
  have hf₂ (x : Fin d → ℝ) : f x ^ 2 = (σ ^ 2)⁻¹ * (∑ i, v i * x i) ^ 2 := by
    rw [hf, mul_pow, inv_pow]
  have hMeas : AEStronglyMeasurable (fun y : ℝ ↦ y ^ 2) (μ.map f) :=
    (continuous_id.pow 2).aestronglyMeasurable
  have hInt : Integrable (fun y : ℝ ↦ y ^ 2) (μ.map f) := by
    apply (integrable_map_measure hMeas f.continuous.measurable.aemeasurable).2
    change Integrable (fun x ↦ f x ^ 2) μ
    simp_rw [hf₂]
    exact hSecond.1.const_mul (σ ^ 2)⁻¹
  have hUnit : (∫ y : ℝ, y ^ 2 ∂(μ.map f)) = 1 := by
    rw [integral_map f.continuous.measurable.aemeasurable hMeas]
    simp_rw [hf₂, integral_const_mul, hSecond.2, ← hσsq]
    exact inv_mul_cancel₀ (pow_ne_zero _ hσ.ne')
  obtain ⟨hInt₈, hBound⟩ := hMoment (μ.map f) hMap hInt hUnit.le
  have hEven (y : ℝ) : ‖y‖ ^ 8 = y ^ 8 := by
    rw [Real.norm_eq_abs, ← abs_pow, abs_of_nonneg (by positivity)]
  simp_rw [hEven] at hInt₈ hBound
  have hLift : Integrable (fun x ↦ f x ^ 8) μ :=
    hInt₈.comp_aemeasurable f.continuous.measurable.aemeasurable
  rw [integral_map f.continuous.measurable.aemeasurable hInt₈.aestronglyMeasurable] at hBound
  have hScale (x : Fin d → ℝ) : (∑ i, v i * x i) ^ 8 = σ ^ 8 * f x ^ 8 := by
    rw [← mul_pow, hf, ← mul_assoc, mul_inv_cancel₀ hσ.ne', one_mul]
  simp_rw [hScale]
  refine ⟨hLift.const_mul _, ?_⟩
  rw [integral_const_mul, show σ ^ 8 = rowEnergy v ^ 4 / (d : ℝ) ^ 4 by
    rw [show σ ^ 8 = (σ ^ 2) ^ 4 by ring, hσsq, div_pow]]
  calc
    _ ≤ (rowEnergy v ^ 4 / (d : ℝ) ^ 4) * K := mul_le_mul_of_nonneg_left hBound (by positivity)
    _ = _ := by ring

noncomputable def centeredQuadratic {d : ℕ} (v : (Fin d × Fin d) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ p, v p * (x p.1 * x p.2 - (if p.1 = p.2 then 1 / (d : ℝ) else 0))

def RowEnergyPowerBound (C η : ℝ) : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ μ : Measure (Fin d → ℝ), OMA.S_mo_388606.RowLaw μ →
    (∫ x, (rowEnergy x - 1) ^ 2 ∂μ) ≤ C * (d : ℝ) ^ (-η)

theorem projected_energy_variance {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (μ : Measure (Fin d → ℝ)) (hμ : OMA.S_mo_388606.RowLaw μ) (u : Fin m → Fin d → ℝ)
    (hu : ∀ i j, (∑ l, u i l * u j l) = if i = j then 1 else 0)
    {C η : ℝ} (hBound : RowEnergyPowerBound C η) :
    (∫ x, (∑ i, ((∑ l, u i l * x l) ^ 2 - 1 / (d : ℝ))) ^ 2 ∂μ) ≤
      C * (m : ℝ) ^ (2 - η) / (d : ℝ) ^ 2 := by
  let f := normalizedProjection u
  have hf := f.continuous.measurable.aemeasurable (μ := μ)
  have hν := rowLaw_normalizedProjection hd hm μ hμ u hu
  have h := hBound hm (μ.map f) hν
  have hMeas : AEStronglyMeasurable (fun y ↦ (rowEnergy y - 1) ^ 2) (μ.map f) :=
    ((rowEnergy_continuous.sub continuous_const).pow 2).aestronglyMeasurable
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hEnergy (x : Fin d → ℝ) : rowEnergy (f x) - 1 = (d : ℝ) / (m : ℝ) *
      (∑ i, ((∑ l, u i l * x l) ^ 2 - 1 / (d : ℝ))) := by
    simp only [rowEnergy, f, normalizedProjection_apply, mul_pow, Real.sq_sqrt (by positivity :
      0 ≤ (d : ℝ) / (m : ℝ)), ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [integral_map hf hMeas] at h
  simp_rw [hEnergy, mul_pow, integral_const_mul] at h
  apply (le_div_iff₀ (sq_pos_of_pos hd')).mpr
  have h' := mul_le_mul_of_nonneg_left h (sq_nonneg (m : ℝ))
  have hScale : (m : ℝ) ^ 2 * ((d : ℝ) / (m : ℝ)) ^ 2 = (d : ℝ) ^ 2 := by
    field_simp
  rw [sub_eq_add_neg, Real.rpow_add hm', Real.rpow_ofNat]
  calc
    _ = (m : ℝ) ^ 2 * (((d : ℝ) / (m : ℝ)) ^ 2 *
        ∫ x, (∑ i, ((∑ l, u i l * x l) ^ 2 - 1 / (d : ℝ))) ^ 2 ∂μ) := by
      rw [← mul_assoc, hScale, mul_comm]
    _ ≤ (m : ℝ) ^ 2 * (C * (m : ℝ) ^ (-η)) := h'
    _ = _ := by ring

def RowQuadraticVariance {d : ℕ} (μ : Measure (Fin d → ℝ)) (C : ℝ) : Prop :=
  ∀ (v : (Fin d × Fin d) → ℝ), (∀ i j, v (i, j) = v (j, i)) →
    (∫ x, centeredQuadratic v x ^ 2 ∂μ) ≤ (C / (d : ℝ) ^ 2) * ∑ p, v p ^ 2

-- Source: https://github.com/openai/math/blob/main/lean/OAI/Analysis/RieszRectifiability/Kernel/L2Pairings.lean#L34
private theorem integral_mul_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * (∫ x, g x ^ 2 ∂μ) := by
  have hPair {s t : α → ℝ} (hs : MemLp s 2 μ) (ht : MemLp t 2 μ) :
      inner ℝ (hs.toLp s) (ht.toLp t) = ∫ x, s x * t x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hs.coeFn_toLp, ht.coeFn_toLp] with x hx hy
    simp [hx, hy, mul_comm]
  simpa only [hPair, pow_two] using real_inner_mul_inner_self_le (hf.toLp f) (hg.toLp g)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos420.erdos_420.variants.log_frequently_lt_two.R1.H1.lean#L476
private theorem abs_quadratic_form_le_rows {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (K : ι → ι → ℝ) (hK : ∀ i j, |K i j| = |K j i|) :
    |∑ i, ∑ j, c i * c j * K i j| ≤ ∑ i, c i ^ 2 * ∑ j, |K i j| := by
  calc
    |∑ i, ∑ j, c i * c j * K i j| ≤ ∑ i, ∑ j, |c i * c j * K i j| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, (c i ^ 2 + c j ^ 2) / 2 * |K i j| := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul, abs_mul]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      nlinarith [sq_nonneg (|c i| - |c j|), sq_abs (c i), sq_abs (c j)]
    _ = ∑ i, c i ^ 2 * ∑ j, |K i j| := by
      simp_rw [add_div, add_mul, Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun i j ↦ c j ^ 2 / 2 * |K i j|)]
      simp_rw [← hK, ← Finset.mul_sum, ← Finset.sum_add_distrib, ← add_mul, add_halves]

private theorem centered_directional_sq_memLp {d : ℕ} (hd : 0 < d) (μ : Measure (Fin d → ℝ))
    (hμ : OMA.S_mo_388606.RowLaw μ) (v : Fin d → ℝ) :
    MemLp (fun x ↦ (∑ l, v l * x l) ^ 2 - 1 / (d : ℝ)) 2 μ := by
  let : IsProbabilityMeasure μ := hμ.1
  let f (x : Fin d → ℝ) := ∑ l, v l * x l
  let c : ℝ := 1 / (d : ℝ)
  obtain ⟨_, _, hMoment⟩ := rowLaw_uniform_directional_eighth
  have h8 : Integrable (fun x ↦ f x ^ 8) μ := (hMoment hd μ hμ v).1
  have hCont : Continuous f := continuous_finsetSum _ fun l _ ↦ continuous_const.mul (continuous_apply l)
  have hMeas := ((hCont.pow 2).sub (continuous_const (y := c))).aestronglyMeasurable (μ := μ)
  apply (memLp_two_iff_integrable_sq hMeas).mpr
  apply ((h8.const_mul (2 : ℝ)).add (integrable_const (2 + 2 * c ^ 2))).mono'
    (((hCont.pow 2).sub continuous_const).pow 2).aestronglyMeasurable
  apply ae_of_all
  intro x
  change ‖(f x ^ 2 - c) ^ 2‖ ≤ 2 * f x ^ 8 + (2 + 2 * c ^ 2)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith only [sq_nonneg (f x ^ 2 + c), sq_nonneg (f x ^ 4 - 1)]

private theorem subset_energy_variance {d : ℕ} (hd : 0 < d) (μ : Measure (Fin d → ℝ))
    (hμ : OMA.S_mo_388606.RowLaw μ) (u : Fin d → Fin d → ℝ)
    (hu : ∀ i j, (∑ l, u i l * u j l) = if i = j then 1 else 0)
    {C η : ℝ} (hBound : RowEnergyPowerBound C η) (S : Finset (Fin d)) (hS : S.Nonempty) :
    (∫ x, (∑ i ∈ S, ((∑ l, u i l * x l) ^ 2 - 1 / (d : ℝ))) ^ 2 ∂μ) ≤
      C * (S.card : ℝ) ^ (2 - η) / (d : ℝ) ^ 2 := by
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let w (i : Fin S.card) := u (e i).val
  have hw (i j : Fin S.card) : (∑ l, w i l * w j l) = if i = j then 1 else 0 := by
    dsimp [w]
    rw [hu]
    have he : (e i).val = (e j).val ↔ i = j := ⟨
      fun h ↦ e.injective (Subtype.ext h), fun h ↦ congrArg (fun k ↦ (e k).val) h⟩
    simp only [he]
  have hsum (x : Fin d → ℝ) :
      (∑ i, ((∑ l, w i l * x l) ^ 2 - 1 / (d : ℝ))) =
        ∑ i ∈ S, ((∑ l, u i l * x l) ^ 2 - 1 / (d : ℝ)) := by
    rw [← Finset.sum_coe_sort S]
    exact Equiv.sum_comp e (fun q : S ↦ (∑ l, u q l * x l) ^ 2 - 1 / (d : ℝ))
  simpa only [hsum] using projected_energy_variance hd hS.card_pos μ hμ w hw hBound

theorem diagonal_variance_of_energy_power {d : ℕ} (hd : 0 < d) (μ : Measure (Fin d → ℝ))
    (hμ : OMA.S_mo_388606.RowLaw μ) (u : Fin d → Fin d → ℝ)
    (hu : ∀ i j, (∑ l, u i l * u j l) = if i = j then 1 else 0)
    {C η : ℝ} (hC : 0 ≤ C) (hη : η ≤ 2) (hBound : RowEnergyPowerBound C η) (c : Fin d → ℝ) :
    (∫ x, (∑ i, c i * ((∑ l, u i l * x l) ^ 2 - 1 / (d : ℝ))) ^ 2 ∂μ) ≤
      ((2 * C * (d : ℝ) ^ (1 - η / 2)) / (d : ℝ) ^ 2) * ∑ i, c i ^ 2 := by
  classical
  let Z (i : Fin d) (x : Fin d → ℝ) := (∑ l, u i l * x l) ^ 2 - 1 / (d : ℝ)
  let K (i j : Fin d) := ∫ x, Z i x * Z j x ∂μ
  let scale : ℝ := C * (d : ℝ) ^ (1 - η / 2) / (d : ℝ) ^ 2
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hZ (i : Fin d) : MemLp (Z i) 2 μ := centered_directional_sq_memLp hd μ hμ (u i)
  have hK (i j : Fin d) : Integrable (fun x ↦ Z i x * Z j x) μ := (hZ i).integrable_mul (hZ j)
  have hS (S : Finset (Fin d)) : MemLp (fun x ↦ ∑ j ∈ S, Z j x) 2 μ :=
    memLp_finsetSum S (fun j _ ↦ hZ j)
  have hVar (S : Finset (Fin d)) (hS : S.Nonempty) :
      (∫ x, (∑ j ∈ S, Z j x) ^ 2 ∂μ) ≤ C * (S.card : ℝ) ^ (2 - η) / (d : ℝ) ^ 2 :=
    subset_energy_variance hd μ hμ u hu hBound S hS
  have hSingle (i : Fin d) : (∫ x, Z i x ^ 2 ∂μ) ≤ C / (d : ℝ) ^ 2 := by
    simpa using hVar {i} (Finset.singleton_nonempty i)
  have hSubset (i : Fin d) (S : Finset (Fin d)) : |∑ j ∈ S, K i j| ≤ scale := by
    rcases S.eq_empty_or_nonempty with rfl | hs
    · simp [scale]; positivity
    have hSBound : (∫ x, (∑ j ∈ S, Z j x) ^ 2 ∂μ) ≤
        C * (d : ℝ) ^ (2 - η) / (d : ℝ) ^ 2 := by
      apply (hVar S hs).trans
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      apply mul_le_mul_of_nonneg_left _ hC
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast Fintype.card_fin d ▸ S.card_le_univ) (by linarith)
    have hEq : (∫ x, Z i x * (∑ j ∈ S, Z j x) ∂μ) = ∑ j ∈ S, K i j := by
      simp_rw [Finset.mul_sum, integral_finsetSum _ (fun j _ ↦ hK i j), K]
    have h := integral_mul_sq_le (hZ i) (hS S)
    rw [hEq] at h
    apply (sq_le_sq₀ (abs_nonneg _) (by dsimp [scale]; positivity)).mp
    rw [sq_abs]
    refine h.trans ((mul_le_mul (hSingle i) hSBound (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)).trans_eq ?_)
    dsimp [scale]
    rw [div_pow, mul_pow, ← Real.rpow_natCast ((d : ℝ) ^ (1 - η / 2)), ← Real.rpow_mul hd'.le,
      show (1 - η / 2) * (↑(2 : ℕ) : ℝ) = 2 - η by push_cast; ring]
    ring
  have hRow (i : Fin d) : (∑ j, |K i j|) ≤ 2 * scale := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ 0 ≤ K i j)]
    have hPos := hSubset i (Finset.univ.filter fun j ↦ 0 ≤ K i j)
    have hNeg := hSubset i (Finset.univ.filter fun j ↦ ¬ 0 ≤ K i j)
    have hp : (∑ j ∈ Finset.univ.filter (fun j ↦ 0 ≤ K i j), |K i j|) =
        ∑ j ∈ Finset.univ.filter (fun j ↦ 0 ≤ K i j), K i j := by
      exact Finset.sum_congr rfl fun j hj ↦ abs_of_nonneg (Finset.mem_filter.mp hj).2
    have hn : (∑ j ∈ Finset.univ.filter (fun j ↦ ¬ 0 ≤ K i j), |K i j|) =
        -(∑ j ∈ Finset.univ.filter (fun j ↦ ¬ 0 ≤ K i j), K i j) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j hj ↦ abs_of_neg (lt_of_not_ge (Finset.mem_filter.mp hj).2)
    rw [hp, hn]
    linarith only [(abs_le.mp hPos).2, (abs_le.mp hNeg).1]
  have hEq : (∫ x, (∑ i, c i * Z i x) ^ 2 ∂μ) = ∑ i, ∑ j, c i * c j * K i j := by
    have hterm (i j : Fin d) (x : Fin d → ℝ) :
        (c i * Z i x) * (c j * Z j x) = (c i * c j) * (Z i x * Z j x) := mul_mul_mul_comm ..
    have hI (i j : Fin d) := (hK i j).const_mul (c i * c j)
    simp_rw [pow_two, Finset.sum_mul_sum, hterm,
      integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hI i j)),
      integral_finsetSum _ (fun j _ ↦ hI _ j), integral_const_mul, K]
  change (∫ x, (∑ i, c i * Z i x) ^ 2 ∂μ) ≤ _
  rw [hEq]
  calc
    _ ≤ |∑ i, ∑ j, c i * c j * K i j| := le_abs_self _
    _ ≤ ∑ i, c i ^ 2 * ∑ j, |K i j| := abs_quadratic_form_le_rows c K (by
      intro i j
      simp only [K, mul_comm (Z i _)])
    _ ≤ ∑ i, c i ^ 2 * (2 * scale) :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hRow i) (sq_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; dsimp [scale]; ring

private theorem sum_diag_ite {d : ℕ} (f : (Fin d × Fin d) → ℝ) :
    (∑ p, if p.1 = p.2 then f p else 0) = ∑ i, f (i, i) := by
  rw [Fintype.sum_prod_type]
  simp

private theorem sum_diag_mul {d : ℕ} (a : ℝ) (f : (Fin d × Fin d) → ℝ) :
    (∑ p, (if p.1 = p.2 then a else 0) * f p) = a * ∑ i, f (i, i) := by
  simp_rw [ite_mul, zero_mul, sum_diag_ite, Finset.mul_sum]

theorem rowQuadraticVariance_of_energy_power {d : ℕ} (hd : 0 < d) (μ : Measure (Fin d → ℝ))
    (hμ : OMA.S_mo_388606.RowLaw μ) {C η : ℝ} (hC : 0 ≤ C) (hη : η ≤ 2)
    (hBound : RowEnergyPowerBound C η) : RowQuadraticVariance μ (2 * C * (d : ℝ) ^ (1 - η / 2)) := by
  intro v hv
  let M : Matrix (Fin d) (Fin d) ℝ := Matrix.of (fun i j ↦ v (i, j))
  have hM : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (by ext i j; exact hv j i)
  let U : Matrix (Fin d) (Fin d) ℝ := hM.eigenvectorUnitary
  let u (i j : Fin d) : ℝ := U j i
  let c := hM.eigenvalues
  have hu (i j : Fin d) : (∑ l, u i l * u j l) = if i = j then 1 else 0 := by
    have hU : star U * U = 1 := Unitary.coe_star_mul_self hM.eigenvectorUnitary
    have h := congrArg (fun A : Matrix (Fin d) (Fin d) ℝ ↦ A i j) hU
    simpa only [Matrix.mul_apply, Matrix.star_apply, star_trivial, Matrix.one_apply, u] using h
  have hDiag : M = U * Matrix.diagonal c * star U := by
    simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp, U, c] using hM.spectral_theorem
  have hEntry (i j : Fin d) : v (i, j) = ∑ l, c l * (u l i * u l j) := by
    change M i j = _
    rw [hDiag, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro l _
    rw [Matrix.mul_diagonal, Matrix.star_apply, star_trivial]
    dsimp [u]
    ring
  have hTrace : (∑ i, v (i, i)) = ∑ l, c l := by
    change (∑ i, M i i) = ∑ l, c l
    simpa only [Matrix.trace, Matrix.diag_apply, RCLike.ofReal_real_eq_id, id_eq, c] using hM.trace_eq_sum_eigenvalues
  have hNorm : (∑ l, c l ^ 2) = ∑ p, v p ^ 2 := by
    change (∑ l, hM.eigenvalues l ^ 2) = _
    rw [← trace_pow_eq_sum hM 2, pow_two, Fintype.sum_prod_type]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    change v (i, j) * v (j, i) = v (i, j) ^ 2
    rw [← hv i j, pow_two]
  have hForm (x : Fin d → ℝ) : centeredQuadratic v x =
      ∑ l, c l * ((∑ j, u l j * x j) ^ 2 - 1 / (d : ℝ)) := by
    have hunc : (∑ p, v p * (x p.1 * x p.2)) = ∑ l, c l * (∑ j, u l j * x j) ^ 2 := by
      calc
        _ = ∑ l, ∑ p : Fin d × Fin d, c l * ((u l p.1 * x p.1) * (u l p.2 * x p.2)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [hEntry, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = _ := by
          apply Finset.sum_congr rfl
          intro l _
          rw [← Finset.mul_sum, pow_two, Finset.sum_mul_sum, Fintype.sum_prod_type]
    unfold centeredQuadratic
    simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, ← Finset.sum_mul, sum_diag_ite, hTrace, hunc]
  simpa only [← hForm, hNorm] using diagonal_variance_of_energy_power hd μ hμ u hu hC hη hBound c

theorem rowEnergy_variance_of_quadratic {d : ℕ} (hd : 0 < d) {μ : Measure (Fin d → ℝ)}
    {C : ℝ} (hQ : RowQuadraticVariance μ C) :
    (∫ x, (rowEnergy x - 1) ^ 2 ∂μ) ≤ C / (d : ℝ) := by
  let v : (Fin d × Fin d) → ℝ := fun p ↦ if p.1 = p.2 then 1 else 0
  have hs : ∀ i j, v (i, j) = v (j, i) := by intro i j; simp [v, eq_comm]
  have hd' : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd : (0 : ℝ) < d).ne'
  have hv (x : Fin d → ℝ) : centeredQuadratic v x = rowEnergy x - 1 := by
    unfold centeredQuadratic v
    rw [sum_diag_mul, one_mul]
    simp [← pow_two, Finset.sum_sub_distrib, nsmul_eq_mul, hd', rowEnergy]
  have hv₂ : (∑ p, v p ^ 2) = (d : ℝ) := by
    have hz (p : Fin d × Fin d) : v p ^ 2 = if p.1 = p.2 then (1 : ℝ) else 0 := by
      unfold v
      split <;> norm_num
    simp only [hz, sum_diag_ite, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have h := hQ v hs
  simp_rw [hv, hv₂] at h
  convert h using 1
  field_simp

private theorem rowQuadraticVariance_all {d : ℕ} {μ : Measure (Fin d → ℝ)} {C : ℝ}
    (hC : 0 ≤ C) (hQ : RowQuadraticVariance μ C) (v : (Fin d × Fin d) → ℝ) :
    (∫ x, centeredQuadratic v x ^ 2 ∂μ) ≤ (C / (d : ℝ) ^ 2) * ∑ p, v p ^ 2 := by
  let w : (Fin d × Fin d) → ℝ := fun p ↦ (v p + v p.swap) / 2
  have hsym : ∀ i j, w (i, j) = w (j, i) := by intro i j; simp [w, add_comm]
  have hq (x : Fin d → ℝ) : centeredQuadratic w x = centeredQuadratic v x := by
    let f (p : Fin d × Fin d) := x p.1 * x p.2 - (if p.1 = p.2 then 1 / (d : ℝ) else 0)
    have hf (p : Fin d × Fin d) : f p.swap = f p := by simp [f, mul_comm, eq_comm]
    have hswap : (∑ p, v p.swap * f p) = ∑ p, v p * f p := by
      have h := Equiv.sum_comp (Equiv.prodComm (Fin d) (Fin d)) (fun p ↦ v p * f p)
      simpa only [Equiv.prodComm_apply, hf] using h
    change (∑ p, (v p + v p.swap) / 2 * f p) = ∑ p, v p * f p
    calc
      _ = ((∑ p, v p * f p) + ∑ p, v p.swap * f p) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
      _ = _ := by rw [hswap]; ring
  have hw : (∑ p, w p ^ 2) ≤ ∑ p, v p ^ 2 := by
    have hswap : (∑ p : Fin d × Fin d, v p.swap ^ 2) = ∑ p, v p ^ 2 :=
      Equiv.sum_comp (Equiv.prodComm (Fin d) (Fin d)) (fun p ↦ v p ^ 2)
    calc
      _ ≤ ∑ p, (v p ^ 2 + v p.swap ^ 2) / 2 := by
        apply Finset.sum_le_sum
        intro p _
        dsimp [w]
        nlinarith only [sq_nonneg (v p - v p.swap)]
      _ = _ := by rw [← Finset.sum_div, Finset.sum_add_distrib, hswap]; ring
  simpa only [hq] using (hQ w hsym).trans (mul_le_mul_of_nonneg_left hw (by positivity))

theorem liftRow_variance_of_quadratic {d : ℕ} (hd : 0 < d) {μ : Measure (Fin d → ℝ)}
    {C : ℝ} (hC : 0 ≤ C) (hQ : RowQuadraticVariance μ C) (v : (Fin d × Fin d) → ℝ) :
    (∫ x, (∑ p, v p * liftRow x p) ^ 2 ∂μ) ≤ (C / (d : ℝ) ^ 2) * ∑ p, v p ^ 2 := by
  let diag := ∑ i : Fin d, v (i, i)
  let a := diag / (d : ℝ)
  let q : (Fin d × Fin d) → ℝ := fun p ↦ if p.1 = p.2 then a else 0
  let w : (Fin d × Fin d) → ℝ := fun p ↦ v p - q p
  have hd' : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd : (0 : ℝ) < d).ne'
  have ha : a * (d : ℝ) = diag := div_mul_cancel₀ _ hd'
  have hq (x : Fin d → ℝ) : centeredQuadratic w x = ∑ p, v p * liftRow x p := by
    let f (p : Fin d × Fin d) := x p.1 * x p.2
    let F (p : Fin d × Fin d) := f p - (if p.1 = p.2 then 1 / (d : ℝ) else 0)
    have hs (t : ℝ) : (∑ p, v p * (if p.1 = p.2 then t else 0)) = t * diag := by
      simpa only [mul_comm (v _)] using sum_diag_mul t v
    have ht : (∑ i : Fin d, F (i, i)) = rowEnergy x - 1 := by
      simp [F, f, ← pow_two, Finset.sum_sub_distrib, rowEnergy, nsmul_eq_mul, hd']
    change (∑ p, (v p - q p) * F p) =
      ∑ p, v p * (f p - (if p.1 = p.2 then rowEnergy x / (d : ℝ) else 0))
    rw [show (∑ p, (v p - q p) * F p) = (∑ p, v p * F p) - ∑ p, q p * F p by
      simp only [sub_mul, Finset.sum_sub_distrib]]
    rw [show (∑ p, q p * F p) = a * ∑ i, F (i, i) from sum_diag_mul a F, ht]
    simp only [F, mul_sub, Finset.sum_sub_distrib, hs]
    dsimp [a]
    ring
  have hw : (∑ p, w p ^ 2) ≤ ∑ p, v p ^ 2 := by
    have hexpand : (∑ p, w p ^ 2) = (∑ p, v p ^ 2) - 2 * (∑ p, q p * v p) + ∑ p, q p * q p := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun _ _ ↦ by dsimp [w]; ring)
    rw [hexpand, show (∑ p, q p * v p) = a * diag from sum_diag_mul a v,
      show (∑ p, q p * q p) = a * ∑ i, q (i, i) from sum_diag_mul a q]
    simp only [q, if_pos rfl, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← ha]
    have hnon : 0 ≤ (d : ℝ) * a ^ 2 := by positivity
    nlinarith only [hnon]
  simpa only [hq] using (rowQuadraticVariance_all hC hQ w).trans
    (mul_le_mul_of_nonneg_left hw (by positivity))

theorem limits_of_lift_variance_rates {n d : ℕ → ℕ} {γ : ℝ}
    (hdim : ∀ k, 0 < n k ∧ 0 < d k) (hd : Tendsto d atTop atTop)
    (hRatio : Tendsto (fun k ↦ (n k : ℝ) / (d k : ℝ)) atTop (𝓝 γ))
    (μ : ∀ k, Measure (Fin (d k) → ℝ)) (hμ : ∀ k, OMA.S_mo_388606.RowLaw (μ k))
    {β V : ℕ → ℝ} (hβ : Tendsto (fun k ↦ (d k : ℝ) * β k) atTop (𝓝 0))
    (hCov : ∀ k (v : (Fin (d k) × Fin (d k)) → ℝ),
      (∫ x, (∑ p, v p * liftRow x p) ^ 2 ∂μ k) ≤ β k * ∑ p, v p ^ 2)
    (hV : Tendsto V atTop (𝓝 0)) {p : ℕ} (hp : 1 < p)
    (hVP : Tendsto (fun k ↦ (n k : ℝ) * V k ^ p) atTop (𝓝 0))
    (hE : ∀ k, (∫ x, (rowEnergy x - 1) ^ 2 ∂μ k) ≤ V k) :
    (∀ f : ℝ →ᵇ ℝ, ConvergesInProbability (n := n) μ
      (fun k X ↦ (∑ i, f (eigenvalues X i)) / (n k : ℝ)) (f 1)) ∧
    ConvergesInProbability (n := n) μ (fun _ X ↦ sInf (Set.range (eigenvalues X))) 1 := by
  let : ∀ k, IsProbabilityMeasure (μ k) := fun k ↦ (hμ k).1
  obtain ⟨K, hK, hMoment⟩ := rowLaw_uniform_directional_eighth
  have hLinear k := hMoment (hdim k).2 (μ k) (hμ k)
  have hNorm k := eighth_norm_of_linear_eighth (hdim k).2 (μ k) (hLinear k)
  have hVar (k : ℕ) : Integrable (fun x ↦ (rowEnergy x - 1) ^ 2) (μ k) ∧
      (∫ x, (rowEnergy x - 1) ^ 2 ∂μ k) ≤ V k := by
    refine ⟨?_, hE k⟩
    apply ((hNorm k).1.add (integrable_const (2 : ℝ))).mono'
      ((rowEnergy_continuous.sub continuous_const).pow 2).aestronglyMeasurable
    refine ae_of_all _ fun x ↦ ?_
    change ‖(rowEnergy x - 1) ^ 2‖ ≤ rowEnergy x ^ 4 + 2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith only [sq_nonneg (rowEnergy x ^ 2 - 1), sq_nonneg (rowEnergy x), rowEnergy_nonneg x]
  apply limits_of_lift_onesided_events hdim μ ?_ ?_ ?_ hd
  · exact lift_events_of_covariance_rate hdim hd hRatio μ hβ (by positivity) (fun k ↦ (hNorm k).1) hCov
      (fun k ↦ lift_pair_fourth_of_linear_eighth (hdim k).2 (μ k) (hLinear k))
  · exact rows_lower_tail_of_variance_rate hp hV hVP μ
      (fun k ↦ compactLogConcave_of_rowLaw (μ k) (hμ k)) hVar
  · exact rows_average_upper_tail_of_variance_rate (fun k ↦ (hdim k).1) hV μ hVar

theorem main_of_quadratic_variance
    (hQ : ∃ C : ℝ, 0 ≤ C ∧ ∀ {d : ℕ}, 0 < d → ∀ μ : Measure (Fin d → ℝ),
      OMA.S_mo_388606.RowLaw μ → RowQuadraticVariance μ C) :
    type_of% @OMA.S_mo_388606.main := by
  intro n d γ _ hdim _ hd hRatio μ hμ
  obtain ⟨C, hC, hQuad⟩ := hQ
  have hQk k := hQuad (hdim k).2 (μ k) (hμ k)
  have hV : Tendsto (fun k ↦ C / (d k : ℝ)) atTop (𝓝 0) := by
    simpa using mixed_rate_tendsto hd hRatio C 0 1 (by decide)
  have hVP : Tendsto (fun k ↦ (n k : ℝ) * (C / (d k : ℝ)) ^ 2) atTop (𝓝 0) := by
    simpa only [pow_one, Nat.reduceAdd, div_pow] using
      mixed_rate_tendsto hd hRatio (C ^ 2) 1 1 (by decide)
  have hβ : Tendsto (fun k ↦ (d k : ℝ) * (C / (d k : ℝ) ^ 2)) atTop (𝓝 0) := by
    convert hV using 1
    funext k
    have hdk : (d k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hdim k).2 : (0 : ℝ) < d k).ne'
    field_simp
  exact limits_of_lift_variance_rates hdim hd hRatio μ hμ hβ
    (fun k ↦ liftRow_variance_of_quadratic (hdim k).2 hC (hQk k)) hV (by decide : 1 < 2) hVP
    (fun k ↦ rowEnergy_variance_of_quadratic (hdim k).2 (hQk k))

theorem main_of_polynomial_quadratic_variance {C η : ℝ} (hC : 0 ≤ C) (hη : 0 < η)
    (hQ : ∀ {d : ℕ}, 0 < d → ∀ μ : Measure (Fin d → ℝ), OMA.S_mo_388606.RowLaw μ →
      RowQuadraticVariance μ (C * (d : ℝ) ^ (1 - η))) :
    type_of% @OMA.S_mo_388606.main := by
  intro n d γ _ hdim _ hd hRatio μ hμ
  let V (k : ℕ) := C * (d k : ℝ) ^ (-η)
  let β (k : ℕ) := (C * (d k : ℝ) ^ (1 - η)) / (d k : ℝ) ^ 2
  have hEq (k : ℕ) : C * (d k : ℝ) ^ (1 - η) / (d k : ℝ) = V k := by
    have hk : (0 : ℝ) < d k := Nat.cast_pos.mpr (hdim k).2
    dsimp [V]
    rw [sub_eq_add_neg, Real.rpow_add hk, Real.rpow_one]
    field_simp
  have hd' : Tendsto (fun k ↦ (d k : ℝ)) atTop atTop := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hd
  have hV : Tendsto V atTop (𝓝 0) := by
    simpa only [V, Function.comp_def, mul_zero] using ((tendsto_rpow_neg_atTop hη).comp hd').const_mul C
  have hβ : Tendsto (fun k ↦ (d k : ℝ) * β k) atTop (𝓝 0) := by
    convert hV using 1
    funext k
    rw [← hEq]
    dsimp [β]
    have hdk : (d k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hdim k).2 : (0 : ℝ) < d k).ne'
    field_simp
  obtain ⟨m, hm⟩ := exists_nat_gt η⁻¹
  let p := m + 2
  have hp : 1 < p := by dsimp [p]; omega
  have hpη : 0 < η * (p : ℝ) - 1 := by
    have hm' : 1 < (m : ℝ) * η := (inv_lt_iff_one_lt_mul₀ hη).mp hm
    rw [show (p : ℝ) = (m : ℝ) + 2 by simp [p]]
    nlinarith only [hm', hη]
  have hVP : Tendsto (fun k ↦ (n k : ℝ) * V k ^ p) atTop (𝓝 0) := by
    have h := (hRatio.mul ((tendsto_rpow_neg_atTop hpη).comp hd')).const_mul (C ^ p)
    have he (k : ℕ) : C ^ p * ((n k : ℝ) / (d k : ℝ) * (d k : ℝ) ^ (-(η * (p : ℝ) - 1))) =
        (n k : ℝ) * V k ^ p := by
      have hk : (0 : ℝ) < d k := Nat.cast_pos.mpr (hdim k).2
      dsimp [V]
      rw [mul_pow, ← Real.rpow_natCast ((d k : ℝ) ^ (-η)), ← Real.rpow_mul hk.le,
        show -(η * (p : ℝ) - 1) = 1 + (-η) * (p : ℝ) by ring, Real.rpow_add hk, Real.rpow_one]
      field_simp
    simpa only [Function.comp_def, he, mul_zero] using h
  have hQk k := hQ (hdim k).2 (μ k) (hμ k)
  exact limits_of_lift_variance_rates hdim hd hRatio μ hμ hβ
    (fun k ↦ liftRow_variance_of_quadratic (hdim k).2 (by positivity) (hQk k)) hV hp hVP
    (fun k ↦ (rowEnergy_variance_of_quadratic (hdim k).2 (hQk k)).trans_eq (hEq k))

def EuclideanQuadraticVarianceBound (C : ℝ) : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ ν : Measure (EuclideanSpace ℝ (Fin d)),
    IsProbabilityMeasure ν → CompactLogConcave ν →
    (∀ i : Fin d, Integrable (fun x ↦ x i) ν ∧ (∫ x, x i ∂ν) = 0) →
    (∀ i j : Fin d, Integrable (fun x ↦ x i * x j) ν ∧
      (∫ x, x i * x j ∂ν) = if i = j then 1 else 0) →
    ∀ M : Matrix (Fin d) (Fin d) ℝ, M.IsSymm →
      ProbabilityTheory.variance (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ i, ∑ j, M i j * x i * x j) ν ≤
        C * (M * M).trace

def EuclideanEnergyPowerBound (C η : ℝ) : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ ν : Measure (EuclideanSpace ℝ (Fin d)),
    IsProbabilityMeasure ν → CompactLogConcave ν →
    (∀ i : Fin d, Integrable (fun x ↦ x i) ν ∧ (∫ x, x i ∂ν) = 0) →
    (∀ i j : Fin d, Integrable (fun x ↦ x i * x j) ν ∧
      (∫ x, x i * x j ∂ν) = if i = j then 1 else 0) →
    ProbabilityTheory.variance (fun x ↦ ‖x‖ ^ 2) ν ≤ C * (d : ℝ) ^ (2 - η)

open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem tendsto_matrix_whitening {d : ℕ} {S : ℕ → Matrix (Fin d) (Fin d) ℝ}
    (hS : Tendsto S atTop (𝓝 1)) (hpos : ∀ᶠ R in atTop, (S R).PosSemidef) :
    Tendsto (fun R ↦ CFC.sqrt ((S R)⁻¹)) atTop (𝓝 1) ∧
      ∀ᶠ R in atTop, CFC.sqrt ((S R)⁻¹) * S R * (CFC.sqrt ((S R)⁻¹))ᵀ = 1 := by
  have hinvCont : ContinuousAt (fun A : Matrix (Fin d) (Fin d) ℝ ↦ A⁻¹) 1 := by
    apply continuousAt_matrix_inv
    rw [Matrix.det_one]
    exact (NormedRing.inverse_continuousAt (1 : ℝˣ))
  have hinv : Tendsto (fun R ↦ (S R)⁻¹) atTop (𝓝 1) := by
    simpa only [Function.comp_def, inv_one] using hinvCont.tendsto.comp hS
  have hsqrt := (CFC.continuousOn_sqrt (A := Matrix (Fin d) (Fin d) ℝ)) 1
    (show (0 : Matrix (Fin d) (Fin d) ℝ) ≤ 1 by exact zero_le_one)
  refine ⟨?_, ?_⟩
  · have hWithin : Tendsto (fun R ↦ (S R)⁻¹) atTop (𝓝[{A | 0 ≤ A}] 1) :=
      tendsto_nhdsWithin_iff.mpr ⟨hinv, hpos.mono fun R h ↦ h.inv.nonneg⟩
    simpa only [Function.comp_def, CFC.sqrt_one] using hsqrt.tendsto.comp hWithin
  · have hdet : Tendsto (fun R ↦ (S R).det) atTop (𝓝 1) := by
      simpa only [Function.comp_def, id_eq, Matrix.det_one] using continuous_id.matrix_det.continuousAt.tendsto.comp hS
    filter_upwards [hdet.eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)), hpos] with R hR hSR
    let T := CFC.sqrt ((S R)⁻¹)
    have hT : T.PosSemidef := (CFC.sqrt_nonneg _).posSemidef
    have hT2 : T * T = (S R)⁻¹ := CFC.sqrt_mul_sqrt_self _ hSR.inv.nonneg
    have hRunit : IsUnit (S R).det := isUnit_iff_ne_zero.mpr hR.ne'
    have hcomm : Commute T (S R) := by
      have h := ((Commute.refl T).mul_right (Commute.refl T)).eq
      rw [hT2] at h
      change T * S R = S R * T
      calc
        T * S R = S R * ((S R)⁻¹ * T) * S R := by
          rw [← mul_assoc (S R), Matrix.mul_nonsing_inv _ hRunit, one_mul]
        _ = S R * (T * (S R)⁻¹) * S R := by rw [h]
        _ = S R * T := by
          rw [mul_assoc, mul_assoc T, Matrix.nonsing_inv_mul _ hRunit, mul_one]
    change T * S R * Tᵀ = 1
    have hsym : Tᵀ = T := Matrix.isHermitian_iff_isSymm.mp hT.isHermitian
    rw [hsym, hcomm.eq, mul_assoc, hT2, Matrix.mul_nonsing_inv _ hRunit]

private noncomputable def matrixEuclideanCLM (d : ℕ) :
    Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
  LinearMap.toContinuousLinearMap.toLinearMap.comp Matrix.toEuclideanLin.toLinearMap

private theorem matrixEuclideanCLM_apply {d : ℕ} (T : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    matrixEuclideanCLM d T x i = ∑ j, T i j * x j := rfl

private theorem euclidean_memLp_four_of_logConcave {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hLC : CompactLogConcave μ)
    (hCov : ∀ i j : Fin d, Integrable (fun x ↦ x i * x j) μ ∧
      (∫ x, x i * x j ∂μ) = if i = j then 1 else 0) :
    MemLp (id : EuclideanSpace ℝ (Fin d) → _) 4 μ := by
  obtain ⟨K, hK, hMom⟩ := CompactLogConcave.uniform_moments 4
  apply MemLp.of_eval_piLp
  intro i
  let f := EuclideanSpace.proj i (𝕜 := ℝ) (ι := Fin d)
  let ν := μ.map f
  let : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map f.continuous.measurable.aemeasurable
  have hf : AEMeasurable f μ := f.continuous.measurable.aemeasurable
  have hs : Continuous (fun t : ℝ ↦ t ^ 2) := by fun_prop
  have hn : Continuous (fun t : ℝ ↦ ‖t‖ ^ 4) := by fun_prop
  have hI : Integrable (fun t : ℝ ↦ t ^ 2) ν := by
    rw [integrable_map_measure hs.aestronglyMeasurable hf]
    simpa [f, pow_two, Function.comp_def] using (hCov i i).1
  have hM : (∫ t : ℝ, t ^ 2 ∂ν) ≤ 1 := by
    rw [integral_map hf hs.aestronglyMeasurable]
    simpa [f, pow_two] using le_of_eq (hCov i i).2
  have h4 := (hMom ν (hLC.map f) hI hM).1
  rw [integrable_map_measure hn.aestronglyMeasurable hf] at h4
  apply (integrable_norm_rpow_iff (p := 4) f.continuous.aestronglyMeasurable (by norm_num) (by simp)).mp
  simpa [Function.comp_def] using h4

private theorem integrable_cond_of_integrable {E G : Type*} [MeasurableSpace E]
    [NormedAddCommGroup G] {μ : Measure E} {B : Set E} {f : E → G} (hf : Integrable f μ) :
    Integrable f (ProbabilityTheory.cond μ B) := by
  by_cases hB : μ B = 0
  · rw [ProbabilityTheory.cond_eq_zero_of_meas_eq_zero hB]
    exact integrable_zero_measure
  · exact hf.restrict.smul_measure (ENNReal.inv_ne_top.mpr hB)

private theorem integral_centered_coord_pair {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] (hMean : ∀ i, Integrable (fun x ↦ x i) μ)
    {i j : Fin d} (hPair : Integrable (fun x ↦ x i * x j) μ) :
    let a := ∫ x, x ∂μ
    Integrable (fun x ↦ (x - a) i * (x - a) j) μ ∧
      (∫ x, (x - a) i * (x - a) j ∂μ) = (∫ x, x i * x j ∂μ) - a i * a j := by
  intro a
  have ha (k : Fin d) : a k = ∫ x, x k ∂μ := eval_integral_piLp hMean k
  have hEq (x : EuclideanSpace ℝ (Fin d)) : (x - a) i * (x - a) j =
      x i * x j - x i * a j - x j * a i + a i * a j := by
    change (x i - a i) * (x j - a j) = _
    ring
  have hi := (hMean i).mul_const (a j)
  have hj := (hMean j).mul_const (a i)
  have hsub : Integrable (fun x ↦ x i * x j - x i * a j) μ := hPair.sub hi
  have hsub' : Integrable (fun x ↦ x i * x j - x i * a j - x j * a i) μ := hsub.sub hj
  refine ⟨?_, ?_⟩
  · simp_rw [hEq]
    exact hsub'.add (integrable_const _)
  · simp_rw [hEq]
    rw [integral_add hsub' (integrable_const _), integral_sub hsub hj,
      integral_sub hPair hi, integral_mul_const, integral_mul_const, integral_const,
      probReal_univ, one_smul, ← ha i, ← ha j]
    ring

private theorem secondMomentMatrix_mulVec {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (μ : Measure Ω) (Y : Ω → J → ℝ) (T : Matrix J J ℝ)
    (hPair : ∀ p q, Integrable (fun x ↦ Y x p * Y x q) μ) :
    (∀ i j, Integrable (fun x ↦ (T *ᵥ Y x) i * (T *ᵥ Y x) j) μ) ∧
      secondMomentMatrix μ (fun x ↦ T *ᵥ Y x) = T * secondMomentMatrix μ Y * Tᵀ := by
  have hEq (x : Ω) (i j : J) : (T *ᵥ Y x) i * (T *ᵥ Y x) j =
      ∑ p, ∑ q, (T i p * T j q) * (Y x p * Y x q) := by
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul_sum, mul_mul_mul_comm]
  have hIntegrable (i j p : J) : Integrable (fun x ↦ ∑ q, (T i p * T j q) * (Y x p * Y x q)) μ :=
    integrable_finsetSum _ fun q _ ↦ (hPair p q).const_mul _
  refine ⟨fun i j ↦ ?_, ?_⟩
  · simp_rw [hEq]
    exact integrable_finsetSum _ fun p _ ↦ hIntegrable i j p
  · ext i j
    simp only [secondMomentMatrix, Matrix.of_apply]
    simp_rw [hEq, integral_finsetSum _ (fun p _ ↦ hIntegrable i j p),
      integral_finsetSum _ (fun q _ ↦ (hPair _ q).const_mul _), integral_const_mul]
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    ring

private theorem tendsto_integral_whitened_cond {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] {T : ℕ → E →L[ℝ] E} {a : ℕ → E}
    (hT : Tendsto T atTop (𝓝 (ContinuousLinearMap.id ℝ E))) (ha : Tendsto a atTop (𝓝 0))
    {f : E → ℝ} (hf : Continuous f) {p : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (hGrowth : ∀ x, ‖f x‖ ≤ K * (‖x‖ + 1) ^ p)
    (hInt : Integrable (fun x : E ↦ (‖x‖ + 1) ^ p) μ) :
    Tendsto (fun R : ℕ ↦ ∫ x, f (T R (x - a R))
      ∂(ProbabilityTheory.cond μ (Metric.closedBall 0 (R : ℝ)))) atTop (𝓝 (∫ x, f x ∂μ)) := by
  have hb : ∀ᶠ R in atTop, ‖T R‖ < 2 := hT.norm.eventually
    (gt_mem_nhds (ContinuousLinearMap.norm_id_le.trans_lt (by norm_num)))
  have ha' : ∀ᶠ R in atTop, ‖a R‖ < 1 := ha.norm.eventually (by simpa using gt_mem_nhds zero_lt_one)
  apply tendsto_integral_cond_closedBall_of_dominated μ (fun x ↦ (K * 3 ^ p) * (‖x‖ + 1) ^ p)
    (hInt.const_mul _)
  · exact Eventually.of_forall fun R ↦ (show Continuous (fun x ↦ f (T R (x - a R))) by fun_prop).aestronglyMeasurable
  · filter_upwards [hb, ha'] with R hR hRa
    refine ae_of_all _ fun x ↦ (hGrowth _).trans ?_
    have hnorm : ‖T R (x - a R)‖ ≤ 2 * (‖x‖ + 1) :=
      ((T R).le_opNorm _).trans (mul_le_mul hR.le
        ((norm_sub_le _ _).trans (add_le_add_right hRa.le _)) (norm_nonneg _) (by norm_num))
    have hnorm' : ‖T R (x - a R)‖ + 1 ≤ 3 * (‖x‖ + 1) := by linarith [norm_nonneg x]
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hnorm' _) hK
  · refine ae_of_all _ fun x ↦ hf.continuousAt.tendsto.comp ?_
    have hEval : Continuous (fun z : (E →L[ℝ] E) × E ↦ z.1 z.2) := continuous_fst.clm_apply continuous_snd
    have hx : Tendsto (fun R ↦ x - a R) atTop (𝓝 (x - 0)) := tendsto_const_nhds.sub ha
    have h := hEval.continuousAt.tendsto.comp (hT.prodMk_nhds hx)
    simpa only [Function.comp_def, ContinuousLinearMap.id_apply, sub_zero] using h

def CompactEuclideanEnergyPowerBound (C η : ℝ) : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ ν : Measure (EuclideanSpace ℝ (Fin d)),
    IsProbabilityMeasure ν → CompactLogConcave ν → IsCompact ν.support →
    (∀ i : Fin d, Integrable (fun x ↦ x i) ν ∧ (∫ x, x i ∂ν) = 0) →
    (∀ i j : Fin d, Integrable (fun x ↦ x i * x j) ν ∧
      (∫ x, x i * x j ∂ν) = if i = j then 1 else 0) →
    ProbabilityTheory.variance (fun x ↦ ‖x‖ ^ 2) ν ≤ C * (d : ℝ) ^ (2 - η)

private theorem variance_energy_eq_integral {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hCov : ∀ i j : Fin d, Integrable (fun x ↦ x i * x j) μ ∧
      (∫ x, x i * x j ∂μ) = if i = j then 1 else 0) :
    ProbabilityTheory.variance (fun x ↦ ‖x‖ ^ 2) μ = ∫ x, (‖x‖ ^ 2 - (d : ℝ)) ^ 2 ∂μ := by
  rw [ProbabilityTheory.variance_eq_integral (by fun_prop)]
  have hI (i : Fin d) : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (x i) ^ 2) μ := by
    simpa [pow_two] using (hCov i i).1
  have hv (i : Fin d) : (∫ x : EuclideanSpace ℝ (Fin d), (x i) ^ 2 ∂μ) = 1 := by
    simpa [pow_two] using (hCov i i).2
  have hMeanEnergy : (∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ 2 ∂μ) = d := by
    simp_rw [EuclideanSpace.real_norm_sq_eq, integral_finsetSum _ (fun i _ ↦ hI i), hv]
    simp
  rw [hMeanEnergy]

open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem euclideanEnergyPowerBound_of_compact {C η : ℝ}
    (hBound : CompactEuclideanEnergyPowerBound C η) : EuclideanEnergyPowerBound C η := by
  intro d hd μ hProb hLC hMean hCov
  let E := EuclideanSpace ℝ (Fin d)
  let B (R : ℕ) := Metric.closedBall (0 : E) (R : ℝ)
  let ν (R : ℕ) := ProbabilityTheory.cond μ (B R)
  let a (R : ℕ) : E := ∫ x, x ∂ν R
  let Y (R : ℕ) (x : E) : Fin d → ℝ := fun i ↦ (x - a R) i
  let S (R : ℕ) := secondMomentMatrix (ν R) (Y R)
  let T (R : ℕ) : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt ((S R)⁻¹)
  let L (R : ℕ) := matrixEuclideanCLM d (T R)
  let F (R : ℕ) (x : E) := L R (x - a R)
  let ρ (R : ℕ) := (ν R).map (F R)
  have hContinuous (R : ℕ) : Continuous (F R) := (L R).continuous.comp (continuous_id.sub continuous_const)
  have hmass : ∀ᶠ R in atTop, μ (B R) ≠ 0 := (tendsto_closedBall_mass μ).eventually
    (isOpen_ne.mem_nhds (show (1 : ℝ≥0∞) ≠ 0 by simp))
  have hInt : Integrable (id : E → E) μ := Integrable.of_eval_piLp (fun i ↦ (hMean i).1)
  have hMean0 : (∫ x, x ∂μ) = (0 : E) := by
    ext i
    rw [eval_integral_piLp (fun i ↦ (hMean i).1), (hMean i).2]
    rfl
  have ha : Tendsto a atTop (𝓝 0) := by
    simpa only [id_eq, hMean0] using tendsto_integral_cond_closedBall μ hInt
  have hIntR (R : ℕ) : Integrable (id : E → E) (ν R) := integrable_cond_of_integrable hInt
  have hMeanR (R : ℕ) (i : Fin d) : Integrable (fun x : E ↦ x i) (ν R) :=
    integrable_cond_of_integrable (hMean i).1
  have hPairR (R : ℕ) (i j : Fin d) : Integrable (fun x : E ↦ x i * x j) (ν R) :=
    integrable_cond_of_integrable (hCov i j).1
  have hCP (R : ℕ) (hR : μ (B R) ≠ 0) (i j : Fin d) := by
    letI : IsProbabilityMeasure (ν R) := ProbabilityTheory.cond_isProbabilityMeasure hR
    exact integral_centered_coord_pair (hMeanR R) (hPairR R i j)
  have hS : Tendsto S atTop (𝓝 1) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    have hraw := tendsto_integral_cond_closedBall μ (hCov i j).1
    have hcoord (i : Fin d) : Tendsto (fun R ↦ a R i) atTop (𝓝 0) := by
      have h := (EuclideanSpace.proj i (𝕜 := ℝ)).continuous.continuousAt.tendsto.comp ha
      rw [map_zero] at h
      exact h
    have hai := hcoord i
    have haj := hcoord j
    have hlim := hraw.sub (hai.mul haj)
    rw [(hCov i j).2] at hlim
    simpa only [Function.comp_def, mul_zero,
      sub_zero, Matrix.one_apply] using hlim.congr' (by
        filter_upwards [hmass] with R hR
        exact (hCP R hR i j).2.symm)
  have hPos : ∀ᶠ R in atTop, (S R).PosSemidef := hmass.mono fun R hR ↦
    secondMomentMatrix_posSemidef (ν R) (Y R) (fun i j ↦ (hCP R hR i j).1)
  obtain ⟨hT, hWhite⟩ := tendsto_matrix_whitening hS hPos
  have hL : Tendsto L atTop (𝓝 (ContinuousLinearMap.id ℝ E)) := by
    have hone : matrixEuclideanCLM d (1 : Matrix (Fin d) (Fin d) ℝ) = ContinuousLinearMap.id ℝ E := by
      apply ContinuousLinearMap.ext
      intro x
      ext i
      rw [matrixEuclideanCLM_apply, ContinuousLinearMap.id_apply]
      simp [Matrix.one_apply, ite_mul]
    simpa only [hone, Function.comp_def] using
      (matrixEuclideanCLM d).continuous_of_finiteDimensional.continuousAt.tendsto.comp hT
  have h4 := euclidean_memLp_four_of_logConcave μ hLC hCov
  have hI4 : Integrable (fun x : E ↦ (‖x‖ + 1) ^ 4) μ := by
    have h := (h4.norm.add (memLp_const (1 : ℝ))).integrable_norm_pow (p := 4) (by decide)
    refine h.congr (ae_of_all _ fun x ↦ ?_)
    change ‖‖x‖ + (1 : ℝ)‖ ^ 4 = (‖x‖ + 1) ^ 4
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  let f (x : E) : ℝ := (‖x‖ ^ 2 - (d : ℝ)) ^ 2
  have hf : Continuous f := by unfold f; fun_prop
  have hGrowth (x : E) : ‖f x‖ ≤ (1 + (d : ℝ)) ^ 2 * (‖x‖ + 1) ^ 4 := by
    have hNorm := norm_nonneg x
    have hD : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
    have hSq : ‖x‖ ^ 2 + (d : ℝ) ≤ (1 + (d : ℝ)) * (‖x‖ + 1) ^ 2 := by
      have h := mul_nonneg hD (show 0 ≤ ‖x‖ ^ 2 + 2 * ‖x‖ by positivity)
      nlinarith only [h, hNorm]
    have hAbs : |‖x‖ ^ 2 - (d : ℝ)| ≤ ‖x‖ ^ 2 + d := abs_le.mpr ⟨by linarith [sq_nonneg ‖x‖], by linarith⟩
    change |(‖x‖ ^ 2 - (d : ℝ)) ^ 2| ≤ _
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs, show (4 : ℕ) = 2 * 2 by decide,
      pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hAbs.trans hSq) _
  have hLimit := tendsto_integral_whitened_cond μ hL ha hf (by positivity) hGrowth hI4
  rw [variance_energy_eq_integral hCov]
  apply le_of_tendsto hLimit
  filter_upwards [hmass, hWhite] with R hR hW
  let : IsProbabilityMeasure (ν R) := ProbabilityTheory.cond_isProbabilityMeasure hR
  have hm : AEMeasurable (F R) (ν R) := (hContinuous R).measurable.aemeasurable
  have hProb' : IsProbabilityMeasure (ρ R) := Measure.isProbabilityMeasure_map hm
  have hLC' : CompactLogConcave (ρ R) := by
    have h := (hLC.cond (convex_closedBall _ _) Metric.isClosed_closedBall hR).map_affine (L R) (-L R (a R))
    simpa [F, ρ, ν, map_sub, sub_eq_add_neg] using h
  have hCompact' : IsCompact (ρ R).support := by
    have hK : IsCompact (F R '' B R) := (isCompact_closedBall _ _).image (hContinuous R)
    apply hK.of_isClosed_subset Measure.isClosed_support
    apply Measure.support_subset_of_isClosed hK.isClosed
    exact (ae_map_iff hm hK.measurableSet).mpr <|
      (ProbabilityTheory.ae_cond_mem Metric.isClosed_closedBall.measurableSet).mono fun x hx ↦ ⟨x, hx, rfl⟩
  have hIntX : Integrable (fun x : E ↦ x) (ν R) := hIntR R
  have hIntF : Integrable (F R) (ν R) := (L R).integrable_comp (hIntX.sub (integrable_const (a R)))
  have hIntF0 : (∫ x, F R x ∂ν R) = 0 := by
    rw [show (∫ x, F R x ∂ν R) = L R (∫ x, x - a R ∂ν R) from
      (L R).integral_comp_comm (hIntX.sub (integrable_const _))]
    rw [integral_sub hIntX (integrable_const _), integral_const, probReal_univ,
      one_smul]
    change L R (a R - a R) = 0
    simp
  have hcoord (i : Fin d) : Continuous (fun x : E ↦ x i) := (EuclideanSpace.proj i).continuous
  have hMean' (i : Fin d) : Integrable (fun x : E ↦ x i) (ρ R) ∧ (∫ x : E, x i ∂ρ R) = 0 := by
    refine ⟨(integrable_map_measure (hcoord i).aestronglyMeasurable hm).mpr (hIntF.eval_piLp i), ?_⟩
    rw [integral_map hm (hcoord i).aestronglyMeasurable, ← eval_integral_piLp (hIntF.eval_piLp) i, hIntF0]
    rfl
  obtain ⟨hIntPair, hPairEq⟩ := secondMomentMatrix_mulVec (ν R) (Y R) (T R) (fun i j ↦ (hCP R hR i j).1)
  have hCov' (i j : Fin d) : Integrable (fun x : E ↦ x i * x j) (ρ R) ∧
      (∫ x : E, x i * x j ∂ρ R) = if i = j then 1 else 0 := by
    have hc : AEStronglyMeasurable (fun x : E ↦ x i * x j) (ρ R) :=
      ((hcoord i).mul (hcoord j)).aestronglyMeasurable
    refine ⟨(integrable_map_measure hc hm).mpr (hIntPair i j), ?_⟩
    rw [integral_map hm hc]
    change secondMomentMatrix (ν R) (fun x ↦ T R *ᵥ Y R x) i j = _
    rw [hPairEq, ← show S R = secondMomentMatrix (ν R) (Y R) from rfl, hW, Matrix.one_apply]
  rw [← integral_map hm hf.aestronglyMeasurable, ← variance_energy_eq_integral hCov']
  exact hBound hd (ρ R) hProb' hLC' hCompact' hMean' hCov'

noncomputable def euclideanStandardization (d : ℕ) :
    (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  Real.sqrt (d : ℝ) • (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.toContinuousLinearMap

theorem euclideanStandardization_apply {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    euclideanStandardization d x i = Real.sqrt (d : ℝ) * x i := rfl

theorem euclideanStandardization_isotropic {d : ℕ} (hd : 0 < d) {μ : Measure (Fin d → ℝ)}
    (hμ : OMA.S_mo_388606.RowLaw μ) :
    let ν := μ.map (euclideanStandardization d)
    IsProbabilityMeasure ν ∧ CompactLogConcave ν ∧
      (∀ i : Fin d, Integrable (fun x ↦ x i) ν ∧ (∫ x, x i ∂ν) = 0) ∧
      (∀ i j : Fin d, Integrable (fun x ↦ x i * x j) ν ∧
        (∫ x, x i * x j ∂ν) = if i = j then 1 else 0) := by
  let : IsProbabilityMeasure μ := hμ.1
  let f := euclideanStandardization d
  let ν := μ.map f
  have hf := f.continuous.measurable.aemeasurable (μ := μ)
  let : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hf
  have hLC : CompactLogConcave ν := (compactLogConcave_of_rowLaw μ hμ).map f
  have hcoord (i : Fin d) : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) :=
    (EuclideanSpace.proj i).continuous
  have hd' : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd : (0 : ℝ) < d).ne'
  have hF (x : Fin d → ℝ) (i : Fin d) : f x i = Real.sqrt (d : ℝ) * x i :=
    euclideanStandardization_apply x i
  have hProd (x : Fin d → ℝ) (i j : Fin d) : f x i * f x j = (d : ℝ) * (x i * x j) := by
    rw [hF, hF, mul_mul_mul_comm, ← pow_two, Real.sq_sqrt (Nat.cast_nonneg d)]
  have hMean (i : Fin d) : Integrable (fun y ↦ y i) ν ∧ (∫ y, y i ∂ν) = 0 := by
    refine ⟨?_, ?_⟩
    · apply (integrable_map_measure (hcoord i).aestronglyMeasurable hf).mpr
      change Integrable (fun x ↦ f x i) μ
      simp_rw [hF]
      exact (hμ.2.2.1 i).1.const_mul _
    · rw [integral_map hf (hcoord i).aestronglyMeasurable]
      simp_rw [hF, integral_const_mul, (hμ.2.2.1 i).2, mul_zero]
  have hCov (i j : Fin d) : Integrable (fun y ↦ y i * y j) ν ∧
      (∫ y, y i * y j ∂ν) = if i = j then 1 else 0 := by
    have hmeas : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin d) ↦ y i * y j) ν :=
      ((hcoord i).mul (hcoord j)).aestronglyMeasurable
    refine ⟨?_, ?_⟩
    · apply (integrable_map_measure hmeas hf).mpr
      change Integrable (fun x ↦ f x i * f x j) μ
      simp_rw [hProd]
      exact (hμ.2.2.2 i j).1.const_mul _
    · rw [integral_map hf hmeas]
      simp_rw [hProd, integral_const_mul, (hμ.2.2.2 i j).2]
      split <;> simp [hd']
  exact ⟨inferInstance, hLC, hMean, hCov⟩

theorem rowEnergyPowerBound_of_euclidean {C η : ℝ} (hBound : EuclideanEnergyPowerBound C η) :
    RowEnergyPowerBound C η := by
  intro d hd μ hμ
  let f := euclideanStandardization d
  let ν := μ.map f
  obtain ⟨hProb, hLC, hMean, hCov⟩ := euclideanStandardization_isotropic hd hμ
  have hf := f.continuous.measurable.aemeasurable (μ := μ)
  have hI (i : Fin d) : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ (y i) ^ 2) ν := by
    simpa only [pow_two] using (hCov i i).1
  have hCoordEnergy (i : Fin d) : (∫ y : EuclideanSpace ℝ (Fin d), (y i) ^ 2 ∂ν) = 1 := by
    have hi : (∫ y : EuclideanSpace ℝ (Fin d), y i * y i ∂ν) = if i = i then 1 else 0 :=
      (hCov i i).2
    simpa only [pow_two, if_pos rfl, if_true] using hi
  have hMeanEnergy : (∫ y : EuclideanSpace ℝ (Fin d), ‖y‖ ^ 2 ∂ν) = d := by
    simp_rw [EuclideanSpace.real_norm_sq_eq, integral_finsetSum _ (fun i _ ↦ hI i), hCoordEnergy]
    simp
  have hEnergy (x : Fin d → ℝ) : ‖f x‖ ^ 2 - (d : ℝ) = (d : ℝ) * (rowEnergy x - 1) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [f, euclideanStandardization_apply, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), ← Finset.mul_sum]
    unfold rowEnergy
    ring
  have h := hBound hd ν hProb hLC hMean hCov
  have hMeasEnergy : AEMeasurable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) ν :=
    (continuous_norm.pow 2).measurable.aemeasurable
  have hMeas : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin d) ↦ (‖y‖ ^ 2 - (d : ℝ)) ^ 2) ν :=
    (((continuous_norm.pow 2).sub continuous_const).pow 2).aestronglyMeasurable
  rw [ProbabilityTheory.variance_eq_integral hMeasEnergy,
    hMeanEnergy, integral_map hf hMeas] at h
  simp_rw [hEnergy, mul_pow, integral_const_mul] at h
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [sub_eq_add_neg, Real.rpow_add hd', Real.rpow_ofNat] at h
  exact (mul_le_mul_iff_right₀ (sq_pos_of_pos hd')).mp (by simpa only [mul_assoc, mul_comm, mul_left_comm] using h)

theorem rowQuadraticVariance_of_euclidean {d : ℕ} (hd : 0 < d) {μ : Measure (Fin d → ℝ)}
    (hμ : OMA.S_mo_388606.RowLaw μ) {C : ℝ} (hBound : EuclideanQuadraticVarianceBound C) :
    RowQuadraticVariance μ C := by
  let f := euclideanStandardization d
  let ν := μ.map f
  obtain ⟨hProb, hLC, hMean, hCov⟩ := euclideanStandardization_isotropic hd hμ
  have hf := f.continuous.measurable.aemeasurable (μ := μ)
  have hcoord (i : Fin d) : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) :=
    (EuclideanSpace.proj i).continuous
  have hd' : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd : (0 : ℝ) < d).ne'
  have hProd (x : Fin d → ℝ) (i j : Fin d) : f x i * f x j = (d : ℝ) * (x i * x j) := by
    change (euclideanStandardization d x i) * (euclideanStandardization d x j) = _
    rw [euclideanStandardization_apply, euclideanStandardization_apply, mul_mul_mul_comm,
      ← pow_two, Real.sq_sqrt (Nat.cast_nonneg d)]
  intro v hv
  let M : Matrix (Fin d) (Fin d) ℝ := Matrix.of (fun i j ↦ v (i, j))
  have hM : M.IsSymm := by ext i j; exact hv j i
  have hTrace : (M * M).trace = ∑ p, v p ^ 2 := by
    rw [Fintype.sum_prod_type, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    change v (i, j) * v (j, i) = v (i, j) ^ 2
    rw [← hv i j, pow_two]
  let q (y : EuclideanSpace ℝ (Fin d)) := ∑ p : Fin d × Fin d, v p * (y p.1 * y p.2)
  have hQFun (y : EuclideanSpace ℝ (Fin d)) : (∑ i, ∑ j, M i j * y i * y j) = q y := by
    unfold q
    rw [Fintype.sum_prod_type]
    simp [M, mul_assoc]
  have hV := hBound hd ν hProb hLC hMean hCov M hM
  simp_rw [hQFun, hTrace] at hV
  have hQi (p : Fin d × Fin d) : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ v p * (y p.1 * y p.2)) ν :=
    (hCov p.1 p.2).1.const_mul _
  have hQCont : Continuous q := continuous_finsetSum _ (fun p _ ↦
    continuous_const.mul ((hcoord p.1).mul (hcoord p.2)))
  have hCovInt (p : Fin d × Fin d) : (∫ y : EuclideanSpace ℝ (Fin d), y p.1 * y p.2 ∂ν) =
      if p.1 = p.2 then 1 else 0 := (hCov p.1 p.2).2
  have hMeanQ : (∫ y, q y ∂ν) = ∑ i, v (i, i) := by
    unfold q
    simp_rw [integral_finsetSum _ (fun p _ ↦ hQi p), integral_const_mul, hCovInt,
      mul_ite, mul_one, mul_zero, sum_diag_ite]
  have hCent (x : Fin d → ℝ) : q (f x) - (∫ y, q y ∂ν) = (d : ℝ) * centeredQuadratic v x := by
    have he (y : EuclideanSpace ℝ (Fin d)) : q y - (∑ i, v (i, i)) =
        ∑ p : Fin d × Fin d, v p * (y p.1 * y p.2 - (if p.1 = p.2 then 1 else 0)) := by
      simp only [q, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, sum_diag_ite]
    rw [hMeanQ, he, centeredQuadratic, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [hProd]
    by_cases hp : p.1 = p.2
    · simp only [hp, if_true]
      field_simp
    · simp only [hp, if_false, sub_zero]
      ring
  have hSqMeas : AEStronglyMeasurable (fun y ↦ (q y - ∫ z, q z ∂ν) ^ 2) ν :=
    ((hQCont.sub continuous_const).pow 2).aestronglyMeasurable
  rw [ProbabilityTheory.variance_eq_integral hQCont.measurable.aemeasurable, integral_map hf hSqMeas] at hV
  simp_rw [hCent, mul_pow, integral_const_mul] at hV
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ (sq_pos_of_ne_zero hd')).mpr (by simpa only [mul_comm] using hV)

theorem main_of_energy_power {C η : ℝ} (hC : 0 ≤ C) (hη : 0 < η)
    (hBound : RowEnergyPowerBound C η) : type_of% @OMA.S_mo_388606.main := by
  let θ := min η 2
  have hθ : 0 < θ := lt_min hη (by norm_num)
  have hBound' : RowEnergyPowerBound C θ := by
    intro d hd μ hμ
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    refine (hBound hd μ hμ).trans (mul_le_mul_of_nonneg_left ?_ hC)
    exact Real.rpow_le_rpow_of_exponent_le hd' (neg_le_neg (min_le_left _ _))
  exact main_of_polynomial_quadratic_variance (mul_nonneg (by norm_num) hC) (by linarith : 0 < θ / 2)
    (fun hd μ hμ ↦ rowQuadraticVariance_of_energy_power hd μ hμ hC (min_le_right _ _) hBound')

theorem main_of_euclidean_energy_power {C η : ℝ} (hC : 0 ≤ C) (hη : 0 < η)
    (hBound : EuclideanEnergyPowerBound C η) : type_of% @OMA.S_mo_388606.main :=
  main_of_energy_power hC hη (rowEnergyPowerBound_of_euclidean hBound)

theorem main_of_compact_euclidean_energy_power {C η : ℝ} (hC : 0 ≤ C) (hη : 0 < η)
    (hBound : CompactEuclideanEnergyPowerBound C η) : type_of% @OMA.S_mo_388606.main :=
  main_of_euclidean_energy_power hC hη (euclideanEnergyPowerBound_of_compact hBound)

theorem main_of_euclidean_quadratic_variance
    (h : ∃ C : ℝ, 0 ≤ C ∧ EuclideanQuadraticVarianceBound C) : type_of% @OMA.S_mo_388606.main := by
  obtain ⟨C, hC, hBound⟩ := h
  exact main_of_quadratic_variance ⟨C, hC, fun hd _ hμ ↦ rowQuadraticVariance_of_euclidean hd hμ hBound⟩

theorem row_energy_fourth_from_poincare_tests {d : ℕ} (μ : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ] {K α : ℝ} (hα : 0 ≤ α) (hK : 0 ≤ K)
    (hNorm : Integrable (fun x ↦ rowEnergy x ^ 4) μ)
    (hBound : (∫ x, rowEnergy x ^ 4 ∂μ) ≤ K)
    (hVar : (∫ x, (rowEnergy x - 1) ^ 2 ∂μ) ≤ 4 * α)
    (hVarSq : (∫ x, (rowEnergy x - 1) ^ 4 ∂μ) - (∫ x, (rowEnergy x - 1) ^ 2 ∂μ) ^ 2 ≤
      16 * α * (∫ x, (rowEnergy x - 1) ^ 2 * rowEnergy x ∂μ)) :
    Integrable (fun x ↦ |rowEnergy x - 1| ^ 4) μ ∧
      (∫ x, |rowEnergy x - 1| ^ 4 ∂μ) ≤ (224 + 4096 * (K + 1)) * α ^ 2 := by
  let z : (Fin d → ℝ) → ℝ := fun x ↦ rowEnergy x - 1
  have hcont : Continuous z := rowEnergy_continuous.sub continuous_const
  have hDom : Integrable (fun x ↦ 16 * (rowEnergy x ^ 4 + 1)) μ :=
    (hNorm.add (integrable_const (1 : ℝ))).const_mul _
  have hpt (x : Fin d → ℝ) : z x ^ 4 ≤ 16 * (rowEnergy x ^ 4 + 1) := by
    simpa [z] using difference_four_le (rowEnergy x) 1
  have hcont₄ : Continuous (fun x ↦ z x ^ 4) := hcont.pow 4
  have hcont₂ : Continuous (fun x ↦ z x ^ 2) := hcont.pow 2
  have hI₄ : Integrable (fun x ↦ z x ^ 4) μ := hDom.mono' hcont₄.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by simpa only [Real.norm_of_nonneg (by positivity : 0 ≤ z x ^ 4)] using hpt x)
  have hI₂ : Integrable (fun x ↦ z x ^ 2) μ :=
    (hI₄.add (integrable_const (1 : ℝ))).mono' hcont₂.aestronglyMeasurable (ae_of_all _ fun x ↦ by
      change ‖z x ^ 2‖ ≤ z x ^ 4 + 1
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg (z x ^ 2 - 1)])
  have hEven (x : Fin d → ℝ) : |rowEnergy x - 1| ^ 4 = z x ^ 4 := by
    rw [← abs_pow, abs_of_nonneg (by positivity)]
  simp_rw [hEven]
  refine ⟨hI₄, ?_⟩
  by_cases hsmall : α ≤ 1 / 16
  · have hP (x : Fin d → ℝ) : z x ^ 2 * rowEnergy x ≤ (3 / 2 : ℝ) * z x ^ 2 + (1 / 2 : ℝ) * z x ^ 4 := by
      have he : rowEnergy x = z x + 1 := by dsimp [z]; ring
      rw [he]
      nlinarith [sq_nonneg (z x * (z x - 1))]
    have hPI : Integrable (fun x ↦ z x ^ 2 * rowEnergy x) μ :=
      ((hI₂.const_mul (3/2 : ℝ)).add (hI₄.const_mul (1/2 : ℝ))).mono'
        (hcont₂.mul rowEnergy_continuous).aestronglyMeasurable (ae_of_all _ fun x ↦ by
          change ‖z x ^ 2 * rowEnergy x‖ ≤ _
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (rowEnergy_nonneg x))]
          exact hP x)
    have hPE := integral_mono hPI ((hI₂.const_mul (3/2 : ℝ)).add (hI₄.const_mul (1/2 : ℝ))) hP
    simp only [Pi.add_apply] at hPE
    rw [integral_add (hI₂.const_mul _) (hI₄.const_mul _), integral_const_mul, integral_const_mul] at hPE
    let u : ℝ := ∫ x, z x ^ 2 ∂μ
    let w : ℝ := ∫ x, z x ^ 4 ∂μ
    have hu : 0 ≤ u := integral_nonneg (fun _ ↦ sq_nonneg _)
    have hw : 0 ≤ w := integral_nonneg (fun _ ↦ by positivity)
    change u ≤ 4 * α at hVar
    change w - u ^ 2 ≤ 16 * α * (∫ x, z x ^ 2 * rowEnergy x ∂μ) at hVarSq
    change ∫ x, z x ^ 2 * rowEnergy x ∂μ ≤ (3 / 2) * u + (1 / 2) * w at hPE
    have hh := hVarSq.trans (mul_le_mul_of_nonneg_left hPE (by positivity : 0 ≤ 16 * α))
    have hu₂ := pow_le_pow_left₀ hu hVar 2
    have hu' := mul_le_mul_of_nonneg_left hVar (by positivity : 0 ≤ α)
    have hw' := mul_le_mul_of_nonneg_right hsmall hw
    have hres : w ≤ 224 * α ^ 2 := by nlinarith only [hh, hu₂, hu', hw']
    exact hres.trans (by gcongr; linarith)
  · have hM := integral_mono hI₄ hDom hpt
    rw [integral_const_mul, integral_add hNorm (integrable_const _), integral_const] at hM
    have hw : (∫ x, z x ^ 4 ∂μ) ≤ 16 * (K + 1) := by
      simp only [probReal_univ, one_smul] at hM
      exact hM.trans (mul_le_mul_of_nonneg_left (add_le_add_left hBound _) (by norm_num))
    have hbig : (1 / 16 : ℝ) ≤ α := le_of_lt (lt_of_not_ge hsmall)
    have hc := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 16) hbig 2
    have hb := mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ 4096 * (K + 1))
    apply hw.trans
    nlinarith only [hb, sq_nonneg α]

open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Pointwise ENNReal

section GaussianLocalization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def localizationExponent (s : ℝ) (z x : E) : ℝ :=
  s * ⟪z, x⟫_ℝ - s ^ 2 * ‖x‖ ^ 2 / 2

noncomputable def localizationMass [MeasurableSpace E] (μ : Measure E)
    (s : ℝ) (A : Set E) (z : E) : ℝ :=
  ∫ x in A, Real.exp (localizationExponent s z x) ∂μ

theorem localizationExponent_continuous (s : ℝ) :
    Continuous (fun zx : E × E ↦ localizationExponent s zx.1 zx.2) := by
  unfold localizationExponent
  fun_prop

theorem localizationExponent_midpoint (s : ℝ) (z x y : E) :
    localizationExponent s z ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) =
      (localizationExponent s z x + localizationExponent s z y) / 2 +
        s ^ 2 * ‖x - y‖ ^ 2 / 8 := by
  rw [← smul_add]
  simp only [localizationExponent, real_inner_smul_right, inner_add_right, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
    norm_add_sq_real, norm_sub_sq_real, mul_pow]
  ring

theorem abs_localizationExponent_le (s : ℝ) (z x : E) :
    |localizationExponent s z x| ≤ |s| * ‖z‖ * ‖x‖ + s ^ 2 * ‖x‖ ^ 2 / 2 := by
  calc
    _ ≤ |s * ⟪z, x⟫_ℝ| + |s ^ 2 * ‖x‖ ^ 2 / 2| := by
      simpa only [localizationExponent, sub_zero, zero_sub, abs_neg] using
        (abs_sub_le (s * ⟪z, x⟫_ℝ) 0 (s ^ 2 * ‖x‖ ^ 2 / 2))
    _ ≤ _ := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ s ^ 2 * ‖x‖ ^ 2 / 2), mul_assoc]
      exact add_le_add_left (mul_le_mul_of_nonneg_left (by
        simpa only [Real.norm_eq_abs] using (norm_inner_le_norm (𝕜 := ℝ) z x)) (abs_nonneg s)) _

variable [MeasurableSpace E] [BorelSpace E]

theorem integrableOn_localizationWeight (μ : Measure E) [IsFiniteMeasure μ]
    (s : ℝ) (z : E) {A : Set E} (hAm : MeasurableSet A) {R : ℝ} (hA : ∀ x ∈ A, ‖x‖ ≤ R) :
    IntegrableOn (fun x ↦ Real.exp (localizationExponent s z x)) A μ := by
  have hc : Continuous (fun x ↦ Real.exp (localizationExponent s z x)) :=
    Real.continuous_exp.comp ((localizationExponent_continuous s).comp (continuous_const.prodMk continuous_id))
  apply (integrable_const (Real.exp (|s| * ‖z‖ * R))).mono' hc.aestronglyMeasurable
  filter_upwards [ae_restrict_mem hAm] with x hx
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  calc
    _ ≤ |s * ⟪z, x⟫_ℝ| := (sub_le_self _ (by positivity)).trans (le_abs_self _)
    _ ≤ _ := by
      rw [abs_mul, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg s)
      exact (show |⟪z, x⟫_ℝ| ≤ ‖z‖ * ‖x‖ by
        simpa only [Real.norm_eq_abs] using (norm_inner_le_norm (𝕜 := ℝ) z x)).trans
        (mul_le_mul_of_nonneg_left (hA x hx) (norm_nonneg z))

variable [FiniteDimensional ℝ E]

private theorem gaussian_inner_mgf (w : E) :
    mgf (fun z : E ↦ ⟪w, z⟫_ℝ) (stdGaussian E) 1 = Real.exp (‖w‖ ^ 2 / 2) := by
  let L := innerSL ℝ w
  have hVar : variance L (stdGaussian E) = ‖w‖ ^ 2 := by
    rw [variance_dual_stdGaussian, innerSL_apply_norm]
  rw [show (fun z : E ↦ ⟪w, z⟫_ℝ) = L from rfl,
    mgf_gaussianReal (IsGaussian.map_eq_gaussianReal L), integral_strongDual_stdGaussian,
    hVar, Real.coe_toNNReal _ (sq_nonneg ‖w‖)]
  ring_nf

private theorem gaussian_integral_exp_inner_const (w : E) (b : ℝ) :
    Integrable (fun z : E ↦ Real.exp (⟪w, z⟫_ℝ - b)) (stdGaussian E) ∧
      (∫ z : E, Real.exp (⟪w, z⟫_ℝ - b) ∂(stdGaussian E)) = Real.exp (‖w‖ ^ 2 / 2 - b) := by
  have hI : Integrable (fun z : E ↦ Real.exp (⟪w, z⟫_ℝ)) (stdGaussian E) := by
    have h := mgf_pos_iff.mp (by rw [gaussian_inner_mgf w]; exact Real.exp_pos _)
    simpa only [one_mul] using h
  simp_rw [Real.exp_sub, div_eq_mul_inv, mul_comm _ (Real.exp b)⁻¹]
  refine ⟨hI.const_mul _, ?_⟩
  rw [integral_const_mul]
  have hi := gaussian_inner_mgf w
  simp only [mgf, one_mul] at hi
  rw [hi]
  ring_nf

theorem gaussian_localizationWeight (s : ℝ) (x : E) :
    Integrable (fun z : E ↦ Real.exp (localizationExponent s z x)) (stdGaussian E) ∧
      (∫ z : E, Real.exp (localizationExponent s z x) ∂(stdGaussian E)) = 1 := by
  have h := gaussian_integral_exp_inner_const (s • x) (s ^ 2 * ‖x‖ ^ 2 / 2)
  simpa [localizationExponent, real_inner_smul_left, real_inner_comm x,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] using h

theorem gaussian_localizationWeight_mul (s : ℝ) (x y : E) :
    Integrable (fun z : E ↦ Real.exp (localizationExponent s z x) *
      Real.exp (localizationExponent s z y)) (stdGaussian E) ∧
      (∫ z : E, Real.exp (localizationExponent s z x) *
        Real.exp (localizationExponent s z y) ∂(stdGaussian E)) = Real.exp (s ^ 2 * ⟪x, y⟫_ℝ) := by
  have h := gaussian_integral_exp_inner_const (s • (x + y))
    (s ^ 2 * ‖x‖ ^ 2 / 2 + s ^ 2 * ‖y‖ ^ 2 / 2)
  have he (z : E) : localizationExponent s z x + localizationExponent s z y =
      ⟪s • (x + y), z⟫_ℝ - (s ^ 2 * ‖x‖ ^ 2 / 2 + s ^ 2 * ‖y‖ ^ 2 / 2) := by
    simp only [localizationExponent, real_inner_smul_left, inner_add_left, real_inner_comm _ z]
    ring
  simp_rw [← Real.exp_add, he]
  refine ⟨h.1, h.2.trans (congrArg Real.exp ?_)⟩
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_add_sq_real]
  ring

theorem gaussian_localizationMass (μ : Measure E) [IsFiniteMeasure μ]
    (s : ℝ) (A : Set E) :
    Integrable (localizationMass μ s A) (stdGaussian E) ∧
      (∫ z, localizationMass μ s A z ∂(stdGaussian E)) = μ.real A := by
  let g : Measure E := stdGaussian E
  let w : E × E → ℝ := fun zx ↦ Real.exp (localizationExponent s zx.1 zx.2)
  have hw : Continuous w := Real.continuous_exp.comp (localizationExponent_continuous s)
  have hI : Integrable w (g.prod (μ.restrict A)) := by
    refine (integrable_prod_iff' hw.aestronglyMeasurable).2 ⟨ae_of_all _ fun x ↦
      (gaussian_localizationWeight s x).1, ?_⟩
    have h (x : E) : (∫ z, ‖w (z, x)‖ ∂g) = 1 := by
      simpa only [w, Real.norm_of_nonneg (Real.exp_pos _).le] using (gaussian_localizationWeight s x).2
    simp_rw [h]
    exact integrable_const _
  refine ⟨hI.integral_prod_left, ?_⟩
  change (∫ z, ∫ x in A, w (z, x) ∂μ ∂g) = _
  rw [← integral_prod _ hI, integral_prod_symm _ hI]
  simp_rw [show ∀ x : E, (∫ z, w (z, x) ∂g) = 1 from fun x ↦ (gaussian_localizationWeight s x).2]
  simp

theorem gaussian_localizationMass_mul (μ : Measure E) [IsFiniteMeasure μ]
    (s : ℝ) {A B : Set E} (hAm : MeasurableSet A) (hBm : MeasurableSet B)
    {R : ℝ} (hA : ∀ x ∈ A, ‖x‖ ≤ R) (hB : ∀ x ∈ B, ‖x‖ ≤ R) :
    Integrable (fun z ↦ localizationMass μ s A z * localizationMass μ s B z) (stdGaussian E) ∧
      (∫ z, localizationMass μ s A z * localizationMass μ s B z ∂(stdGaussian E)) =
        ∫ x in A, ∫ y in B, Real.exp (s ^ 2 * ⟪x, y⟫_ℝ) ∂μ ∂μ := by
  let g : Measure E := stdGaussian E
  let ρ := (μ.restrict A).prod (μ.restrict B)
  let K : E × E → ℝ := fun xy ↦ Real.exp (s ^ 2 * ⟪xy.1, xy.2⟫_ℝ)
  let w : E × (E × E) → ℝ := fun zxy ↦
    Real.exp (localizationExponent s zxy.1 zxy.2.1) * Real.exp (localizationExponent s zxy.1 zxy.2.2)
  have hK : Continuous K := by dsimp [K]; fun_prop
  have hw : Continuous w := by
    refine (Real.continuous_exp.comp ((localizationExponent_continuous s).comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))).mul ?_
    exact Real.continuous_exp.comp ((localizationExponent_continuous s).comp
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  have hKI : Integrable K ρ := by
    apply (integrable_const (Real.exp (s ^ 2 * R ^ 2))).mono' hK.aestronglyMeasurable
    have hAE : ∀ᵐ xy ∂ρ, xy.1 ∈ A ∧ xy.2 ∈ B := by
      apply (Measure.ae_prod_mem_iff_ae_ae_mem (hAm.prod hBm)).2
      filter_upwards [ae_restrict_mem hAm] with x hx
      filter_upwards [ae_restrict_mem hBm] with y hy
      exact ⟨hx, hy⟩
    filter_upwards [hAE] with xy hxy
    simp only [K, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    calc
      _ ≤ |⟪xy.1, xy.2⟫_ℝ| := le_abs_self _
      _ ≤ ‖xy.1‖ * ‖xy.2‖ := by simpa only [Real.norm_eq_abs] using
        (norm_inner_le_norm (𝕜 := ℝ) xy.1 xy.2)
      _ ≤ R ^ 2 := by
        rw [pow_two]
        exact mul_le_mul (hA _ hxy.1) (hB _ hxy.2) (norm_nonneg _) ((norm_nonneg _).trans (hA _ hxy.1))
  have hwI : Integrable w (g.prod ρ) := by
    refine (integrable_prod_iff' hw.aestronglyMeasurable).2 ⟨ae_of_all _ fun xy ↦
      (gaussian_localizationWeight_mul s xy.1 xy.2).1, ?_⟩
    have he (xy : E × E) : (∫ z, ‖w (z, xy)‖ ∂g) = K xy := by
      simpa only [w, K, Real.norm_of_nonneg (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le] using
        (gaussian_localizationWeight_mul s xy.1 xy.2).2
    simpa only [he] using hKI
  have he (z : E) : (∫ xy, w (z, xy) ∂ρ) = localizationMass μ s A z * localizationMass μ s B z := by
    exact integral_prod_mul (fun x ↦ Real.exp (localizationExponent s z x))
      (fun y ↦ Real.exp (localizationExponent s z y))
  refine ⟨by simpa only [he] using hwI.integral_prod_left, ?_⟩
  simp_rw [← he]
  rw [← integral_prod _ hwI, integral_prod_symm _ hwI]
  simp_rw [show ∀ xy : E × E, (∫ z, w (z, xy) ∂g) = K xy from
    fun xy ↦ (gaussian_localizationWeight_mul s xy.1 xy.2).2]
  exact integral_prod _ hKI

omit [FiniteDimensional ℝ E] in
private theorem localizationMass_has_slice (μ : Measure E) [IsFiniteMeasure μ]
    (s : ℝ) (z : E) {A : Set E} (hA : IsCompact A) (M : ℕ)
    (hM : ∀ x ∈ A, |localizationExponent s z x| ≤ M) :
    ∃ (a : ℝ) (S : Set E), IsCompact S ∧ S ⊆ A ∧
      (∀ x ∈ S, a ≤ localizationExponent s z x) ∧
      localizationMass μ s A z ≤ (Real.exp 1 * (2 * M + 1)) * (Real.exp a * μ.real S) := by
  let q := localizationExponent s z
  have hq : Continuous q := (localizationExponent_continuous s).comp
    (continuous_const.prodMk continuous_id)
  let a (i : Fin (2 * M + 1)) : ℝ := (i.val : ℝ) - M
  let S (i : Fin (2 * M + 1)) := A ∩ {x | a i ≤ q x}
  have hS (i : Fin (2 * M + 1)) : IsCompact (S i) :=
    hA.inter_right (isClosed_le continuous_const hq)
  let f (i : Fin (2 * M + 1)) : E → ℝ := (S i).indicator (fun _ ↦ Real.exp (a i))
  have hfi (i : Fin (2 * M + 1)) : IntegrableOn (f i) A μ :=
    (integrable_const _).indicator (hS i).measurableSet
  obtain ⟨i, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (2 * M + 1)))
    (fun i ↦ Real.exp (a i) * μ.real (S i)) Finset.univ_nonempty
  refine ⟨a i, S i, hS i, inter_subset_left, fun x hx ↦ hx.2, ?_⟩
  have hqI : IntegrableOn (fun x ↦ Real.exp (q x)) A μ := by
    apply (integrable_const (Real.exp (M : ℝ))).mono' (Real.continuous_exp.comp hq).aestronglyMeasurable
    filter_upwards [ae_restrict_mem hA.measurableSet] with x hx
    change ‖Real.exp (q x)‖ ≤ _
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    exact (abs_le.mp (hM x hx)).2
  have hpt (x : E) (hx : x ∈ A) : Real.exp (q x) ≤ Real.exp 1 * ∑ j, f j x := by
    have hxb := abs_le.mp (hM x hx)
    let m : ℕ := ⌊q x + (M : ℝ)⌋₊
    have hlo : (m : ℝ) ≤ q x + (M : ℝ) := Nat.floor_le (by linarith)
    have hhi : q x + (M : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hm : m < 2 * M + 1 := by
      exact_mod_cast (show (m : ℝ) < 2 * (M : ℝ) + 1 by linarith)
    let j : Fin (2 * M + 1) := ⟨m, hm⟩
    have hmem : x ∈ S j := ⟨hx, sub_le_iff_le_add.mpr hlo⟩
    calc
      _ ≤ Real.exp (1 + a j) := by apply Real.exp_le_exp.mpr; change q x ≤ 1 + ((m : ℝ) - M); linarith
      _ = Real.exp 1 * f j x := by rw [Real.exp_add]; simp [f, hmem]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun k ↦ f k x)
        (fun k _ ↦ Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _) (Finset.mem_univ _)) (Real.exp_pos _).le
  have hbound := setIntegral_mono_on hqI
    ((integrable_finsetSum _ (fun j _ ↦ hfi j)).const_mul (Real.exp 1)) hA.measurableSet hpt
  rw [integral_const_mul, integral_finsetSum _ (fun j _ ↦ hfi j)] at hbound
  have hef (j : Fin (2 * M + 1)) : (∫ x in A, f j x ∂μ) = Real.exp (a j) * μ.real (S j) := by
    change (∫ x in A, (S j).indicator (fun _ ↦ Real.exp (a j)) x ∂μ) = _
    rw [integral_indicator_const _ (hS j).measurableSet,
      measureReal_restrict_apply (hS j).measurableSet, inter_eq_left.mpr inter_subset_left,
      smul_eq_mul, mul_comm]
  simp_rw [hef] at hbound
  refine hbound.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hmax).trans_eq ?_) (Real.exp_pos _).le
  simp [mul_comm]

omit [FiniteDimensional ℝ E] in
theorem localizationMass_mul_le_of_separation (μ : Measure E) [IsFiniteMeasure μ]
    (hμ : CompactLogConcave μ) (s : ℝ) (z : E) {A B : Set E} (hA : IsCompact A) (hB : IsCompact B)
    {R δ : ℝ} (hδ : 0 ≤ δ) (hAR : ∀ x ∈ A, ‖x‖ ≤ R) (hBR : ∀ x ∈ B, ‖x‖ ≤ R)
    (hSep : ∀ x ∈ A, ∀ y ∈ B, δ ≤ ‖x - y‖) (M : ℕ)
    (hMA : ∀ x ∈ A, |localizationExponent s z x| ≤ M)
    (hMB : ∀ x ∈ B, |localizationExponent s z x| ≤ M) :
    localizationMass μ s A z * localizationMass μ s B z ≤
      (Real.exp 1 * (2 * M + 1)) ^ 2 * Real.exp (-(s ^ 2 * δ ^ 2 / 4)) *
        localizationMass μ s (Metric.closedBall 0 R) z ^ 2 := by
  obtain ⟨a, S, hS, hSA, ha, hAS⟩ := localizationMass_has_slice μ s z hA M hMA
  obtain ⟨b, T, hT, hTB, hb, hBT⟩ := localizationMass_has_slice μ s z hB M hMB
  let U := (1 / 2 : ℝ) • S + (1 / 2 : ℝ) • T
  have hU : IsCompact U := (hS.smul _).add (hT.smul _)
  have hSub : U ⊆ Metric.closedBall 0 R := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    apply (convex_closedBall (0 : E) R) (show x ∈ Metric.closedBall (0 : E) R by simpa using hAR x (hSA hx))
      (show y ∈ Metric.closedBall (0 : E) R by simpa using hBR y (hTB hy)) <;> norm_num
  have hweight (u : E) (hu : u ∈ U) :
      Real.exp ((a + b) / 2 + s ^ 2 * δ ^ 2 / 8) ≤ Real.exp (localizationExponent s z u) := by
    rcases hu with ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    rw [Real.exp_le_exp, localizationExponent_midpoint]
    have hSep' := pow_le_pow_left₀ hδ (hSep x (hSA hx) y (hTB hy)) 2
    gcongr <;> first | exact ha x hx | exact hb y hy
  have hLC := hμ S T hS hT (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  change μ S ^ (1 / 2 : ℝ) * μ T ^ (1 / 2 : ℝ) ≤ μ U at hLC
  have hlc' : Real.sqrt (μ.real S) * Real.sqrt (μ.real T) ≤ μ.real U := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    simpa only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← measureReal_def] using
      (ENNReal.toReal_mono (measure_ne_top μ U) hLC)
  have hNorm (x : E) (hx : x ∈ U) : ‖x‖ ≤ R := by simpa using hSub hx
  have hInt := integrableOn_localizationWeight μ s z hU.measurableSet hNorm
  have hIntB := integrableOn_localizationWeight μ s z (measurableSet_closedBall (x := (0 : E)) (ε := R))
    (R := R) (fun x hx ↦ by simpa using hx)
  have hIntegral : Real.exp ((a + b) / 2 + s ^ 2 * δ ^ 2 / 8) * μ.real U ≤
      localizationMass μ s (Metric.closedBall 0 R) z := by
    calc
      _ = ∫ _ in U, Real.exp ((a + b) / 2 + s ^ 2 * δ ^ 2 / 8) ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ localizationMass μ s U z := setIntegral_mono_on (integrable_const _) hInt hU.measurableSet hweight
      _ ≤ _ := setIntegral_mono_set hIntB (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
        (ae_of_all _ hSub)
  have hc : 0 ≤ Real.exp 1 * (2 * (M : ℝ) + 1) := by positivity
  have hnon (D : Set E) : 0 ≤ localizationMass μ s D z := integral_nonneg (fun _ ↦ (Real.exp_pos _).le)
  have hE := mul_le_mul_of_nonneg_left hlc' (Real.exp_pos ((a + b) / 2 + s ^ 2 * δ ^ 2 / 8)).le
  have hq := pow_le_pow_left₀ (by positivity : 0 ≤ Real.exp ((a + b) / 2 + s ^ 2 * δ ^ 2 / 8) *
    (Real.sqrt (μ.real S) * Real.sqrt (μ.real T))) (hE.trans hIntegral) 2
  rw [mul_pow, mul_pow, Real.sq_sqrt measureReal_nonneg, Real.sq_sqrt measureReal_nonneg,
    ← Real.exp_nat_mul] at hq
  have hq' := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ Real.exp (-(s ^ 2 * δ ^ 2 / 4)))
  norm_num only [Nat.cast_ofNat] at hq'
  rw [← mul_assoc, ← Real.exp_add, show -(s ^ 2 * δ ^ 2 / 4) + 2 * ((a + b) / 2 + s ^ 2 * δ ^ 2 / 8) = a + b by ring,
    Real.exp_add] at hq'
  calc
    _ ≤ _ := mul_le_mul hAS hBT (hnon B) (mul_nonneg hc (mul_nonneg (Real.exp_pos _).le measureReal_nonneg))
    _ = (Real.exp 1 * (2 * (M : ℝ) + 1)) ^ 2 * (Real.exp a * Real.exp b * (μ.real S * μ.real T)) := by ring
    _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hq' (sq_nonneg (Real.exp 1 * (2 * (M : ℝ) + 1)))

end GaussianLocalization

theorem CompactLogConcave.uniform_exp_small : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], CompactLogConcave ν →
      Integrable (fun x ↦ x ^ 2) ν → (∫ x, x ^ 2 ∂ν) ≤ 1 →
      Integrable (fun x ↦ Real.exp (‖x‖ / 12)) ν ∧ (∫ x, Real.exp (‖x‖ / 12) ∂ν) ≤ K := by
  let c : ℕ → ℝ := fun k ↦ 2 ^ (k + 1)
  let b : ℕ → ℝ := fun k ↦ (1 / 3 : ℝ) ^ k
  have hc (k : ℕ) : 0 ≤ c k := by positivity
  have hb (k : ℕ) : 0 ≤ b k := by positivity
  have hsum : Summable (fun k ↦ c k * b k) := by
    have h : Summable (fun k : ℕ ↦ (2 / 3 : ℝ) ^ k) := summable_geometric_of_norm_lt_one (by norm_num)
    refine (h.mul_left 2).congr fun k ↦ ?_
    simp only [c, b, pow_succ' (2 : ℝ), div_pow, one_pow]
    ring
  refine ⟨∑' k, c k * b k, tsum_nonneg fun k ↦ mul_nonneg (hc k) (hb k), ?_⟩
  intro ν _ hν hI hM
  let A : ℕ → Set ℝ := fun k ↦ {x | (k : ℝ) * 6 ≤ ‖x‖}
  have hA (k : ℕ) : MeasurableSet (A k) := (isClosed_le continuous_const continuous_norm).measurableSet
  let f : ℕ → ℝ → ℝ≥0∞ := fun k ↦ (A k).indicator fun _ ↦ ENNReal.ofReal (c k)
  let O : Set ℝ := {x | (2 : ℝ) ≤ ‖x‖}
  have hO : MeasurableSet O := (isClosed_le continuous_const continuous_norm).measurableSet
  have hOeq : {x : ℝ | (4 : ℝ) ≤ x ^ 2} = O := by
    ext x
    change 4 ≤ x ^ 2 ↔ 2 ≤ ‖x‖
    rw [← sq_abs x, Real.norm_eq_abs]
    simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using
      (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg x))
  have hm := mul_meas_ge_le_integral_of_nonneg (μ := ν) (ae_of_all _ fun x ↦ sq_nonneg x) hI 4
  rw [hOeq] at hm
  have hOc : Oᶜ = Metric.ball (0 : ℝ) 2 := by
    ext x
    simp [O, Metric.mem_ball]
  have hcompl := probReal_compl_eq_one_sub (μ := ν) hO
  rw [hOc] at hcompl
  have hball : ENNReal.ofReal (3 / 4) ≤ ν (Metric.ball 0 2) := by
    apply (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (measure_ne_top _ _)).mp
    rw [ENNReal.toReal_ofReal (by norm_num), ← Measure.real]
    linarith
  have htail (k : ℕ) : ν (A k) ≤ ENNReal.ofReal (b k) := by
    by_cases hk : k = 0
    · subst k
      simpa [b] using (measure_mono (μ := ν) (Set.subset_univ (A 0)))
    · have hkp : 0 < k := Nat.pos_of_ne_zero hk
      have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hkp
      calc
        _ ≤ ν {x | ((2 : ℝ) * k + 1) * 2 ≤ ‖x‖} := measure_mono fun x hx ↦ by
          change (k : ℝ) * 6 ≤ ‖x‖ at hx
          change (2 * (k : ℝ) + 1) * 2 ≤ ‖x‖
          linarith
        _ ≤ ENNReal.ofReal (1 / 3) ^ (k + 1) := hν.measure_norm_ge_le hball k hkp
        _ ≤ ENNReal.ofReal (1 / 3) ^ k := by
          rw [pow_succ]
          exact mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr (by norm_num))
        _ = _ := (ENNReal.ofReal_pow (by norm_num) _).symm
  have hhalf : Real.exp (1 / 2) ≤ 2 := by
    have hs : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    have hh := Real.exp_one_lt_three
    have hpos := Real.exp_pos (1 / 2)
    nlinarith
  have hpt (x : ℝ) : ENNReal.ofReal (Real.exp (‖x‖ / 12)) ≤ ∑' k, f k x := by
    let m : ℕ := ⌊‖x‖ / 6⌋₊
    have hmlo : (m : ℝ) ≤ ‖x‖ / 6 := Nat.floor_le (by positivity)
    have hmhi : ‖x‖ / 6 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hmem : x ∈ A m := (le_div_iff₀ (by norm_num)).mp hmlo
    calc
      _ ≤ ENNReal.ofReal (Real.exp (((m : ℝ) + 1) * (1 / 2))) := by
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))
      _ ≤ ENNReal.ofReal (c m) := by
        apply ENNReal.ofReal_le_ofReal
        rw [← Nat.cast_add_one, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le hhalf _
      _ = f m x := (Set.indicator_of_mem hmem (fun _ : ℝ ↦ ENNReal.ofReal (c m))).symm
      _ ≤ _ := ENNReal.le_tsum m
  have hbound : ∫⁻ x, ENNReal.ofReal (Real.exp (‖x‖ / 12)) ∂ν ≤ ENNReal.ofReal (∑' k, c k * b k) := by
    calc
      _ ≤ ∫⁻ x, ∑' k, f k x ∂ν := lintegral_mono hpt
      _ = ∑' k, ∫⁻ x, f k x ∂ν := lintegral_tsum fun k ↦ (measurable_const.indicator (hA k)).aemeasurable
      _ = ∑' k, ENNReal.ofReal (c k) * ν (A k) := by
        congr 1; ext k; exact lintegral_indicator_const (hA k) _
      _ ≤ ∑' k, ENNReal.ofReal (c k) * ENNReal.ofReal (b k) :=
        ENNReal.tsum_le_tsum fun k ↦ mul_le_mul' le_rfl (htail k)
      _ = _ := by
        simp_rw [← ENNReal.ofReal_mul (hc _)]
        exact (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (hc k) (hb k)) hsum).symm
  have hi : Integrable (fun x : ℝ ↦ Real.exp (‖x‖ / 12)) ν := by
    refine ⟨by fun_prop, ?_⟩
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).2
      (hbound.trans_lt ENNReal.ofReal_lt_top)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)] at hbound
  exact ⟨hi, (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun k ↦ mul_nonneg (hc k) (hb k))).1 hbound⟩

private theorem abs_exp_mul_sub_one_le {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 12) (u : ℝ) :
    |Real.exp (a * u) - 1| ≤ (12 * a) * Real.exp (‖u‖ / 12) := by
  have hplus : Real.exp (a * |u|) - 1 ≤ (12 * a) * Real.exp (|u| / 12) := by
    have hh := convexOn_exp.2 (show |u| / 12 ∈ (univ : Set ℝ) by simp)
      (show 0 ∈ (univ : Set ℝ) by simp) (show 0 ≤ 12 * a by positivity)
      (show 0 ≤ 1 - 12 * a by linarith) (show 12 * a + (1 - 12 * a) = 1 by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at hh
    rw [show 12 * a * (|u| / 12) = a * |u| by ring] at hh
    linarith
  rw [Real.norm_eq_abs]
  apply le_trans _ hplus
  by_cases hu : 0 ≤ u
  · rw [abs_of_nonneg hu, abs_of_nonneg]
    exact sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg ha hu))
  · have hu' : u ≤ 0 := le_of_not_ge hu
    rw [abs_of_nonpos hu', abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ha hu'))),
      mul_neg]
    have h := Real.add_one_le_exp (a * u)
    have h' := Real.add_one_le_exp (-(a * u))
    linarith

section Overlap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

def DirectionalExpBound (μ : Measure E) (K : ℝ) : Prop :=
  ∀ u : E, ‖u‖ = 1 → Integrable (fun y ↦ Real.exp (‖⟪u, y⟫_ℝ‖ / 12)) μ ∧
    (∫ y, Real.exp (‖⟪u, y⟫_ℝ‖ / 12) ∂μ) ≤ K

omit [FiniteDimensional ℝ E] in
theorem directionalExpBound_of_isotropic (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : CompactLogConcave μ) [μ.InnerRegular] {K : ℝ}
    (hExp : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], CompactLogConcave ν →
      Integrable (fun x ↦ x ^ 2) ν → (∫ x, x ^ 2 ∂ν) ≤ 1 →
      Integrable (fun x ↦ Real.exp (‖x‖ / 12)) ν ∧ (∫ x, Real.exp (‖x‖ / 12) ∂ν) ≤ K)
    (hCov : ∀ u : E, ‖u‖ = 1 → Integrable (fun y ↦ ⟪u, y⟫_ℝ ^ 2) μ ∧
      (∫ y, ⟪u, y⟫_ℝ ^ 2 ∂μ) = 1) : DirectionalExpBound μ K := by
  intro u hu
  let L := innerSL ℝ u
  let ν := μ.map L
  have hm : AEMeasurable L μ := L.continuous.measurable.aemeasurable
  let : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hm
  have hc : Continuous (fun t : ℝ ↦ t ^ 2) := continuous_id.pow 2
  obtain ⟨hI, hV⟩ := hCov u hu
  have hIV := (integrable_map_measure hc.aestronglyMeasurable hm).2 hI
  have hVV : (∫ t : ℝ, t ^ 2 ∂ν) = 1 := (integral_map hm hc.aestronglyMeasurable).trans hV
  obtain ⟨hI', hW⟩ := hExp ν (hμ.map L) hIV hVV.le
  exact ⟨hI'.comp_aemeasurable hm, (integral_map hm hI'.aestronglyMeasurable).symm.trans_le hW⟩

theorem localization_overlap_le (μ : Measure E) [IsProbabilityMeasure μ] {K : ℝ} (hK : 0 ≤ K)
    (hμ : DirectionalExpBound μ K) {s R : ℝ} (hR : 0 ≤ R) (hs : s ^ 2 * R ≤ 1 / 12)
    {x : E} (hx : ‖x‖ ≤ R) {A : Set E} (hA : MeasurableSet A) :
    IntegrableOn (fun y ↦ Real.exp (s ^ 2 * ⟪x, y⟫_ℝ)) A μ ∧
      (∫ y in A, Real.exp (s ^ 2 * ⟪x, y⟫_ℝ) ∂μ) ≤ μ.real A + 12 * (s ^ 2 * R) * K := by
  by_cases hzero : x = 0
  · subst x
    simpa using (show (∫ _ in A, (1 : ℝ) ∂μ) ≤ μ.real A + 12 * (s ^ 2 * R) * K by
      simp [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 12) (mul_nonneg (sq_nonneg s) hR)) hK])
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hzero
  let u : E := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := by
    rw [show u = ‖x‖⁻¹ • x from rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
  have hux : ‖x‖ • u = x := by simp [u, smul_smul, mul_inv_cancel₀ hn.ne']
  have hEq (y : E) : s ^ 2 * ⟪x, y⟫_ℝ = (s ^ 2 * ‖x‖) * ⟪u, y⟫_ℝ := by
    rw [mul_assoc, ← real_inner_smul_left u y, hux]
  obtain ⟨hI, hbound⟩ := hμ u hu
  let c : ℝ := 12 * (s ^ 2 * R)
  have hc : 0 ≤ c := by positivity
  have hDom : Integrable (fun y ↦ 1 + c * Real.exp (‖⟪u, y⟫_ℝ‖ / 12)) μ :=
    (integrable_const _).add (hI.const_mul _)
  have hpt (y : E) : Real.exp (s ^ 2 * ⟪x, y⟫_ℝ) ≤ 1 + c * Real.exp (‖⟪u, y⟫_ℝ‖ / 12) := by
    rw [hEq]
    have hn' := mul_le_mul_of_nonneg_left hx (sq_nonneg s)
    have h' := abs_exp_mul_sub_one_le (mul_nonneg (sq_nonneg s) hn.le) (hn'.trans hs) ⟪u, y⟫_ℝ
    apply sub_le_iff_le_add'.mp
    exact (le_abs_self _).trans (h'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hn' (by norm_num)) (Real.exp_pos _).le))
  have hExpI : Integrable (fun y ↦ Real.exp (s ^ 2 * ⟪x, y⟫_ℝ)) μ := by
    refine hDom.mono' (by fun_prop) (ae_of_all _ fun y ↦ ?_)
    simpa only [Real.norm_of_nonneg (Real.exp_pos _).le] using hpt y
  refine ⟨hExpI.integrableOn, ?_⟩
  have h := setIntegral_mono_on hExpI.integrableOn hDom.integrableOn hA (fun y _ ↦ hpt y)
  rw [integral_add (integrable_const _) ((hI.const_mul _).integrableOn), setIntegral_const,
    smul_eq_mul, mul_one, integral_const_mul] at h
  refine h.trans <| add_le_add_right (mul_le_mul_of_nonneg_left ?_ hc) _
  exact (setIntegral_le_integral hI (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).trans hbound

theorem gaussian_localizationMass_centered_sq_le (μ : Measure E) [IsProbabilityMeasure μ]
    {K : ℝ} (hK : 0 ≤ K) (hμ : DirectionalExpBound μ K)
    {s R : ℝ} (hR : 0 ≤ R) (hs : s ^ 2 * R ≤ 1 / 12)
    {A : Set E} (hAm : MeasurableSet A) (hA : ∀ x ∈ A, ‖x‖ ≤ R) :
    Integrable (fun z ↦ (localizationMass μ s A z - μ.real A) ^ 2) (stdGaussian E) ∧
      (∫ z, (localizationMass μ s A z - μ.real A) ^ 2 ∂(stdGaussian E)) ≤ 12 * (s ^ 2 * R) * K := by
  let F := localizationMass μ s A
  let p := μ.real A
  obtain ⟨hF, hF₁⟩ := gaussian_localizationMass μ s A
  obtain ⟨hF₂, hF₂eq⟩ := gaussian_localizationMass_mul μ s hAm hAm hA hA
  change Integrable F _ at hF
  change Integrable (fun z ↦ F z * F z) _ at hF₂
  change (∫ z, F z ∂(stdGaussian E)) = p at hF₁
  change (∫ z, F z * F z ∂(stdGaussian E)) = _ at hF₂eq
  have hExpr (z : E) : (F z - p) ^ 2 = F z * F z - (2 * p) * F z + p ^ 2 := by ring
  have hScale : Integrable (fun z ↦ 2 * p * F z) (stdGaussian E) := hF.const_mul _
  have hSub : Integrable (fun z ↦ F z * F z - 2 * p * F z) (stdGaussian E) := hF₂.sub hScale
  change Integrable (fun z ↦ (F z - p) ^ 2) _ ∧ (∫ z, (F z - p) ^ 2 ∂(stdGaussian E)) ≤ _
  simp_rw [hExpr]
  refine ⟨hSub.add (integrable_const _), ?_⟩
  rw [integral_add hSub (integrable_const (p ^ 2)),
    integral_sub hF₂ hScale, integral_const_mul, integral_const, probReal_univ, one_smul]
  change (∫ z, F z * F z ∂(stdGaussian E)) - 2 * p * (∫ z, F z ∂(stdGaussian E)) + p ^ 2 ≤ _
  rw [hF₁, hF₂eq]
  have hCont : Continuous (fun xy : E × E ↦ Real.exp (s ^ 2 * ⟪xy.1, xy.2⟫_ℝ)) := by fun_prop
  have hi : Integrable (fun xy : E × E ↦ Real.exp (s ^ 2 * ⟪xy.1, xy.2⟫_ℝ))
      ((μ.restrict A).prod (μ.restrict A)) := by
    refine (integrable_prod_iff hCont.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem hAm] with x hx
      exact (localization_overlap_le μ hK hμ hR hs (hA x hx) hAm).1
    · apply (integrable_const (p + 12 * (s ^ 2 * R) * K)).mono'
        hCont.aestronglyMeasurable.norm.integral_prod_right'
      filter_upwards [ae_restrict_mem hAm] with x hx
      simp_rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      rw [Real.norm_of_nonneg (integral_nonneg (fun _ ↦ (Real.exp_pos _).le))]
      exact (localization_overlap_le μ hK hμ hR hs (hA x hx) hAm).2
  have hj := setIntegral_mono_on hi.integral_prod_left (integrable_const (p + 12 * (s ^ 2 * R) * K)) hAm
    (fun x hx ↦ (localization_overlap_le μ hK hμ hR hs (hA x hx) hAm).2)
  rw [setIntegral_const, smul_eq_mul] at hj
  have hp : p ≤ 1 := (measureReal_mono (μ := μ) (subset_univ A)).trans_eq probReal_univ
  have hh := mul_le_mul_of_nonneg_right hp (show 0 ≤ 12 * (s ^ 2 * R) * K by positivity)
  change (∫ x in A, ∫ y in A, Real.exp (s ^ 2 * ⟪x, y⟫_ℝ) ∂μ ∂μ) ≤ p * (p + 12 * (s ^ 2 * R) * K) at hj
  change (∫ x in A, ∫ y in A, Real.exp (s ^ 2 * ⟪x, y⟫_ℝ) ∂μ ∂μ) - 2 * p * p + p ^ 2 ≤ _
  nlinarith only [hj, hh]

theorem gaussian_norm_secondMoment (d : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) (stdGaussian _) ∧
      (∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ 2 ∂(stdGaussian _)) = d := by
  let g := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hi (i : Fin d) : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (x i) ^ 2) g :=
    (IsGaussian.memLp_two_id.eval_piLp i).integrable_sq
  have hEq (i : Fin d) : (∫ x : EuclideanSpace ℝ (Fin d), (x i) ^ 2 ∂g) = 1 := by
    let L := EuclideanSpace.proj (𝕜 := ℝ) i
    have hmean := integral_strongDual_stdGaussian L
    have hvar := variance_dual_stdGaussian L
    have hnorm : ‖L‖ = 1 := by
      rw [show L = innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) by
        ext x; simp [L, EuclideanSpace.inner_single_left], innerSL_apply_norm]
      simp
    rw [variance_eq_integral L.continuous.measurable.aemeasurable, hmean, hnorm] at hvar
    simpa [L] using hvar
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  refine ⟨integrable_finsetSum _ (fun i _ ↦ hi i), ?_⟩
  rw [integral_finsetSum _ (fun i _ ↦ hi i)]
  simp [hEq]

theorem separated_mass_mul_le_of_gaussian (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : CompactLogConcave μ) {K : ℝ} (hK : 0 ≤ K) (hDir : DirectionalExpBound μ K)
    {s R H ε δ : ℝ} (hR : 0 ≤ R) (hH : 0 < H) (hε : 0 < ε) (hδ : 0 ≤ δ)
    (hs : s ^ 2 * R ≤ 1 / 12) (hslow : 12 * (s ^ 2 * R) * K ≤ ε ^ 2 / 8)
    (hGi : Integrable (fun z : E ↦ ‖z‖ ^ 2) (stdGaussian E))
    (hG : (∫ z : E, ‖z‖ ^ 2 ∂(stdGaussian E)) ≤ H ^ 2 / 8)
    {A B : Set E} (hA : IsCompact A) (hB : IsCompact B)
    (hAR : ∀ x ∈ A, ‖x‖ ≤ R) (hBR : ∀ x ∈ B, ‖x‖ ≤ R)
    (hSep : ∀ x ∈ A, ∀ y ∈ B, δ ≤ ‖x - y‖) (M : ℕ)
    (hM : |s| * H * R + s ^ 2 * R ^ 2 / 2 ≤ M) :
    μ.real A * μ.real B ≤ 64 * (Real.exp 1 * (2 * M + 1)) ^ 2 *
      Real.exp (-(s ^ 2 * δ ^ 2 / 4)) + 9 * ε := by
  let g := stdGaussian E
  let U := Metric.closedBall (0 : E) R
  let F := localizationMass μ s A
  let G := localizationMass μ s B
  let J := localizationMass μ s U
  let Fa := fun z ↦ (F z - μ.real A) ^ 2 / ε ^ 2
  let Gb := fun z ↦ (G z - μ.real B) ^ 2 / ε ^ 2
  let Ju := fun z ↦ J z / 8
  let Z : E → ℝ := fun z ↦ ‖z‖ ^ 2 / H ^ 2
  have hF := gaussian_localizationMass_centered_sq_le μ hK hDir hR hs hA.measurableSet hAR
  have hG' := gaussian_localizationMass_centered_sq_le μ hK hDir hR hs hB.measurableSet hBR
  have hJ := gaussian_localizationMass μ s U
  have hFi : Integrable Fa g := hF.1.div_const _
  have hG'i : Integrable Gb g := hG'.1.div_const _
  have hJi : Integrable Ju g := hJ.1.div_const _
  have hZi : Integrable Z g := hGi.div_const _
  have hF' : (∫ z, Fa z ∂g) ≤ 1 / 8 := by
    dsimp only [Fa, F]; rw [integral_div]; apply (div_le_iff₀ (sq_pos_of_pos hε)).2
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using hF.2.trans hslow
  have hG'' : (∫ z, Gb z ∂g) ≤ 1 / 8 := by
    dsimp only [Gb, G]; rw [integral_div]; apply (div_le_iff₀ (sq_pos_of_pos hε)).2
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using hG'.2.trans hslow
  have hJ' : (∫ z, Ju z ∂g) ≤ 1 / 8 := by
    dsimp only [Ju, J]; rw [integral_div, hJ.2]
    exact div_le_div_of_nonneg_right ((measureReal_mono (μ := μ) (subset_univ U)).trans_eq
      probReal_univ) (by norm_num)
  have hZ : (∫ z, Z z ∂g) ≤ 1 / 8 := by
    dsimp only [Z]; rw [integral_div]; apply (div_le_iff₀ (sq_pos_of_pos hH)).2
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using hG
  have hpos (D : Set E) (z : E) : 0 ≤ localizationMass μ s D z :=
    integral_nonneg (fun _ ↦ (Real.exp_pos _).le)
  obtain ⟨z, hz⟩ : ∃ z : E, Fa z + Gb z + Ju z + Z z < 1 := by
    by_contra! h
    have hbig := integral_mono (integrable_const (1 : ℝ)) (((hFi.add hG'i).add hJi).add hZi) h
    rw [integral_const, probReal_univ, one_smul, integral_add' ((hFi.add hG'i).add hJi) hZi,
      integral_add' (hFi.add hG'i) hJi, integral_add' hFi hG'i] at hbig
    linarith
  have hNonFa : 0 ≤ Fa z := by dsimp [Fa]; positivity
  have hNonGb : 0 ≤ Gb z := by dsimp [Gb]; positivity
  have hNonJu : 0 ≤ Ju z := div_nonneg (hpos U z) (by norm_num)
  have hNonZ : 0 ≤ Z z := by dsimp [Z]; positivity
  have hZv : ‖z‖ ≤ H := (sq_le_sq₀ (norm_nonneg z) hH.le).mp
    ((div_le_one (sq_pos_of_pos hH)).mp (show Z z ≤ 1 by linarith))
  have hfz : μ.real A - F z ≤ ε := by
    have hh := (div_le_one (sq_pos_of_pos hε)).mp (show Fa z ≤ 1 by linarith)
    have he := (sq_le_sq₀ (abs_nonneg (F z - μ.real A)) hε.le).mp (by simpa only [sq_abs] using hh)
    linarith [(abs_le.mp he).1]
  have hgz : μ.real B - G z ≤ ε := by
    have hh := (div_le_one (sq_pos_of_pos hε)).mp (show Gb z ≤ 1 by linarith)
    have he := (sq_le_sq₀ (abs_nonneg (G z - μ.real B)) hε.le).mp (by simpa only [sq_abs] using hh)
    linarith [(abs_le.mp he).1]
  have hjz : J z ≤ 8 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 8)).mp (show Ju z ≤ 1 by linarith) |>.trans_eq (one_mul _)
  have hLog (x : E) (hx : ‖x‖ ≤ R) : |localizationExponent s z x| ≤ M := by
    apply (abs_localizationExponent_le s z x).trans
    apply le_trans _ hM
    gcongr
  have hJ₂ := pow_le_pow_left₀ (hpos U z) hjz 2
  have htilt := localizationMass_mul_le_of_separation μ hμ s z hA hB hδ hAR hBR hSep M
    (fun x hx ↦ hLog x (hAR x hx)) (fun y hy ↦ hLog y (hBR y hy))
  have hFu : F z ≤ J z := by
    have hU (x : E) : x ∈ U ↔ ‖x‖ ≤ R := by simp only [U, Metric.mem_closedBall, dist_zero_right]
    have hi := integrableOn_localizationWeight μ s z (A := U) measurableSet_closedBall
      (R := R) (fun x hx ↦ (hU x).mp hx)
    apply setIntegral_mono_set hi (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    exact ae_of_all _ fun x hx ↦ (hU x).mpr (hAR x hx)
  have hdA := mul_le_mul_of_nonneg_right hfz (measureReal_nonneg (μ := μ) (s := B))
  have hdB := mul_le_mul_of_nonneg_left hgz (hpos A z)
  have hpa := mul_le_mul_of_nonneg_left ((measureReal_mono (μ := μ) (subset_univ B)).trans_eq
    probReal_univ) hε.le
  have hpb := mul_le_mul_of_nonneg_right (hFu.trans hjz) hε.le
  have hshell : μ.real A * μ.real B ≤ F z * G z + 9 * ε := by nlinarith only [hdA, hdB, hpa, hpb]
  refine hshell.trans (add_le_add_left (htilt.trans ?_) _)
  calc
    _ ≤ (Real.exp 1 * (2 * (M : ℝ) + 1)) ^ 2 * Real.exp (-(s ^ 2 * δ ^ 2 / 4)) * 8 ^ 2 :=
      mul_le_mul_of_nonneg_left hJ₂ (by positivity)
    _ = _ := by ring

end Overlap

open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace ENNReal

section Radial

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

theorem radial_small_bad_set [BorelSpace E] [ProperSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    {r R δ κ ρ : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) (hδ : 0 < δ) (hκ : κ ≤ 1 / 4) (hρ : 0 ≤ ρ)
    (hHalf : 1 / 2 ≤ μ.real (Metric.closedBall (0 : E) r))
    (hOutside : μ.real (Metric.closedBall (0 : E) R)ᶜ ≤ κ)
    (hSep : ∀ A B : Set E, IsCompact A → IsCompact B →
      (∀ x ∈ A, ‖x‖ ≤ R) → (∀ x ∈ B, ‖x‖ ≤ R) →
      (∀ x ∈ A, ∀ y ∈ B, δ ≤ ‖x - y‖) → μ.real A * μ.real B ≤ ρ) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ r + δ ∧
      μ.real {x : E | R < ‖x‖ ∨ 2 * δ < |‖x‖ - a|} ≤ κ + 6 * ρ := by
  let U := Metric.closedBall (0 : E) R
  let L (a : ℝ) := U ∩ {x : E | ‖x‖ ≤ a}
  let H (a : ℝ) := U ∩ {x : E | a ≤ ‖x‖}
  have hUm (x : E) : x ∈ U ↔ ‖x‖ ≤ R := by simp only [U, Metric.mem_closedBall, dist_zero_right]
  have hUc : IsCompact U := isCompact_closedBall _ _
  have hLc (a : ℝ) : IsCompact (L a) := hUc.inter_right (isClosed_le continuous_norm continuous_const)
  have hHc (a : ℝ) : IsCompact (H a) := hUc.inter_right (isClosed_le continuous_const continuous_norm)
  have hLu (a : ℝ) : ∀ x ∈ L a, ‖x‖ ≤ R := fun x hx ↦ (hUm x).mp hx.1
  have hHu (a : ℝ) : ∀ x ∈ H a, ‖x‖ ≤ R := fun x hx ↦ (hUm x).mp hx.1
  have hUlarge : 1 - κ ≤ μ.real U := by
    have hh := probReal_compl_eq_one_sub (μ := μ) hUc.measurableSet
    change μ.real Uᶜ ≤ κ at hOutside
    linarith
  let N := ⌈r / δ⌉₊
  have hRN : r ≤ (N : ℝ) * δ := (div_le_iff₀ hδ).mp (Nat.le_ceil _)
  have hN : (1 / 2 : ℝ) ≤ μ.real (L ((N : ℝ) * δ)) := by
    apply hHalf.trans (measureReal_mono ?_)
    intro x hx
    have hx' : ‖x‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    exact ⟨(hUm x).mpr (hx'.trans hrR), hx'.trans hRN⟩
  have hex : ∃ n : ℕ, (1 / 2 : ℝ) ≤ μ.real (L ((n : ℝ) * δ)) := ⟨N, hN⟩
  let n := Nat.find hex
  let a := (n : ℝ) * δ
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have haR : a ≤ r + δ := by
    have hn : n ≤ N := Nat.find_min' hex hN
    have hN' : (N : ℝ) < r / δ + 1 := Nat.ceil_lt_add_one (div_nonneg hr hδ.le)
    apply le_of_lt
    calc
      a ≤ (N : ℝ) * δ := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hδ.le
      _ < (r / δ + 1) * δ := mul_lt_mul_of_pos_right hN' hδ
      _ = r + δ := by field_simp
  have hMid : (1 / 2 : ℝ) ≤ μ.real (L a) := Nat.find_spec hex
  have hHigh : μ.real (H (a + 2 * δ)) ≤ 2 * ρ := by
    have hProd := hSep (L a) (H (a + 2 * δ)) (hLc _) (hHc _) (hLu _) (hHu _) (by
      intro x hx y hy
      have hh := norm_sub_norm_le y x
      rw [norm_sub_rev] at hh
      exact (show δ ≤ ‖y‖ - ‖x‖ by linarith [show ‖x‖ ≤ a from hx.2,
        show a + 2 * δ ≤ ‖y‖ from hy.2]).trans hh)
    have hh := mul_le_mul_of_nonneg_right hMid (measureReal_nonneg (μ := μ) (s := H (a + 2 * δ)))
    linarith
  have hLow : μ.real (L (a - 2 * δ)) ≤ 4 * ρ := by
    by_cases hn : n = 0
    · have hempty : L (a - 2 * δ) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        have hx' : ‖x‖ ≤ a - 2 * δ := hx.2
        simp [a, hn] at hx'
        linarith [norm_nonneg x]
      rw [hempty, measureReal_empty]
      positivity
    · have hn' : n - 1 < n := by omega
      have hPrev := Nat.find_min hex hn'
      have ha' : ((n - 1 : ℕ) : ℝ) * δ = a - δ := by
        rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]; dsimp [a]; ring
      rw [ha'] at hPrev
      have hCover : U ⊆ L (a - δ) ∪ H (a - δ) := by
        intro x hx
        rcases le_total ‖x‖ (a - δ) with h | h
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, h⟩
      have hM := (measureReal_mono (μ := μ) hCover).trans (measureReal_union_le _ _)
      have hBig : (1 / 4 : ℝ) ≤ μ.real (H (a - δ)) := by linarith
      have hProd := hSep (L (a - 2 * δ)) (H (a - δ)) (hLc _) (hHc _) (hLu _) (hHu _) (by
        intro x hx y hy
        have hh := norm_sub_norm_le y x
        rw [norm_sub_rev] at hh
        exact (show δ ≤ ‖y‖ - ‖x‖ by linarith [show ‖x‖ ≤ a - 2 * δ from hx.2,
          show a - δ ≤ ‖y‖ from hy.2]).trans hh)
      have hh := mul_le_mul_of_nonneg_left hBig (measureReal_nonneg (μ := μ) (s := L (a - 2 * δ)))
      linarith
  refine ⟨a, ha, haR, ?_⟩
  have hCover : {x : E | R < ‖x‖ ∨ 2 * δ < |‖x‖ - a|} ⊆
      Uᶜ ∪ (L (a - 2 * δ) ∪ H (a + 2 * δ)) := by
    intro x hx
    by_cases hxu : x ∈ U
    · have hx' : 2 * δ < |‖x‖ - a| := hx.resolve_left (not_lt_of_ge ((hUm x).mp hxu))
      rw [lt_abs] at hx'
      rcases hx' with hh | hh
      · exact Or.inr (Or.inr ⟨hxu, by change a + 2 * δ ≤ ‖x‖; linarith⟩)
      · exact Or.inr (Or.inl ⟨hxu, by change ‖x‖ ≤ a - 2 * δ; linarith⟩)
    · exact Or.inl hxu
  exact (measureReal_mono hCover).trans ((measureReal_union_le _ _).trans
    (by linarith [measureReal_union_le (μ := μ) (L (a - 2 * δ)) (H (a + 2 * δ))]))

end Radial

section EnergyIntegral

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

omit [BorelSpace E] in
theorem radial_outside_le (μ : Measure E) [IsFiniteMeasure μ] {R m : ℝ} (hR : 0 < R)
    (hInt : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ)
    (hMoment : (∫ x : E, ‖x‖ ^ 2 ∂μ) ≤ m) :
    μ.real (Metric.closedBall (0 : E) R)ᶜ ≤ m / R ^ 2 := by
  have hMarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (ae_of_all _ fun x : E ↦ sq_nonneg ‖x‖) hInt (R ^ 2)
  apply (le_div_iff₀ (sq_pos_of_pos hR)).mpr
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_ (measure_ne_top _ _)) (sq_nonneg R)).trans
    (hMarkov.trans hMoment)
  intro x hx
  have hx' : R < ‖x‖ := by simpa only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] using hx
  exact (sq_le_sq₀ hR.le (norm_nonneg x)).mpr hx'.le

theorem radial_energy_variance_le (μ : Measure E) [IsProbabilityMeasure μ]
    {R δ a J b T : ℝ} (_hR : 0 ≤ R) (hδ : 0 ≤ δ) (ha : 0 ≤ a) (haR : a ≤ 2 * R) (hT : 0 < T)
    (hI : Integrable (fun x : E ↦ ‖x‖ ^ 8) μ) (hJ : (∫ x : E, ‖x‖ ^ 8 ∂μ) ≤ J)
    (hBad : μ.real {x : E | R < ‖x‖ ∨ 2 * δ < |‖x‖ - a|} ≤ b) :
    variance (fun x : E ↦ ‖x‖ ^ 2) μ ≤ (6 * R * δ) ^ 2 + (J + a ^ 8) / (2 * T) + (T / 2) * b := by
  let D := {x : E | R < ‖x‖ ∨ 2 * δ < |‖x‖ - a|}
  let f := fun x : E ↦ ‖x‖ ^ 2 - a ^ 2
  have hDm : MeasurableSet D :=
    (measurableSet_lt measurable_const continuous_norm.measurable).union
      (measurableSet_lt measurable_const (continuous_norm.sub continuous_const).abs.measurable)
  have hf : Continuous f := (continuous_norm.pow _).sub continuous_const
  have hDom : Integrable (fun x : E ↦ ‖x‖ ^ 8 + a ^ 8) μ := hI.add (integrable_const _)
  have hFourth (x : E) : f x ^ 4 ≤ ‖x‖ ^ 8 + a ^ 8 := by
    dsimp only [f]
    rcases le_total (‖x‖ ^ 2) (a ^ 2) with h | h
    · rw [show (‖x‖ ^ 2 - a ^ 2) ^ 4 = (a ^ 2 - ‖x‖ ^ 2) ^ 4 by ring]
      have hh := pow_le_pow_left₀ (sub_nonneg.mpr h)
        (sub_le_self (a ^ 2) (sq_nonneg ‖x‖)) 4
      norm_num [← pow_mul] at hh
      nlinarith only [hh, pow_nonneg (norm_nonneg x) 8]
    · have hh := pow_le_pow_left₀ (sub_nonneg.mpr h)
        (sub_le_self (‖x‖ ^ 2) (sq_nonneg a)) 4
      norm_num [← pow_mul] at hh
      nlinarith only [hh, pow_nonneg ha 8]
  have hf4 : Integrable (fun x ↦ f x ^ 4) μ := hDom.mono'
    (hf.pow _).aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; exact hFourth x)
  have hf2 : Integrable (fun x ↦ f x ^ 2) μ := (hf4.add (integrable_const (1 : ℝ))).mono'
    (hf.pow _).aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      change f x ^ 2 ≤ f x ^ 4 + 1
      nlinarith only [sq_nonneg (f x ^ 2 - 1), sq_nonneg (f x)])
  have hLp : MemLp f 2 μ := by
    apply (integrable_norm_rpow_iff (p := 2) hf.aestronglyMeasurable (by norm_num) (by simp)).mp
    simpa [Real.norm_eq_abs, sq_abs] using hf2
  have hV : variance (fun x : E ↦ ‖x‖ ^ 2) μ ≤ ∫ x, f x ^ 2 ∂μ := by
    have hMeas : AEStronglyMeasurable (fun x : E ↦ ‖x‖ ^ 2) μ := by fun_prop
    rw [← variance_add_const hMeas (-(a ^ 2))]
    simp_rw [← sub_eq_add_neg]
    change variance f μ ≤ _
    rw [variance_eq_sub hLp]
    exact sub_le_self _ (sq_nonneg _)
  have hNear (x : E) (hx : x ∈ Dᶜ) : f x ^ 2 ≤ (6 * R * δ) ^ 2 := by
    have hx' : ¬ (R < ‖x‖ ∨ 2 * δ < |‖x‖ - a|) := hx
    have hxn : ‖x‖ ≤ R := le_of_not_gt (not_or.mp hx').1
    have hxd : |‖x‖ - a| ≤ 2 * δ := le_of_not_gt (not_or.mp hx').2
    have hh : |f x| ≤ 6 * R * δ := by
      rw [show f x = (‖x‖ - a) * (‖x‖ + a) by dsimp [f]; ring, abs_mul,
        abs_of_nonneg (add_nonneg (norm_nonneg x) ha)]
      calc
        _ ≤ (2 * δ) * (3 * R) := mul_le_mul hxd (by linarith) (by positivity) (mul_nonneg (by norm_num) hδ)
        _ = _ := by ring
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hh 2
  have hFar (x : E) : f x ^ 2 ≤ (‖x‖ ^ 8 + a ^ 8) / (2 * T) + T / 2 := by
    have hh : f x ^ 2 ≤ f x ^ 4 / (2 * T) + T / 2 := by
      apply sub_le_iff_le_add.mp
      apply (le_div_iff₀ (show 0 < 2 * T by positivity)).mpr
      nlinarith only [sq_nonneg (f x ^ 2 - T)]
    exact hh.trans (add_le_add (div_le_div_of_nonneg_right (hFourth x) (show 0 ≤ 2 * T by positivity)) le_rfl)
  have hNearI := setIntegral_mono_on hf2.integrableOn (integrable_const ((6 * R * δ) ^ 2)) hDm.compl hNear
  rw [setIntegral_const, smul_eq_mul] at hNearI
  have hNearB : (∫ x in Dᶜ, f x ^ 2 ∂μ) ≤ (6 * R * δ) ^ 2 :=
    hNearI.trans (mul_le_of_le_one_left (sq_nonneg _) ((measureReal_mono (μ := μ)
      (subset_univ Dᶜ)).trans_eq probReal_univ))
  have hFarI := setIntegral_mono_on hf2.integrableOn
    ((hDom.div_const (2 * T)).add (integrable_const (T / 2))).integrableOn hDm (fun x _ ↦ hFar x)
  have hRest : (∫ x in D, ‖x‖ ^ 8 + a ^ 8 ∂μ) ≤ J + a ^ 8 := by
    refine (setIntegral_le_integral hDom (ae_of_all _ fun x ↦ by positivity)).trans ?_
    rw [integral_add hI (integrable_const (a ^ 8)), integral_const, probReal_univ, one_smul]
    exact add_le_add hJ le_rfl
  have hFarB : (∫ x in D, f x ^ 2 ∂μ) ≤ (J + a ^ 8) / (2 * T) + T / 2 * b := by
    refine hFarI.trans ?_
    rw [integral_add' (hDom.integrableOn.div_const (2 * T)) (integrable_const (T / 2)),
      integral_div, setIntegral_const, smul_eq_mul]
    exact add_le_add (div_le_div_of_nonneg_right hRest (by positivity))
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hBad (by positivity))
  apply hV.trans
  rw [← integral_add_compl hDm hf2]
  linarith

end EnergyIntegral

section EuclideanShell


theorem euclidean_isotropic_second {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (hCov : ∀ i j : Fin d, Integrable (fun x ↦ x i * x j) μ ∧
      (∫ x, x i * x j ∂μ) = if i = j then 1 else 0) (u : (EuclideanSpace ℝ (Fin d))) :
    Integrable (fun y ↦ ⟪u, y⟫_ℝ ^ 2) μ ∧ (∫ y, ⟪u, y⟫_ℝ ^ 2 ∂μ) = ‖u‖ ^ 2 := by
  have hPair (i j : Fin d) : Integrable (fun x : (EuclideanSpace ℝ (Fin d)) ↦ (u i * u j) * (x i * x j)) μ :=
    (hCov i j).1.const_mul _
  have hSum (i : Fin d) := integrable_finsetSum Finset.univ (fun j _ ↦ hPair i j)
  have hExpr (x : (EuclideanSpace ℝ (Fin d))) : ⟪u, x⟫_ℝ ^ 2 = ∑ i, ∑ j, (u i * u j) * (x i * x j) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, pow_two, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [Pi.star_apply, star_trivial]
    ring
  simp_rw [hExpr]
  refine ⟨integrable_finsetSum _ (fun i _ ↦ hSum i), ?_⟩
  simp_rw [integral_finsetSum _ (fun i _ ↦ hSum i), integral_finsetSum _ (fun j _ ↦ hPair _ j),
    integral_const_mul, fun i j ↦ (hCov i j).2]
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [mul_ite, Finset.sum_ite_eq, pow_two]

theorem euclidean_norm_second_of_covariance {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (hCov : ∀ i : Fin d, Integrable (fun x ↦ x i * x i) μ ∧
      (∫ x, x i * x i ∂μ) = 1) :
    Integrable (fun x : (EuclideanSpace ℝ (Fin d)) ↦ ‖x‖ ^ 2) μ ∧ (∫ x : (EuclideanSpace ℝ (Fin d)), ‖x‖ ^ 2 ∂μ) = d := by
  have hI (i : Fin d) : Integrable (fun x : (EuclideanSpace ℝ (Fin d)) ↦ x i ^ 2) μ := by simpa [pow_two] using (hCov i).1
  have hV (i : Fin d) : (∫ x : (EuclideanSpace ℝ (Fin d)), x i ^ 2 ∂μ) = 1 := by simpa [pow_two] using (hCov i).2
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  refine ⟨integrable_finsetSum _ (fun i _ ↦ hI i), ?_⟩
  rw [integral_finsetSum _ (fun i _ ↦ hI i)]
  simp [hV]

private theorem euclidean_eighth_le_of_coord {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) {C : ℝ}
    (hC : ∀ i : Fin d, Integrable (fun x ↦ x i ^ 8) μ ∧ (∫ x, x i ^ 8 ∂μ) ≤ C) :
    Integrable (fun x : (EuclideanSpace ℝ (Fin d)) ↦ ‖x‖ ^ 8) μ ∧ (∫ x : (EuclideanSpace ℝ (Fin d)), ‖x‖ ^ 8 ∂μ) ≤ C * (d : ℝ) ^ 4 := by
  have hsq (f : Fin d → ℝ) : (∑ i, f i) ^ 2 ≤ (d : ℝ) * ∑ i, f i ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin d ↦ (1 : ℝ)) f
  have hI : Integrable (fun x : (EuclideanSpace ℝ (Fin d)) ↦ (d : ℝ) ^ 3 * ∑ i, x i ^ 8) μ :=
    (integrable_finsetSum _ (fun i _ ↦ (hC i).1)).const_mul _
  have hpt (x : (EuclideanSpace ℝ (Fin d))) : ‖x‖ ^ 8 ≤ (d : ℝ) ^ 3 * ∑ i, x i ^ 8 := by
    have h₁ := pow_le_pow_left₀ (sq_nonneg _) (hsq fun i ↦ x i ^ 2) 2
    have h₂ := hsq fun i ↦ x i ^ 4
    norm_num [mul_pow, ← pow_mul] at h₁ h₂
    rw [show ‖x‖ ^ 8 = (‖x‖ ^ 2) ^ 4 by ring, EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ (d : ℝ) ^ 2 * (∑ i, x i ^ 4) ^ 2 := h₁
      _ ≤ (d : ℝ) ^ 2 * ((d : ℝ) * ∑ i, x i ^ 8) := mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ = _ := by ring
  have hNormI : Integrable (fun x : (EuclideanSpace ℝ (Fin d)) ↦ ‖x‖ ^ 8) μ := hI.mono'
    (continuous_norm.pow _).aestronglyMeasurable (ae_of_all _ fun x ↦ by
      simpa only [Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) 8)] using hpt x)
  refine ⟨hNormI, (integral_mono hNormI hI hpt).trans ?_⟩
  rw [integral_const_mul, integral_finsetSum _ (fun i _ ↦ (hC i).1)]
  have hsum : (∑ i : Fin d, ∫ x : (EuclideanSpace ℝ (Fin d)), x i ^ 8 ∂μ) ≤ ∑ _i : Fin d, C :=
    Finset.sum_le_sum (fun i _ ↦ (hC i).2)
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem euclidean_norm_eighth_of_iso_logConcave : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ], CompactLogConcave μ →
      (∀ i : Fin d, Integrable (fun x ↦ x i * x i) μ ∧ (∫ x, x i * x i ∂μ) = 1) →
      Integrable (fun x : (EuclideanSpace ℝ (Fin d)) ↦ ‖x‖ ^ 8) μ ∧ (∫ x : (EuclideanSpace ℝ (Fin d)), ‖x‖ ^ 8 ∂μ) ≤ C * (d : ℝ) ^ 4 := by
  obtain ⟨C, hC, hM⟩ := CompactLogConcave.uniform_moments 8
  refine ⟨C, hC, ?_⟩
  intro d μ _ hLC hCov
  apply euclidean_eighth_le_of_coord
  intro i
  let f := EuclideanSpace.proj (𝕜 := ℝ) i
  let ν := μ.map f
  have hf : AEMeasurable f μ := f.continuous.measurable.aemeasurable
  let : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hf
  have hs : Continuous (fun t : ℝ ↦ t ^ 2) := continuous_id.pow 2
  have hI : Integrable (fun t : ℝ ↦ t ^ 2) ν := by
    rw [integrable_map_measure hs.aestronglyMeasurable hf]
    simpa [f, pow_two, Function.comp_def] using (hCov i).1
  have h2 : (∫ t : ℝ, t ^ 2 ∂ν) ≤ 1 := by
    rw [integral_map hf hs.aestronglyMeasurable]
    simpa [f, pow_two] using (hCov i).2.le
  obtain ⟨h8, hV⟩ := hM ν (hLC.map f) hI h2
  have hExpr (t : ℝ) : ‖t‖ ^ 8 = t ^ 8 := by
    rw [show ‖t‖ ^ 8 = (‖t‖ ^ 2) ^ 4 by ring, Real.norm_eq_abs, sq_abs]; ring
  simp_rw [hExpr] at h8 hV
  exact ⟨h8.comp_aemeasurable hf, (integral_map hf h8.aestronglyMeasurable).symm.trans_le hV⟩

end EuclideanShell

open MeasureTheory ProbabilityTheory Set


private theorem gaussian_shell_exp_term {q : ℝ} (hq : 1 ≤ q) (M : ℕ) (hM : (M : ℝ) ≤ 20 * q ^ 64) :
    64 * (Real.exp 1 * (2 * (M : ℝ) + 1)) ^ 2 * Real.exp (-(q ^ 8 / 4)) ≤
      (64 * 123 ^ 2 * ((17 : ℕ).factorial : ℝ) * 4 ^ 17) / q ^ 2 := by
  have hq0 : 0 < q := by linarith
  have hpow (m n : ℕ) (h : m ≤ n) : q ^ m ≤ q ^ n := pow_le_pow_right₀ hq h
  have hq64 : 1 ≤ q ^ 64 := by simpa only [pow_zero] using hpow 0 64 (by decide)
  have hc : Real.exp 1 * (2 * (M : ℝ) + 1) ≤ 123 * q ^ 64 := by
    calc
      _ ≤ 3 * (2 * (M : ℝ) + 1) := mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (by positivity)
      _ ≤ _ := by linarith
  have hExp : Real.exp (-(q ^ 8 / 4)) ≤ ((17 : ℕ).factorial : ℝ) * 4 ^ 17 / q ^ 136 := by
    have hh := Real.pow_div_factorial_le_exp (x := q ^ 8 / 4) (by positivity) 17
    rw [Real.exp_neg]
    have hi := one_div_le_one_div_of_le (show 0 < (q ^ 8 / 4) ^ 17 / ((17 : ℕ).factorial : ℝ) by positivity) hh
    rw [one_div_div, div_pow, ← pow_mul] at hi
    have he : ((17 : ℕ).factorial : ℝ) / (q ^ (8 * 17) / 4 ^ 17) =
        ((17 : ℕ).factorial : ℝ) * 4 ^ 17 / q ^ 136 := by rw [div_div_eq_mul_div]
    simpa only [one_div, he] using hi
  calc
    _ ≤ 64 * (123 * q ^ 64) ^ 2 * (((17 : ℕ).factorial : ℝ) * 4 ^ 17 / q ^ 136) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hc 2) (by norm_num))
        hExp (Real.exp_pos _).le (by positivity)
    _ = (64 * 123 ^ 2 * ((17 : ℕ).factorial : ℝ) * 4 ^ 17) / q ^ 8 := by
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) (hpow 2 8 (by decide))

noncomputable def gaussianShellSeparationConstant (K : ℝ) : ℝ :=
  64 * 123 ^ 2 * ((17 : ℕ).factorial : ℝ) * 4 ^ 17 + 9 * (384 * (K + 1) + 1)

theorem gaussianShellSeparationConstant_nonneg {K : ℝ} (hK : 0 ≤ K) :
    0 ≤ gaussianShellSeparationConstant K := by unfold gaussianShellSeparationConstant; positivity

theorem separated_mass_mul_le_of_gaussian_shell {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : CompactLogConcave μ) {K q : ℝ} (hK : 0 ≤ K) (hDir : DirectionalExpBound μ K)
    (hq : 3 ≤ q) (hqd : q ^ 64 = (d : ℝ))
    {A B : Set (EuclideanSpace ℝ (Fin d))} (hA : IsCompact A) (hB : IsCompact B)
    (hAR : ∀ x ∈ A, ‖x‖ ≤ 4 * q ^ 36) (hBR : ∀ x ∈ B, ‖x‖ ≤ 4 * q ^ 36)
    (hSep : ∀ x ∈ A, ∀ y ∈ B, q ^ 24 ≤ ‖x - y‖) :
    μ.real A * μ.real B ≤ gaussianShellSeparationConstant K / q ^ 2 := by
  let s : ℝ := 1 / q ^ 20
  let R : ℝ := 4 * q ^ 36
  let H : ℝ := 3 * q ^ 32
  let L : ℝ := 384 * (K + 1) + 1
  let ε : ℝ := L / q ^ 2
  let M : ℕ := 20 * d
  have hq0 : 0 < q := by linarith
  have hq1 : 1 ≤ q := by linarith
  have hL : 0 < L := by dsimp [L]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hH : 0 < H := by dsimp [H]; positivity
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hq41 : 48 ≤ q ^ 4 := by
    calc
      (48 : ℝ) ≤ 3 ^ 4 := by norm_num
      _ ≤ q ^ 4 := pow_le_pow_left₀ (by norm_num) hq 4
  have hsqr : s ^ 2 * R = 4 / q ^ 4 := by dsimp [s, R]; field_simp
  have hs : s ^ 2 * R ≤ 1 / 12 := by
    rw [hsqr]
    apply (div_le_iff₀ (by positivity : 0 < q ^ 4)).mpr
    linarith
  have hεsq : ε ^ 2 = L ^ 2 / q ^ 4 := by dsimp [ε]; rw [div_pow, ← pow_mul]
  have hslow : 12 * (s ^ 2 * R) * K ≤ ε ^ 2 / 8 := by
    have hh : 384 * K ≤ L ^ 2 := by
      have hL1 : 1 ≤ L := by dsimp [L]; linarith
      have hLe := mul_le_mul_of_nonneg_left hL1 hL.le
      dsimp [L] at hLe ⊢
      nlinarith only [hLe]
    rw [hsqr, hεsq]
    calc
      12 * (4 / q ^ 4) * K = (384 * K) / q ^ 4 / 8 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hh (by positivity)) (by norm_num)
  have hG := gaussian_norm_secondMoment d
  have hAUX : (d : ℝ) ≤ H ^ 2 / 8 := by
    have hEq : H ^ 2 = 9 * q ^ 64 := by dsimp [H]; ring
    rw [← hqd, hEq]
    linarith [pow_nonneg hq0.le 64]
  have hM : |s| * H * R + s ^ 2 * R ^ 2 / 2 ≤ M := by
    have hEq : |s| * H * R + s ^ 2 * R ^ 2 / 2 = 12 * q ^ 48 + 8 * q ^ 32 := by
      rw [abs_of_nonneg (by dsimp [s]; positivity : 0 ≤ s)]
      dsimp [s, H, R]
      field_simp; ring
    have hp₁ : q ^ 48 ≤ q ^ 64 := pow_le_pow_right₀ hq1 (by decide)
    have hp₂ : q ^ 32 ≤ q ^ 64 := pow_le_pow_right₀ hq1 (by decide)
    rw [hEq, show (M : ℝ) = 20 * q ^ 64 by simp [M, hqd]]
    linarith
  have hM' : (M : ℝ) ≤ 20 * q ^ 64 := by simp [M, hqd]
  have hSepBound := separated_mass_mul_le_of_gaussian μ hμ hK hDir hR hH hε
    (pow_nonneg hq0.le 24) hs hslow hG.1 (hG.2.trans_le hAUX) hA hB hAR hBR hSep M hM
  have hExpEq : s ^ 2 * (q ^ 24) ^ 2 / 4 = q ^ 8 / 4 := by dsimp [s]; field_simp
  rw [hExpEq] at hSepBound
  refine hSepBound.trans ((add_le_add (gaussian_shell_exp_term hq1 M hM') le_rfl).trans_eq ?_)
  unfold gaussianShellSeparationConstant
  dsimp [ε, L]
  ring


private theorem gaussian_shell_large_dimension {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hLC : CompactLogConcave μ) {K C q : ℝ} (hK : 0 ≤ K) (hDir : DirectionalExpBound μ K)
    (hq : 3 ≤ q) (hqd : q ^ 64 = (d : ℝ))
    (hI₂ : Integrable (fun x : (EuclideanSpace ℝ (Fin d)) ↦ ‖x‖ ^ 2) μ) (h₂ : (∫ x : (EuclideanSpace ℝ (Fin d)), ‖x‖ ^ 2 ∂μ) = d)
    (hI₈ : Integrable (fun x : (EuclideanSpace ℝ (Fin d)) ↦ ‖x‖ ^ 8) μ) (h₈ : (∫ x : (EuclideanSpace ℝ (Fin d)), ‖x‖ ^ 8 ∂μ) ≤ C * q ^ 256) :
    variance (fun x : (EuclideanSpace ℝ (Fin d)) ↦ ‖x‖ ^ 2) μ ≤
      (576 + (C + 3 ^ 8) / 2 + (1 + 6 * gaussianShellSeparationConstant K) / 2) * q ^ 127 := by
  let r : ℝ := 2 * q ^ 32
  let R : ℝ := 4 * q ^ 36
  let δ : ℝ := q ^ 24
  let B := gaussianShellSeparationConstant K
  have hq0 : 0 < q := by linarith
  have hq1 : 1 ≤ q := by linarith
  have hB : 0 ≤ B := gaussianShellSeparationConstant_nonneg hK
  have hr : 0 < r := by dsimp [r]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hpow (m n : ℕ) (h : m ≤ n) : q ^ m ≤ q ^ n := pow_le_pow_right₀ hq1 h
  have hrR : r ≤ R := by
    dsimp [r, R]
    linarith [hpow 32 36 (by decide), pow_nonneg hq0.le 36]
  have hδr : δ ≤ q ^ 32 := hpow 24 32 (by decide)
  have hκ : 1 / q ^ 2 ≤ 1 / 4 := by
    apply one_div_le_one_div_of_le (by norm_num)
    calc
      (4 : ℝ) ≤ 3 ^ 2 := by norm_num
      _ ≤ q ^ 2 := pow_le_pow_left₀ (by norm_num) hq 2
  have hTailr : μ.real (Metric.closedBall (0 : (EuclideanSpace ℝ (Fin d))) r)ᶜ ≤ 1 / 4 := by
    refine (radial_outside_le μ hr hI₂ h₂.le).trans_eq ?_
    rw [← hqd]
    dsimp [r]
    field_simp
    ring
  have hHalf : 1 / 2 ≤ μ.real (Metric.closedBall (0 : (EuclideanSpace ℝ (Fin d))) r) := by
    have hh := probReal_compl_eq_one_sub (μ := μ) (measurableSet_closedBall (x := (0 : (EuclideanSpace ℝ (Fin d)))) (ε := r))
    linarith
  have hTailR : μ.real (Metric.closedBall (0 : (EuclideanSpace ℝ (Fin d))) R)ᶜ ≤ 1 / q ^ 2 := by
    refine (radial_outside_le μ hR hI₂ h₂.le).trans ?_
    rw [← hqd, show q ^ 64 / R ^ 2 = 1 / (16 * q ^ 8) by dsimp [R]; field_simp; ring]
    exact one_div_le_one_div_of_le (by positivity) (by linarith [hpow 2 8 (by decide), pow_nonneg hq0.le 8])
  have hSep A B' hA hB' hAR hBR hsep := separated_mass_mul_le_of_gaussian_shell μ hLC hK hDir hq hqd
    (A := A) (B := B') hA hB' hAR hBR hsep
  obtain ⟨a, ha, har, hBad⟩ := radial_small_bad_set μ hr.le hrR hδ hκ
    (show 0 ≤ B / q ^ 2 by positivity) hHalf hTailR hSep
  have ha32 : a ≤ 3 * q ^ 32 := by dsimp [r] at har; linarith
  have haR : a ≤ 2 * R := by dsimp [R]; linarith [hpow 32 36 (by decide), pow_nonneg hq0.le 36]
  have ha8 : a ^ 8 ≤ 3 ^ 8 * q ^ 256 := by
    simpa only [mul_pow, ← pow_mul] using pow_le_pow_left₀ ha ha32 8
  have hNear : (6 * R * δ) ^ 2 ≤ 576 * q ^ 127 := by
    rw [show (6 * R * δ) ^ 2 = 576 * q ^ 120 by dsimp [R, δ]; ring]
    exact mul_le_mul_of_nonneg_left (hpow 120 127 (by decide)) (by norm_num)
  have hBad' : μ.real {x : (EuclideanSpace ℝ (Fin d)) | R < ‖x‖ ∨ 2 * δ < |‖x‖ - a|} ≤ (1 + 6 * B) / q ^ 2 := by
    refine hBad.trans_eq ?_
    ring
  have hV := radial_energy_variance_le μ hR.le hδ.le ha haR (T := q ^ 129) (by positivity) hI₈ h₈ hBad'
  refine hV.trans ?_
  calc
    _ ≤ 576 * q ^ 127 + (C * q ^ 256 + 3 ^ 8 * q ^ 256) / (2 * q ^ 129) +
        (q ^ 129 / 2) * ((1 + 6 * B) / q ^ 2) := by
      exact add_le_add (add_le_add hNear (div_le_div_of_nonneg_right (add_le_add le_rfl ha8) (by positivity))) le_rfl
    _ = _ := by change _ = (576 + (C + 3 ^ 8) / 2 + (1 + 6 * B) / 2) * q ^ 127; field_simp

theorem euclideanEnergyPowerBound_gaussian : ∃ C : ℝ, 0 ≤ C ∧ EuclideanEnergyPowerBound C (1 / 64) := by
  obtain ⟨K, hK, hExp⟩ := CompactLogConcave.uniform_exp_small
  obtain ⟨C₈, hC₈, hMom⟩ := euclidean_norm_eighth_of_iso_logConcave
  let B := gaussianShellSeparationConstant K
  let C : ℝ := 600 + 4 * C₈ + 3 ^ 8 + 6 * B
  have hB : 0 ≤ B := gaussianShellSeparationConstant_nonneg hK
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro d hd μ hProb hLC _ hCov
  let : IsProbabilityMeasure μ := hProb
  have hCovD (i : Fin d) : Integrable (fun x : (EuclideanSpace ℝ (Fin d)) ↦ x i * x i) μ ∧ (∫ x, x i * x i ∂μ) = 1 := by
    simpa using hCov i i
  obtain ⟨hI₂, h₂⟩ := euclidean_norm_second_of_covariance μ hCovD
  obtain ⟨hI₈, h₈⟩ := hMom μ hLC hCovD
  let q : ℝ := (d : ℝ) ^ (1 / 64 : ℝ)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hq0 : 0 < q := Real.rpow_pos_of_pos hd0 _
  have hrpow (m : ℕ) : q ^ m = (d : ℝ) ^ ((1 / 64 : ℝ) * m) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd0.le]
  have hqd : q ^ 64 = (d : ℝ) := by rw [hrpow]; norm_num
  have hq127 : q ^ 127 = (d : ℝ) ^ (2 - 1 / 64 : ℝ) := by rw [hrpow]; congr 1; norm_num
  have h₈' : (∫ x : (EuclideanSpace ℝ (Fin d)), ‖x‖ ^ 8 ∂μ) ≤ C₈ * q ^ 256 := by
    rwa [show q ^ 256 = (d : ℝ) ^ 4 by rw [← hqd]; ring]
  rw [← hq127]
  by_cases hq : 3 ≤ q
  · have hDir : DirectionalExpBound μ K := directionalExpBound_of_isotropic μ hLC hExp (by
      intro u hu
      simpa only [hu, one_pow] using euclidean_isotropic_second μ hCov u)
    apply (gaussian_shell_large_dimension μ hLC hK hDir hq hqd hI₂ h₂ hI₈ h₈').trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    change 576 + (C₈ + 3 ^ 8) / 2 + (1 + 6 * B) / 2 ≤ C
    dsimp [C]
    linarith [show (0 : ℝ) ≤ 3 ^ 8 by positivity]
  · have hBad : μ.real {x : (EuclideanSpace ℝ (Fin d)) | 0 < ‖x‖ ∨ 2 * 0 < |‖x‖ - 0|} ≤ 1 :=
      (measureReal_mono (subset_univ _)).trans_eq probReal_univ
    have hV := radial_energy_variance_le μ (R := 0) (δ := 0) (a := 0) (J := C₈ * q ^ 256)
      (T := q ^ 128) le_rfl le_rfl le_rfl (by norm_num) (by positivity) hI₈ h₈' hBad
    refine hV.trans ?_
    calc
      _ = ((C₈ + 1) / 2) * q ^ 128 := by field_simp; ring
      _ = ((C₈ + 1) / 2 * q) * q ^ 127 := by ring
      _ ≤ C * q ^ 127 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hh := mul_le_mul_of_nonneg_left (le_of_not_ge hq) (show 0 ≤ (C₈ + 1) / 2 by positivity)
        dsimp [C]
        linarith [show (0 : ℝ) ≤ 3 ^ 8 by positivity]

end OMA.P_mo_388606

theorem OMA.solution : type_of% @OMA.S_mo_388606.main := by
  obtain ⟨C, hC, hBound⟩ := OMA.P_mo_388606.euclideanEnergyPowerBound_gaussian
  exact OMA.P_mo_388606.main_of_euclidean_energy_power hC (by norm_num : (0 : ℝ) < 1 / 64) hBound

