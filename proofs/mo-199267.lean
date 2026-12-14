import OMAStatements.S_mo_199267

/-
Crux. For every n : ℕ, every G : SimpleGraph (Fin n) with [DecidableRel G.Adj],
every d : ℕ with 0 < d and G.IsRegularOfDegree d, every lam : ℝ, and every
f : Fin n → ℝ, there exists w : Fin n → ℝ with w ∈ W G d lam such that
f ⬝ᵥ w = w ⬝ᵥ w and
lam * (f ⬝ᵥ f - w ⬝ᵥ w) ≤ f ⬝ᵥ (lap G d *ᵥ f).
-/

open scoped BigOperators Matrix InnerProductSpace
open Matrix OMA.S_mo_199267

namespace OMA

private theorem lap_eq_smul {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {d : ℕ} (hd : 0 < d) (hreg : G.IsRegularOfDegree d) :
    lap G d = (d : ℝ)⁻¹ • G.lapMatrix ℝ := by
  have hd₀ : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hdeg : G.degMatrix ℝ = (d : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [SimpleGraph.degMatrix, hreg.degree_eq]
    · simp [SimpleGraph.degMatrix, Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  rw [lap, SimpleGraph.lapMatrix, smul_sub, hdeg, smul_smul, inv_mul_cancel₀ hd₀, one_smul]

private theorem spectral_projection {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {d : ℕ} (hd : 0 < d) (hreg : G.IsRegularOfDegree d) (lam : ℝ) (f : Fin n → ℝ) :
    ∃ w ∈ W G d lam, f ⬝ᵥ w = w ⬝ᵥ w ∧
      lam * (f ⬝ᵥ f - w ⬝ᵥ w) ≤ f ⬝ᵥ (lap G d *ᵥ f) := by
  classical
  have hpos : (lap G d).PosSemidef := by
    rw [lap_eq_smul G hd hreg]
    exact (G.posSemidef_lapMatrix ℝ).smul (by positivity)
  let b := hpos.isHermitian.eigenvectorBasis
  let μ := hpos.isHermitian.eigenvalues
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 f
  let a (i : Fin n) := ⟪b i, x⟫_ℝ
  let c (i : Fin n) := if μ i < lam then a i else 0
  let y : EuclideanSpace ℝ (Fin n) := ∑ i, c i • b i
  let T := (lap G d).toLpLin 2 2
  have heig (i : Fin n) : lap G d *ᵥ (b i).ofLp = μ i • (b i).ofLp := by
    simpa [b, μ] using hpos.isHermitian.mulVec_eigenvectorBasis i
  have hTeig (i : Fin n) : T (b i) = μ i • b i := by
    apply WithLp.ofLp_injective
    simpa [T, Matrix.toLpLin_apply] using heig i
  have hx : ∑ i, a i • b i = x := by
    simpa only [a, ← b.repr_apply_apply] using b.sum_repr x
  have hTx : T x = ∑ i, (a i * μ i) • b i := by
    conv_lhs => rw [← hx]
    simp only [map_sum, map_smul, hTeig, smul_smul]
  have hy (i : Fin n) : ⟪b i, y⟫_ℝ = c i := by
    simp [y, inner_sum, real_inner_smul_right, b.inner_eq_ite, mul_ite]
  have pairing (z : EuclideanSpace ℝ (Fin n)) (u : Fin n → ℝ) :
      ⟪∑ i, u i • b i, z⟫_ℝ = ∑ i, u i * ⟪b i, z⟫_ℝ := by
    simp only [sum_inner, real_inner_smul_left]
  have hxx : ⟪x, x⟫_ℝ = ∑ i, a i * a i := by
    exact (congrArg (fun z => ⟪z, x⟫_ℝ) hx.symm).trans (pairing x a)
  have hyx : ⟪y, x⟫_ℝ = ∑ i, c i * a i := pairing x c
  have hyy : ⟪y, y⟫_ℝ = ∑ i, c i * c i := by
    calc
      ⟪y, y⟫_ℝ = ∑ i, c i * ⟪b i, y⟫_ℝ := pairing y c
      _ = _ := by simp only [hy]
  have henergy : ⟪T x, x⟫_ℝ = ∑ i, (a i * μ i) * a i := by
    rw [hTx, pairing]
  have realPairing (u v : EuclideanSpace ℝ (Fin n)) :
      ⟪u, v⟫_ℝ = v.ofLp ⬝ᵥ u.ofLp := by
    have hs : star u.ofLp = u.ofLp := funext fun i => star_trivial (u.ofLp i)
    rw [EuclideanSpace.inner_eq_star_dotProduct, hs]
  refine ⟨y.ofLp, ?_, ?_, ?_⟩
  · rw [show y = ∑ i, c i • b i from rfl, WithLp.ofLp_sum]
    apply Submodule.sum_mem
    intro i _
    rw [WithLp.ofLp_smul]
    by_cases hi : μ i < lam
    · apply Submodule.smul_mem
      have hv : (b i).ofLp ∈ Module.End.eigenspace (lap G d).toLin' (μ i) := by
        rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
        exact heig i
      exact Submodule.mem_iSup_of_mem (μ i) (Submodule.mem_iSup_of_mem hi hv)
    · simp [c, hi]
  · rw [← show ⟪y, x⟫_ℝ = f ⬝ᵥ y.ofLp from realPairing y x,
        ← realPairing y y,
        hyx, hyy]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : μ i < lam <;> simp [c, hi]
  · rw [← show ⟪x, x⟫_ℝ = f ⬝ᵥ f from realPairing x x,
        ← realPairing y y,
        ← show ⟪T x, x⟫_ℝ = f ⬝ᵥ (lap G d *ᵥ f) by
          rw [realPairing, show T x = WithLp.toLp 2 (lap G d *ᵥ f) from
            Matrix.toLpLin_apply 2 2 _ _],
        hxx, hyy, henergy, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : μ i < lam
    · have hp := mul_nonneg (hpos.eigenvalues_nonneg i) (sq_nonneg (a i))
      simpa [c, hi] using (show (0 : ℝ) ≤ (a i * μ i) * a i by
        dsimp [μ]; nlinarith only [hp])
    · simpa [c, hi] using (show lam * (a i * a i) ≤ (a i * μ i) * a i by
        nlinarith only [mul_le_mul_of_nonneg_right (le_of_not_gt hi) (sq_nonneg (a i))])


private def indicatorVector {n : ℕ} (S : Finset (Fin n)) (i : Fin n) : ℝ :=
  if i ∈ S then 1 else 0

private theorem indicator_dot {n : ℕ} (S : Finset (Fin n)) (v : Fin n → ℝ) :
    indicatorVector S ⬝ᵥ v = ∑ i ∈ S, v i := by
  simp_rw [dotProduct, indicatorVector, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  simp

private theorem indicator_energy {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {d : ℕ} (hd : 0 < d) (hreg : G.IsRegularOfDegree d) (S : Finset (Fin n)) :
    indicatorVector S ⬝ᵥ (lap G d *ᵥ indicatorVector S) = (cut G S : ℝ) / d := by
  let g (i j : Fin n) : ℝ := if G.Adj i j then 1 else 0
  have hcut : (cut G S : ℝ) = ∑ i ∈ S, ∑ j ∈ Sᶜ, g i j := by
    rw [← Finset.sum_product S Sᶜ (fun p => g p.1 p.2)]
    change (cut G S : ℝ) = ∑ p ∈ S ×ˢ Sᶜ, if G.Adj p.1 p.2 then 1 else 0
    rw [cut, ← Finset.sum_filter]
    simp
  have hrow (i : Fin n) : ∑ j, g i j = (d : ℝ) := by
    calc
      _ = (G.adjMatrix ℝ *ᵥ fun _ => 1) i := by
        simp [Matrix.mulVec, dotProduct, g]
      _ = _ := by
        rw [G.adjMatrix_mulVec_apply]
        simp [hreg.degree_eq]
  have hadj (i : Fin n) : (G.adjMatrix ℝ *ᵥ indicatorVector S) i = ∑ j ∈ S, g i j := by
    change (fun j => G.adjMatrix ℝ i j) ⬝ᵥ indicatorVector S = _
    rw [dotProduct_comm, indicator_dot]
    simp [g]
  have hd₀ : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [indicator_dot, hcut, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have hparts := (S.sum_add_sum_compl (g i)).trans (hrow i)
  rw [lap, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hadj]
  simp only [indicatorVector, if_pos hi]
  apply (eq_div_iff hd₀).mpr
  calc
    (1 - (d : ℝ)⁻¹ * ∑ j ∈ S, g i j) * d = (d : ℝ) - ∑ j ∈ S, g i j := by
      field_simp
    _ = _ := by linarith only [hparts]

private theorem expansion_denominator {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {d : ℕ} (hd : 0 < d) (S : Finset (Fin n)) (hS : S.Nonempty) :
    (cut G S : ℝ) / ((d : ℝ) * S.card) ≤ φ G d S := by
  by_cases hfull : S = Finset.univ
  · subst S
    simp [φ, cut]
  · have hcard : S.card < n := by
      simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hfull)
    have hcard' : (S.card : ℝ) < n := by exact_mod_cast hcard
    have hk : 0 < (S.card : ℝ) := by exact_mod_cast hS.card_pos
    have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
    unfold φ
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos hd' (lt_min hk (sub_pos.mpr hcard')))
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) hd'.le


private theorem projection_mass {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty)
    {C δ : ℝ} (hsize : (S.card : ℝ) ≤ δ * n) (w : Fin n → ℝ)
    (horth : (∑ i ∈ S, w i) = ∑ i, w i ^ 2)
    (hmoment : (∑ i, w i ^ 4) / n ≤ C * ((∑ i, w i ^ 2) / n) ^ 2) :
    (∑ i, w i ^ 2) ≤ S.card * Real.sqrt (C * δ) := by
  let k : ℝ := S.card
  let q : ℝ := ∑ i, w i ^ 2
  let r : ℝ := ∑ i ∈ S, w i ^ 2
  let t : ℝ := ∑ i, w i ^ 4
  change q ≤ k * Real.sqrt (C * δ)
  change (∑ i ∈ S, w i) = q at horth
  change t / n ≤ C * (q / n) ^ 2 at hmoment
  change k ≤ δ * n at hsize
  have hk : 0 < k := by
    dsimp [k]
    exact_mod_cast hS.card_pos
  have hn : 0 < (n : ℝ) := by
    have hcard : S.card ≤ n := by simpa using Finset.card_le_univ S
    exact_mod_cast hS.card_pos.trans_le hcard
  have hδ : 0 ≤ δ := by
    by_contra! hneg
    exact (not_lt_of_ge (hk.le.trans hsize)) (mul_neg_of_neg_of_pos hneg hn)
  by_cases hq : 0 < q
  · have hr : 0 ≤ r := Finset.sum_nonneg fun i _ => sq_nonneg (w i)
    have ht : 0 ≤ t := Finset.sum_nonneg fun i _ => by positivity
    have hfirst : q ^ 2 ≤ k * r := by
      rw [← horth]
      simpa using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) w
    have hsecond : r ^ 2 ≤ k * t := by
      have hsub : (∑ i ∈ S, w i ^ 4) ≤ t := by
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => by positivity)
      calc
        r ^ 2 ≤ k * ∑ i ∈ S, (w i ^ 2) ^ 2 := by
          simpa [r, k] using
            Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun i => w i ^ 2)
        _ = k * ∑ i ∈ S, w i ^ 4 := by
          congr 1
          exact Finset.sum_congr rfl (fun i _ => by ring)
        _ ≤ k * t := mul_le_mul_of_nonneg_left hsub hk.le
    have htn : t * n ≤ C * q ^ 2 := calc
      t * n = t / n * (n : ℝ) ^ 2 := by field_simp
      _ ≤ (C * (q / n) ^ 2) * (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hmoment (sq_nonneg _)
      _ = C * q ^ 2 := by field_simp
    have hC : 0 ≤ C := by
      by_contra! hneg
      exact (not_lt_of_ge ((mul_nonneg ht hn.le).trans htn))
        (mul_neg_of_neg_of_pos hneg (pow_pos hq 2))
    have hq4 : q ^ 4 ≤ k ^ 3 * t := calc
      q ^ 4 = (q ^ 2) ^ 2 := by ring
      _ ≤ (k * r) ^ 2 := by gcongr
      _ = k ^ 2 * r ^ 2 := by ring
      _ ≤ k ^ 2 * (k * t) := mul_le_mul_of_nonneg_left hsecond (sq_nonneg k)
      _ = k ^ 3 * t := by ring
    have hcancel : q ^ 2 * n ≤ k ^ 3 * C := by
      apply (mul_le_mul_iff_right₀ (pow_pos hq 2)).mp
      calc
        q ^ 2 * (q ^ 2 * n) = q ^ 4 * n := by ring
        _ ≤ (k ^ 3 * t) * n := mul_le_mul_of_nonneg_right hq4 hn.le
        _ = k ^ 3 * (t * n) := by ring
        _ ≤ k ^ 3 * (C * q ^ 2) := mul_le_mul_of_nonneg_left htn (pow_nonneg hk.le _)
        _ = q ^ 2 * (k ^ 3 * C) := by ring
    have hsquare : q ^ 2 ≤ (k * Real.sqrt (C * δ)) ^ 2 := by
      apply (mul_le_mul_iff_right₀ hn).mp
      calc
        n * q ^ 2 = q ^ 2 * n := mul_comm _ _
        _ ≤ k ^ 3 * C := hcancel
        _ = k ^ 2 * C * k := by ring
        _ ≤ k ^ 2 * C * (δ * n) :=
          mul_le_mul_of_nonneg_left hsize (mul_nonneg (sq_nonneg _) hC)
        _ = n * (k * Real.sqrt (C * δ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (mul_nonneg hC hδ)]
          ring
    exact (sq_le_sq₀ hq.le (mul_nonneg hk.le (Real.sqrt_nonneg _))).mp hsquare
  · exact (le_of_not_gt hq).trans (mul_nonneg hk.le (Real.sqrt_nonneg _))

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_199267.main := by
  intro n G inst d hd hreg lam C δ hlam _ hmoment S hS hsize
  obtain ⟨w, hw, horth, henergy⟩ := OMA.spectral_projection G hd hreg lam (OMA.indicatorVector S)
  have hw_sq : w ⬝ᵥ w = ∑ i, w i ^ 2 := by simp [dotProduct, pow_two]
  have hind_sq : OMA.indicatorVector S ⬝ᵥ OMA.indicatorVector S = (S.card : ℝ) := by
    rw [OMA.indicator_dot]
    calc
      ∑ i ∈ S, OMA.indicatorVector S i = ∑ _ ∈ S, (1 : ℝ) :=
        Finset.sum_congr rfl (fun i hi => by simp [OMA.indicatorVector, hi])
      _ = _ := by simp
  rw [OMA.indicator_dot, hw_sq] at horth
  rw [hind_sq, hw_sq, OMA.indicator_energy G hd hreg S] at henergy
  have hmass := OMA.projection_mass hS hsize w horth (hmoment w hw)
  have hk : 0 < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  calc
    lam * (1 - Real.sqrt (C * δ)) ≤ ((cut G S : ℝ) / d) / S.card := by
      apply (le_div_iff₀ hk).mpr
      calc
        lam * (1 - Real.sqrt (C * δ)) * S.card =
            lam * ((S.card : ℝ) - S.card * Real.sqrt (C * δ)) := by ring
        _ ≤ lam * ((S.card : ℝ) - ∑ i, w i ^ 2) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_left hmass _) hlam
        _ ≤ _ := henergy
    _ = (cut G S : ℝ) / ((d : ℝ) * S.card) := div_div _ _ _
    _ ≤ φ G d S := OMA.expansion_denominator G hd S hS
