import OMAStatements.S_mo_162460

/-!
# Interpolation reduction for Rosenthal tensor products

Credit: @UlteriorAI. The gauges are the discrete interpolation gauges used in
Davis–Figiel–Johnson–Pełczyński factorization. The endpoint argument uses
Rosenthal's dichotomy and Stegall's convex hull theorem.
-/

namespace OMA.R_mo_162460_R1

open OMA.S_mo_162460
open scoped TensorProduct

noncomputable section

open Set
open scoped NNReal

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- The discrete interpolation gauges, starting at the injective endpoint. -/
private def gauge (p q : Seminorm ℝ V) (n : ℕ) : Seminorm ℝ V :=
  ((2 : ℝ≥0)⁻¹ ^ n) • q ⊓ ((2 : ℝ≥0) ^ n) • p

/-- The supremum of the discrete interpolation gauges. -/
private def interp (p q : Seminorm ℝ V) : Seminorm ℝ V :=
  ⨆ n : ℕ, gauge p q n

theorem interpolationGauge_le_projective (p q : Seminorm ℝ V) (n : ℕ) :
    (gauge p q n) ≤ ((2 : ℝ≥0)⁻¹ ^ n) • q :=
  inf_le_left

theorem interpolationGauge_le_injective (p q : Seminorm ℝ V) (n : ℕ) :
    (gauge p q n) ≤ ((2 : ℝ≥0) ^ n) • p :=
  inf_le_right

theorem interpolationGauge_le (p q : Seminorm ℝ V) (n : ℕ) :
    (gauge p q n) ≤ q := by
  refine (interpolationGauge_le_projective p q n).trans fun x => ?_
  rw [smul_apply, NNReal.smul_def, smul_eq_mul]
  refine mul_le_of_le_one_left (apply_nonneg q x) ?_
  exact_mod_cast (pow_le_one₀ (by positivity : 0 ≤ (2 : ℝ≥0)⁻¹)
    (inv_le_one_of_one_le₀ (by norm_num : (1 : ℝ≥0) ≤ 2)) (n := n))

theorem interpolationNorm_le (p q : Seminorm ℝ V) : (interp p q) ≤ q :=
  ciSup_le (interpolationGauge_le p q)

theorem interpolationGauge_le_norm (p q : Seminorm ℝ V) (n : ℕ) :
    (gauge p q n) ≤ (interp p q) :=
  le_ciSup ⟨q, forall_mem_range.mpr (interpolationGauge_le p q)⟩ n

theorem le_interpolationNorm (p q : Seminorm ℝ V) (hpq : p ≤ q) :
    p ≤ (interp p q) := by
  convert interpolationGauge_le_norm p q 0 using 1
  simp [gauge, inf_eq_right.mpr hpq]

theorem interpolationGauge_le_decomposition (p q : Seminorm ℝ V) (n : ℕ) (x v : V) :
    (gauge p q n) x ≤
      (((2 : ℝ≥0)⁻¹ ^ n) • q) v + (((2 : ℝ≥0) ^ n) • p) (x - v) := by
  rw [gauge, Seminorm.inf_apply]
  exact ciInf_le Seminorm.bddBelow_range_add v

theorem interpolationGauge_map_le
    (p q : Seminorm ℝ V) (p' q' : Seminorm ℝ W) (f : V →ₗ[ℝ] W) (C : ℝ≥0)
    (hp : ∀ x, p' (f x) ≤ C * p x) (hq : ∀ x, q' (f x) ≤ C * q x) (n : ℕ) (x : V) :
    (gauge p' q' n) (f x) ≤ C * (gauge p q n) x := by
  simp only [gauge, Seminorm.inf_apply]
  rw [Real.mul_iInf_of_nonneg C.coe_nonneg]
  apply le_ciInf
  intro v
  refine (interpolationGauge_le_decomposition p' q' n (f x) (f v)).trans ?_
  simp only [smul_apply, NNReal.smul_def, smul_eq_mul]
  rw [← f.map_sub, mul_add]
  refine add_le_add ?_ ?_
  · rw [mul_left_comm (C : ℝ)]
    exact mul_le_mul_of_nonneg_left (hq v) (by positivity)
  · rw [mul_left_comm (C : ℝ)]
    exact mul_le_mul_of_nonneg_left (hp (x - v)) (by positivity)

theorem interpolationNorm_map_le
    (p q : Seminorm ℝ V) (p' q' : Seminorm ℝ W) (f : V →ₗ[ℝ] W) (C : ℝ≥0)
    (hp : ∀ x, p' (f x) ≤ C * p x) (hq : ∀ x, q' (f x) ≤ C * q x) (x : V) :
    (interp p' q') (f x) ≤ C * (interp p q) x := by
  rw [interp, Seminorm.iSup_apply
    ⟨q', forall_mem_range.mpr (interpolationGauge_le p' q')⟩]
  refine ciSup_le fun n => (interpolationGauge_map_le p q p' q' f C hp hq n x).trans ?_
  exact mul_le_mul_of_nonneg_left (interpolationGauge_le_norm p q n x) C.coe_nonneg

open Filter Topology

/-- Every fixed vector has small gauges past some index. -/
theorem interpolationGauge_eventually_le (p q : Seminorm ℝ V) (x : V)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, (gauge p q n) x ≤ δ := by
  have hpow : Tendsto (fun n : ℕ => ((2 : ℝ)⁻¹ ^ n) * q x) atTop (𝓝 0) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2 : ℝ)⁻¹)
        (by norm_num : (2 : ℝ)⁻¹ < 1)).mul_const (q x)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hpow.eventually_le_const hδ)
  refine ⟨N, fun n hn => (interpolationGauge_le_projective p q n x).trans ?_⟩
  simpa [smul_apply, NNReal.smul_def, smul_eq_mul] using hN n hn

/-- A vector small in the injective endpoint can be added at a cost of at most
`δ` beyond the larger of the two interpolation norms. -/
theorem interpolationNorm_add_le_of_small (p q : Seminorm ℝ V) (x : V)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y : V, p y < ε →
      (interp p q) (x + y) ≤
        max (interp p q x) (interp p q y) + δ := by
  obtain ⟨N, hN⟩ := interpolationGauge_eventually_le p q x hδ
  refine ⟨δ / (2 : ℝ) ^ N, by positivity, fun y hy => ?_⟩
  rw [interp, Seminorm.iSup_apply ⟨q, forall_mem_range.mpr
    (interpolationGauge_le p q)⟩]
  refine ciSup_le fun n => (map_add_le_add (gauge p q n) x y).trans ?_
  by_cases hn : N ≤ n
  · exact (add_le_add (hN n hn) (interpolationGauge_le_norm p q n y)).trans
      (by
        simpa only [interp, add_comm] using
          add_le_add_left (le_max_right (interp p q x) (interp p q y)) δ)
  · have hg : (gauge p q n) y ≤ δ := by
      refine (interpolationGauge_le_injective p q n y).trans ?_
      simp only [smul_apply, NNReal.smul_def, smul_eq_mul, NNReal.coe_pow, NNReal.coe_ofNat]
      refine (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℝ)) (le_of_not_ge hn))
        (apply_nonneg p y)).trans ?_
      rw [mul_comm, ← le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ N)]
      exact hy.le
    exact add_le_add ((interpolationGauge_le_norm p q n x).trans (le_max_left _ _)) hg

open scoped BigOperators

/-- To exclude an `ℓ₁` basis in the interpolation norm, it suffices to find
a normalized finite combination of arbitrarily small injective norm in every tail. -/
theorem not_containsEll1_interpolationNorm (p q : Seminorm ℝ V)
    (hsmall : ∀ (u : ℕ → V) (C : ℝ), (∀ i, (interp p q) (u i) ≤ C) →
      ∀ (N : ℕ) (ε : ℝ), 0 < ε →
        ∃ (s : Finset ℕ) (a : ℕ → ℝ), (∀ i ∈ s, N ≤ i) ∧
          (∑ i ∈ s, |a i|) = 1 ∧ p (∑ i ∈ s, a i • u i) < ε) :
    ¬ ContainsEll1 ((interp p q)) := by
  classical
  rintro ⟨u, c, C, hc, hC, hb⟩
  have hu (i : ℕ) : (interp p q) (u i) ≤ C := by
    simpa using (hb {i} (fun _ => 1)).2
  have hblocks (m : ℕ) : ∃ (s : Finset ℕ) (a : ℕ → ℝ),
      (∑ i ∈ s, |a i|) = m ∧
      (interp p q) (∑ i ∈ s, a i • u i) ≤ C + m * (c / 2) := by
    induction m with
    | zero => exact ⟨∅, 0, by simp, by simpa using hC.le⟩
    | succ m ih =>
        obtain ⟨s, a, hmass, hsum⟩ := ih
        obtain ⟨ε, hε, hadd⟩ := interpolationNorm_add_le_of_small p q
          (∑ i ∈ s, a i • u i) (show 0 < c / 2 by positivity)
        obtain ⟨t, b, htail, hmass', hsmall'⟩ :=
          hsmall u C hu (s.sup id + 1) ε hε
        have hd : Disjoint s t := Finset.disjoint_left.mpr fun i his hit =>
          (not_lt_of_ge (show i ≤ s.sup id from Finset.le_sup (f := id) his))
            (htail i hit)
        let coeff := s.piecewise a b
        have hs (i : ℕ) (hi : i ∈ s) : coeff i = a i := Finset.piecewise_eq_of_mem s a b hi
        have ht (i : ℕ) (hi : i ∈ t) : coeff i = b i :=
          Finset.piecewise_eq_of_notMem s a b (Finset.disjoint_left.mp hd · hi)
        refine ⟨s ∪ t, coeff, ?_, ?_⟩
        · rw [Finset.sum_union hd,
            Finset.sum_congr rfl (fun i hi => congrArg abs (hs i hi)),
            Finset.sum_congr rfl (fun i hi => congrArg abs (ht i hi)), hmass, hmass']
          push_cast
          rfl
        · rw [Finset.sum_union hd,
            Finset.sum_congr rfl (fun i hi => congrArg (· • u i) (hs i hi)),
            Finset.sum_congr rfl (fun i hi => congrArg (· • u i) (ht i hi))]
          have hy : (interp p q) (∑ i ∈ t, b i • u i) ≤ C := by
            simpa [hmass'] using (hb t b).2
          have hmax := max_le hsum (hy.trans (le_add_of_nonneg_right (by positivity : 0 ≤ (m : ℝ) * (c / 2))))
          refine (hadd _ hsmall').trans ?_
          push_cast
          linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * C / c)
  obtain ⟨s, a, hmass, hsum⟩ := hblocks m
  have hlower := (hb s a).1
  rw [hmass] at hlower
  have hgt := (div_lt_iff₀ hc).mp hm
  linarith

/-- Interpolation cannot introduce an `ℓ₁` basis if no sequence bounded in the
projective endpoint has an `ℓ₁` lower estimate in the injective endpoint. -/
theorem not_containsEll1_interpolationNorm_of_endpoint (p q : Seminorm ℝ V)
    (hendpoint : ∀ (u : ℕ → V) (B d : ℝ), 0 < d → (∀ i, q (u i) ≤ B) →
      ¬ ∀ (s : Finset ℕ) (a : ℕ → ℝ),
        d * (∑ i ∈ s, |a i|) ≤ p (∑ i ∈ s, a i • u i)) :
    ¬ ContainsEll1 ((interp p q)) := by
  classical
  apply not_containsEll1_interpolationNorm p q
  intro u C hu N ε hε
  have hpow : Tendsto (fun n : ℕ => ((2 : ℝ)⁻¹ ^ n) * (C + 1)) atTop (𝓝 0) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2 : ℝ)⁻¹)
        (by norm_num : (2 : ℝ)⁻¹ < 1)).mul_const (C + 1)
  obtain ⟨n, hn⟩ := eventually_atTop.mp
    (hpow.eventually_lt_const (show 0 < ε / 2 by positivity))
  have hC : 0 ≤ C := (apply_nonneg ((interp p q)) (u 0)).trans (hu 0)
  have happ (i : ℕ) : ∃ v : V, q v ≤ (2 : ℝ) ^ n * (C + 1) ∧
      p (u (i + N) - v) ≤ ε / 2 := by
    have hlt : (gauge p q n) (u (i + N)) < C + 1 :=
      lt_of_le_of_lt ((interpolationGauge_le_norm p q n _).trans (hu _)) (by linarith)
    simp only [gauge, Seminorm.inf_apply] at hlt
    obtain ⟨v, hv⟩ := exists_lt_of_ciInf_lt hlt
    simp only [smul_apply, NNReal.smul_def, smul_eq_mul, NNReal.coe_pow,
      NNReal.coe_inv, NNReal.coe_ofNat] at hv
    have hq : (2 : ℝ)⁻¹ ^ n * q v ≤ C + 1 := by
      linarith [show 0 ≤ (2 : ℝ) ^ n * p (u (i + N) - v) by positivity]
    have hp : (2 : ℝ) ^ n * p (u (i + N) - v) ≤ C + 1 := by
      linarith [show 0 ≤ (2 : ℝ)⁻¹ ^ n * q v by positivity]
    rw [inv_pow, inv_mul_eq_div, div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ n),
      mul_comm] at hq
    rw [mul_comm, ← le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ n)] at hp
    refine ⟨v, hq, hp.trans ?_⟩
    simpa [inv_pow, inv_mul_eq_div] using (hn n le_rfl).le
  choose v hvq hvp using happ
  push Not at hendpoint
  obtain ⟨s, a, ha⟩ :=
    hendpoint v ((2 : ℝ) ^ n * (C + 1)) (ε / 2) (by positivity) hvq
  let mass : ℝ := ∑ i ∈ s, |a i|
  have hmass : 0 < mass := by
    have := (apply_nonneg p _).trans_lt ha
    exact pos_of_mul_pos_right this (by positivity)
  have herror :
      p (∑ i ∈ s, a i • u (i + N) - ∑ i ∈ s, a i • v i) ≤ ε / 2 * mass := by
    have hterm (i : ℕ) :
        p (a i • u (i + N) - a i • v i) ≤ ε / 2 * |a i| := by
      rw [← smul_sub, map_smul_eq_mul, Real.norm_eq_abs, mul_comm (ε / 2)]
      exact mul_le_mul_of_nonneg_left (hvp i) (abs_nonneg _)
    have hsum (t : Finset ℕ) :
        p (∑ i ∈ t, (a i • u (i + N) - a i • v i)) ≤ ∑ i ∈ t, ε / 2 * |a i| := by
      induction t using Finset.induction_on with
      | empty => simp
      | insert i t hi ih =>
          rw [Finset.sum_insert hi, Finset.sum_insert hi]
          exact (map_add_le_add p _ _).trans (add_le_add (hterm i) ih)
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact hsum s
  have hunorm : p (∑ i ∈ s, a i • u (i + N)) < ε * mass := by
    refine (le_map_add_map_sub p _ (∑ i ∈ s, a i • v i)).trans_lt ?_
    change p (∑ i ∈ s, a i • v i) < ε / 2 * mass at ha
    linarith
  let shift : ℕ ↪ ℕ := ⟨fun i => i + N, fun _ _ h => Nat.add_right_cancel h⟩
  refine ⟨s.map shift, fun i => mass⁻¹ * a (i - N), ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
    change N ≤ j + N
    omega
  · rw [Finset.sum_map]
    change (∑ i ∈ s, |mass⁻¹ * a (i + N - N)|) = 1
    simp_rw [Nat.add_sub_cancel, abs_mul, abs_of_pos (inv_pos.mpr hmass),
      ← Finset.mul_sum]
    exact inv_mul_cancel₀ hmass.ne'
  · rw [Finset.sum_map]
    change p (∑ i ∈ s, (mass⁻¹ * a (i + N - N)) • u (i + N)) < ε
    simp_rw [Nat.add_sub_cancel, ← smul_smul]
    rw [← Finset.smul_sum, map_smul_eq_mul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hmass), inv_mul_eq_div, div_lt_iff₀ hmass]
    exact hunorm

private theorem exists_close_finite_lift (a : TensorNorm) (E F : BanachSpace)
    (u : TensorProduct ℝ E F) {r : ℝ} (hr : a.norm E F u < r) :
    ∃ (M : Submodule ℝ E) (N : Submodule ℝ F)
      (_ : FiniteDimensional ℝ M) (_ : FiniteDimensional ℝ N)
      (v : TensorProduct ℝ M N),
      TensorProduct.map M.subtype N.subtype v = u ∧ a.norm ⟨M⟩ ⟨N⟩ v < r := by
  classical
  obtain ⟨M, N, hM, hN, h⟩ :=
    TensorProduct.exists_finite_submodule_of_setFinite {u} (Set.finite_singleton _)
  obtain ⟨v, hv⟩ := h (Set.mem_singleton u)
  rw [a.finitely_generated] at hr
  obtain ⟨_, ⟨M', N', hM', hN', v', hv', rfl⟩, hlt⟩ :=
    exists_lt_of_csInf_lt (by exact ⟨_, M, N, hM, hN, v, hv, rfl⟩) hr
  exact ⟨M', N', hM', hN', v', hv', hlt⟩

private theorem exists_common_finite_lifts {ι : Type} [Fintype ι]
    (a : ι → TensorNorm) (E F : BanachSpace)
    (u : ι → TensorProduct ℝ E F) (r : ι → ℝ) (hr : ∀ i, (a i).norm E F (u i) < r i) :
    ∃ (M : Submodule ℝ E) (N : Submodule ℝ F)
      (_ : FiniteDimensional ℝ M) (_ : FiniteDimensional ℝ N)
      (v : ι → TensorProduct ℝ M N),
      ∀ i, TensorProduct.map M.subtype N.subtype (v i) = u i ∧
        (a i).norm ⟨M⟩ ⟨N⟩ (v i) < r i := by
  classical
  choose M N hM hN v hv using fun i => exists_close_finite_lift (a i) E F (u i) (hr i)
  let : ∀ i, FiniteDimensional ℝ (M i) := hM
  let : ∀ i, FiniteDimensional ℝ (N i) := hN
  let M' : Submodule ℝ E := Finset.univ.sup M
  let N' : Submodule ℝ F := Finset.univ.sup N
  have hMle (i : ι) : M i ≤ M' := Finset.le_sup (Finset.mem_univ i)
  have hNle (i : ι) : N i ≤ N' := Finset.le_sup (Finset.mem_univ i)
  let S (i : ι) : M i →L[ℝ] M' :=
    (show M i →ₗᵢ[ℝ] M' from ⟨Submodule.inclusion (hMle i), fun _ => rfl⟩).toContinuousLinearMap
  let T (i : ι) : N i →L[ℝ] N' :=
    (show N i →ₗᵢ[ℝ] N' from ⟨Submodule.inclusion (hNle i), fun _ => rfl⟩).toContinuousLinearMap
  refine ⟨M', N', inferInstance, inferInstance,
    fun i => TensorProduct.map (S i).toLinearMap (T i).toLinearMap (v i), fun i => ⟨?_, ?_⟩⟩
  · change (TensorProduct.map M'.subtype N'.subtype ∘ₗ TensorProduct.map
      (Submodule.inclusion (hMle i)) (Submodule.inclusion (hNle i))) (v i) = u i
    rw [← TensorProduct.map_comp, Submodule.subtype_comp_inclusion, Submodule.subtype_comp_inclusion]
    exact (hv i).1
  · refine ((a i).map_le ⟨M i⟩ ⟨M'⟩ ⟨N i⟩ ⟨N'⟩ (S i) (T i) (v i)).trans_lt ?_
    have hS : ‖S i‖ ≤ 1 := (S i).opNorm_le_bound (by norm_num) (by intro x; rw [one_mul]; exact le_rfl)
    have hT : ‖T i‖ ≤ 1 := (T i).opNorm_le_bound (by norm_num) (by intro x; rw [one_mul]; exact le_rfl)
    exact (mul_le_of_le_one_left ((a i).norm_nonneg _ _ _)
      (mul_le_one₀ hS (norm_nonneg _) hT)).trans_lt (hv i).2

private theorem interpolation_finitely_generated
    (p q : TensorNorm) (P Q : ∀ E F : BanachSpace, Seminorm ℝ (TensorProduct ℝ E F))
    (hP : ∀ E F u, P E F u = p.norm E F u)
    (hQ : ∀ E F u, Q E F u = q.norm E F u)
    (E F : BanachSpace) (u : TensorProduct ℝ E F) :
    interp (P E F) (Q E F) u = sInf {r : ℝ |
      ∃ (M : Submodule ℝ E) (N : Submodule ℝ F)
        (_ : FiniteDimensional ℝ M) (_ : FiniteDimensional ℝ N)
        (v : TensorProduct ℝ M N),
        TensorProduct.map M.subtype N.subtype v = u ∧ interp (P ⟨M⟩ ⟨N⟩) (Q ⟨M⟩ ⟨N⟩) v = r} := by
  classical
  let R := {r : ℝ | ∃ (M : Submodule ℝ E) (N : Submodule ℝ F)
        (_ : FiniteDimensional ℝ M) (_ : FiniteDimensional ℝ N)
        (v : TensorProduct ℝ M N),
        TensorProduct.map M.subtype N.subtype v = u ∧ interp (P ⟨M⟩ ⟨N⟩) (Q ⟨M⟩ ⟨N⟩) v = r}
  change interp (P E F) (Q E F) u = sInf R
  have hRne : R.Nonempty := by
    obtain ⟨M, N, hM, hN, v, hv, _⟩ :=
      exists_close_finite_lift q E F u (show q.norm E F u < q.norm E F u + 1 by linarith)
    exact ⟨_, M, N, hM, hN, v, hv, rfl⟩
  have hRlb : BddBelow R := ⟨0, by
    rintro _ ⟨M, N, hM, hN, v, _, rfl⟩
    exact apply_nonneg _ _⟩
  apply le_antisymm
  · apply le_csInf hRne
    rintro _ ⟨M, N, hM, hN, v, hv, rfl⟩
    rw [← hv]
    have hmap (a : TensorNorm) (x : TensorProduct ℝ M N) :
        a.norm E F (TensorProduct.map M.subtype N.subtype x) ≤ a.norm ⟨M⟩ ⟨N⟩ x :=
      (a.map_le ⟨M⟩ E ⟨N⟩ F M.subtypeL N.subtypeL x).trans
        (mul_le_of_le_one_left (a.norm_nonneg _ _ _)
          (mul_le_one₀ M.norm_subtypeL_le (norm_nonneg _) N.norm_subtypeL_le))
    have hPmap (x : TensorProduct ℝ M N) :
        P E F (TensorProduct.map M.subtype N.subtype x) ≤
          ((1 : ℝ≥0) : ℝ) * P ⟨M⟩ ⟨N⟩ x := by
      simpa only [hP, NNReal.coe_one, one_mul] using hmap p x
    have hQmap (x : TensorProduct ℝ M N) :
        Q E F (TensorProduct.map M.subtype N.subtype x) ≤
          ((1 : ℝ≥0) : ℝ) * Q ⟨M⟩ ⟨N⟩ x := by
      simpa only [hQ, NNReal.coe_one, one_mul] using hmap q x
    simpa only [NNReal.coe_one, one_mul] using
      interpolationNorm_map_le _ _ _ _ _ 1 hPmap hQmap v
  · apply le_of_forall_pos_le_add
    intro ε hε
    let A := interp (P E F) (Q E F) u
    let B := q.norm E F u + 1
    have hB : 0 < B := by dsimp [B]; linarith [q.norm_nonneg E F u]
    have hpow : Tendsto (fun n : ℕ => ((2 : ℝ)⁻¹ ^ n) * B) atTop (𝓝 0) := by
      simpa using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2 : ℝ)⁻¹)
          (by norm_num : (2 : ℝ)⁻¹ < 1)).mul_const B
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hpow.eventually_le_const hε)
    have hsplit (n : Fin K) : ∃ (x : TensorProduct ℝ E F) (b c : ℝ),
        q.norm E F x < b ∧ p.norm E F (u - x) < c ∧
        (2 : ℝ)⁻¹ ^ (n : ℕ) * b + (2 : ℝ) ^ (n : ℕ) * c ≤ A + ε := by
      have hlt : gauge (P E F) (Q E F) n u < A + ε :=
        lt_of_le_of_lt (interpolationGauge_le_norm _ _ _ _) (lt_add_of_pos_right _ hε)
      simp only [gauge, Seminorm.inf_apply] at hlt
      obtain ⟨x, hx⟩ := exists_lt_of_ciInf_lt hlt
      simp only [smul_apply, NNReal.smul_def, smul_eq_mul, NNReal.coe_pow,
        NNReal.coe_inv, NNReal.coe_ofNat, hP, hQ] at hx
      let a₁ := (2 : ℝ)⁻¹ ^ (n : ℕ)
      let a₂ := (2 : ℝ) ^ (n : ℕ)
      let δ := (A + ε - (a₁ * q.norm E F x + a₂ * p.norm E F (u - x))) / (a₁ + a₂)
      have hden : 0 < a₁ + a₂ := by dsimp [a₁, a₂]; positivity
      have hδ : 0 < δ := div_pos (sub_pos.mpr hx) hden
      refine ⟨x, q.norm E F x + δ, p.norm E F (u - x) + δ,
        lt_add_of_pos_right _ hδ, lt_add_of_pos_right _ hδ, ?_⟩
      change a₁ * (q.norm E F x + δ) + a₂ * (p.norm E F (u - x) + δ) ≤ A + ε
      have heq := div_mul_cancel₀ (A + ε - (a₁ * q.norm E F x + a₂ * p.norm E F (u - x)))
        hden.ne'
      change δ * (a₁ + a₂) = _ at heq
      nlinarith only [heq]
    choose x b c hb hc hbc using hsplit
    let a : Option (Fin K × Bool) → TensorNorm
      | none => q
      | some (_, false) => q
      | some (_, true) => p
    let z : Option (Fin K × Bool) → TensorProduct ℝ E F
      | none => u
      | some (n, false) => x n
      | some (n, true) => u - x n
    let r : Option (Fin K × Bool) → ℝ
      | none => B
      | some (n, false) => b n
      | some (n, true) => c n
    have hr (i : Option (Fin K × Bool)) : (a i).norm E F (z i) < r i := by
      rcases i with _ | ⟨n, flag⟩
      · exact lt_add_of_pos_right _ (by norm_num)
      · cases flag
        · exact hb n
        · exact hc n
    obtain ⟨M, N, hM, hN, v, hv⟩ := exists_common_finite_lifts a E F z r hr
    have hu : TensorProduct.map M.subtype N.subtype (v none) = u := (hv none).1
    refine (csInf_le hRlb ⟨M, N, hM, hN, v none, hu, rfl⟩).trans ?_
    change interp (P ⟨M⟩ ⟨N⟩) (Q ⟨M⟩ ⟨N⟩) (v none) ≤ A + ε
    rw [interp, Seminorm.iSup_apply ⟨_, forall_mem_range.mpr (interpolationGauge_le _ _)⟩]
    refine ciSup_le fun n => ?_
    by_cases hn : K ≤ n
    · refine (interpolationGauge_le_projective _ _ _ _).trans ?_
      simp only [smul_apply, NNReal.smul_def, smul_eq_mul, NNReal.coe_pow,
        NNReal.coe_inv, NNReal.coe_ofNat, hQ]
      have hqv : q.norm ⟨M⟩ ⟨N⟩ (v none) < B := (hv none).2
      exact ((mul_le_mul_of_nonneg_left hqv.le (by positivity)).trans (hK n hn)).trans
        (le_add_of_nonneg_left (apply_nonneg _ _))
    · let j : Fin K := ⟨n, lt_of_not_ge hn⟩
      have hsub : v none - v (some (j, false)) = v (some (j, true)) := by
        apply Module.Flat.tensorProduct_mapIncl_injective_of_right M N
        change TensorProduct.map M.subtype N.subtype (v none - v (some (j, false))) =
          TensorProduct.map M.subtype N.subtype (v (some (j, true)))
        rw [map_sub, hu, (hv (some (j, false))).1, (hv (some (j, true))).1]
      refine (interpolationGauge_le_decomposition _ _ n _ (v (some (j, false)))).trans ?_
      simp only [hsub, smul_apply, NNReal.smul_def, smul_eq_mul, NNReal.coe_pow,
        NNReal.coe_inv, NNReal.coe_ofNat, hP, hQ]
      have hqv : q.norm ⟨M⟩ ⟨N⟩ (v (some (j, false))) < b j := (hv (some (j, false))).2
      have hpv : p.norm ⟨M⟩ ⟨N⟩ (v (some (j, true))) < c j := (hv (some (j, true))).2
      exact (add_le_add (mul_le_mul_of_nonneg_left hqv.le (by positivity))
        (mul_le_mul_of_nonneg_left hpv.le (by positivity))).trans (hbc j)

private theorem exists_seminorms (a : TensorNorm) :
    ∃ P : ∀ E F : BanachSpace, Seminorm ℝ (TensorProduct ℝ E F),
      ∀ E F u, P E F u = a.norm E F u := by
  let P (E F : BanachSpace) : Seminorm ℝ (TensorProduct ℝ E F) :=
    Seminorm.ofSMulLE (a.norm E F) ((a.norm_eq_zero E F _).2 rfl) (a.norm_add_le E F)
      (fun c u => by rw [a.norm_smul, Real.norm_eq_abs])
  exact ⟨P, fun _ _ _ => rfl⟩

/-- The classical injective and projective norms satisfy the tensor norm axioms. -/
def H1 : Prop :=
  ∃ p q : TensorNorm,
    (∀ (E F : BanachSpace) (u : TensorProduct ℝ E F), p.norm E F u = sSup {r : ℝ | ∃ (f : StrongDual ℝ E) (g : StrongDual ℝ F),
        ‖f‖ ≤ 1 ∧ ‖g‖ ≤ 1 ∧ |dualPair f g u| = r}) ∧
    (∀ (E F : BanachSpace) (u : TensorProduct ℝ E F), q.norm E F u = sInf {r : ℝ | ∃ (n : ℕ) (x : Fin n → E) (y : Fin n → F),
        (∑ j, x j ⊗ₜ[ℝ] y j) = u ∧ (∑ j, ‖x j‖ * ‖y j‖) = r}) ∧
    (∀ E F u, p.norm E F u ≤ q.norm E F u)

/-- Projectively bounded sequences on Rosenthal inputs have no injective
`ℓ₁` lower bound. -/
def H2 : Prop :=
  ∀ (E F : BanachSpace), IsRosenthal E → IsRosenthal F →
    ∀ (u : ℕ → TensorProduct ℝ E F) (B d : ℝ), 0 < d →
      (∀ i, sInf {r : ℝ | ∃ (n : ℕ) (x : Fin n → E) (y : Fin n → F),
        (∑ j, x j ⊗ₜ[ℝ] y j) = u i ∧ (∑ j, ‖x j‖ * ‖y j‖) = r} ≤ B) →
      ¬ ∀ (s : Finset ℕ) (a : ℕ → ℝ),
        d * (∑ i ∈ s, |a i|) ≤ sSup {r : ℝ | ∃ (f : StrongDual ℝ E) (g : StrongDual ℝ F),
        ‖f‖ ≤ 1 ∧ ‖g‖ ≤ 1 ∧ |dualPair f g (∑ i ∈ s, a i • u i)| = r}

theorem main : H1 → H2 → type_of% @OMA.S_mo_162460.main := by
  rintro ⟨p, q, hp, hq, hpq⟩ hendpoint
  obtain ⟨P, hP⟩ := exists_seminorms p
  obtain ⟨Q, hQ⟩ := exists_seminorms q
  have hlo (E F : BanachSpace) : P E F ≤ (interp (P E F) (Q E F)) :=
    le_interpolationNorm _ _ fun u => by rw [hP, hQ]; exact hpq E F u
  let α : TensorNorm := {
    norm := fun E F => (interp (P E F) (Q E F))
    norm_nonneg := fun E F => apply_nonneg _
    norm_eq_zero := fun E F u => by
      constructor
      · intro h
        apply (p.norm_eq_zero E F u).1
        rw [← hP E F u]
        exact le_antisymm ((hlo E F u).trans_eq h) (apply_nonneg _ _)
      · rintro rfl
        exact map_zero _
    norm_add_le := fun _ _ => map_add_le_add _
    norm_smul := fun _ _ c u => by rw [map_smul_eq_mul, Real.norm_eq_abs]
    norm_tmul_le := fun E F x y =>
      (interpolationNorm_le (P E F) (Q E F) (x ⊗ₜ[ℝ] y)).trans
        (by rw [hQ]; exact q.norm_tmul_le E F x y)
    dual_le_norm := fun E F f g u => by
      refine (p.dual_le_norm E F f g u).trans ?_
      rw [← hP E F u]
      exact mul_le_mul_of_nonneg_left (hlo E F u) (by positivity)
    map_le := fun E₁ E₂ F₁ F₂ S T u => by
      let C : ℝ≥0 := ‖S‖₊ * ‖T‖₊
      apply interpolationNorm_map_le (C := C)
      · intro v
        rw [hP, hP]
        exact p.map_le E₁ E₂ F₁ F₂ S T v
      · intro v
        rw [hQ, hQ]
        exact q.map_le E₁ E₂ F₁ F₂ S T v
    finitely_generated := interpolation_finitely_generated p q P Q hP hQ }
  refine ⟨α, fun E F hE hF => ?_⟩
  apply not_containsEll1_interpolationNorm_of_endpoint (P E F) (Q E F)
  intro u B d hd hB
  simp_rw [hP, hp]
  exact hendpoint E F hE hF u B d hd (fun i => by rw [← hq, ← hQ]; exact hB i)

end

end OMA.R_mo_162460_R1
