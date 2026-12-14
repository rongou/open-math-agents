import OMAStatements.S_mo_316562
import Mathlib

-- Problem: mo-316562
-- Upstream: https://mathoverflow.net/questions/316562
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_316562

open Set

private abbrev I := unitInterval
private abbrev PairMap := C(I × I, ℝ)

private def valid : Set PairMap :=
  {d | (∀ x, d (x, x) = 0) ∧ (∀ x y, d (x, y) = d (y, x)) ∧
    (∀ x y z, d (x, z) ≤ d (x, y) + d (y, z))}

private theorem valid_closed : IsClosed valid := by
  have ev (x y : I) : Continuous (fun d : PairMap => d (x, y)) :=
    continuous_eval_const _
  have he : valid =
    (⋂ x : I, {d : PairMap | d (x, x) = 0}) ∩
    ((⋂ x : I, ⋂ y : I, {d : PairMap | d (x, y) = d (y, x)}) ∩
     (⋂ x : I, ⋂ y : I, ⋂ z : I, {d : PairMap | d (x, z) ≤ d (x, y) + d (y, z)})) := by
    ext d
    simp only [valid, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  rw [he]
  exact (isClosed_iInter fun x => isClosed_eq (ev x x) continuous_const).inter
    ((isClosed_iInter fun x => isClosed_iInter fun y => isClosed_eq (ev x y) (ev y x)).inter
      (isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun z =>
        isClosed_le (ev x z) ((ev x y).add (ev y z))))

private abbrev PM := ↥valid

private instance : CompleteSpace PM := valid_closed.completeSpace_coe

private instance : Nonempty PM := ⟨⟨0, by
  change (∀ x : I, (0 : ℝ) = 0) ∧ _ ∧ _
  exact ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => by simp⟩⟩⟩

private def val (d : PM) (x y : I) : ℝ := d.1 (x, y)

private theorem val_nonneg (d : PM) (x y : I) : 0 ≤ val d x y := by
  have h := d.2.2.2 x y x
  rw [d.2.1 x, ← d.2.2.1 x y] at h
  change 0 ≤ d.1 (x, y)
  linarith

private theorem val_cont (x y : I) : Continuous (fun d : PM => val d x y) :=
  (continuous_eval_const (x, y)).comp continuous_subtype_val

private theorem val_dist (d e : PM) (x y : I) :
    |val d x y - val e x y| ≤ dist d e :=
  ContinuousMap.dist_apply_le_dist (f := d.1) (g := e.1) (x, y)

private noncomputable def proj : ℝ → I := projIcc 0 1 zero_le_one

private theorem proj_cont : Continuous proj := continuous_projIcc

private theorem proj_mono : Monotone proj := monotone_projIcc zero_le_one

private theorem proj_eq (x : I) : proj x = x := projIcc_of_mem zero_le_one x.2

private theorem proj_one : proj 1 = (1 : I) := proj_eq (1 : I)

private theorem proj_zero : proj 0 = (0 : I) := proj_eq (0 : I)

private theorem proj_close (x : I) (t : ℝ) :
    dist (proj ((x : ℝ) + t)) x ≤ |t| := by
  change |(max 0 (min 1 ((x : ℝ) + t))) - (x : ℝ)| ≤ |t|
  have hx0 := x.2.1
  have hx1 := x.2.2
  have ht := le_abs_self t
  have ht' := (abs_le.mp (le_rfl : |t| ≤ |t|)).1
  have ha := abs_nonneg t
  rw [abs_le]
  constructor
  · have hm : (x : ℝ) - |t| ≤ min 1 ((x : ℝ) + t) :=
      le_min (by linarith) (by linarith)
    have h := hm.trans (le_max_right 0 _)
    linarith
  · have hm : max 0 (min 1 ((x : ℝ) + t)) ≤ (x : ℝ) + |t| :=
      max_le (by linarith) ((min_le_right _ _).trans (by linarith))
    linarith

private noncomputable def node (N i : ℕ) (r : ℝ) : I := proj (((i : ℝ) + r) / N)

-- Each grid cell folds back on itself twice. The two pairs of coincident
-- endpoints span the entire cell, and every point moves by at most 3 / (4 * N).
private noncomputable def fold (N : ℕ) (x : I) : I :=
  proj ((x : ℝ) + (3 / 4 / N) * Real.sin (2 * Real.pi * ((N : ℝ) * (x : ℝ))))

private theorem fold_cont (N : ℕ) : Continuous (fold N) :=
  proj_cont.comp (by fun_prop)

private theorem fold_close {N : ℕ} (hN : 0 < N) (x : I) :
    dist (fold N x) x ≤ 3 / 4 / (N : ℝ) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have ha : 0 ≤ (3 / 4 / (N : ℝ)) := by positivity
  apply (proj_close x _).trans
  rw [abs_mul, abs_of_nonneg ha]
  exact mul_le_of_le_one_right ha (Real.abs_sin_le_one _)

private theorem node_coe {N i : ℕ} (hi : i < N) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (node N i r : ℝ) = ((i : ℝ) + r) / N := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hi' : (i : ℝ) + 1 ≤ N := by exact_mod_cast (show i + 1 ≤ N by omega)
  have hmem : ((i : ℝ) + r) / (N : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_iff₀ hN).2 (by linarith)⟩
  exact congrArg Subtype.val (projIcc_of_mem zero_le_one hmem)

private theorem fold_node {N i : ℕ} (hi : i < N) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    fold N (node N i r) =
      proj (((i : ℝ) + r + (3 / 4) * Real.sin (2 * Real.pi * r)) / N) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold fold
  rw [node_coe hi hr hr']
  congr 1
  have hs : 2 * Real.pi * ((N : ℝ) * (((i : ℝ) + r) / N)) =
      2 * Real.pi * r + (i : ℝ) * (2 * Real.pi) := by
    field_simp
    ring
  rw [hs, Real.sin_add_nat_mul_two_pi]
  ring

private theorem fold_pairs {N i : ℕ} (hi : i < N) :
    fold N (node N i 0) = fold N (node N i (3 / 4)) ∧
      fold N (node N i (1 / 4)) = fold N (node N (i + 1) 0) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hs₁ : Real.sin (2 * Real.pi * (1 / 4)) = 1 := by
    rw [show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hs₃ : Real.sin (2 * Real.pi * (3 / 4)) = -1 := by
    rw [show 2 * Real.pi * (3 / 4) = (1 : ℕ) * (2 * Real.pi) - Real.pi / 2 by push_cast; ring,
      Real.sin_nat_mul_two_pi_sub, Real.sin_pi_div_two]
  constructor
  · rw [fold_node hi (by norm_num : (0 : ℝ) ≤ 0) (by norm_num),
      fold_node hi (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num), hs₃]
    simp
  · rw [fold_node hi (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num), hs₁]
    have hn : fold N (node N (i + 1) 0) = proj (((i : ℝ) + 1) / N) := by
      by_cases h : i + 1 < N
      · rw [fold_node h (by norm_num : (0 : ℝ) ≤ 0) (by norm_num)]
        push_cast
        simp
      · have he : i + 1 = N := by omega
        have hn : node N (i + 1) 0 = (1 : I) := by
          simp [node, he, hN.ne', proj_one]
        rw [hn]
        have he' : (i : ℝ) + 1 = (N : ℝ) := by exact_mod_cast he
        simp [fold, he', hN.ne', mul_comm (2 * Real.pi) (N : ℝ),
          show Real.sin ((N : ℝ) * (2 * Real.pi)) = 0 by
            simpa using Real.sin_add_nat_mul_two_pi 0 N, proj_one]
    rw [hn]
    congr 1
    ring

private noncomputable def scale (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

private theorem scale_small {ε : ℝ} (hε : 0 < ε) : ∃ n, scale n < ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  have hn' : 1 / ε < (n : ℝ) + 1 := by linarith
  refine ⟨n, ?_⟩
  unfold scale
  rw [div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 1), mul_comm]
  exact (div_lt_iff₀ hε).mp hn'

private def separated (n : ℕ) : Set PM :=
  {d | ∃ η > 0, ∀ x y, scale n ≤ dist x y → η ≤ val d x y}

private theorem separated_open (n : ℕ) : IsOpen (separated n) := by
  apply Metric.isOpen_iff.mpr
  rintro d ⟨η, hη, hd⟩
  refine ⟨η / 2, by positivity, ?_⟩
  intro e he
  refine ⟨η / 2, by positivity, fun x y hxy => ?_⟩
  have he' : dist e d < η / 2 := he
  have h := (le_abs_self (val d x y - val e x y)).trans (val_dist d e x y)
  rw [dist_comm] at h
  linarith [hd x y hxy]

private noncomputable def addDist (d : PM) (a : ℝ) (ha : 0 ≤ a) : PM := by
  let e : PairMap := ⟨fun p => d.1 p + a * dist p.1 p.2, by fun_prop⟩
  refine ⟨e, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x
    change d.1 (x, x) + a * dist x x = 0
    simp [d.2.1 x]
  · intro x y
    change d.1 (x, y) + a * dist x y = d.1 (y, x) + a * dist y x
    rw [d.2.2.1 x y, dist_comm x y]
  · intro x y z
    change val d x z + a * dist x z ≤
      val d x y + a * dist x y + (val d y z + a * dist y z)
    have h := d.2.2.2 x y z
    change val d x z ≤ val d x y + val d y z at h
    linarith [mul_le_mul_of_nonneg_left (dist_triangle x y z) ha]

private theorem ordinary_dist_le_one (x y : I) : dist x y ≤ 1 := by
  change |(x : ℝ) - (y : ℝ)| ≤ 1
  rw [abs_le]
  exact ⟨by linarith [x.2.1, y.2.2], by linarith [x.2.2, y.2.1]⟩

private theorem separated_dense (n : ℕ) : Dense (separated n) := by
  rw [Metric.dense_iff]
  intro d ε hε
  let e := addDist d (ε / 2) (by positivity)
  have ha : 0 ≤ ε / 2 := by positivity
  refine ⟨e, ?_, ?_⟩
  · apply lt_of_le_of_lt ?_ (show ε / 2 < ε by linarith)
    change dist e.1 d.1 ≤ ε / 2
    rw [ContinuousMap.dist_le ha]
    rintro ⟨x, y⟩
    change |(val d x y + ε / 2 * dist x y) - val d x y| ≤ ε / 2
    rw [add_sub_cancel_left, abs_of_nonneg (mul_nonneg ha dist_nonneg)]
    exact mul_le_of_le_one_right ha (ordinary_dist_le_one x y)
  · refine ⟨(ε / 2) * scale n, mul_pos (by positivity) (scale_pos n), fun x y hxy => ?_⟩
    change (ε / 2) * scale n ≤ val d x y + (ε / 2) * dist x y
    linarith [val_nonneg d x y, mul_le_mul_of_nonneg_left hxy ha]

private def shortcuts (n : ℕ) : Set PM :=
  ⋃ m : ℕ, ⋂ i : Fin (m + 1),
    {d | val d (node (m + 1) i 0) (node (m + 1) i (3 / 4)) < scale n / (m + 1) ∧
      val d (node (m + 1) i (1 / 4)) (node (m + 1) (i + 1) 0) < scale n / (m + 1)}

private theorem shortcuts_open (n : ℕ) : IsOpen (shortcuts n) := by
  apply isOpen_iUnion
  intro m
  apply isOpen_iInter_of_finite
  intro i
  exact (isOpen_lt (val_cont _ _) continuous_const).inter
    (isOpen_lt (val_cont _ _) continuous_const)

private noncomputable def pullFold (d : PM) (N : ℕ) : PM :=
  ⟨⟨fun p => d.1 (fold N p.1, fold N p.2),
      d.1.continuous.comp (((fold_cont N).comp continuous_fst).prodMk
        ((fold_cont N).comp continuous_snd))⟩,
    fun x => d.2.1 (fold N x),
    fun x y => d.2.2.1 (fold N x) (fold N y),
    fun x y z => d.2.2.2 (fold N x) (fold N y) (fold N z)⟩

private theorem shortcuts_dense (n : ℕ) : Dense (shortcuts n) := by
  rw [Metric.dense_iff]
  intro d ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous d.1.continuous) (ε / 2) (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_gt ((3 / 4) / δ)
  let N := m + 1
  have hN : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hclose : 3 / 4 / (N : ℝ) < δ := by
    have hm' : 3 / 4 / δ < (N : ℝ) := by push_cast [N]; linarith
    rw [div_lt_iff₀ hNr, mul_comm]
    exact (div_lt_iff₀ hδ).mp hm'
  let e := pullFold d N
  refine ⟨e, ?_, ?_⟩
  · apply lt_of_le_of_lt ?_ (show ε / 2 < ε by linarith)
    change dist e.1 d.1 ≤ ε / 2
    rw [ContinuousMap.dist_le (by positivity)]
    rintro ⟨x, y⟩
    apply (hd (show dist (fold N x, fold N y) (x, y) < δ from ?_)).le
    exact max_lt ((fold_close hN x).trans_lt hclose) ((fold_close hN y).trans_lt hclose)
  · refine mem_iUnion.mpr ⟨m, mem_iInter.mpr fun i => ?_⟩
    have hp := fold_pairs i.isLt
    have hk : 0 < scale n / ((m : ℝ) + 1) := div_pos (scale_pos n) (by positivity)
    change val d (fold N (node N i 0)) (fold N (node N i (3 / 4))) < _ ∧
      val d (fold N (node N i (1 / 4))) (fold N (node N (i + 1) 0)) < _
    rw [hp.1, hp.2]
    exact ⟨by exact (show d.1 _ = 0 from d.2.1 _).trans_lt hk,
      by exact (show d.1 _ = 0 from d.2.1 _).trans_lt hk⟩

-- Closedness gives completeness. Baire category lets the separation and
-- shortcut constraints hold at every scale for the same continuous function.
private theorem exists_metric :
    ∃ d : PM, ∀ n, d ∈ separated n ∩ shortcuts n := by
  have hd : Dense (⋂ n, separated n ∩ shortcuts n) :=
    dense_iInter_of_isOpen_nat (fun n => (separated_open n).inter (shortcuts_open n))
      (fun n => (separated_dense n).inter_of_isOpen_right (shortcuts_dense n) (shortcuts_open n))
  obtain ⟨d, hd⟩ := hd.nonempty
  exact ⟨d, fun n => mem_iInter.mp hd n⟩

private theorem cover_bound {f : I → ℝ} (hf : Monotone f ∨ Antitone f)
    {a b c e : I} (hab : a ≤ b) (hbc : b ≤ c) (hce : c ≤ e) :
    |f a - f e| ≤ |f a - f c| + |f b - f e| := by
  rcases hf with hf | hf
  · rw [abs_of_nonpos (sub_nonpos.mpr (hf (hab.trans (hbc.trans hce)))),
      abs_of_nonpos (sub_nonpos.mpr (hf (hab.trans hbc))),
      abs_of_nonpos (sub_nonpos.mpr (hf (hbc.trans hce)))]
    linarith [hf hbc]
  · rw [abs_of_nonneg (sub_nonneg.mpr (hf (hab.trans (hbc.trans hce)))),
      abs_of_nonneg (sub_nonneg.mpr (hf (hab.trans hbc))),
      abs_of_nonneg (sub_nonneg.mpr (hf (hbc.trans hce)))]
    linarith [hf hbc]

private theorem no_lipschitz (d : PM) (hd : ∀ n, d ∈ shortcuts n)
    (h : I ≃ₜ I) (C : ℝ) (hC : 0 < C)
    (hLip : ∀ x y, |(h x : ℝ) - h y| ≤ C * val d x y) : False := by
  let f : I → ℝ := fun x => h x
  have hfcont : Continuous f := continuous_subtype_val.comp h.continuous
  have hfinj : Function.Injective f := Subtype.val_injective.comp h.injective
  have hf : Monotone f ∨ Antitone f :=
    (hfcont.strictMono_of_inj hfinj).imp StrictMono.monotone StrictAnti.antitone
  have h01 : (0 : I) ≠ 1 := by norm_num
  have hpos : 0 < |f 0 - f 1| :=
    abs_pos.mpr (sub_ne_zero.mpr fun he => h01 (hfinj he))
  obtain ⟨n, hn⟩ := scale_small (div_pos hpos (show 0 < 2 * C by positivity))
  obtain ⟨m, hm⟩ := mem_iUnion.mp (hd n)
  let N := m + 1
  have hN : (0 : ℝ) < N := by push_cast [N]; positivity
  have hstep (i : ℕ) (hi : i < N) :
      |f (node N i 0) - f (node N (i + 1) 0)| ≤ 2 * C * (scale n / N) := by
    have hshort := mem_iInter.mp hm ⟨i, hi⟩
    simp only [mem_ofPred_eq, ← Nat.cast_succ] at hshort
    change val d (node N i 0) (node N i (3 / 4)) < scale n / N ∧
      val d (node N i (1 / 4)) (node N (i + 1) 0) < scale n / N at hshort
    have hb : node N i 0 ≤ node N i (1 / 4) := by
      exact proj_mono (div_le_div_of_nonneg_right (by linarith) hN.le)
    have hc : node N i (1 / 4) ≤ node N i (3 / 4) := by
      exact proj_mono (div_le_div_of_nonneg_right (by linarith) hN.le)
    have he : node N i (3 / 4) ≤ node N (i + 1) 0 := by
      apply proj_mono (div_le_div_of_nonneg_right ?_ hN.le)
      push_cast
      linarith
    have hfirst := (hLip (node N i 0) (node N i (3 / 4))).trans
      (mul_le_mul_of_nonneg_left hshort.1.le hC.le)
    have hsecond := (hLip (node N i (1 / 4)) (node N (i + 1) 0)).trans
      (mul_le_mul_of_nonneg_left hshort.2.le hC.le)
    change |f (node N i 0) - f (node N i (3 / 4))| ≤ C * (scale n / N) at hfirst
    change |f (node N i (1 / 4)) - f (node N (i + 1) 0)| ≤ C * (scale n / N) at hsecond
    linarith [cover_bound hf hb hc he]
  have hsum (r : ℕ) (hr : r ≤ N) :
      |f (node N 0 0) - f (node N r 0)| ≤ (r : ℝ) * (2 * C * (scale n / N)) := by
    induction r with
    | zero => simp
    | succ r ih =>
      have htri := abs_sub_le (f (node N 0 0)) (f (node N r 0)) (f (node N (r + 1) 0))
      rw [Nat.cast_succ, add_mul, one_mul]
      exact htri.trans (add_le_add (ih (by omega)) (hstep r (by omega)))
  have hstart : node N 0 0 = (0 : I) := by simp [node, proj_zero]
  have hfinish : node N N 0 = (1 : I) := by simp [node, hN.ne', proj_one]
  have ht := hsum N le_rfl
  rw [hstart, hfinish] at ht
  have hh : (N : ℝ) * (2 * C * (scale n / N)) = 2 * C * scale n := by
    field_simp
  rw [hh] at ht
  have hlt := (lt_div_iff₀ (show 0 < 2 * C by positivity)).mp hn
  linarith

end OMA.Aux_mo_316562

open OMA.Aux_mo_316562 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_316562.main) := by
  intro hm
  obtain ⟨d, hd⟩ := exists_metric
  have sep (n : ℕ) := (hd n).1
  have hz (x y : unitInterval) : val d x y = 0 ↔ x = y := by
    refine ⟨fun h => ?_, fun h => h ▸ d.2.1 x⟩
    by_contra hxy
    obtain ⟨n, hn⟩ := scale_small (dist_pos.mpr hxy)
    obtain ⟨η, hη, hsep⟩ := sep n
    linarith [hsep x y hn.le]
  have hforward (x : unitInterval) (ε : ℝ) (hε : 0 < ε) :
      ∃ δ > 0, ∀ y : unitInterval, |(x : ℝ) - y| < δ → val d x y < ε := by
    have hc : Continuous (val d x) := d.1.continuous.comp (continuous_const.prodMk continuous_id)
    obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp hc.continuousAt ε hε
    refine ⟨δ, hδ, fun y hy => ?_⟩
    have hy' : dist x y < δ := hy
    have habs : |val d x y - val d x x| < ε := h (dist_comm x y ▸ hy')
    rw [(hz x x).mpr rfl, sub_zero, abs_of_nonneg (val_nonneg d x y)] at habs
    exact habs
  have hback (x : unitInterval) (ε : ℝ) (hε : 0 < ε) :
      ∃ δ > 0, ∀ y : unitInterval, val d x y < δ → |(x : ℝ) - y| < ε := by
    obtain ⟨n, hn⟩ := scale_small hε
    obtain ⟨η, hη, hsep⟩ := sep n
    refine ⟨η, hη, fun y hy => ?_⟩
    exact (lt_of_not_ge (fun h => (not_le_of_gt hy) (hsep x y h))).trans hn
  obtain ⟨h, C, hC, hLip⟩ := hm (val d) hz d.2.2.1 d.2.2.2 hforward hback
  exact no_lipschitz d (fun n => (hd n).2) h C hC hLip
