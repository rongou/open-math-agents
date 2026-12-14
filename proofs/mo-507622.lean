import OMAStatements.S_mo_507622

open Polynomial Filter Topology

private lemma mobiusSlope_sub (a b c d x y : ℝ)
    (hx : a + b * x ≠ 0) (hy : a + b * y ≠ 0) :
    OMA.S_mo_507622.mobiusSlope a b c d x - OMA.S_mo_507622.mobiusSlope a b c d y =
      (a * d - b * c) * (x - y) / ((a + b * x) * (a + b * y)) := by
  unfold OMA.S_mo_507622.mobiusSlope
  rw [div_sub_div _ _ hx hy]
  congr 1
  ring

private lemma cr1_eq (t : ℝ) :
    OMA.S_mo_507622.cr1 t = 2 * (3 - t) / (2 - t) := by
  unfold OMA.S_mo_507622.cr1 OMA.S_mo_507622.crossRatio
  have hnum : (1 - 3) * (2 - (t - 1)) = -(2 * (3 - t)) := by ring
  have hden : (1 - (t - 1)) * (2 - 3) = -(2 - t) := by ring
  rw [hnum, hden, neg_div_neg_eq]

private lemma cr2_eq (t : ℝ) :
    OMA.S_mo_507622.cr2 t = 2 * (3 - Real.exp t) / (2 - Real.exp t) := by
  unfold OMA.S_mo_507622.cr2 OMA.S_mo_507622.crossRatio
  have hnum : (1 - 3) * (2 - (Real.exp t - 1)) = -(2 * (3 - Real.exp t)) := by ring
  have hden : (1 - (Real.exp t - 1)) * (2 - 3) = -(2 - Real.exp t) := by ring
  rw [hnum, hden, neg_div_neg_eq]

private lemma poly_tendsto_zero_eq_zero (p : Polynomial ℝ)
    (h : Tendsto (fun t : ℝ => p.eval t) atTop (nhds 0)) : p = 0 := by
  by_contra hp
  by_cases hdeg : p.natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg] at h hp
    have hc : p.coeff 0 ≠ 0 := by
      intro h0
      apply hp
      simp [h0]
    have hconst : Tendsto (fun _ : ℝ => p.coeff 0) atTop (nhds (p.coeff 0)) := tendsto_const_nhds
    have hsimp : (fun t : ℝ => (Polynomial.C (p.coeff 0)).eval t) = fun _ => p.coeff 0 := by
      ext t; simp
    rw [hsimp] at h
    exact hc (tendsto_nhds_unique hconst h)
  · have hpos : (0 : WithBot ℕ) < p.degree := by
      rw [Polynomial.degree_eq_natDegree hp]
      exact_mod_cast Nat.pos_of_ne_zero hdeg
    have hnorm : Tendsto (fun t : ℝ => ‖p.eval t‖) atTop atTop := by
      have hlead : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
      rcases lt_or_gt_of_ne hlead with hneg | hpos_lc
      · have hbot : Tendsto (fun t : ℝ => p.eval t) atTop atBot :=
          Polynomial.tendsto_atBot_of_leadingCoeff_nonpos p hpos (le_of_lt hneg)
        have hneg_top : Tendsto (fun t : ℝ => -p.eval t) atTop atTop :=
          tendsto_neg_atBot_atTop.comp hbot
        exact (tendsto_norm_atTop_atTop.comp hneg_top).congr fun t => norm_neg (p.eval t)
      · have htop : Tendsto (fun t : ℝ => p.eval t) atTop atTop :=
          Polynomial.tendsto_atTop_of_leadingCoeff_nonneg p hpos (le_of_lt hpos_lc)
        exact Filter.Tendsto.comp tendsto_norm_atTop_atTop htop
    have hnorm0 : Tendsto (fun t : ℝ => ‖p.eval t‖) atTop (nhds 0) := by
      simpa using h.norm
    have h1 : ∀ᶠ t : ℝ in atTop, 1 ≤ ‖p.eval t‖ := hnorm.eventually_ge_atTop 1
    have h2 : ∀ᶠ t : ℝ in atTop, ‖p.eval t‖ < 1 :=
      hnorm0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
    obtain ⟨t, ht1, ht2⟩ := (h1.and h2).exists
    linarith

private lemma poly_mul_exp_neg_tendsto_zero (p : Polynomial ℝ) (k : ℕ) (hk : 0 < k) :
    Tendsto (fun t : ℝ => p.eval t * Real.exp (-((k : ℝ) * t))) atTop (nhds 0) := by
  have heq : (fun t : ℝ => p.eval t * Real.exp (-((k : ℝ) * t))) =
      fun t => ∑ i ∈ Finset.range (p.natDegree + 1),
        p.coeff i * (t ^ i * Real.exp (-((k : ℝ) * t))) := by
    ext t
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [heq]
  have hsum : Tendsto (fun t : ℝ => ∑ i ∈ Finset.range (p.natDegree + 1),
      p.coeff i * (t ^ i * Real.exp (-((k : ℝ) * t)))) atTop
      (nhds (∑ _i ∈ Finset.range (p.natDegree + 1), (0 : ℝ))) := by
    refine tendsto_finset_sum _ fun i _ => ?_
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hmul : Tendsto (fun t : ℝ => (k : ℝ) * t) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hk_pos tendsto_id
    have hexp : Tendsto (fun t : ℝ => ((k : ℝ) * t) ^ i * Real.exp (-((k : ℝ) * t)))
        atTop (nhds 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero i).comp hmul
    have hscale : Tendsto (fun t : ℝ => (p.coeff i / (k : ℝ) ^ i) *
        (((k : ℝ) * t) ^ i * Real.exp (-((k : ℝ) * t)))) atTop (nhds 0) := by
      simpa using hexp.const_mul (p.coeff i / (k : ℝ) ^ i)
    refine hscale.congr fun t => ?_
    have hki : (k : ℝ) ^ i ≠ 0 := pow_ne_zero i (ne_of_gt hk_pos)
    rw [mul_pow]
    field_simp [hki]
  simpa using hsum

private lemma alg_indep_id_exp (G : Polynomial (Polynomial ℝ))
    (hG : ∀ t : ℝ, 3 < t → (G.map (Polynomial.evalRingHom t)).eval (Real.exp t) = 0) :
    G = 0 := by
  by_contra hne
  set d := G.natDegree
  have hcd : G.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
  have hlim : Tendsto (fun t : ℝ => (G.coeff d).eval t) atTop (nhds 0) := by
    have hrhs : Tendsto (fun t : ℝ => - ∑ k ∈ Finset.range d,
        (G.coeff k).eval t * Real.exp (-(((d - k : ℕ) : ℝ) * t))) atTop (nhds 0) := by
      have h1 : Tendsto (fun t : ℝ => ∑ k ∈ Finset.range d,
          (G.coeff k).eval t * Real.exp (-(((d - k : ℕ) : ℝ) * t))) atTop
          (nhds (∑ _k ∈ Finset.range d, (0 : ℝ))) := by
        refine tendsto_finset_sum _ fun k hk => ?_
        have hlt : k < d := Finset.mem_range.mp hk
        exact poly_mul_exp_neg_tendsto_zero (G.coeff k) (d - k) (Nat.sub_pos_of_lt hlt)
      simpa using h1.neg
    refine hrhs.congr' ?_
    filter_upwards [eventually_gt_atTop (3 : ℝ)] with t ht
    have h0 := hG t ht
    rw [Polynomial.eval_eq_sum_range' (n := d + 1)] at h0
    · simp only [Polynomial.coeff_map, Polynomial.coe_evalRingHom] at h0
      rw [Finset.sum_range_succ] at h0
      have hexp_pos : 0 < (Real.exp t) ^ d := pow_pos (Real.exp_pos t) d
      have hexp_ne : (Real.exp t) ^ d ≠ 0 := ne_of_gt hexp_pos
      have hdiv : (∑ k ∈ Finset.range d, (G.coeff k).eval t * (Real.exp t) ^ k) / (Real.exp t) ^ d +
          (G.coeff d).eval t = 0 := by
        have hmul := congrArg (fun x => x / (Real.exp t) ^ d) h0
        simp only [zero_div, add_div] at hmul
        rw [mul_div_cancel_right₀ _ hexp_ne] at hmul
        exact hmul
      have hsum_div : (∑ k ∈ Finset.range d, (G.coeff k).eval t * (Real.exp t) ^ k) / (Real.exp t) ^ d =
          ∑ k ∈ Finset.range d, (G.coeff k).eval t * Real.exp (-(((d - k : ℕ) : ℝ) * t)) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hle : k ≤ d := le_of_lt (Finset.mem_range.mp hk)
        rw [mul_div_assoc]
        congr 1
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_sub]
        congr 1
        have hcast : ((d - k : ℕ) : ℝ) = (d : ℝ) - (k : ℝ) := Nat.cast_sub hle
        rw [hcast]
        ring
      rw [hsum_div] at hdiv
      linarith
    · exact Nat.lt_succ_of_le Polynomial.natDegree_map_le
  exact hcd (poly_tendsto_zero_eq_zero (G.coeff d) hlim)

private noncomputable def clearOne (m : ℕ) (p : Polynomial ℝ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (m + 1),
    Polynomial.C (p.coeff i) * (Polynomial.C 2 * (Polynomial.C 3 - Polynomial.X)) ^ i *
      (Polynomial.C 2 - Polynomial.X) ^ (m - i)

private lemma eval_clearOne (m : ℕ) (p : Polynomial ℝ) (hm : p.natDegree ≤ m) (u : ℝ) (hu : u ≠ 2) :
    (clearOne m p).eval u = (2 - u) ^ m * p.eval (2 * (3 - u) / (2 - u)) := by
  have h2u : 2 - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu)
  unfold clearOne
  rw [Polynomial.eval_finset_sum, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hm), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_C, Polynomial.eval_X]
  rw [div_pow]
  have hpow : (2 - u) ^ m = (2 - u) ^ i * (2 - u) ^ (m - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hle]
  rw [hpow]
  have hpi : (2 - u) ^ i ≠ 0 := pow_ne_zero i h2u
  field_simp [hpi]

private noncomputable def clearTwo (m n : ℕ) (F : Polynomial (Polynomial ℝ)) :
    Polynomial (Polynomial ℝ) :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C (clearOne m (F.coeff k)) *
      (Polynomial.C (Polynomial.C 2) * (Polynomial.C (Polynomial.C 3) - Polynomial.X)) ^ k *
      (Polynomial.C (Polynomial.C 2) - Polynomial.X) ^ (n - k)

private lemma eval_clearTwo (m n : ℕ) (F : Polynomial (Polynomial ℝ))
    (hn : F.natDegree ≤ n) (hm : ∀ k, (F.coeff k).natDegree ≤ m)
    (u v : ℝ) (hu : u ≠ 2) (hv : v ≠ 2) :
    ((clearTwo m n F).map (Polynomial.evalRingHom u)).eval v =
      (2 - u) ^ m * (2 - v) ^ n *
        (F.map (Polynomial.evalRingHom (2 * (3 - u) / (2 - u)))).eval (2 * (3 - v) / (2 - v)) := by
  have h2v : 2 - v ≠ 0 := sub_ne_zero.mpr (Ne.symm hv)
  unfold clearTwo
  rw [Polynomial.map_sum, Polynomial.eval_finset_sum]
  have hdeg : (F.map (Polynomial.evalRingHom (2 * (3 - u) / (2 - u)))).natDegree < n + 1 :=
    Nat.lt_succ_of_le (le_trans Polynomial.natDegree_map_le hn)
  rw [Polynomial.eval_eq_sum_range' hdeg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hle : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_C,
    Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.coe_evalRingHom, Polynomial.coeff_map]
  rw [eval_clearOne m (F.coeff k) (hm k) u hu, div_pow]
  have hpow : (2 - v) ^ n = (2 - v) ^ k * (2 - v) ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hle]
  rw [hpow]
  have hpk : (2 - v) ^ k ≠ 0 := pow_ne_zero k h2v
  field_simp [hpk]

private lemma poly_eq_zero_of_eval_ne_two (p : Polynomial ℝ)
    (h : ∀ x : ℝ, x ≠ 2 → p.eval x = 0) : p = 0 := by
  by_contra hp
  have hinf : (Set.univ \ ({2} : Set ℝ)).Infinite :=
    (Set.infinite_univ (α := ℝ)).sdiff (Set.finite_singleton 2)
  have hsub : (Set.univ \ ({2} : Set ℝ)) ⊆ (p.roots.toFinset : Set ℝ) := by
    intro x hx
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp]
    exact h x (by simpa using hx)
  exact hinf ((p.roots.toFinset.finite_toSet).subset hsub)

theorem OMA.solution : type_of% @OMA.S_mo_507622.main := by
  constructor
  · intro a b c d s1 s2 s3 s4 hdet h14 h23 h1 h2 h3 h4
    unfold OMA.S_mo_507622.crossRatio
    rw [mobiusSlope_sub a b c d s1 s3 h1 h3,
        mobiusSlope_sub a b c d s2 s4 h2 h4,
        mobiusSlope_sub a b c d s1 s4 h1 h4,
        mobiusSlope_sub a b c d s2 s3 h2 h3]
    have hs14 : s1 - s4 ≠ 0 := sub_ne_zero.mpr h14
    have hs23 : s2 - s3 ≠ 0 := sub_ne_zero.mpr h23
    field_simp [hdet, hs14, hs23, h1, h2, h3, h4]
  · intro F hF
    set n := F.natDegree
    set m := (Finset.range (n + 1)).sup (fun k => (F.coeff k).natDegree)
    have hm : ∀ k, (F.coeff k).natDegree ≤ m := by
      intro k
      by_cases hk : k < n + 1
      · exact Finset.le_sup (f := fun k => (F.coeff k).natDegree) (Finset.mem_range.mpr hk)
      · have hgt : F.natDegree < k := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
        simp
    have hG0 : clearTwo m n F = 0 := by
      apply alg_indep_id_exp
      intro t ht
      have ht2 : t ≠ 2 := by linarith
      have hexp2 : Real.exp t ≠ 2 := by
        have h1 : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
        linarith
      rw [eval_clearTwo m n F le_rfl hm t (Real.exp t) ht2 hexp2]
      have hFt := hF t ht
      rw [cr1_eq, cr2_eq] at hFt
      rw [hFt, mul_zero]
    have hFxy : ∀ x y : ℝ, x ≠ 2 → y ≠ 2 →
        (F.map (Polynomial.evalRingHom x)).eval y = 0 := by
      intro x y hx hy
      set u := (2 * x - 6) / (x - 2)
      set v := (2 * y - 6) / (y - 2)
      have hx2 : x - 2 ≠ 0 := sub_ne_zero.mpr hx
      have hy2 : y - 2 ≠ 0 := sub_ne_zero.mpr hy
      have hu2 : u ≠ 2 := by
        intro h
        have h1 : 2 * x - 6 = 2 * (x - 2) := (div_eq_iff hx2).mp h
        linarith
      have hv2 : v ≠ 2 := by
        intro h
        have h1 : 2 * y - 6 = 2 * (y - 2) := (div_eq_iff hy2).mp h
        linarith
      have hux : 2 * (3 - u) / (2 - u) = x := by
        have h2u : 2 - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu2)
        dsimp [u]
        field_simp [hx2, h2u]
        ring
      have hvy : 2 * (3 - v) / (2 - v) = y := by
        have h2v : 2 - v ≠ 0 := sub_ne_zero.mpr (Ne.symm hv2)
        dsimp [v]
        field_simp [hy2, h2v]
        ring
      have heval := eval_clearTwo m n F le_rfl hm u v hu2 hv2
      rw [hG0, Polynomial.map_zero, Polynomial.eval_zero, hux, hvy] at heval
      have h2u : (2 - u) ^ m ≠ 0 := pow_ne_zero m (sub_ne_zero.mpr (Ne.symm hu2))
      have h2v : (2 - v) ^ n ≠ 0 := pow_ne_zero n (sub_ne_zero.mpr (Ne.symm hv2))
      have hprod : (2 - u) ^ m * (2 - v) ^ n ≠ 0 := mul_ne_zero h2u h2v
      exact (mul_eq_zero.mp heval.symm).resolve_left hprod
    exact Polynomial.ext fun k => by
      have hcoeff : ∀ x : ℝ, x ≠ 2 → (F.coeff k).eval x = 0 := by
        intro x hx
        have hpoly : F.map (Polynomial.evalRingHom x) = 0 :=
          poly_eq_zero_of_eval_ne_two _ (fun y hy => hFxy x y hx hy)
        have hk0 := congrArg (fun P => P.coeff k) hpoly
        simpa using hk0
      simpa using poly_eq_zero_of_eval_ne_two (F.coeff k) hcoeff
