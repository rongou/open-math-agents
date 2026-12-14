import OMAStatements.S_mo_378824

open OMA.S_mo_378824

private lemma tendsto_bohrTop_iff {A : Set Circle} {f : ℕ → ℤ} {a : ℤ} :
    @Filter.Tendsto ℕ ℤ f Filter.atTop (@nhds ℤ (bohrTop A) a) ↔
      ∀ z ∈ A, Filter.Tendsto (fun n => (z : Circle) ^ f n) Filter.atTop (nhds ((z : Circle) ^ a)) := by
  rw [bohrTop]
  simp only [nhds_iInf, nhds_induced, Filter.tendsto_iInf, Filter.tendsto_comap_iff]
  rfl

private lemma integral_cos_two_pi_int {k : ℤ} (hk : k ≠ 0) :
    ∫ t in (0 : ℝ)..1, Real.cos (2 * Real.pi * (k : ℝ) * t) = 0 := by
  have hc : (2 * Real.pi * (k : ℝ)) ≠ 0 := by
    have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    exact mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hk'
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x => Real.sin (2 * Real.pi * (k : ℝ) * x) / (2 * Real.pi * (k : ℝ)))
        (Real.cos (2 * Real.pi * (k : ℝ) * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun x => 2 * Real.pi * (k : ℝ) * x) (2 * Real.pi * (k : ℝ)) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi * (k : ℝ))
    have h2 := (Real.hasDerivAt_sin (2 * Real.pi * (k : ℝ) * t)).comp t h1
    have h3 := h2.div_const (2 * Real.pi * (k : ℝ))
    simpa [mul_div_cancel_right₀ _ hc] using h3
  have hint : IntervalIntegrable (fun t : ℝ => Real.cos (2 * Real.pi * (k : ℝ) * t))
      MeasureTheory.volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  rw [mul_one, mul_zero, Real.sin_zero, zero_div, sub_zero]
  have h2 : 2 * Real.pi * (k : ℝ) = ((2 * k : ℤ) : ℝ) * Real.pi := by
    push_cast
    ring
  rw [h2, Real.sin_int_mul_pi (2 * k), zero_div]

private lemma no_nontrivial_conv_univ : ¬ HasNontrivialConvSeq Set.univ Set.univ := by
  rintro ⟨f, a, hinj, _, htend⟩
  rw [tendsto_bohrTop_iff] at htend
  -- For every t : ℝ, 1 - cos(2π (f n - a) t) → 0
  have hpt : ∀ t : ℝ,
      Filter.Tendsto (fun n => 1 - Real.cos (2 * Real.pi * ((f n - a : ℤ) : ℝ) * t))
        Filter.atTop (nhds 0) := by
    intro t
    let z : Circle := Circle.exp (2 * Real.pi * t)
    have hz : Filter.Tendsto (fun n => (z : Circle) ^ f n) Filter.atTop (nhds (z ^ a)) :=
      htend z (Set.mem_univ z)
    have hz1 : Filter.Tendsto (fun n => (z : Circle) ^ (f n - a)) Filter.atTop (nhds 1) := by
      have hmul := hz.mul_const (z ^ a)⁻¹
      rw [mul_inv_cancel] at hmul
      refine hmul.congr fun n => ?_
      rw [zpow_sub]
    have hre : Filter.Tendsto (fun n => (((z ^ (f n - a) : Circle) : ℂ)).re) Filter.atTop (nhds 1) := by
      have h1 : Filter.Tendsto (fun n => ((z ^ (f n - a) : Circle) : ℂ)) Filter.atTop (nhds (1 : ℂ)) :=
        (continuous_subtype_val.tendsto (1 : Circle)).comp hz1
      exact (Complex.continuous_re.tendsto (1 : ℂ)).comp h1
    have hcos : ∀ n, (((z ^ (f n - a) : Circle) : ℂ)).re =
        Real.cos (2 * Real.pi * ((f n - a : ℤ) : ℝ) * t) := by
      intro n
      have : (z ^ (f n - a) : Circle) = Circle.exp (((f n - a : ℤ) : ℝ) * (2 * Real.pi * t)) := by
        simp only [z, ← Circle.exp_zsmul, zsmul_eq_mul]
      rw [this, Circle.coe_exp, Complex.exp_mul_I]
      simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
        Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
      congr 1
      ring
    simp_rw [← hcos]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hre
  -- By dominated convergence on [0, 1], the integrals tend to 0.
  have hint_zero : Filter.Tendsto
      (fun n => ∫ t in (0 : ℝ)..1, (1 - Real.cos (2 * Real.pi * ((f n - a : ℤ) : ℝ) * t)))
      Filter.atTop (nhds 0) := by
    have hdom := MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => (2 : ℝ))
      (F := fun n t => 1 - Real.cos (2 * Real.pi * ((f n - a : ℤ) : ℝ) * t))
      (f := fun _ => (0 : ℝ))
      (μ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))
      (fun n => (continuous_const.sub (Real.continuous_cos.comp (continuous_const.mul continuous_id))).aestronglyMeasurable)
      (MeasureTheory.integrable_const (2 : ℝ))
      (fun n => Filter.Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_le]
        have h1 : |Real.cos (2 * Real.pi * ((f n - a : ℤ) : ℝ) * t)| ≤ 1 := Real.abs_cos_le_one _
        constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2])
      (Filter.Eventually.of_forall fun t => hpt t)
    simp only [MeasureTheory.integral_zero] at hdom
    refine hdom.congr fun n => ?_
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  -- On the other hand, for all sufficiently large n, f n - a ≠ 0, so the integral is 1.
  have hev : ∀ᶠ n in Filter.atTop,
      (∫ t in (0 : ℝ)..1, (1 - Real.cos (2 * Real.pi * ((f n - a : ℤ) : ℝ) * t))) = 1 := by
    have hfin : { n : ℕ | f n = a }.Finite :=
      Set.Finite.preimage hinj.injOn (Set.finite_singleton a)
    rcases hfin.bddAbove with ⟨N, hN⟩
    filter_upwards [Filter.eventually_gt_atTop N] with n hn
    have hne : f n - a ≠ 0 := by
      intro h0
      have hfa : f n = a := sub_eq_zero.mp h0
      have : n ≤ N := hN hfa
      omega
    have hci : IntervalIntegrable (fun t : ℝ => Real.cos (2 * Real.pi * ((f n - a : ℤ) : ℝ) * t))
        MeasureTheory.volume 0 1 :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_sub intervalIntegrable_const hci]
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero, integral_cos_two_pi_int hne,
      sub_zero]
  have h1 : Filter.Tendsto
      (fun n => ∫ t in (0 : ℝ)..1, (1 - Real.cos (2 * Real.pi * ((f n - a : ℤ) : ℝ) * t)))
      Filter.atTop (nhds 1) :=
    tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hint_zero h1
  norm_num at h01

private lemma not_isSplittingFamily_of_countable {F : Set (Set ℕ)} (hF : F.Countable) :
    ¬ IsSplittingFamily F := by
  classical
  intro hsplit
  by_cases hne : F.Nonempty
  · rcases hF.exists_eq_range hne with ⟨g, rfl⟩
    -- Inductively define infinite nested sets X k
    let step : ℕ → Set ℕ → Set ℕ := fun k X =>
      if (X ∩ g k).Infinite then X ∩ g k else X \ g k
    let X : ℕ → Set ℕ := fun k => Nat.rec Set.univ step k
    have hX_inf : ∀ k, (X k).Infinite := by
      intro k
      induction k with
      | zero => exact Set.infinite_univ
      | succ k ih =>
        show (step k (X k)).Infinite
        dsimp only [step]
        split_ifs with h
        · exact h
        · have hdisj : X k = (X k ∩ g k) ∪ (X k \ g k) := (Set.inter_union_diff (X k) (g k)).symm
          rw [hdisj] at ih
          exact (Set.infinite_union.mp ih).resolve_left h
    have hX_sub : ∀ k, X (k + 1) ⊆ X k := by
      intro k
      show step k (X k) ⊆ X k
      dsimp only [step]
      split_ifs
      · exact Set.inter_subset_left
      · exact Set.diff_subset
    have hX_anti : Antitone X := antitone_nat_of_succ_le hX_sub
    -- Pick a strictly increasing sequence x k ∈ X k
    have hpick : ∀ k (m : ℕ), ∃ n ∈ X k, m < n := fun k m => (hX_inf k).exists_gt m
    let x : ℕ → ℕ := fun k =>
      Nat.rec (Classical.choose (hpick 0 0)) (fun n prev => Classical.choose (hpick (n + 1) prev)) k
    have hx_mem : ∀ k, x k ∈ X k := by
      intro k
      cases k with
      | zero => exact (Classical.choose_spec (hpick 0 0)).1
      | succ k => exact (Classical.choose_spec (hpick (k + 1) (x k))).1
    have hx_mono : StrictMono x := strictMono_nat_of_lt_succ fun k =>
      (Classical.choose_spec (hpick (k + 1) (x k))).2
    have hY_inf : (Set.range x).Infinite := Set.infinite_range_of_injective hx_mono.injective
    rcases hsplit (Set.range x) hY_inf with ⟨S, ⟨k, rfl⟩, h1, h2⟩
    -- For all m ≥ k + 1, x m ∈ X (k + 1)
    have htail : ∀ m ≥ k + 1, x m ∈ X (k + 1) := fun m hm => hX_anti hm (hx_mem m)
    have hcase : (X (k + 1) ⊆ g k) ∨ (X (k + 1) ∩ g k = ∅) := by
      show (step k (X k) ⊆ g k) ∨ (step k (X k) ∩ g k = ∅)
      dsimp only [step]
      split_ifs
      · exact Or.inl Set.inter_subset_right
      · exact Or.inr (by ext y; simp)
    rcases hcase with hsub | hdisj
    · -- Then Set.range x \ g k is finite
      have hfin : (Set.range x \ g k).Finite := by
        refine (Set.finite_lt_nat (k + 1)).image x |>.subset ?_
        rintro _ ⟨⟨m, rfl⟩, hnot⟩
        refine ⟨m, ?_, rfl⟩
        by_contra hge
        exact hnot (hsub (htail m (not_lt.mp hge)))
      exact h2 hfin
    · -- Then Set.range x ∩ g k is finite
      have hfin : (Set.range x ∩ g k).Finite := by
        refine (Set.finite_lt_nat (k + 1)).image x |>.subset ?_
        rintro _ ⟨⟨m, rfl⟩, hmem⟩
        refine ⟨m, ?_, rfl⟩
        by_contra hge
        have : x m ∈ X (k + 1) ∩ g k := ⟨htail m (not_lt.mp hge), hmem⟩
        rw [hdisj] at this
        exact this
      exact h1 hfin
  · rcases hsplit Set.univ Set.infinite_univ with ⟨S, hS, _, _⟩
    exact hne ⟨S, hS⟩

private lemma aleph0_lt_splittingNumber : Cardinal.aleph0 < splittingNumber := by
  have hne : { c : Cardinal | ∃ F : Set (Set ℕ), IsSplittingFamily F ∧ Cardinal.mk F = c }.Nonempty := by
    refine ⟨Cardinal.mk (Set.univ : Set (Set ℕ)), Set.univ, ?_, rfl⟩
    intro X hX
    -- Split X into even and odd indices of its enumeration
    let e : ℕ → ℕ := Nat.nth (· ∈ X)
    have he_inj : Function.Injective e := Nat.nth_injective hX
    have he_mem : ∀ n, e n ∈ X := fun n => Nat.nth_mem_of_infinite hX n
    refine ⟨Set.range (fun n => e (2 * n)), Set.mem_univ _, ?_, ?_⟩
    · have h2 : Function.Injective (fun n : ℕ => e (2 * n)) := fun a b h => by
        have := he_inj h
        omega
      refine (Set.infinite_range_of_injective h2).mono ?_
      rintro _ ⟨n, rfl⟩
      exact ⟨he_mem (2 * n), n, rfl⟩
    · have h2 : Function.Injective (fun n : ℕ => e (2 * n + 1)) := fun a b h => by
        have := he_inj h
        omega
      refine (Set.infinite_range_of_injective h2).mono ?_
      rintro _ ⟨n, rfl⟩
      refine ⟨he_mem (2 * n + 1), ?_⟩
      rintro ⟨m, hm⟩
      have := he_inj hm
      omega
  obtain ⟨F, hF, hcard⟩ := csInf_mem hne
  rw [splittingNumber, ← hcard]
  by_contra hle
  rw [not_lt] at hle
  have hcnt : F.Countable := Cardinal.le_aleph0_iff_set_countable.mp hle
  exact not_isSplittingFamily_of_countable hcnt hF

private lemma tendsto_of_unsplit_real {u : ℕ → ℝ} (hbdd : ∀ n, |u n| ≤ 1)
    (hunsplit : ∀ q : ℚ, (∀ᶠ n in Filter.atTop, u n < q) ∨ (∀ᶠ n in Filter.atTop, (q : ℝ) ≤ u n)) :
    ∃ L : ℝ, Filter.Tendsto u Filter.atTop (nhds L) := by
  -- Use Cauchy sequence criterion in ℝ
  suffices h : CauchySeq u from cauchySeq_tendsto_of_complete h
  rw [Metric.cauchySeq_iff]
  intro ε hε
  -- Cover [-1, 1] by finitely many rational intervals of length < ε/2
  obtain ⟨q, hq_pos, hq_lt⟩ : ∃ q : ℚ, (0 : ℝ) < q ∧ (q : ℝ) < ε / 2 := by
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (half_pos hε)
    exact ⟨q, by linarith, h2⟩
  -- Find the least integer k with -1 + k * q ≥ 1
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / (q : ℝ))
  -- For each j ≤ N, let r j = -1 + j * q
  let r : ℕ → ℚ := fun j => -1 + (j : ℚ) * q
  have hN_ge : (1 : ℝ) < (r N : ℝ) := by
    simp only [r, Rat.cast_add, Rat.cast_neg, Rat.cast_one, Rat.cast_mul, Rat.cast_natCast]
    have hq0 : (0 : ℝ) < q := hq_pos
    have : 2 < (N : ℝ) * (q : ℝ) := (div_lt_iff₀ hq0).mp hN
    linarith
  have h0_le : ∀ n, (r 0 : ℝ) ≤ u n := by
    intro n
    simp only [r, Nat.cast_zero, zero_mul, add_zero, Rat.cast_neg, Rat.cast_one]
    exact (abs_le.mp (hbdd n)).1
  -- There exists a smallest j ≤ N such that eventually u n < r j
  have hex : ∃ j : ℕ, ∀ᶠ n in Filter.atTop, u n < r j := by
    refine ⟨N, Filter.Eventually.of_forall fun n => ?_⟩
    exact lt_of_le_of_lt (abs_le.mp (hbdd n)).2 hN_ge
  classical
  let j := Nat.find hex
  have hj_lt : ∀ᶠ n in Filter.atTop, u n < r j := Nat.find_spec hex
  have hj_pos : 0 < j := by
    by_contra hj0
    have hj0' : j = 0 := Nat.eq_zero_of_not_pos hj0
    rw [hj0'] at hj_lt
    rcases hj_lt.exists with ⟨n, hn⟩
    linarith [h0_le n]
  have hj_ge : ∀ᶠ n in Filter.atTop, (r (j - 1) : ℝ) ≤ u n := by
    have hnot : ¬ ∀ᶠ n in Filter.atTop, u n < r (j - 1) :=
      Nat.find_min hex (Nat.sub_lt hj_pos Nat.one_pos)
    exact (hunsplit (r (j - 1))).resolve_left hnot
  rcases (hj_lt.and hj_ge).exists_forall_of_atTop with ⟨M, hM⟩
  refine ⟨M, fun m hm n hn => ?_⟩
  have hm' := hM m hm
  have hn' := hM n hn
  rw [Real.dist_eq, abs_lt]
  have hdiff : (r j : ℝ) - (r (j - 1) : ℝ) = (q : ℝ) := by
    simp only [r, Rat.cast_add, Rat.cast_neg, Rat.cast_one, Rat.cast_mul, Rat.cast_natCast]
    have : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
      rw [Nat.cast_sub (Nat.succ_le_of_lt hj_pos), Nat.cast_one]
    rw [this]
    ring
  constructor <;> linarith

private lemma splittingNumber_le_of_no_conv {A : Set Circle} {I : Set ℤ}
    (hI : I.Infinite) (hno : ¬ HasNontrivialConvSeq A (diffSet I)) :
    splittingNumber ≤ Cardinal.mk A := by
  by_contra hlt
  rw [not_le] at hlt
  -- Pick an injective sequence a : ℕ → ℤ with range in I
  obtain ⟨a, ha_inj, ha_mem⟩ : ∃ a : ℕ → ℤ, Function.Injective a ∧ ∀ n, a n ∈ I := by
    haveI : Infinite I := hI.to_subtype
    let f := Infinite.natEmbedding I
    exact ⟨fun n => (f n).1, fun x y h => f.injective (Subtype.ext h), fun n => (f n).2⟩
  -- Define the family F of subsets of ℕ
  let F1 : Set (Set ℕ) := Set.range (fun p : A × ℚ => { n : ℕ | (((p.1 : Circle) ^ a n : Circle) : ℂ).re < p.2 })
  let F2 : Set (Set ℕ) := Set.range (fun p : A × ℚ => { n : ℕ | (((p.1 : Circle) ^ a n : Circle) : ℂ).im < p.2 })
  let F : Set (Set ℕ) := F1 ∪ F2
  have hcard_F : Cardinal.mk F < splittingNumber := by
    have h1 : Cardinal.mk F1 ≤ Cardinal.mk A * Cardinal.aleph0 := by
      calc Cardinal.mk F1 ≤ Cardinal.mk (A × ℚ) := Cardinal.mk_range_le
        _ = Cardinal.mk A * Cardinal.aleph0 := by simp [Cardinal.mk_prod, Cardinal.mk_denumerable]
    have h2 : Cardinal.mk F2 ≤ Cardinal.mk A * Cardinal.aleph0 := by
      calc Cardinal.mk F2 ≤ Cardinal.mk (A × ℚ) := Cardinal.mk_range_le
        _ = Cardinal.mk A * Cardinal.aleph0 := by simp [Cardinal.mk_prod, Cardinal.mk_denumerable]
    have hmax : max (Cardinal.mk A) Cardinal.aleph0 < splittingNumber :=
      max_lt hlt aleph0_lt_splittingNumber
    have hmul : Cardinal.mk A * Cardinal.aleph0 < splittingNumber := by
      calc Cardinal.mk A * Cardinal.aleph0
          ≤ max (Cardinal.mk A) Cardinal.aleph0 * max (Cardinal.mk A) Cardinal.aleph0 :=
            mul_le_mul' (le_max_left _ _) (le_max_right _ _)
        _ = max (Cardinal.mk A) Cardinal.aleph0 :=
            Cardinal.mul_eq_self (le_max_right _ _)
        _ < splittingNumber := hmax
    have hadd : Cardinal.mk F ≤ Cardinal.mk F1 + Cardinal.mk F2 := Cardinal.mk_union_le F1 F2
    calc Cardinal.mk F ≤ Cardinal.mk F1 + Cardinal.mk F2 := hadd
      _ ≤ Cardinal.mk A * Cardinal.aleph0 + Cardinal.mk A * Cardinal.aleph0 := add_le_add h1 h2
      _ < splittingNumber := Cardinal.add_lt_of_lt aleph0_lt_splittingNumber.le hmul hmul
  -- Hence F is not a splitting family
  have hnot_split : ¬ IsSplittingFamily F := by
    intro hsplit
    have hle : splittingNumber ≤ Cardinal.mk F :=
      csInf_le (OrderBot.bddBelow _) ⟨F, hsplit, rfl⟩
    exact not_lt_of_ge hle hcard_F
  -- So there is an infinite X ⊆ ℕ not split by any S ∈ F
  unfold IsSplittingFamily at hnot_split
  push_neg at hnot_split
  rcases hnot_split with ⟨X, hX_inf, hX_unsplit⟩
  -- Enumerate X strictly increasingly
  let e : ℕ → ℕ := Nat.nth (· ∈ X)
  have he_inj : Function.Injective e := Nat.nth_injective hX_inf
  have he_mem : ∀ k, e k ∈ X := fun k => Nat.nth_mem_of_infinite hX_inf k
  -- For every z ∈ A, z ^ (a (e k)) converges in Circle
  have hconv : ∀ z ∈ A, ∃ L : Circle,
      Filter.Tendsto (fun k => (z : Circle) ^ a (e k)) Filter.atTop (nhds L) := by
    intro z hz
    have hre_unsplit : ∀ q : ℚ,
        (∀ᶠ k in Filter.atTop, (((z : Circle) ^ a (e k) : Circle) : ℂ).re < q) ∨
        (∀ᶠ k in Filter.atTop, (q : ℝ) ≤ (((z : Circle) ^ a (e k) : Circle) : ℂ).re) := by
      intro q
      let S : Set ℕ := { n : ℕ | (((z : Circle) ^ a n : Circle) : ℂ).re < q }
      have hS : S ∈ F := Or.inl ⟨⟨⟨z, hz⟩, q⟩, rfl⟩
      have hfin := hX_unsplit S hS
      by_cases h1 : (X ∩ S).Infinite
      · left
        have h2 : (X \ S).Finite := hfin h1
        have hpre : { k : ℕ | e k ∉ S }.Finite :=
          (h2.preimage he_inj.injOn).subset fun k hk => ⟨he_mem k, hk⟩
        rcases hpre.bddAbove with ⟨N, hN⟩
        filter_upwards [Filter.eventually_gt_atTop N] with k hk
        by_contra hnot
        have : k ≤ N := hN hnot
        omega
      · right
        have h2 : (X ∩ S).Finite := Set.not_infinite.mp h1
        have hpre : { k : ℕ | e k ∈ S }.Finite :=
          (h2.preimage he_inj.injOn).subset fun k hk => ⟨he_mem k, hk⟩
        rcases hpre.bddAbove with ⟨N, hN⟩
        filter_upwards [Filter.eventually_gt_atTop N] with k hk
        have hnot : e k ∉ S := fun hmem => by
          have : k ≤ N := hN hmem
          omega
        exact not_lt.mp hnot
    have him_unsplit : ∀ q : ℚ,
        (∀ᶠ k in Filter.atTop, (((z : Circle) ^ a (e k) : Circle) : ℂ).im < q) ∨
        (∀ᶠ k in Filter.atTop, (q : ℝ) ≤ (((z : Circle) ^ a (e k) : Circle) : ℂ).im) := by
      intro q
      let S : Set ℕ := { n : ℕ | (((z : Circle) ^ a n : Circle) : ℂ).im < q }
      have hS : S ∈ F := Or.inr ⟨⟨⟨z, hz⟩, q⟩, rfl⟩
      have hfin := hX_unsplit S hS
      by_cases h1 : (X ∩ S).Infinite
      · left
        have h2 : (X \ S).Finite := hfin h1
        have hpre : { k : ℕ | e k ∉ S }.Finite :=
          (h2.preimage he_inj.injOn).subset fun k hk => ⟨he_mem k, hk⟩
        rcases hpre.bddAbove with ⟨N, hN⟩
        filter_upwards [Filter.eventually_gt_atTop N] with k hk
        by_contra hnot
        have : k ≤ N := hN hnot
        omega
      · right
        have h2 : (X ∩ S).Finite := Set.not_infinite.mp h1
        have hpre : { k : ℕ | e k ∈ S }.Finite :=
          (h2.preimage he_inj.injOn).subset fun k hk => ⟨he_mem k, hk⟩
        rcases hpre.bddAbove with ⟨N, hN⟩
        filter_upwards [Filter.eventually_gt_atTop N] with k hk
        have hnot : e k ∉ S := fun hmem => by
          have : k ≤ N := hN hmem
          omega
        exact not_lt.mp hnot
    have hre_bdd : ∀ k, |(((z : Circle) ^ a (e k) : Circle) : ℂ).re| ≤ 1 := fun k => by
      have h1 : ‖(((z : Circle) ^ a (e k) : Circle) : ℂ)‖ = 1 := Circle.norm_coe _
      exact (Complex.abs_re_le_norm _).trans h1.le
    have him_bdd : ∀ k, |(((z : Circle) ^ a (e k) : Circle) : ℂ).im| ≤ 1 := fun k => by
      have h1 : ‖(((z : Circle) ^ a (e k) : Circle) : ℂ)‖ = 1 := Circle.norm_coe _
      exact (Complex.abs_im_le_norm _).trans h1.le
    obtain ⟨Lre, hLre⟩ := tendsto_of_unsplit_real hre_bdd hre_unsplit
    obtain ⟨Lim, hLim⟩ := tendsto_of_unsplit_real him_bdd him_unsplit
    let Lc : ℂ := ⟨Lre, Lim⟩
    have hLc_tend : Filter.Tendsto (fun k => (((z : Circle) ^ a (e k) : Circle) : ℂ))
        Filter.atTop (nhds Lc) := by
      have hre_c : Filter.Tendsto (fun k => ((((z : Circle) ^ a (e k) : Circle) : ℂ).re : ℂ))
          Filter.atTop (nhds (Lre : ℂ)) :=
        (Complex.continuous_ofReal.tendsto Lre).comp hLre
      have him_c : Filter.Tendsto (fun k => ((((z : Circle) ^ a (e k) : Circle) : ℂ).im : ℂ) * Complex.I)
          Filter.atTop (nhds ((Lim : ℂ) * Complex.I)) :=
        ((Complex.continuous_ofReal.tendsto Lim).comp hLim).mul tendsto_const_nhds
      have hsum := hre_c.add him_c
      have hLc_eq : (Lre : ℂ) + (Lim : ℂ) * Complex.I = Lc := by
        apply Complex.ext <;> simp [Lc]
      rw [hLc_eq] at hsum
      refine hsum.congr fun k => ?_
      exact Complex.re_add_im _
    have hLc_norm : ‖Lc‖ = 1 := by
      have hnorm : Filter.Tendsto (fun k => ‖(((z : Circle) ^ a (e k) : Circle) : ℂ)‖)
          Filter.atTop (nhds ‖Lc‖) :=
        continuous_norm.continuousAt.tendsto.comp hLc_tend
      have h1 : Filter.Tendsto (fun k => ‖(((z : Circle) ^ a (e k) : Circle) : ℂ)‖)
          Filter.atTop (nhds 1) := by
        simp_rw [Circle.norm_coe]
        exact tendsto_const_nhds
      exact tendsto_nhds_unique hnorm h1
    refine ⟨⟨Lc, by show Lc ∈ Metric.sphere (0 : ℂ) 1; rw [mem_sphere_zero_iff_norm]; exact hLc_norm⟩, ?_⟩
    exact tendsto_subtype_rng.mpr hLc_tend
  -- Now construct a strictly increasing idx : ℕ → ℕ such that d k = a (e (idx (k+1))) - a (e (idx k))
  -- is injective.
  have hstep : ∀ (prev : ℕ) (used : Finset ℤ),
      ∃ m > prev, a (e m) - a (e prev) ∉ used := by
    intro prev used
    let bad : Set ℕ := { m : ℕ | m ≤ prev } ∪ { m : ℕ | a (e m) - a (e prev) ∈ used }
    have hbad_fin : bad.Finite := by
      refine (Set.finite_le_nat prev).union ?_
      have hinj_sub : Function.Injective (fun m => a (e m) - a (e prev)) := fun x y h =>
        he_inj (ha_inj (sub_left_inj.mp h))
      exact used.finite_toSet.preimage hinj_sub.injOn
    obtain ⟨m, hm⟩ := (Set.infinite_univ.diff hbad_fin).nonempty
    refine ⟨m, ?_, ?_⟩
    · by_contra hle
      exact hm.2 (Or.inl (not_lt.mp hle))
    · intro hmem
      exact hm.2 (Or.inr hmem)
  -- Build (idx k, used_k) by recursion on k
  let recPair : ℕ → ℕ × Finset ℤ := fun k =>
    Nat.rec (0, ∅) (fun _ p =>
      let m := Classical.choose (hstep p.1 p.2)
      (m, insert (a (e m) - a (e p.1)) p.2)) k
  let idx : ℕ → ℕ := fun k => (recPair k).1
  let used : ℕ → Finset ℤ := fun k => (recPair k).2
  have hidx_mono : StrictMono idx := strictMono_nat_of_lt_succ fun k =>
    (Classical.choose_spec (hstep (recPair k).1 (recPair k).2)).1
  have hd_not_mem : ∀ k, a (e (idx (k + 1))) - a (e (idx k)) ∉ used k := fun k =>
    (Classical.choose_spec (hstep (recPair k).1 (recPair k).2)).2
  have hused_mem : ∀ j k, j < k → a (e (idx (j + 1))) - a (e (idx j)) ∈ used k := by
    intro j k hjk
    induction k with
    | zero => omega
    | succ k ih =>
      show a (e (idx (j + 1))) - a (e (idx j)) ∈
        insert (a (e (idx (k + 1))) - a (e (idx k))) (used k)
      by_cases h : j = k
      · subst h
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (ih (by omega))
  let d : ℕ → ℤ := fun k => a (e (idx (k + 1))) - a (e (idx k))
  have hd_inj : Function.Injective d := by
    intro j k hjk
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmem : d j ∈ used k := hused_mem j k hlt
      rw [hjk] at hmem
      exact hd_not_mem k hmem
    · have hmem : d k ∈ used j := hused_mem k j hgt
      rw [← hjk] at hmem
      exact hd_not_mem j hmem
  have hd_mem : ∀ k, d k ∈ diffSet I := fun k => ⟨a (e (idx (k + 1))), ha_mem _, a (e (idx k)), ha_mem _, rfl⟩
  have hd_tend : @Filter.Tendsto ℕ ℤ d Filter.atTop (@nhds ℤ (bohrTop A) 0) := by
    rw [tendsto_bohrTop_iff]
    intro z hz
    rcases hconv z hz with ⟨L, hL⟩
    have hL1 : Filter.Tendsto (fun k => (z : Circle) ^ a (e (idx (k + 1)))) Filter.atTop (nhds L) :=
      hL.comp (hidx_mono.tendsto_atTop.comp (Filter.tendsto_add_atTop_nat 1))
    have hL0 : Filter.Tendsto (fun k => (z : Circle) ^ a (e (idx k))) Filter.atTop (nhds L) :=
      hL.comp hidx_mono.tendsto_atTop
    have hmul : Filter.Tendsto (fun k => (z : Circle) ^ a (e (idx (k + 1))) * ((z : Circle) ^ a (e (idx k)))⁻¹)
        Filter.atTop (nhds (L * L⁻¹)) := hL1.mul hL0.inv
    rw [mul_inv_cancel] at hmul
    rw [zpow_zero]
    refine hmul.congr fun k => ?_
    simp only [d, zpow_sub]
  exact hno ⟨d, 0, hd_inj, hd_mem, hd_tend⟩

theorem OMA.solution : type_of% @OMA.S_mo_378824.main := by
  constructor
  · have hne : { c : Cardinal | ∃ (A : Set Circle) (I : Set ℤ),
        I.Infinite ∧ ¬ HasNontrivialConvSeq A (diffSet I) ∧ Cardinal.mk A = c }.Nonempty := by
      refine ⟨Cardinal.mk (Set.univ : Set Circle), Set.univ, Set.univ, Set.infinite_univ, ?_, rfl⟩
      have huniv : diffSet (Set.univ : Set ℤ) = Set.univ := by
        ext x
        simp only [diffSet, Set.mem_setOf_eq, Set.mem_univ, true_and, iff_true]
        exact ⟨x, 0, (sub_zero x).symm⟩
      rw [huniv]
      exact no_nontrivial_conv_univ
    refine le_csInf hne ?_
    rintro c ⟨A, I, hI, hno, rfl⟩
    exact splittingNumber_le_of_no_conv hI hno
  · have hne : { c : Cardinal | ∃ A : Set Circle,
        ¬ HasNontrivialConvSeq A Set.univ ∧ Cardinal.mk A = c }.Nonempty :=
      ⟨Cardinal.mk (Set.univ : Set Circle), Set.univ, no_nontrivial_conv_univ, rfl⟩
    refine csInf_le_csInf (OrderBot.bddBelow _) hne ?_
    rintro c ⟨A, hno, rfl⟩
    refine ⟨A, Set.univ, Set.infinite_univ, ?_, rfl⟩
    have huniv : diffSet (Set.univ : Set ℤ) = Set.univ := by
      ext x
      simp only [diffSet, Set.mem_setOf_eq, Set.mem_univ, true_and, iff_true]
      exact ⟨x, 0, (sub_zero x).symm⟩
    rw [huniv]
    exact hno
