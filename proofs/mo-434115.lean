import OMAStatements.S_mo_434115

open OMA.S_mo_434115

namespace OMA.P_mo_434115

open Filter Topology Cardinal Classical

universe u

abbrev I : Type u := (Cardinal.aleph.{u} 1).ord.ToType

lemma I_uncountable : ¬ Countable I.{u} := by
  intro h
  have h1 : #(I.{u}) ≤ ℵ₀ := Cardinal.mk_le_aleph0
  have h2 : #(I.{u}) = ℵ₁ := by
    rw [Cardinal.mk_toType, Cardinal.card_ord]
  rw [h2] at h1
  exact not_lt_of_ge h1 Cardinal.aleph0_lt_aleph_one

lemma Iio_countable (α : I.{u}) : (Set.Iio α).Countable := by
  rw [← Cardinal.le_aleph0_iff_set_countable]
  let e : Set.Iio (Cardinal.aleph.{u} 1).ord ≃o I.{u} := Ordinal.ToType.mk
  let β : Ordinal.{u} := (e.symm α).1
  have hβ : β < (Cardinal.aleph.{u} 1).ord := (e.symm α).2
  have hcard : β.card ≤ ℵ₀ := Cardinal.lt_aleph_one_iff.mp (Cardinal.lt_ord.mp hβ)
  let eβ : Set.Iio β ≃o β.ToType := Ordinal.ToType.mk
  have heq : #(Set.Iio α) = #(β.ToType) := by
    have hlt : ∀ y : β.ToType, (eβ.symm y).1 ∈ Set.Iio (Cardinal.aleph.{u} 1).ord := fun y =>
      Set.mem_Iio.mpr (lt_trans (Set.mem_Iio.mp (eβ.symm y).2) hβ)
    refine Cardinal.mk_congr
      { toFun := fun x => eβ ⟨(e.symm x.1).1, Set.mem_Iio.mpr (by
          have hx : e.symm x.1 < e.symm α := e.symm.lt_iff_lt.mpr (Set.mem_Iio.mp x.2)
          exact hx)⟩
        invFun := fun y => ⟨e ⟨(eβ.symm y).1, hlt y⟩, Set.mem_Iio.mpr (by
          have hy : (⟨(eβ.symm y).1, hlt y⟩ :
              Set.Iio (Cardinal.aleph.{u} 1).ord) < e.symm α := Set.mem_Iio.mp (eβ.symm y).2
          simpa using e.lt_iff_lt.mpr hy)⟩
        left_inv := fun x => by ext; simp
        right_inv := fun y => by
          have : (⟨(e.symm (e ⟨(eβ.symm y).1, hlt y⟩)).1,
              by simp [(eβ.symm y).2]⟩ : Set.Iio β) = eβ.symm y := by ext; simp
          simp [this] }
  rw [heq, Cardinal.mk_toType]
  exact hcard

lemma Iic_countable (α : I.{u}) : (Set.Iic α).Countable := by
  have : Set.Iic α = insert α (Set.Iio α) := by
    ext x
    simp [le_iff_eq_or_lt]
  rw [this]
  exact (Iio_countable α).insert α

abbrev E : Type u := lp (fun _ : I.{u} => ℝ) 1

lemma E_summable_norm (x : E.{u}) : Summable (fun i : I.{u} => ‖x i‖) := by
  simpa using (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)

lemma E_norm_eq_tsum (x : E.{u}) : ‖x‖ = ∑' i : I.{u}, ‖x i‖ := by
  have h := lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal) x
  simpa using h

lemma E_memℓp_iff {f : I.{u} → ℝ} : Memℓp f 1 ↔ Summable (fun i => ‖f i‖) := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)]
  simp

noncomputable instance : Lattice E.{u} where
  le x y := ∀ i, x i ≤ y i
  le_refl x i := le_rfl
  le_trans x y z hxy hyz i := (hxy i).trans (hyz i)
  le_antisymm x y hxy hyx := by
    ext i
    exact le_antisymm (hxy i) (hyx i)
  sup x y := ⟨fun i => max (x i) (y i), E_memℓp_iff.mpr <| by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_)
      ((E_summable_norm x).add (E_summable_norm y))
    rcases le_total (x i) (y i) with h | h
    · rw [max_eq_right h]; linarith [norm_nonneg (x i)]
    · rw [max_eq_left h]; linarith [norm_nonneg (y i)]⟩
  le_sup_left x y i := le_max_left (x i) (y i)
  le_sup_right x y i := le_max_right (x i) (y i)
  sup_le x y z hxz hyz i := max_le (hxz i) (hyz i)
  inf x y := ⟨fun i => min (x i) (y i), E_memℓp_iff.mpr <| by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_)
      ((E_summable_norm x).add (E_summable_norm y))
    rcases le_total (x i) (y i) with h | h
    · rw [min_eq_left h]; linarith [norm_nonneg (y i)]
    · rw [min_eq_right h]; linarith [norm_nonneg (x i)]⟩
  inf_le_left x y i := min_le_left (x i) (y i)
  inf_le_right x y i := min_le_right (x i) (y i)
  le_inf x y z hxy hxz i := le_min (hxy i) (hxz i)

instance : IsOrderedAddMonoid E.{u} where
  add_le_add_left x y hxy z i := add_le_add_left (hxy i) (z i)

instance : PosSMulMono ℝ E.{u} where
  smul_le_smul_of_nonneg_left _ hc _ _ hxy i := mul_le_mul_of_nonneg_left (hxy i) hc

instance : HasSolidNorm E.{u} where
  solid {x y} hxy := by
    rw [E_norm_eq_tsum, E_norm_eq_tsum]
    refine Summable.tsum_le_tsum (fun i => ?_) (E_summable_norm x) (E_summable_norm y)
    have hi : |x i| ≤ |y i| := by
      have h := hxy i
      change max (x i) (-x i) ≤ max (y i) (-y i) at h
      rwa [← abs_eq_max_neg, ← abs_eq_max_neg] at h
    simpa [Real.norm_eq_abs] using hi

lemma E_norm_add_of_nonneg (x y : E.{u}) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ‖x + y‖ = ‖x‖ + ‖y‖ := by
  rw [E_norm_eq_tsum, E_norm_eq_tsum, E_norm_eq_tsum, ← (E_summable_norm x).tsum_add (E_summable_norm y)]
  congr 1
  ext i
  have hxi : 0 ≤ x i := hx i
  have hyi : 0 ≤ y i := hy i
  simp [Real.norm_eq_abs, abs_of_nonneg hxi, abs_of_nonneg hyi, abs_of_nonneg (add_nonneg hxi hyi)]

noncomputable def proj (S : Set I.{u}) : E.{u} →L[ℝ] E.{u} :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun i => if i ∈ S then x i else 0, E_memℓp_iff.mpr <| by
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_) (E_summable_norm x)
        by_cases h : i ∈ S <;> simp [h]⟩
      map_add' := fun x y => by
        ext i
        change (if i ∈ S then x i + y i else 0) = (if i ∈ S then x i else 0) + (if i ∈ S then y i else 0)
        split_ifs <;> ring
      map_smul' := fun c x => by
        ext i
        change (if i ∈ S then c * x i else 0) = c * (if i ∈ S then x i else 0)
        split_ifs <;> ring } 1 (by
    intro x
    rw [one_mul, E_norm_eq_tsum, E_norm_eq_tsum]
    refine Summable.tsum_le_tsum (fun i => ?_) (E_summable_norm _) (E_summable_norm x)
    by_cases h : i ∈ S <;> simp [h])

lemma proj_apply (S : Set I.{u}) (x : E.{u}) (i : I.{u}) :
    proj S x i = if i ∈ S then x i else 0 := rfl

noncomputable def restrict (φ : WeakDual ℝ E.{u}) (S : Set I.{u}) : WeakDual ℝ E.{u} :=
  StrongDual.toWeakDual ((WeakDual.toStrongDual φ).comp (proj S))

lemma restrict_apply (φ : WeakDual ℝ E.{u}) (S : Set I.{u}) (x : E.{u}) :
    restrict φ S x = φ (proj S x) := rfl

lemma restrict_univ (φ : WeakDual ℝ E.{u}) : restrict φ Set.univ = φ := by
  apply (WeakDual.toStrongDual_inj _ _).mp
  ext x
  change φ (proj Set.univ x) = φ x
  congr 1
  ext i
  simp [proj_apply]

lemma restrict_union_disjoint (φ : WeakDual ℝ E.{u}) {S T : Set I.{u}} (h : Disjoint S T) :
    restrict φ (S ∪ T) = restrict φ S + restrict φ T := by
  apply (WeakDual.toStrongDual_inj _ _).mp
  ext x
  change φ (proj (S ∪ T) x) = φ (proj S x) + φ (proj T x)
  rw [← map_add]
  congr 1
  ext i
  by_cases hS : i ∈ S
  · have hT : i ∉ T := Set.disjoint_left.mp h hS
    simp [proj_apply, hS, hT]
  · by_cases hT : i ∈ T <;> simp [proj_apply, hS, hT]

noncomputable def coord (i : I.{u}) : WeakDual ℝ E.{u} :=
  StrongDual.toWeakDual <| LinearMap.mkContinuous
    { toFun := fun x : E.{u} => x i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 (fun x => by
        rw [one_mul]
        exact lp.norm_apply_le_norm (by norm_num : (1 : ENNReal) ≠ 0) x i)

lemma coord_apply (i : I.{u}) (x : E.{u}) : coord i x = x i := rfl

lemma restrict_finset (φ : WeakDual ℝ E.{u}) (F : Finset I.{u}) :
    restrict φ (F : Set I.{u}) = ∑ i ∈ F, (φ (lp.single 1 i 1)) • coord i := by
  apply (WeakDual.toStrongDual_inj _ _).mp
  ext x
  change φ (proj (F : Set I.{u}) x) =
    (WeakDual.toStrongDual (∑ i ∈ F, (φ (lp.single 1 i 1)) • coord i)) x
  have hx : proj (F : Set I.{u}) x = ∑ i ∈ F, (x i) • lp.single 1 i (1 : ℝ) := by
    ext j
    simp only [proj_apply, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, lp.single_apply]
    by_cases hj : j ∈ F
    · rw [Finset.sum_eq_single j]
      · simp [hj]
      · intro b _ hbj; simp [hbj]
      · intro h; exact absurd hj h
    · rw [if_neg (Finset.mem_coe.not.mpr hj)]
      refine (Finset.sum_eq_zero fun b hb => ?_).symm
      have hbj : b ≠ j := fun h => hj (h ▸ hb)
      simp [hbj]
  rw [hx, map_sum, map_sum, ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
  change x i * φ (lp.single 1 i 1) = φ (lp.single 1 i 1) * x i
  ring

lemma proj_tendsto_of_pointwise {α : Type*} {𝓕 : Filter α} (S : α → Set I.{u}) (T : Set I.{u})
    (hpt : ∀ i : I.{u}, ∀ᶠ a in 𝓕, i ∈ S a ↔ i ∈ T) (x : E.{u}) :
    Tendsto (fun a => proj (S a) x) 𝓕 (𝓝 (proj T x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm : (fun a => ‖proj (S a) x - proj T x‖) =
      fun a => ∑' i : I.{u}, ‖proj (S a) x i - proj T x i‖ := by
    ext a
    exact E_norm_eq_tsum (proj (S a) x - proj T x)
  rw [hnorm]
  have hzero : (0 : ℝ) = ∑' _ : I.{u}, (0 : ℝ) := by simp
  rw [hzero]
  refine tendsto_tsum_of_dominated_convergence (E_summable_norm x) (fun i => ?_) ?_
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hpt i] with a ha
    by_cases hT : i ∈ T
    · have hS : i ∈ S a := ha.mpr hT
      simp [proj_apply, hS, hT]
    · have hS : i ∉ S a := mt ha.mp hT
      simp [proj_apply, hS, hT]
  · filter_upwards with a i
    by_cases hS : i ∈ S a <;> by_cases hT : i ∈ T <;> simp [proj_apply, hS, hT]

lemma restrict_tendsto_of_pointwise {α : Type*} {𝓕 : Filter α} (φ : WeakDual ℝ E.{u})
    (S : α → Set I.{u}) (T : Set I.{u})
    (hpt : ∀ i : I.{u}, ∀ᶠ a in 𝓕, i ∈ S a ↔ i ∈ T) :
    Tendsto (fun a => restrict φ (S a)) 𝓕 (𝓝 (restrict φ T)) := by
  rw [tendsto_iff_forall_eval_tendsto_topDualPairing]
  intro x
  exact ((WeakDual.toStrongDual φ).continuous.tendsto (proj T x)).comp
    (proj_tendsto_of_pointwise S T hpt x)

lemma seq_cont_vanish_of_vanish_coord (M : WeakDual ℝ E.{u} →ₗ[ℝ] ℝ)
    (hM : SeqContinuous M) (hcoord : ∀ i : I.{u}, M (coord i) = 0) :
    ∀ φ : WeakDual ℝ E.{u}, M φ = 0 := by
  have hfin : ∀ (φ : WeakDual ℝ E.{u}) (F : Finset I.{u}), M (restrict φ (F : Set I.{u})) = 0 := by
    intro φ F
    rw [restrict_finset, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, hcoord i, smul_zero]
  have hcnt : ∀ (φ : WeakDual ℝ E.{u}) (S : Set I.{u}), S.Countable → M (restrict φ S) = 0 := by
    intro φ S hS
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simpa using hfin φ ∅
    · obtain ⟨f, hf⟩ := hS.exists_surjective hne
      let F : ℕ → Finset I.{u} := fun n => (Finset.range n).image (fun k => (f k).1)
      have htend : Tendsto (fun n => restrict φ (F n : Set I.{u})) atTop (𝓝 (restrict φ S)) := by
        refine restrict_tendsto_of_pointwise φ (fun n => (F n : Set I.{u})) S (fun i => ?_)
        by_cases hi : i ∈ S
        · obtain ⟨k, hk⟩ := hf ⟨i, hi⟩
          filter_upwards [eventually_ge_atTop (k + 1)] with n hn
          simp only [hi, iff_true, Finset.mem_coe, F, Finset.mem_image, Finset.mem_range]
          exact ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hn, congrArg Subtype.val hk⟩
        · filter_upwards with n
          simp only [hi, iff_false, Finset.mem_coe, F, Finset.mem_image, Finset.mem_range,
            not_exists, not_and]
          intro k _ hfk
          exact hi (hfk ▸ (f k).2)
      have hMtend : Tendsto (fun n => M (restrict φ (F n : Set I.{u}))) atTop (𝓝 (M (restrict φ S))) :=
        hM htend
      have hzero : (fun n => M (restrict φ (F n : Set I.{u}))) = fun _ => 0 := by
        ext n; exact hfin φ (F n)
      rw [hzero] at hMtend
      exact tendsto_nhds_unique hMtend tendsto_const_nhds
  have hdisj_cnt : ∀ (φ : WeakDual ℝ E.{u}) (A : I.{u} → Set I.{u}),
      Pairwise (Function.onFun Disjoint A) →
      {γ : I.{u} | M (restrict φ (A γ)) ≠ 0}.Countable := by
    intro φ A hpair
    have hunion : {γ : I.{u} | M (restrict φ (A γ)) ≠ 0} =
        ⋃ n : ℕ, {γ : I.{u} | (1 : ℝ) / (n + 1 : ℝ) ≤ |M (restrict φ (A γ))|} := by
      ext γ
      simp only [Set.mem_setOf_eq, Set.mem_iUnion]
      constructor
      · intro hne
        have hpos : 0 < |M (restrict φ (A γ))| := abs_pos.mpr hne
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
        exact ⟨n, le_of_lt hn⟩
      · rintro ⟨n, hn⟩ h0
        rw [h0, abs_zero] at hn
        have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
        linarith
    rw [hunion]
    refine Set.countable_iUnion fun n => ?_
    refine Set.Finite.countable ?_
    by_contra hinf
    have hinf' : Set.Infinite {γ : I.{u} | (1 : ℝ) / (n + 1 : ℝ) ≤ |M (restrict φ (A γ))|} := hinf
    let emb := hinf'.natEmbedding
    let g : ℕ → I.{u} := fun k => (emb k).1
    have hginj : Function.Injective g := Subtype.val_injective.comp emb.injective
    have hgmem : ∀ k, (1 : ℝ) / (n + 1 : ℝ) ≤ |M (restrict φ (A (g k)))| := fun k => (emb k).2
    have htend : Tendsto (fun k => restrict φ (A (g k))) atTop (𝓝 (restrict φ ∅)) := by
      refine restrict_tendsto_of_pointwise φ (fun k => A (g k)) ∅ (fun i => ?_)
      by_cases hex : ∃ k, i ∈ A (g k)
      · obtain ⟨k₀, hk₀⟩ := hex
        filter_upwards [eventually_ge_atTop (k₀ + 1)] with k hk
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hmem
        have hne : g k ≠ g k₀ := fun heq => by
          have := hginj heq
          omega
        exact Set.disjoint_left.mp (hpair hne) hmem hk₀
      · push Not at hex
        filter_upwards with k
        simp [hex k]
    have hMempty : M (restrict φ ∅) = 0 := by simpa using hfin φ ∅
    have hMtend0 : Tendsto (fun k => M (restrict φ (A (g k)))) atTop (𝓝 (0 : ℝ)) := by
      simpa [Function.comp_def, hMempty] using hM htend
    have hMtend : Tendsto (fun k => |M (restrict φ (A (g k)))|) atTop (𝓝 (0 : ℝ)) := by
      simpa [Function.comp_def] using (continuous_abs.tendsto (0 : ℝ)).comp hMtend0
    have hge : ∀ k, (1 : ℝ) / (n + 1 : ℝ) ≤ |M (restrict φ (A (g k)))| := fun k => hgmem k
    have hle : (1 : ℝ) / (n + 1 : ℝ) ≤ 0 := ge_of_tendsto' hMtend hge
    have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    linarith
  have hiUnion_zero : ∀ (φ : WeakDual ℝ E.{u}) (B : ℕ → Set I.{u}),
      Pairwise (Function.onFun Disjoint B) →
      (∀ n, M (restrict φ (B n)) = 0) →
      M (restrict φ (⋃ n, B n)) = 0 := by
    intro φ B hpair hB
    let U : ℕ → Set I.{u} := fun N => ⋃ k < N, B k
    have hMU : ∀ N, M (restrict φ (U N)) = 0 := by
      intro N
      induction N with
      | zero =>
        have hU0 : U 0 = ∅ := by simp [U]
        rw [hU0]
        simpa using hfin φ ∅
      | succ N ih =>
        have hUsucc : U (N + 1) = U N ∪ B N := by
          ext i
          simp only [U, Set.mem_iUnion, Set.mem_union]
          constructor
          · rintro ⟨k, hk, hki⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
            · exact Or.inl ⟨k, hlt, hki⟩
            · exact Or.inr hki
          · rintro (⟨k, hk, hki⟩ | hNi)
            · exact ⟨k, Nat.lt_succ_of_lt hk, hki⟩
            · exact ⟨N, Nat.lt_succ_self N, hNi⟩
        have hdisj : Disjoint (U N) (B N) := by
          rw [Set.disjoint_left]
          intro i hiU hiB
          simp only [U, Set.mem_iUnion] at hiU
          obtain ⟨k, hk, hki⟩ := hiU
          exact Set.disjoint_left.mp (hpair (Nat.ne_of_lt hk)) hki hiB
        rw [hUsucc, restrict_union_disjoint φ hdisj, map_add, ih, hB N, add_zero]
    have htend : Tendsto (fun N => restrict φ (U N)) atTop (𝓝 (restrict φ (⋃ n, B n))) := by
      refine restrict_tendsto_of_pointwise φ U (⋃ n, B n) (fun i => ?_)
      by_cases hi : i ∈ ⋃ n, B n
      · simp only [Set.mem_iUnion] at hi
        obtain ⟨k, hk⟩ := hi
        filter_upwards [eventually_ge_atTop (k + 1)] with N hN
        simp only [Set.mem_iUnion, U]
        constructor
        · rintro ⟨m, _, hm⟩; exact ⟨m, hm⟩
        · intro _; exact ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hN, hk⟩
      · filter_upwards with N
        simp only [hi, iff_false]
        intro hiU
        apply hi
        simp only [U, Set.mem_iUnion] at hiU
        obtain ⟨k, _, hk⟩ := hiU
        exact Set.mem_iUnion.mpr ⟨k, hk⟩
    have hMtend : Tendsto (fun N => M (restrict φ (U N))) atTop (𝓝 (M (restrict φ (⋃ n, B n)))) :=
      hM htend
    have hzero : (fun N => M (restrict φ (U N))) = fun _ => 0 := by ext N; exact hMU N
    rw [hzero] at hMtend
    exact tendsto_nhds_unique hMtend tendsto_const_nhds
  -- Now construct the Ulam matrix on I
  intro φ
  have h_inj : ∀ α : I.{u}, ∃ f : Set.Iio α → ℕ, Function.Injective f := by
    intro α
    haveI : Countable (Set.Iio α) := (Iio_countable α).to_subtype
    exact exists_injective_nat (Set.Iio α)
  choose f hf using h_inj
  let A : I.{u} → ℕ → Set I.{u} := fun γ n => {α : I.{u} | ∃ h : γ < α, f α ⟨γ, h⟩ = n}
  have hpair_col : ∀ n : ℕ, Pairwise (Function.onFun Disjoint (fun γ => A γ n)) := by
    intro n γ₁ γ₂ hne
    change Disjoint (A γ₁ n) (A γ₂ n)
    rw [Set.disjoint_left]
    rintro α ⟨h₁, hf₁⟩ ⟨h₂, hf₂⟩
    have heq : (⟨γ₁, h₁⟩ : Set.Iio α) = ⟨γ₂, h₂⟩ := hf α (hf₁.trans hf₂.symm)
    exact hne (congrArg Subtype.val heq)
  have hbad_cnt : (⋃ n : ℕ, {γ : I.{u} | M (restrict φ (A γ n)) ≠ 0}).Countable :=
    Set.countable_iUnion fun n => hdisj_cnt φ (fun γ => A γ n) (hpair_col n)
  have hex_good : ∃ γ₀ : I.{u}, ∀ n : ℕ, M (restrict φ (A γ₀ n)) = 0 := by
    by_contra hall
    push Not at hall
    have huniv : (⋃ n : ℕ, {γ : I.{u} | M (restrict φ (A γ n)) ≠ 0}) = Set.univ := by
      ext γ
      simp only [Set.mem_iUnion, Set.mem_setOf_eq, Set.mem_univ, iff_true]
      exact hall γ
    rw [huniv] at hbad_cnt
    exact I_uncountable (Set.countable_univ_iff.mp hbad_cnt)
  obtain ⟨γ₀, hγ₀⟩ := hex_good
  have hpair_row : Pairwise (Function.onFun Disjoint (A γ₀)) := by
    intro n₁ n₂ hne
    change Disjoint (A γ₀ n₁) (A γ₀ n₂)
    rw [Set.disjoint_left]
    rintro α ⟨h₁, hf₁⟩ ⟨h₂, hf₂⟩
    exact hne (hf₁.symm.trans hf₂)
  have hU_zero : M (restrict φ (⋃ n, A γ₀ n)) = 0 := hiUnion_zero φ (A γ₀) hpair_row hγ₀
  have hU_eq : (⋃ n, A γ₀ n) = Set.Ioi γ₀ := by
    ext α
    simp only [A, Set.mem_iUnion, Set.mem_setOf_eq, Set.mem_Ioi]
    constructor
    · rintro ⟨_, h, _⟩; exact h
    · intro h; exact ⟨f α ⟨γ₀, h⟩, h, rfl⟩
  have hIoi_zero : M (restrict φ (Set.Ioi γ₀)) = 0 := hU_eq ▸ hU_zero
  have hIic_zero : M (restrict φ (Set.Iic γ₀)) = 0 := hcnt φ (Set.Iic γ₀) (Iic_countable γ₀)
  have huniv_eq : Set.univ = Set.Iic γ₀ ∪ Set.Ioi γ₀ := by
    ext α
    simp
  have hdisj_ic_oi : Disjoint (Set.Iic γ₀) (Set.Ioi γ₀) := by
    rw [Set.disjoint_left]
    intro α h1 h2
    exact not_lt_of_ge (Set.mem_Iic.mp h1) (Set.mem_Ioi.mp h2)
  rw [← restrict_univ φ, huniv_eq, restrict_union_disjoint φ hdisj_ic_oi, map_add,
    hIic_zero, hIoi_zero, add_zero]

lemma E_seq_cont_imp_cont (L : WeakDual ℝ E.{u} →ₗ[ℝ] ℝ) (hL : SeqContinuous L) :
    Continuous L := by
  let a : I.{u} → ℝ := fun i => L (coord i)
  have hsum : Summable (fun i => ‖a i‖) := by
    by_contra hnsum
    have hunb : ∀ n : ℕ, ∃ F : Finset I.{u}, (n + 1 : ℝ) ≤ ∑ i ∈ F, ‖a i‖ := by
      intro n
      by_contra hbd
      push Not at hbd
      exact hnsum (summable_of_sum_le (fun _ => norm_nonneg _) (fun F => le_of_lt (hbd F)))
    choose F hF using hunb
    let ψ : ℕ → WeakDual ℝ E.{u} := fun n =>
      ((1 : ℝ) / (n + 1 : ℝ)) • ∑ i ∈ F n, (if 0 ≤ a i then (1 : ℝ) else -1) • coord i
    have htend : Tendsto ψ atTop (𝓝 0) := by
      rw [tendsto_iff_forall_eval_tendsto_topDualPairing]
      intro x
      change Tendsto (fun n => (ψ n) x) atTop (𝓝 0)
      have hbound : ∀ n : ℕ, ‖(ψ n) x‖ ≤ (1 / (n + 1 : ℝ)) * ‖x‖ := by
        intro n
        have hval : (ψ n) x = (1 / (n + 1 : ℝ)) *
            ∑ i ∈ F n, (if 0 ≤ a i then (1 : ℝ) else -1) * x i := by
          change (WeakDual.toStrongDual (ψ n)) x = _
          simp only [ψ, map_smul, map_sum, ContinuousLinearMap.smul_apply,
            ContinuousLinearMap.sum_apply, smul_eq_mul]
          rfl
        rw [hval, norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n + 1 : ℝ))]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc ‖∑ i ∈ F n, (if 0 ≤ a i then (1 : ℝ) else -1) * x i‖
            ≤ ∑ i ∈ F n, ‖(if 0 ≤ a i then (1 : ℝ) else -1) * x i‖ := norm_sum_le _ _
          _ = ∑ i ∈ F n, ‖x i‖ := by
              refine Finset.sum_congr rfl fun i _ => ?_
              by_cases h : 0 ≤ a i <;> simp [h]
          _ ≤ ∑' i, ‖x i‖ := Summable.sum_le_tsum (F n) (fun _ _ => norm_nonneg _) (E_summable_norm x)
          _ = ‖x‖ := (E_norm_eq_tsum x).symm
      have hlim : Tendsto (fun n : ℕ => (1 / (n + 1 : ℝ)) * ‖x‖) atTop (𝓝 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const ‖x‖
      exact squeeze_zero_norm hbound hlim
    have hLψ : ∀ n : ℕ, 1 ≤ L (ψ n) := by
      intro n
      have hval : L (ψ n) = (1 / (n + 1 : ℝ)) * ∑ i ∈ F n, ‖a i‖ := by
        simp only [ψ, map_smul, map_sum, smul_eq_mul]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : 0 ≤ a i
        · simp [h, a, Real.norm_eq_abs, abs_of_nonneg h]
        · have hlt : a i < 0 := lt_of_not_ge h
          simp [h, a, Real.norm_eq_abs, abs_of_neg hlt]
      rw [hval]
      have hpos : (0 : ℝ) < n + 1 := by positivity
      rw [one_div, inv_mul_eq_div, one_le_div hpos]
      exact hF n
    have hLtend : Tendsto (fun n => L (ψ n)) atTop (𝓝 0) := by
      simpa [Function.comp_def, map_zero] using hL htend
    have hle : (1 : ℝ) ≤ 0 := ge_of_tendsto' hLtend hLψ
    linarith
  let x₀ : E.{u} := ⟨a, E_memℓp_iff.mpr hsum⟩
  let M : WeakDual ℝ E.{u} →ₗ[ℝ] ℝ :=
    { toFun := fun φ => L φ - φ x₀
      map_add' := fun φ₁ φ₂ => by
        change L (φ₁ + φ₂) - (φ₁ x₀ + φ₂ x₀) = (L φ₁ - φ₁ x₀) + (L φ₂ - φ₂ x₀)
        rw [map_add]
        ring
      map_smul' := fun c φ => by
        change L (c • φ) - (c * φ x₀) = c * (L φ - φ x₀)
        rw [map_smul, smul_eq_mul]
        ring }
  have hMseq : SeqContinuous M := by
    intro u φ hu
    exact (hL hu).sub ((WeakDual.eval_continuous x₀).continuousAt.tendsto.comp hu)
  have hMcoord : ∀ i : I.{u}, M (coord i) = 0 := by
    intro i
    change L (coord i) - coord i x₀ = 0
    simp [coord_apply, x₀, a]
  have hMzero : ∀ φ : WeakDual ℝ E.{u}, M φ = 0 :=
    seq_cont_vanish_of_vanish_coord M hMseq hMcoord
  have hLeq : (L : WeakDual ℝ E.{u} → ℝ) = fun φ => φ x₀ := by
    ext φ
    exact sub_eq_zero.mp (hMzero φ)
  rw [hLeq]
  exact WeakDual.eval_continuous x₀

noncomputable def V : Submodule ℝ (WeakDual ℝ E.{u}) :=
  Submodule.span ℝ (Set.range coord)

lemma V_dense : Dense (V.{u} : Set (WeakDual ℝ E.{u})) := by
  intro φ
  have htend : Tendsto (fun F : Finset I.{u} => restrict φ (F : Set I.{u})) atTop (𝓝 (restrict φ Set.univ)) := by
    refine restrict_tendsto_of_pointwise φ (fun F : Finset I.{u} => (F : Set I.{u})) Set.univ (fun i => ?_)
    filter_upwards [eventually_ge_atTop ({i} : Finset I.{u})] with F hF
    simp [Finset.singleton_subset_iff.mp hF]
  rw [restrict_univ] at htend
  refine mem_closure_of_tendsto htend (Eventually.of_forall fun F => ?_)
  rw [restrict_finset]
  refine Submodule.sum_mem _ fun i _ => ?_
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

noncomputable def sumFunctional : WeakDual ℝ E.{u} :=
  StrongDual.toWeakDual <| LinearMap.mkContinuous
    { toFun := fun x : E.{u} => ∑' i : I.{u}, x i
      map_add' := fun x y => by
        have hx : Summable (fun i => x i) := (E_summable_norm x).of_norm
        have hy : Summable (fun i => y i) := (E_summable_norm y).of_norm
        exact hx.tsum_add hy
      map_smul' := fun c x => by
        simp [tsum_mul_left] } 1 (fun x => by
          rw [one_mul, E_norm_eq_tsum]
          exact norm_tsum_le_tsum_norm (E_summable_norm x))

lemma sumFunctional_apply (x : E.{u}) : sumFunctional x = ∑' i : I.{u}, x i := rfl

def countableDep : MeasurableSpace E.{u} where
  MeasurableSet' A :=
    ∃ J : Set I.{u}, J.Countable ∧ ∀ x y : E.{u}, (∀ i ∈ J, x i = y i) → (x ∈ A ↔ y ∈ A)
  measurableSet_empty := ⟨∅, Set.countable_empty, fun _ _ _ => Iff.rfl⟩
  measurableSet_compl A := by
    rintro ⟨J, hJ, hA⟩
    exact ⟨J, hJ, fun x y hxy => not_congr (hA x y hxy)⟩
  measurableSet_iUnion f hf := by
    choose J hJ hfJ using hf
    refine ⟨⋃ n, J n, Set.countable_iUnion hJ, fun x y hxy => ?_⟩
    simp only [Set.mem_iUnion]
    exact exists_congr fun n => hfJ n x y fun i hi => hxy i (Set.mem_iUnion.mpr ⟨n, hi⟩)

lemma V_mem_depends_countable (φ : V.{u}) :
    ∃ J : Set I.{u}, J.Countable ∧ ∀ x y : E.{u}, (∀ i ∈ J, x i = y i) →
      (φ : WeakDual ℝ E.{u}) x = (φ : WeakDual ℝ E.{u}) y := by
  refine Submodule.span_induction (p := fun (ψ : WeakDual ℝ E.{u}) _ =>
      ∃ J : Set I.{u}, J.Countable ∧ ∀ x y : E.{u}, (∀ i ∈ J, x i = y i) → ψ x = ψ y)
    ?_ ?_ ?_ ?_ φ.2
  · rintro _ ⟨i, rfl⟩
    exact ⟨{i}, Set.countable_singleton i, fun x y h => h i rfl⟩
  · exact ⟨∅, Set.countable_empty, fun _ _ _ => rfl⟩
  · rintro ψ₁ ψ₂ _ _ ⟨J₁, hJ₁, h₁⟩ ⟨J₂, hJ₂, h₂⟩
    refine ⟨J₁ ∪ J₂, hJ₁.union hJ₂, fun x y hxy => ?_⟩
    change ψ₁ x + ψ₂ x = ψ₁ y + ψ₂ y
    rw [h₁ x y (fun i hi => hxy i (Or.inl hi)), h₂ x y (fun i hi => hxy i (Or.inr hi))]
  · rintro c ψ _ ⟨J, hJ, h⟩
    refine ⟨J, hJ, fun x y hxy => ?_⟩
    change c * ψ x = c * ψ y
    rw [h x y hxy]

lemma iSup_comap_le_countableDep :
    (⨆ φ : V.{u}, MeasurableSpace.comap (fun x : E.{u} => (φ : WeakDual ℝ E.{u}) x) (borel ℝ)) ≤
      countableDep.{u} := by
  refine iSup_le fun φ => ?_
  obtain ⟨J, hJ, hφ⟩ := V_mem_depends_countable φ
  intro A hA
  rcases hA with ⟨B, _, rfl⟩
  refine ⟨J, hJ, fun x y hxy => ?_⟩
  simp only [Set.mem_preimage]
  rw [hφ x y hxy]

lemma sumFunctional_not_measurable :
    ¬ @Measurable E.{u} ℝ
      (⨆ φ : V.{u}, MeasurableSpace.comap (fun x : E.{u} => (φ : WeakDual ℝ E.{u}) x) (borel ℝ))
      (borel ℝ) (fun x : E.{u} => sumFunctional x) := by
  intro hmeas
  have h0 : @MeasurableSet ℝ (borel ℝ) ({0} : Set ℝ) := by
    rw [← BorelSpace.measurable_eq (α := ℝ)]
    exact measurableSet_singleton 0
  have hpre : countableDep.MeasurableSet' ((fun x : E.{u} => sumFunctional x) ⁻¹' {0}) :=
    iSup_comap_le_countableDep _ (hmeas h0)
  obtain ⟨J, hJ, hdep⟩ := hpre
  have hex : ∃ i₀ : I.{u}, i₀ ∉ J := by
    by_contra hall
    push Not at hall
    have huniv : J = Set.univ := Set.eq_univ_of_forall hall
    rw [huniv] at hJ
    exact I_uncountable (Set.countable_univ_iff.mp hJ)
  obtain ⟨i₀, hi₀⟩ := hex
  let y : E.{u} := lp.single 1 i₀ (1 : ℝ)
  have heq : ∀ i ∈ J, (0 : E.{u}) i = y i := by
    intro i hi
    have hne : i ≠ i₀ := fun h => hi₀ (h ▸ hi)
    simp [y, lp.single_apply, hne.symm]
  have hiff := hdep 0 y heq
  have hx0 : (0 : E.{u}) ∈ (fun x : E.{u} => sumFunctional x) ⁻¹' {0} := by
    simp [sumFunctional_apply]
  have hy0 : sumFunctional y = 0 := hiff.mp hx0
  have hy1 : sumFunctional y = 1 := by
    rw [sumFunctional_apply]
    have : (fun i : I.{u} => y i) = fun i => if i = i₀ then (1 : ℝ) else 0 := by
      ext i
      by_cases h : i = i₀ <;> simp [y, lp.single_apply, h]
    rw [this, tsum_ite_eq]
  linarith

end OMA.P_mo_434115

theorem OMA.solution : type_of% @OMA.S_mo_434115.main := by
  intro h
  exact OMA.P_mo_434115.sumFunctional_not_measurable
    (h OMA.P_mo_434115.E OMA.P_mo_434115.E_norm_add_of_nonneg
      OMA.P_mo_434115.E_seq_cont_imp_cont OMA.P_mo_434115.V
      OMA.P_mo_434115.V_dense OMA.P_mo_434115.sumFunctional)
