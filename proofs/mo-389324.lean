import OMAStatements.S_mo_389324
import Mathlib

open scoped RealInnerProductSpace in
theorem OMA.farkas_aux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}
    [DecidableEq ι] (I : Finset ι) : ∀ (u : ι → E) (v : E),
    (¬ ∃ c : ι → ℝ, (∀ i ∈ I, 0 ≤ c i) ∧ v = ∑ i ∈ I, c i • u i) →
    ∃ d : E, (∀ i ∈ I, 0 ≤ ⟪d, u i⟫) ∧ ⟪d, v⟫ < 0 := by
  induction I using Finset.induction_on with
  | empty =>
    intro u v h
    have hv : v ≠ 0 := fun hv => h ⟨0, by simp, by simp [hv]⟩
    refine ⟨-v, by simp, ?_⟩
    rw [inner_neg_left, neg_lt_zero]
    exact real_inner_self_pos.mpr hv
  | insert j I hj ih =>
    intro u v h
    have h1 : ¬ ∃ c : ι → ℝ, (∀ i ∈ I, 0 ≤ c i) ∧ v = ∑ i ∈ I, c i • u i := by
      rintro ⟨c, hc, rfl⟩
      apply h
      refine ⟨fun i => if i = j then 0 else c i, ?_, ?_⟩
      · intro i hi
        rw [Finset.mem_insert] at hi
        by_cases hij : i = j
        · simp [hij]
        · simp only [if_neg hij]; exact hc i (hi.resolve_left hij)
      · rw [Finset.sum_insert hj]
        simp only [if_true, zero_smul, zero_add]
        apply Finset.sum_congr rfl
        intro i hi
        rw [if_neg (by rintro rfl; exact hj hi)]
    obtain ⟨d, hd, hdv⟩ := ih u v h1
    by_cases hdj : 0 ≤ ⟪d, u j⟫
    · refine ⟨d, ?_, hdv⟩
      intro i hi
      rw [Finset.mem_insert] at hi
      rcases hi with rfl | hi
      exacts [hdj, hd i hi]
    push Not at hdj
    set α := ⟪d, u j⟫ with hα
    set π : E → E := fun x => x - (⟪d, x⟫ / α) • u j with hπ
    have h2 : ¬ ∃ c : ι → ℝ, (∀ i ∈ I, 0 ≤ c i) ∧ π v = ∑ i ∈ I, c i • π (u i) := by
      rintro ⟨c, hc, hcv⟩
      apply h
      set μ := (⟪d, v⟫ - ∑ i ∈ I, c i * ⟪d, u i⟫) / α with hμ
      have hμ0 : 0 ≤ μ := by
        apply div_nonneg_of_nonpos _ hdj.le
        have : 0 ≤ ∑ i ∈ I, c i * ⟪d, u i⟫ :=
          Finset.sum_nonneg (fun i hi => mul_nonneg (hc i hi) (hd i hi))
        linarith
      refine ⟨fun i => if i = j then μ else c i, ?_, ?_⟩
      · intro i hi
        rw [Finset.mem_insert] at hi
        by_cases hij : i = j
        · simp [hij, hμ0]
        · simp only [if_neg hij]; exact hc i (hi.resolve_left hij)
      · rw [Finset.sum_insert hj]
        beta_reduce
        rw [Finset.sum_congr rfl (fun i hi => by rw [if_neg (by rintro rfl; exact hj hi)])]
        simp only [hπ, smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul] at hcv
        have e : v = ∑ i ∈ I, c i • u i - (∑ i ∈ I, c i * (⟪d, u i⟫ / α)) • u j
            + (⟪d, v⟫ / α) • u j := by rw [← hcv]; abel
        have e2 : μ = ⟪d, v⟫ / α - ∑ i ∈ I, c i * (⟪d, u i⟫ / α) := by
          rw [hμ, sub_div, Finset.sum_div]
          congr 1
          apply Finset.sum_congr rfl
          intro i _
          ring
        rw [e2]
        nth_rewrite 1 [e]
        simp only [if_true]
        rw [sub_smul]
        abel
    obtain ⟨d', hd', hd'v⟩ := ih (fun i => π (u i)) (π v) h2
    have key : ∀ x, ⟪d' - (⟪d', u j⟫ / α) • d, x⟫ = ⟪d', π x⟫ := by
      intro x
      simp only [hπ, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
      ring
    refine ⟨d' - (⟪d', u j⟫ / α) • d, ?_, ?_⟩
    · intro i hi
      rw [key]
      rw [Finset.mem_insert] at hi
      rcases hi with rfl | hi
      · have : π (u i) = 0 := by
          simp only [hπ]
          rw [← hα, div_self hdj.ne, one_smul, sub_self]
        rw [this, inner_zero_right]
      · exact hd' i hi
    · rw [key]; exact hd'v

open scoped RealInnerProductSpace NNReal Topology in
theorem OMA.solution : type_of% @OMA.S_mo_389324.main := by
  intro n m u a hint hbdd _ _ Q hQ
  classical
  set I : Finset (Fin m) := Finset.univ.filter (fun i => Q ⊆ OMA.S_mo_389324.facetSet u a i)
    with hIdef
  ext v
  constructor
  · intro hv
    rw [SetLike.mem_coe] at hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      intro p hp z hz
      have := (hi hp).2
      rw [this]
      exact hz i
    | zero => intro p _ z _; simp
    | add x y _ _ hx hy =>
      intro p hp z hz
      rw [inner_add_right, inner_add_right]
      linarith [hx p hp z hz, hy p hp z hz]
    | smul c x _ hx =>
      intro p hp z hz
      rw [NNReal.smul_def, real_inner_smul_right, real_inner_smul_right]
      exact mul_le_mul_of_nonneg_left (hx p hp z hz) c.2
  · intro hv
    by_contra hns
    have hnc : ¬ ∃ c : Fin m → ℝ, (∀ i ∈ I, 0 ≤ c i) ∧ v = ∑ i ∈ I, c i • u i := by
      rintro ⟨c, hc, rfl⟩
      apply hns
      rw [SetLike.mem_coe]
      apply Submodule.sum_mem
      intro i hi
      have : c i • u i = (⟨c i, hc i hi⟩ : ℝ≥0) • u i := rfl
      rw [this]
      apply Submodule.smul_mem
      apply Submodule.subset_span
      exact ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩
    obtain ⟨d, hd, hdv⟩ := OMA.farkas_aux I u v hnc
    have hstep : ∀ x ∈ OMA.S_mo_389324.polytope u a, ∀ i ∈ I, ∀ t : ℝ, 0 ≤ t →
        -a i ≤ ⟪x + t • d, u i⟫ := by
      intro x hx i hi t ht
      rw [inner_add_left, real_inner_smul_left]
      have := hx i
      nlinarith [hd i hi]
    by_cases hQn : Q.Nonempty
    · obtain ⟨q, hq⟩ := hQn
      rcases hQ with hQe | ⟨w, b, hwb, hQeq⟩
      · rw [hQe] at hq; exact hq
      have hQP : ∀ x ∈ Q, x ∈ OMA.S_mo_389324.polytope u a := by
        intro x hx; rw [hQeq] at hx; exact hx.1
      have hQw : ∀ x ∈ Q, ⟪x, w⟫ = b := by
        intro x hx; rw [hQeq] at hx; exact hx.2
      have hz : ∀ j : Fin m, ∃ z ∈ Q, j ∉ I → -a j < ⟪z, u j⟫ := by
        intro j
        by_cases hj : j ∈ I
        · exact ⟨q, hq, fun h => absurd hj h⟩
        · have : ¬ Q ⊆ OMA.S_mo_389324.facetSet u a j := by
            intro h; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          obtain ⟨x, hxQ, hxF⟩ := Set.not_subset.mp this
          refine ⟨x, hxQ, fun _ => lt_of_le_of_ne (hQP x hxQ j) ?_⟩
          intro heq
          exact hxF ⟨hQP x hxQ, heq.symm⟩
      choose z hzQ hzs using hz
      set x0 := (1 / ((m : ℝ) + 1)) • (q + ∑ j, z j) with hx0
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hinner : ∀ y, ⟪x0, y⟫ = (1 / ((m : ℝ) + 1)) * (⟪q, y⟫ + ∑ j, ⟪z j, y⟫) := by
        intro y
        rw [hx0, real_inner_smul_left, inner_add_left, sum_inner]
      have hsum_ge : ∀ i, (m : ℝ) * (-a i) ≤ ∑ j, ⟪z j, u i⟫ := by
        intro i
        have := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hQP (z j) (hzQ j) i)
        simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using this
      have hx0P : x0 ∈ OMA.S_mo_389324.polytope u a := by
        intro i
        rw [hinner]
        have h1 := hQP q hq i
        have h2 := hsum_ge i
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hm1]
        nlinarith
      have hstrict : ∀ i, i ∉ I → -a i < ⟪x0, u i⟫ := by
        intro i hi
        rw [hinner]
        have h1 := hQP q hq i
        have h2 : (m : ℝ) * (-a i) < ∑ j, ⟪z j, u i⟫ := by
          have := Finset.sum_lt_sum (s := Finset.univ) (f := fun _ => -a i)
            (g := fun j => ⟪z j, u i⟫)
            (fun j _ => hQP (z j) (hzQ j) i) ⟨i, Finset.mem_univ _, hzs i hi⟩
          simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using this
        rw [div_mul_eq_mul_div, one_mul, lt_div_iff₀ hm1]
        nlinarith
      have hx0Q : x0 ∈ Q := by
        rw [hQeq]
        refine ⟨hx0P, ?_⟩
        rw [hinner, hQw q hq, Finset.sum_congr rfl (fun j _ => hQw (z j) (hzQ j))]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
        ring
      have hev : ∀ i, ∀ᶠ t in 𝓝[>] (0 : ℝ), -a i ≤ ⟪x0 + t • d, u i⟫ := by
        intro i
        by_cases hi : i ∈ I
        · filter_upwards [self_mem_nhdsWithin] with t ht
          exact hstep x0 hx0P i hi t (le_of_lt ht)
        · have hc : Continuous fun t : ℝ => ⟪x0 + t • d, u i⟫ := by fun_prop
          have h0 : -a i < (fun t : ℝ => ⟪x0 + t • d, u i⟫) 0 := by
            simpa using hstrict i hi
          have : ∀ᶠ t in 𝓝 (0 : ℝ), -a i < ⟪x0 + t • d, u i⟫ :=
            (hc.tendsto 0).eventually (lt_mem_nhds h0)
          exact (this.filter_mono nhdsWithin_le_nhds).mono (fun t ht => ht.le)
      have hall := Filter.eventually_all.mpr hev
      obtain ⟨t, ht, htpos⟩ := (hall.and self_mem_nhdsWithin).exists
      have hyP : x0 + t • d ∈ OMA.S_mo_389324.polytope u a := ht
      have := hv x0 hx0Q (x0 + t • d) hyP
      rw [inner_add_left] at this
      have e : ⟪t • d, v⟫ = t * ⟪d, v⟫ := real_inner_smul_left _ _ _
      rw [e] at this
      have htp : (0 : ℝ) < t := htpos
      nlinarith [mul_neg_of_pos_of_neg htp hdv]
    · -- Q is empty: every normal is active, contradiction with boundedness
      have hQe : Q = ∅ := Set.not_nonempty_iff_eq_empty.mp hQn
      have hI : ∀ i, i ∈ I := by
        intro i
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hQe]; exact Set.empty_subset _
      obtain ⟨x, hx⟩ := hint
      have hxP := interior_subset hx
      obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
      have hd0 : d ≠ 0 := by rintro rfl; simp at hdv
      have hdpos : 0 < ‖d‖ := norm_pos_iff.mpr hd0
      have hCx := hC x hxP
      set t := (C + ‖x‖ + 1) / ‖d‖ with htdef
      have ht : 0 ≤ t := by
        apply div_nonneg _ hdpos.le
        linarith [norm_nonneg x]
      have hy : x + t • d ∈ OMA.S_mo_389324.polytope u a :=
        fun i => hstep x hxP i (hI i) t ht
      have h1 := hC _ hy
      have h2 : ‖t • d‖ ≤ ‖x + t • d‖ + ‖x‖ := by
        have := norm_sub_le (x + t • d) x
        simpa using this
      rw [norm_smul, Real.norm_of_nonneg ht, htdef, div_mul_cancel₀ _ hdpos.ne'] at h2
      linarith
