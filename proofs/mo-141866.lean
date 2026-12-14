import OMAStatements.S_mo_141866

open OMA.S_mo_141866

theorem OMA.solution : type_of% @OMA.S_mo_141866.main := by
  intro E _ _ _ T L hsmall μ hint hcaus hlip
  have hcont : ∀ x : Path T E, Continuous (fun t : Time T => ∫ s in (0:ℝ)..(t:ℝ), μ x s) := by
    intro x
    have h1 : ContinuousOn (fun u : ℝ => ∫ s in (0:ℝ)..u, μ x s) (Set.uIcc (0:ℝ) T) :=
      intervalIntegral.continuousOn_primitive_interval' (hint x) Set.left_mem_uIcc
    refine h1.comp_continuous continuous_subtype_val ?_
    intro t
    rw [Set.uIcc_of_le (NNReal.coe_nonneg T)]
    exact t.2
  let F : Path T E → Path T E → Path T E := fun b x =>
    ⟨fun t => b t + ∫ s in (0:ℝ)..(t:ℝ), μ x s, b.continuous.add (hcont x)⟩
  have hFapp : ∀ b x t, F b x t = b t + ∫ s in (0:ℝ)..(t:ℝ), μ x s := fun _ _ _ => rfl
  have hsub : ∀ (x : Path T E) (t : Time T), IntervalIntegrable (μ x) MeasureTheory.volume 0 t := by
    intro x t
    refine (hint x).mono_set ?_
    rw [Set.uIcc_of_le t.2.1, Set.uIcc_of_le (NNReal.coe_nonneg T)]
    exact Set.Icc_subset_Icc le_rfl t.2.2
  have hLip : ∀ b x y, dist (F b x) (F b y) ≤ ((L*T : NNReal) : ℝ) * dist x y := by
    intro b x y
    rw [ContinuousMap.dist_le (by positivity)]
    intro t
    rw [hFapp, hFapp, dist_add_left, dist_eq_norm, ← intervalIntegral.integral_sub (hsub x t) (hsub y t)]
    have hb : ∀ r ∈ Set.uIoc (0:ℝ) t, ‖μ x r - μ y r‖ ≤ L * dist x y := by
      intro r hr
      rw [Set.uIoc_of_le t.2.1] at hr
      have hrT : r ∈ Time T := ⟨hr.1.le, hr.2.trans t.2.2⟩
      rw [← dist_eq_norm]
      exact hlip x y ⟨r, hrT⟩
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans ?_
    rw [sub_zero, abs_of_nonneg t.2.1]
    push_cast
    have htT : (t:ℝ) ≤ T := t.2.2
    have h0 : 0 ≤ (L:ℝ) * dist x y := by positivity
    have := mul_le_mul_of_nonneg_left htT h0
    nlinarith
  have hK : ∀ b, ContractingWith (L*T) (F b) := fun b =>
    ⟨hsmall, LipschitzWith.of_dist_le_mul (hLip b)⟩
  have : Nonempty (Path T E) := ⟨0⟩
  have hFb : ∀ b b' z, dist (F b z) (F b' z) ≤ dist b b' := by
    intro b b' z
    rw [ContinuousMap.dist_le dist_nonneg]
    intro t
    rw [hFapp, hFapp, dist_add_right]
    exact ContinuousMap.dist_apply_le_dist t
  have hdist : ∀ b b', dist (ContractingWith.fixedPoint (F b) (hK b))
      (ContractingWith.fixedPoint (F b') (hK b')) ≤ dist b b' / (1 - ((L*T : NNReal) : ℝ)) :=
    fun b b' => (hK b).dist_fixedPoint_fixedPoint_of_dist_le' (F b') (hK b).fixedPoint_isFixedPt
      (hK b').fixedPoint_isFixedPt (hFb b b')
  have hK1 : (0:ℝ) < 1 - ((L*T : NNReal) : ℝ) := by
    have : ((L*T : NNReal) : ℝ) < 1 := by exact_mod_cast hsmall
    linarith
  refine ⟨fun b => ContractingWith.fixedPoint (F b) (hK b), ?_, ?_, ?_⟩
  · refine Metric.continuous_iff.mpr ?_
    intro b ε hε
    refine ⟨ε * (1 - ((L*T : NNReal) : ℝ)), mul_pos hε hK1, fun a ha => ?_⟩
    calc _ ≤ dist a b / (1 - ((L*T : NNReal) : ℝ)) := hdist a b
      _ < ε := by rw [div_lt_iff₀ hK1]; exact ha
  · intro b b' t hp
    have hiter : ∀ n : ℕ, Past t ((F b)^[n] 0) ((F b')^[n] 0) := by
      intro n
      induction n with
      | zero => intro s hs; rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        intro s hs
        rw [hFapp, hFapp, hp s hs]
        congr 1
        apply intervalIntegral.integral_congr
        intro r hr
        rw [Set.uIcc_of_le s.2.1] at hr
        have hrT : r ∈ Time T := ⟨hr.1, hr.2.trans s.2.2⟩
        apply hcaus (t := ⟨r, hrT⟩)
        intro u hu
        exact ih u (le_trans hu (le_trans (show r ≤ (s:ℝ) from hr.2) (show (s:ℝ) ≤ t from hs)))
    intro s hs
    have h1 := ((continuous_eval_const s).tendsto _).comp
      ((hK b).tendsto_iterate_fixedPoint 0)
    have h2 := ((continuous_eval_const s).tendsto _).comp
      ((hK b').tendsto_iterate_fixedPoint 0)
    exact tendsto_nhds_unique (h1.congr (fun n => hiter n s hs)) h2
  · intro b x
    constructor
    · intro h
      apply (hK b).fixedPoint_unique
      show F b x = x
      ext t
      rw [hFapp]
      exact (h t).symm
    · rintro rfl t
      have := ((hK b).fixedPoint_isFixedPt).eq
      calc _ = F b (ContractingWith.fixedPoint (F b) (hK b)) t := by rw [this]
        _ = _ := hFapp _ _ _
