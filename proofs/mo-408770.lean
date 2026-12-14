import OMAStatements.S_mo_408770

open OMA.S_mo_408770 in
theorem OMA.solution : type_of% @OMA.S_mo_408770.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Coercive cutoff estimate and Riesz finite-dimensionality of V
    intro H _ _ _ D M V c b β hc hb hβ hbc hM_dom hCoerc hComm hOneSubM
      hV_dom hV_closed hV_spec hM_compact
    have hden_pos : 0 < c - (b + β) := by linarith
    have hEst : ∀ u : V, ‖(u : H)‖ ≤ (c / (c - (b + β))) * ‖M u‖ := by
      intro u
      have huD : (u : H) ∈ D.dom := hV_dom u.2
      have h1 : ‖(u : H)‖ ≤ ‖M u‖ + ‖(u : H) - M u‖ := by
        have hsplit : (u : H) = M u + ((u : H) - M u) := by abel
        calc ‖(u : H)‖ = ‖M u + ((u : H) - M u)‖ := by rw [← hsplit]
        _ ≤ ‖M u‖ + ‖(u : H) - M u‖ := norm_add_le _ _
      have h2 := hCoerc ⟨u.1, huD⟩
      have h3 : ‖D.toLinearMap ⟨u.1 - M u.1, D.dom.sub_mem huD (hM_dom u.1 huD)⟩‖ ≤
          ‖D.toLinearMap ⟨u.1 - M u.1, D.dom.sub_mem huD (hM_dom u.1 huD)⟩ -
            (D.toLinearMap ⟨u.1, huD⟩ - M (D.toLinearMap ⟨u.1, huD⟩))‖ +
          ‖D.toLinearMap ⟨u.1, huD⟩ - M (D.toLinearMap ⟨u.1, huD⟩)‖ := by
        have hsplit : D.toLinearMap ⟨u.1 - M u.1, D.dom.sub_mem huD (hM_dom u.1 huD)⟩ =
            (D.toLinearMap ⟨u.1 - M u.1, D.dom.sub_mem huD (hM_dom u.1 huD)⟩ -
              (D.toLinearMap ⟨u.1, huD⟩ - M (D.toLinearMap ⟨u.1, huD⟩))) +
            (D.toLinearMap ⟨u.1, huD⟩ - M (D.toLinearMap ⟨u.1, huD⟩)) := by abel
        calc ‖D.toLinearMap ⟨u.1 - M u.1, D.dom.sub_mem huD (hM_dom u.1 huD)⟩‖
            = ‖(D.toLinearMap ⟨u.1 - M u.1, D.dom.sub_mem huD (hM_dom u.1 huD)⟩ -
                (D.toLinearMap ⟨u.1, huD⟩ - M (D.toLinearMap ⟨u.1, huD⟩))) +
              (D.toLinearMap ⟨u.1, huD⟩ - M (D.toLinearMap ⟨u.1, huD⟩))‖ := by rw [← hsplit]
          _ ≤ _ := norm_add_le _ _
      have h4 := hComm ⟨u.1, huD⟩
      have h5 : ‖D.toLinearMap ⟨u.1, huD⟩ - M (D.toLinearMap ⟨u.1, huD⟩)‖ ≤ b * ‖(u : H)‖ :=
        (hOneSubM (D.toLinearMap ⟨u.1, huD⟩)).trans (hV_spec u)
      have h6 : c * ‖(u : H) - M u‖ ≤ (b + β) * ‖(u : H)‖ := by linarith
      have h7 : c * ‖(u : H)‖ ≤ c * ‖M u‖ + c * ‖(u : H) - M u‖ := by nlinarith
      have h8 : (c - (b + β)) * ‖(u : H)‖ ≤ c * ‖M u‖ := by linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
      linarith
    have hSeq : ∀ s : ℕ → V, (∃ R : ℝ, ∀ n, ‖(s n : H)‖ ≤ R) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (s ∘ φ) := by
      intro s hbdd
      rcases hM_compact s hbdd with ⟨φ, hφ, hC⟩
      refine ⟨φ, hφ, ?_⟩
      rw [Metric.cauchySeq_iff] at hC ⊢
      intro ε hε
      set K : ℝ := c / (c - (b + β))
      have hK_pos : 0 < K := div_pos hc hden_pos
      rcases hC (ε / K) (div_pos hε hK_pos) with ⟨N, hN⟩
      refine ⟨N, fun m hm n hn => ?_⟩
      have hdistM : ‖M ((s (φ m) - s (φ n) : V) : H)‖ < ε / K := by
        have h := hN m hm n hn
        rw [dist_eq_norm] at h
        simpa [map_sub] using h
      have hdistV : dist (s (φ m)) (s (φ n)) ≤ K * ‖M ((s (φ m) - s (φ n) : V) : H)‖ := by
        have h := hEst (s (φ m) - s (φ n))
        simpa [dist_eq_norm] using h
      calc dist (s (φ m)) (s (φ n))
          ≤ K * ‖M ((s (φ m) - s (φ n) : V) : H)‖ := hdistV
        _ < K * (ε / K) := mul_lt_mul_of_pos_left hdistM hK_pos
        _ = ε := mul_div_cancel₀ ε (ne_of_gt hK_pos)
    have hFin : FiniteDimensional ℂ V := by
      have : CompleteSpace V := hV_closed.completeSpace_coe
      have hSeqComp : IsSeqCompact (Metric.closedBall (0 : V) 1) := by
        intro s hs
        have hbdd : ∃ R : ℝ, ∀ n, ‖(s n : H)‖ ≤ R := by
          refine ⟨1, fun n => ?_⟩
          have hn := hs n
          rw [Metric.mem_closedBall, dist_zero_right] at hn
          exact hn
        rcases hSeq s hbdd with ⟨φ, hφ, hC⟩
        rcases cauchySeq_tendsto_of_complete hC with ⟨x, hx⟩
        have hx_mem : x ∈ Metric.closedBall (0 : V) 1 :=
          Metric.isClosed_closedBall.mem_of_tendsto hx (Filter.Eventually.of_forall fun n => hs (φ n))
        exact ⟨x, hx_mem, φ, hφ, hx⟩
      exact FiniteDimensional.of_isCompact_closedBall₀ ℂ zero_lt_one
        (isCompact_iff_isSeqCompact.mpr hSeqComp)
    exact ⟨hEst, hSeq, hFin⟩
  · -- Part 2: Closed self-adjoint operator with finite-dimensional spectral subspace V and gap on Vᗮ
    intro H _ _ _ D V b hb hV_dom hV_fin hDV hDV_orth hGap hClosedGraph hSA
    have : FiniteDimensional ℂ V := hV_fin
    have : CompleteSpace V := (Submodule.closed_of_finiteDimensional V).completeSpace_coe
    have : V.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace V
    -- Step 2.1: kerSubmodule D ≤ V
    have hker_le : kerSubmodule D ≤ V := by
      intro x hx
      rcases hx with ⟨⟨u, huD⟩, hDu, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker] at hDu
      set v : V := ⟨V.starProjection u, Submodule.starProjection_apply_mem V u⟩
      set w : H := u - v.1
      have hw_orth : w ∈ Vᗮ := Submodule.sub_starProjection_mem_orthogonal u
      have hvD : v.1 ∈ D.dom := hV_dom v.2
      have hwD : w ∈ D.dom := D.dom.sub_mem huD hvD
      have hsum : D.toLinearMap ⟨v.1, hvD⟩ + D.toLinearMap ⟨w, hwD⟩ = 0 := by
        have hu_eq : (⟨v.1, hvD⟩ : D.dom) + ⟨w, hwD⟩ = ⟨u, huD⟩ := by
          ext; dsimp [w]; abel
        rw [← map_add, hu_eq, hDu]
      have hDvV : D.toLinearMap ⟨v.1, hvD⟩ ∈ V := hDV v
      have hDwO : D.toLinearMap ⟨w, hwD⟩ ∈ Vᗮ := hDV_orth ⟨w, hwD⟩ hw_orth
      have hDwV : D.toLinearMap ⟨w, hwD⟩ ∈ V := by
        have : D.toLinearMap ⟨w, hwD⟩ = -(D.toLinearMap ⟨v.1, hvD⟩) :=
          eq_neg_of_add_eq_zero_right hsum
        rw [this]
        exact V.neg_mem hDvV
      have hDw0 : D.toLinearMap ⟨w, hwD⟩ = 0 := by
        have hmem : D.toLinearMap ⟨w, hwD⟩ ∈ V ⊓ Vᗮ := ⟨hDwV, hDwO⟩
        rw [Submodule.inf_orthogonal_eq_bot] at hmem
        exact hmem
      have hwnorm : ‖w‖ = 0 := by
        have hle := hGap ⟨w, hwD⟩ hw_orth
        rw [hDw0, norm_zero] at hle
        have hnn : 0 ≤ ‖w‖ := norm_nonneg w
        nlinarith
      have hw0 : w = 0 := norm_eq_zero.mp hwnorm
      have huv : u = v.1 := sub_eq_zero.mp hw0
      change u ∈ V
      rw [huv]
      exact v.2
    have hKerFin : FiniteDimensional ℂ (kerSubmodule D) :=
      Submodule.finiteDimensional_of_le hker_le
    -- Step 2.2: IsClosed (rangeSubmodule D : Set H)
    have hRanClosed : IsClosed (rangeSubmodule D : Set H) := by
      refine IsSeqClosed.isClosed fun y_seq y hy_mem hy_lim => ?_
      have hChoose : ∀ n, ∃ u : D.dom, D.toLinearMap u = y_seq n := fun n => hy_mem n
      choose u hu using hChoose
      let v : ℕ → V := fun n => ⟨V.starProjection (u n).1, Submodule.starProjection_apply_mem V (u n).1⟩
      let w : ℕ → H := fun n => (u n).1 - (v n).1
      have hw_orth : ∀ n, w n ∈ Vᗮ := fun n => Submodule.sub_starProjection_mem_orthogonal (u n).1
      have hw_dom : ∀ n, w n ∈ D.dom := fun n => D.dom.sub_mem (u n).2 (hV_dom (v n).2)
      have hsplit_y : ∀ n, y_seq n = D.toLinearMap ⟨(v n).1, hV_dom (v n).2⟩ +
          D.toLinearMap ⟨w n, hw_dom n⟩ := by
        intro n
        have hadd : (⟨(v n).1, hV_dom (v n).2⟩ : D.dom) + ⟨w n, hw_dom n⟩ = u n := by
          ext; dsimp [w]; abel
        rw [← hu n, ← hadd, map_add]
      have hproj_y : ∀ n, V.starProjection (y_seq n) =
          D.toLinearMap ⟨(v n).1, hV_dom (v n).2⟩ := by
        intro n
        rw [hsplit_y n, map_add]
        have h1 : V.starProjection (D.toLinearMap ⟨(v n).1, hV_dom (v n).2⟩) =
            D.toLinearMap ⟨(v n).1, hV_dom (v n).2⟩ :=
          Submodule.starProjection_eq_self_iff.mpr (hDV (v n))
        have h2 : V.starProjection (D.toLinearMap ⟨w n, hw_dom n⟩) = 0 := by
          set z := D.toLinearMap ⟨w n, hw_dom n⟩
          have hzO : z ∈ Vᗮ := hDV_orth ⟨w n, hw_dom n⟩ (hw_orth n)
          have hmem : V.starProjection z ∈ V ⊓ Vᗮ := by
            refine ⟨Submodule.starProjection_apply_mem V z, ?_⟩
            have : V.starProjection z = z - (z - V.starProjection z) := by abel
            rw [this]
            exact Vᗮ.sub_mem hzO (Submodule.sub_starProjection_mem_orthogonal z)
          rw [Submodule.inf_orthogonal_eq_bot] at hmem
          exact hmem
        rw [h1, h2, add_zero]
      have horth_y : ∀ n, y_seq n - V.starProjection (y_seq n) =
          D.toLinearMap ⟨w n, hw_dom n⟩ := by
        intro n
        rw [hproj_y n, hsplit_y n]
        abel
      -- Convergence of V-part in finite-dimensional image D(V)
      let DVmap : V →ₗ[ℂ] H := D.toLinearMap.comp (Submodule.inclusion hV_dom)
      have hDVran_closed : IsClosed (LinearMap.range DVmap : Set H) :=
        Submodule.closed_of_finiteDimensional (LinearMap.range DVmap)
      have hlimV : Filter.Tendsto (fun n => D.toLinearMap ⟨(v n).1, hV_dom (v n).2⟩)
          Filter.atTop (nhds (V.starProjection y)) := by
        simp_rw [← hproj_y]
        exact V.starProjection.continuous.continuousAt.tendsto.comp hy_lim
      have hv_lim_mem : V.starProjection y ∈ LinearMap.range DVmap := by
        refine hDVran_closed.mem_of_tendsto hlimV (Filter.Eventually.of_forall fun n => ?_)
        exact ⟨v n, rfl⟩
      rcases hv_lim_mem with ⟨v₀, hv₀⟩
      -- Convergence of Vᗮ-part using spectral gap and closed graph
      have hlimO : Filter.Tendsto (fun n => D.toLinearMap ⟨w n, hw_dom n⟩)
          Filter.atTop (nhds (y - V.starProjection y)) := by
        simp_rw [← horth_y]
        exact hy_lim.sub (V.starProjection.continuous.continuousAt.tendsto.comp hy_lim)
      have hCauchy_Dw : CauchySeq (fun n => D.toLinearMap ⟨w n, hw_dom n⟩) :=
        hlimO.cauchySeq
      have hCauchy_w : CauchySeq w := by
        rw [Metric.cauchySeq_iff] at hCauchy_Dw ⊢
        intro ε hε
        rcases hCauchy_Dw (b * ε) (mul_pos hb hε) with ⟨N, hN⟩
        refine ⟨N, fun m hm n hn => ?_⟩
        have hDdiff := hN m hm n hn
        rw [dist_eq_norm] at hDdiff ⊢
        have hgap_mn := hGap ⟨w m - w n, D.dom.sub_mem (hw_dom m) (hw_dom n)⟩
          (Vᗮ.sub_mem (hw_orth m) (hw_orth n))
        have hsub : D.toLinearMap ⟨w m - w n, D.dom.sub_mem (hw_dom m) (hw_dom n)⟩ =
            D.toLinearMap ⟨w m, hw_dom m⟩ - D.toLinearMap ⟨w n, hw_dom n⟩ := by
          have : (⟨w m - w n, D.dom.sub_mem (hw_dom m) (hw_dom n)⟩ : D.dom) =
              ⟨w m, hw_dom m⟩ - ⟨w n, hw_dom n⟩ := rfl
          rw [this, map_sub]
        rw [hsub] at hgap_mn
        nlinarith
      rcases cauchySeq_tendsto_of_complete hCauchy_w with ⟨w₀, hw₀_lim⟩
      rcases hClosedGraph (fun n => ⟨w n, hw_dom n⟩) w₀ (y - (V.starProjection y : H))
          hw₀_lim hlimO with ⟨hw₀_dom, hw₀_eq⟩
      refine ⟨⟨v₀.1 + w₀, D.dom.add_mem (hV_dom v₀.2) hw₀_dom⟩, ?_⟩
      have hadd : (⟨v₀.1 + w₀, D.dom.add_mem (hV_dom v₀.2) hw₀_dom⟩ : D.dom) =
          ⟨v₀.1, hV_dom v₀.2⟩ + ⟨w₀, hw₀_dom⟩ := rfl
      rw [hadd, map_add]
      have hv₀' : D.toLinearMap ⟨v₀.1, hV_dom v₀.2⟩ = (V.starProjection y : H) := hv₀
      rw [hv₀', hw₀_eq, add_sub_cancel]
    have hCokerFin : FiniteDimensional ℂ (rangeSubmodule D)ᗮ := by
      rw [hSA]
      exact hKerFin
    refine ⟨⟨hKerFin, hRanClosed, hCokerFin⟩, ?_⟩
    unfold fredholmIndex
    rw [hSA, sub_self]
  · -- Part 3: Chiral splitting under grading ι: D⁺, D⁻ Fredholm and ind(D⁻) = -ind(D⁺)
    intro H _ _ _ D ι hι_dom hanti hFred hSA
    dsimp only
    set Dp := chiralPlus D ι hι_dom hanti
    set Dm := chiralMinus D ι hι_dom hanti
    -- Basic grading helpers
    have hEven_iff : ∀ u : H, u ∈ evenSubspace ι ↔ ι.toCLM u = u := by
      intro u
      simp [evenSubspace, LinearMap.mem_ker, sub_eq_zero]
    have hOdd_iff : ∀ u : H, u ∈ oddSubspace ι ↔ ι.toCLM u = -u := by
      intro u
      simp [oddSubspace, LinearMap.mem_ker, add_eq_zero_iff_eq_neg]
    have hOrth : ∀ u ∈ evenSubspace ι, ∀ v ∈ oddSubspace ι, inner ℂ u v = 0 := by
      intro u hu v hv
      have hu' := (hEven_iff u).mp hu
      have hv' := (hOdd_iff v).mp hv
      have h1 : inner ℂ u v = -inner ℂ u v := by
        calc inner ℂ u v = inner ℂ (ι.toCLM u) v := by rw [hu']
          _ = inner ℂ u (ι.toCLM v) := ι.isSymmetric u v
          _ = inner ℂ u (-v) := by rw [hv']
          _ = -inner ℂ u v := inner_neg_right u v
      have h2 : (2 : ℂ) * inner ℂ u v = 0 := by
        linear_combination h1
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    have hSplit : ∀ u : H, ∃ u_p ∈ evenSubspace ι, ∃ u_m ∈ oddSubspace ι,
        u = u_p + u_m ∧ (u ∈ D.dom → u_p ∈ D.dom ∧ u_m ∈ D.dom) := by
      intro u
      refine ⟨((2 : ℂ)⁻¹) • (u + ι.toCLM u), ?_, ((2 : ℂ)⁻¹) • (u - ι.toCLM u), ?_, ?_, ?_⟩
      · rw [hEven_iff, map_smul, map_add, ι.sq_eq_id, add_comm]
      · rw [hOdd_iff, map_smul, map_sub, ι.sq_eq_id, ← smul_neg, neg_sub]
      · rw [← smul_add]
        have : (u + ι.toCLM u) + (u - ι.toCLM u) = (2 : ℂ) • u := by
          rw [two_smul]; abel
        rw [this, inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]
      · intro huD
        exact ⟨D.dom.smul_mem _ (D.dom.add_mem huD (hι_dom u huD)),
          D.dom.smul_mem _ (D.dom.sub_mem huD (hι_dom u huD))⟩
    -- 1. Finite-dimensional kernels of Dp and Dm
    have hKerDpFin : FiniteDimensional ℂ (kerSubmodule Dp) := by
      let f : kerSubmodule Dp →ₗ[ℂ] kerSubmodule D :=
        { toFun := fun x => ⟨x.1.1, by
            rcases x.2 with ⟨⟨⟨u, huE⟩, huD⟩, hker, hu_eq⟩
            have hx_eq : u = x.1.1 := congrArg Subtype.val hu_eq
            rw [SetLike.mem_coe, LinearMap.mem_ker] at hker
            have hDu : D.toLinearMap ⟨u, huD⟩ = 0 := congrArg Subtype.val hker
            exact ⟨⟨u, huD⟩, LinearMap.mem_ker.mpr hDu, hx_eq⟩⟩
          map_add' := fun x y => rfl
          map_smul' := fun c x => rfl }
      have hf_inj : Function.Injective f := by
        intro x y hxy
        have h1 : (f x).1 = (f y).1 := congrArg Subtype.val hxy
        exact Subtype.ext (Subtype.ext h1)
      have : FiniteDimensional ℂ (kerSubmodule D) := hFred.1
      exact FiniteDimensional.of_injective f hf_inj
    have hKerDmFin : FiniteDimensional ℂ (kerSubmodule Dm) := by
      let f : kerSubmodule Dm →ₗ[ℂ] kerSubmodule D :=
        { toFun := fun x => ⟨x.1.1, by
            rcases x.2 with ⟨⟨⟨u, huO⟩, huD⟩, hker, hu_eq⟩
            have hx_eq : u = x.1.1 := congrArg Subtype.val hu_eq
            rw [SetLike.mem_coe, LinearMap.mem_ker] at hker
            have hDu : D.toLinearMap ⟨u, huD⟩ = 0 := congrArg Subtype.val hker
            exact ⟨⟨u, huD⟩, LinearMap.mem_ker.mpr hDu, hx_eq⟩⟩
          map_add' := fun x y => rfl
          map_smul' := fun c x => rfl }
      have hf_inj : Function.Injective f := by
        intro x y hxy
        have h1 : (f x).1 = (f y).1 := congrArg Subtype.val hxy
        exact Subtype.ext (Subtype.ext h1)
      have : FiniteDimensional ℂ (kerSubmodule D) := hFred.1
      exact FiniteDimensional.of_injective f hf_inj
    -- 2. Closed ranges of Dp and Dm (via exact preimage of rangeSubmodule D)
    have hRanDp_eq : (rangeSubmodule Dp : Set (oddSubspace ι)) =
        (oddSubspace ι).subtype ⁻¹' (rangeSubmodule D : Set H) := by
      ext ⟨y, hyO⟩
      constructor
      · rintro ⟨⟨⟨u, huE⟩, huD⟩, hEq⟩
        exact ⟨⟨u, huD⟩, congrArg Subtype.val hEq⟩
      · rintro ⟨⟨u, huD⟩, hDu⟩
        rcases hSplit u with ⟨up, hupE, um, humO, hu_eq, hdom_split⟩
        rcases hdom_split huD with ⟨hupD, humD⟩
        have hDupO : D.toLinearMap ⟨up, hupD⟩ ∈ oddSubspace ι :=
          (Dp.toLinearMap ⟨⟨up, hupE⟩, hupD⟩).2
        have hDumE : D.toLinearMap ⟨um, humD⟩ ∈ evenSubspace ι :=
          (Dm.toLinearMap ⟨⟨um, humO⟩, humD⟩).2
        have hsum : D.toLinearMap ⟨up, hupD⟩ + D.toLinearMap ⟨um, humD⟩ = y := by
          have : (⟨up, hupD⟩ : D.dom) + ⟨um, humD⟩ = ⟨u, huD⟩ := Subtype.ext hu_eq.symm
          rw [← map_add, this, hDu]; rfl
        have hDumO : D.toLinearMap ⟨um, humD⟩ ∈ oddSubspace ι := by
          have : D.toLinearMap ⟨um, humD⟩ = y - D.toLinearMap ⟨up, hupD⟩ :=
            eq_sub_of_add_eq' hsum
          rw [this]
          exact (oddSubspace ι).sub_mem hyO hDupO
        have hDum0 : D.toLinearMap ⟨um, humD⟩ = 0 := by
          have h1 := hOrth _ hDumE _ hDumO
          exact inner_self_eq_zero.mp h1
        rw [hDum0, add_zero] at hsum
        exact ⟨⟨⟨up, hupE⟩, hupD⟩, Subtype.ext hsum⟩
    have hRanDm_eq : (rangeSubmodule Dm : Set (evenSubspace ι)) =
        (evenSubspace ι).subtype ⁻¹' (rangeSubmodule D : Set H) := by
      ext ⟨y, hyE⟩
      constructor
      · rintro ⟨⟨⟨u, huO⟩, huD⟩, hEq⟩
        exact ⟨⟨u, huD⟩, congrArg Subtype.val hEq⟩
      · rintro ⟨⟨u, huD⟩, hDu⟩
        rcases hSplit u with ⟨up, hupE, um, humO, hu_eq, hdom_split⟩
        rcases hdom_split huD with ⟨hupD, humD⟩
        have hDupO : D.toLinearMap ⟨up, hupD⟩ ∈ oddSubspace ι :=
          (Dp.toLinearMap ⟨⟨up, hupE⟩, hupD⟩).2
        have hDumE : D.toLinearMap ⟨um, humD⟩ ∈ evenSubspace ι :=
          (Dm.toLinearMap ⟨⟨um, humO⟩, humD⟩).2
        have hsum : D.toLinearMap ⟨up, hupD⟩ + D.toLinearMap ⟨um, humD⟩ = y := by
          have : (⟨up, hupD⟩ : D.dom) + ⟨um, humD⟩ = ⟨u, huD⟩ := Subtype.ext hu_eq.symm
          rw [← map_add, this, hDu]; rfl
        have hDupE : D.toLinearMap ⟨up, hupD⟩ ∈ evenSubspace ι := by
          have : D.toLinearMap ⟨up, hupD⟩ = y - D.toLinearMap ⟨um, humD⟩ :=
            eq_sub_of_add_eq hsum
          rw [this]
          exact (evenSubspace ι).sub_mem hyE hDumE
        have hDup0 : D.toLinearMap ⟨up, hupD⟩ = 0 := by
          have h1 := hOrth _ hDupE _ hDupO
          exact inner_self_eq_zero.mp h1
        rw [hDup0, zero_add] at hsum
        exact ⟨⟨⟨um, humO⟩, humD⟩, Subtype.ext hsum⟩
    have hRanDpClosed : IsClosed (rangeSubmodule Dp : Set (oddSubspace ι)) := by
      rw [hRanDp_eq]
      exact hFred.2.1.preimage continuous_subtype_val
    have hRanDmClosed : IsClosed (rangeSubmodule Dm : Set (evenSubspace ι)) := by
      rw [hRanDm_eq]
      exact hFred.2.1.preimage continuous_subtype_val
    -- 3. Exact cokernel–kernel identities: (ran Dp)ᗮ = ker Dm and (ran Dm)ᗮ = ker Dp
    have hCokerDp_eq : (rangeSubmodule Dp)ᗮ = kerSubmodule Dm := by
      ext ⟨y, hyO⟩
      constructor
      · intro hy
        have hy_orthD : y ∈ (rangeSubmodule D)ᗮ := by
          rw [Submodule.mem_orthogonal]
          rintro _ ⟨⟨u, huD⟩, rfl⟩
          rcases hSplit u with ⟨up, hupE, um, humO, hu_eq, hdom_split⟩
          rcases hdom_split huD with ⟨hupD, humD⟩
          have hadd : (⟨up, hupD⟩ : D.dom) + ⟨um, humD⟩ = ⟨u, huD⟩ := Subtype.ext hu_eq.symm
          rw [← hadd, map_add, inner_add_left]
          have h1 : inner ℂ (D.toLinearMap ⟨up, hupD⟩) y = 0 := by
            have hmem : Dp.toLinearMap ⟨⟨up, hupE⟩, hupD⟩ ∈ rangeSubmodule Dp :=
              ⟨⟨⟨up, hupE⟩, hupD⟩, rfl⟩
            exact (Submodule.mem_orthogonal _ _).mp hy _ hmem
          have h2 : inner ℂ (D.toLinearMap ⟨um, humD⟩) y = 0 :=
            hOrth _ (Dm.toLinearMap ⟨⟨um, humO⟩, humD⟩).2 _ hyO
          rw [h1, h2, add_zero]
        rw [hSA] at hy_orthD
        rcases hy_orthD with ⟨⟨u, huD⟩, hker, hu_eq⟩
        dsimp at hu_eq
        subst hu_eq
        rw [SetLike.mem_coe, LinearMap.mem_ker] at hker
        exact ⟨⟨⟨u, hyO⟩, huD⟩, LinearMap.mem_ker.mpr (Subtype.ext hker), rfl⟩
      · rintro ⟨⟨⟨u, huO⟩, huD⟩, hker, hu_eq⟩
        dsimp at hu_eq
        have hy_eq : u = y := congrArg Subtype.val hu_eq
        subst hy_eq
        rw [SetLike.mem_coe, LinearMap.mem_ker] at hker
        have hDu0 : D.toLinearMap ⟨u, huD⟩ = 0 := congrArg Subtype.val hker
        have hu_orthD : u ∈ (rangeSubmodule D)ᗮ := by
          rw [hSA]
          exact ⟨⟨u, huD⟩, LinearMap.mem_ker.mpr hDu0, rfl⟩
        rw [Submodule.mem_orthogonal]
        rintro _ ⟨⟨⟨v, hvE⟩, hvD⟩, rfl⟩
        exact (Submodule.mem_orthogonal _ _).mp hu_orthD _ ⟨⟨v, hvD⟩, rfl⟩
    have hCokerDm_eq : (rangeSubmodule Dm)ᗮ = kerSubmodule Dp := by
      ext ⟨y, hyE⟩
      constructor
      · intro hy
        have hy_orthD : y ∈ (rangeSubmodule D)ᗮ := by
          rw [Submodule.mem_orthogonal]
          rintro _ ⟨⟨u, huD⟩, rfl⟩
          rcases hSplit u with ⟨up, hupE, um, humO, hu_eq, hdom_split⟩
          rcases hdom_split huD with ⟨hupD, humD⟩
          have hadd : (⟨up, hupD⟩ : D.dom) + ⟨um, humD⟩ = ⟨u, huD⟩ := Subtype.ext hu_eq.symm
          rw [← hadd, map_add, inner_add_left]
          have h1 : inner ℂ (D.toLinearMap ⟨up, hupD⟩) y = 0 := by
            have h0 : inner ℂ y (D.toLinearMap ⟨up, hupD⟩) = 0 :=
              hOrth _ hyE _ (Dp.toLinearMap ⟨⟨up, hupE⟩, hupD⟩).2
            rw [← inner_conj_symm, h0, map_zero]
          have h2 : inner ℂ (D.toLinearMap ⟨um, humD⟩) y = 0 := by
            have hmem : Dm.toLinearMap ⟨⟨um, humO⟩, humD⟩ ∈ rangeSubmodule Dm :=
              ⟨⟨⟨um, humO⟩, humD⟩, rfl⟩
            exact (Submodule.mem_orthogonal _ _).mp hy _ hmem
          rw [h1, h2, add_zero]
        rw [hSA] at hy_orthD
        rcases hy_orthD with ⟨⟨u, huD⟩, hker, hu_eq⟩
        dsimp at hu_eq
        subst hu_eq
        rw [SetLike.mem_coe, LinearMap.mem_ker] at hker
        exact ⟨⟨⟨u, hyE⟩, huD⟩, LinearMap.mem_ker.mpr (Subtype.ext hker), rfl⟩
      · rintro ⟨⟨⟨u, huE⟩, huD⟩, hker, hu_eq⟩
        dsimp at hu_eq
        have hy_eq : u = y := congrArg Subtype.val hu_eq
        subst hy_eq
        rw [SetLike.mem_coe, LinearMap.mem_ker] at hker
        have hDu0 : D.toLinearMap ⟨u, huD⟩ = 0 := congrArg Subtype.val hker
        have hu_orthD : u ∈ (rangeSubmodule D)ᗮ := by
          rw [hSA]
          exact ⟨⟨u, huD⟩, LinearMap.mem_ker.mpr hDu0, rfl⟩
        rw [Submodule.mem_orthogonal]
        rintro _ ⟨⟨⟨v, hvO⟩, hvD⟩, rfl⟩
        exact (Submodule.mem_orthogonal _ _).mp hu_orthD _ ⟨⟨v, hvD⟩, rfl⟩
    have hCokerDpFin : FiniteDimensional ℂ (rangeSubmodule Dp)ᗮ := by
      rw [hCokerDp_eq]; exact hKerDmFin
    have hCokerDmFin : FiniteDimensional ℂ (rangeSubmodule Dm)ᗮ := by
      rw [hCokerDm_eq]; exact hKerDpFin
    have hRank1 : Module.finrank ℂ (rangeSubmodule Dp)ᗮ = Module.finrank ℂ (kerSubmodule Dm) := by
      rw [hCokerDp_eq]
    have hRank2 : Module.finrank ℂ (rangeSubmodule Dm)ᗮ = Module.finrank ℂ (kerSubmodule Dp) := by
      rw [hCokerDm_eq]
    refine ⟨⟨hKerDpFin, hRanDpClosed, hCokerDpFin⟩, ⟨hKerDmFin, hRanDmClosed, hCokerDmFin⟩,
      hRank1, hRank2, ?_⟩
    unfold fredholmIndex
    rw [hRank1, hRank2]
    ring
