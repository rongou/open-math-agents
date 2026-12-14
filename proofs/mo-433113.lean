import OMAStatements.S_mo_433113

/- Crux. For every finite-dimensional normed real vector space E, every normed
real vector space F, every Hausdorff second-countable smooth manifold M modeled
on E, every smooth manifold N modeled on F, every continuous h : M → N, every
y : N, every compact K ⊆ M with h(K) in the source of the chart at y, every
closed L ⊆ interior K, and every open R ⊆ N × N containing (p,p) for every
p ∈ N, there are a continuous g : M → N and a continuous homotopy H from h to g.
For every t ∈ [0,1] and x ∈ M outside K, H(t,x) = h(x). For every x ∈ M,
(h(x),g(x)) belongs to R, and if x belongs to L or h is smooth at x, then g
is smooth at x.

The local interpolation and locally finite iteration follow Hirsch,
Differential Topology, Chapter 2, Theorems 2.5 and 2.6. -/

open Set Filter unitInterval
open scoped ContDiff Manifold Topology

namespace OMA
noncomputable section

section LocalCorrection

variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]

private theorem smoothInChart (h : C(M, N)) (y : N) {K L : Set M}
    (hK : IsCompact K) (hL : IsClosed L) (hLK : L ⊆ interior K)
    (hchart : MapsTo h K (extChartAt 𝓘(ℝ, F) y).source)
    {R : Set (N × N)} (hR : IsOpen R) (hdiag : ∀ p : N, (p, p) ∈ R) :
    ∃ (g : C(M, N)) (H : h.Homotopy g),
      (∀ t x, x ∉ K → H (t, x) = h x) ∧
      (∀ x, (h x, g x) ∈ R) ∧
      (∀ x, x ∈ L ∨ ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ h x →
        ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ g x) := by
  classical
  let _ : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
  let c := extChartAt 𝓘(ℝ, F) y
  let U := h ⁻¹' c.source
  have hU : IsOpen U := (isOpen_extChartAt_source y).preimage h.continuous
  have hKU : K ⊆ U := hchart
  have hT : IsOpen c.target := isOpen_extChartAt_target y
  have hc : ContinuousOn (fun x ↦ c (h x)) U :=
    (continuousOn_extChartAt («I» := 𝓘(ℝ, F)) y).comp h.continuous.continuousOn (fun _ hx ↦ hx)
  have hcT : MapsTo (fun x ↦ c (h x)) U c.target := fun _ hx ↦ c.map_source hx
  obtain ⟨η, hη0, hη1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    𝓘(ℝ, E) (n := ⊤) hU.isClosed_compl hK.isClosed
    (disjoint_left.mpr (fun _ hx hx' ↦ hx (hKU hx')))
  obtain ⟨χ, hχ1, hχ0, hχrange⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ, E) (n := ⊤) hL hLK
  -- Extend the chart coordinates continuously using a cutoff that is one on K.
  let a : M → F := fun x ↦ η x • c (h x)
  have ha : Continuous a := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ U
    · exact (((ContMDiffMap.contMDiff η).continuous.continuousOn.smul hc) x hx).continuousAt (hU.mem_nhds hx)
    · apply (continuousAt_const (y := (0 : F))).congr
      filter_upwards [(mem_nhdsSet_iff_forall.mp hη0) x hx] with p hp
      simp [a, hp]
  have haK (x : M) (hx : x ∈ K) : a x = c (h x) := by
    simp [a, hη1.self_of_nhdsSet x hx]
  -- A uniform tolerance along the compact diagonal controls each interpolating segment.
  let T : Set (F × F) := c.target ×ˢ c.target
  let W : Set (F × F) := T ∩ (fun p ↦ (c.symm p.1, c.symm p.2)) ⁻¹' R
  have hW : IsOpen W := by
    have h₁ : ContinuousOn (fun p : F × F ↦ c.symm p.1) T :=
      (continuousOn_extChartAt_symm («I» := 𝓘(ℝ, F)) y).comp
        continuous_fst.continuousOn (fun _ hp ↦ hp.1)
    have h₂ : ContinuousOn (fun p : F × F ↦ c.symm p.2) T :=
      (continuousOn_extChartAt_symm («I» := 𝓘(ℝ, F)) y).comp
        continuous_snd.continuousOn (fun _ hp ↦ hp.2)
    exact (h₁.prodMk h₂).isOpen_inter_preimage (hT.prod hT) hR
  have hD : IsCompact ((fun x ↦ (a x, a x)) '' K) := hK.image (ha.prodMk ha)
  have hDW : (fun x ↦ (a x, a x)) '' K ⊆ W := by
    rintro _ ⟨x, hx, rfl⟩
    have hax : a x ∈ c.target := by
      rw [haK x hx]
      exact hcT (hKU hx)
    exact ⟨⟨hax, hax⟩, hdiag _⟩
  obtain ⟨δ, hδ, hδW⟩ := hD.exists_thickening_subset_open hW hDW
  obtain ⟨b, hb, -⟩ := ha.exists_contMDiff_approx 𝓘(ℝ, E) ⊤ continuous_const (fun _ ↦ hδ)
  let q : I × M → F := fun p ↦ c (h p.2) +
    ((p.1 : ℝ) * χ p.2) • (b p.2 - c (h p.2))
  have hq : ContinuousOn q (Prod.snd ⁻¹' U) := by
    have hc' : ContinuousOn (fun p : I × M ↦ c (h p.2)) (Prod.snd ⁻¹' U) :=
      hc.comp continuous_snd.continuousOn (fun _ hp ↦ hp)
    have ht : Continuous (fun p : I × M ↦ (p.1 : ℝ) * χ p.2) :=
      (continuous_subtype_val.comp continuous_fst).mul ((ContMDiffMap.contMDiff χ).continuous.comp continuous_snd)
    exact hc'.add (ht.continuousOn.smul
      (((ContMDiffMap.contMDiff b).continuous.comp continuous_snd).continuousOn.sub hc'))
  have hq0 (t : I) (x : M) (hx : x ∉ K) : q (t, x) = c (h x) := by
    simp [q, hχ0 x hx]
  have hqK (t : I) (x : M) (hx : x ∈ K) : (a x, q (t, x)) ∈ W := by
    apply hδW
    apply Metric.mem_thickening_iff.mpr
    refine ⟨(a x, a x), mem_image_of_mem _ hx, ?_⟩
    have hnonneg : 0 ≤ (t : ℝ) * χ x := mul_nonneg t.2.1 (hχrange x).1
    have hle : (t : ℝ) * χ x ≤ 1 := by
      calc
        (t : ℝ) * χ x ≤ 1 * 1 := mul_le_mul t.2.2 (hχrange x).2 (hχrange x).1 zero_le_one
        _ = 1 := one_mul _
    have hdist : dist (q (t, x)) (a x) < δ := by
      have hadd : q (t, x) = ((t : ℝ) * χ x) • (b x - a x) + a x := by
        simp [q, haK x hx, add_comm]
      rw [hadd, dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hnonneg]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hle)
        (by simpa [dist_eq_norm] using hb x)
    simpa [Prod.dist_eq, hδ] using hdist
  have hqT : MapsTo q (Prod.snd ⁻¹' U) c.target := by
    rintro ⟨t, x⟩ hx
    by_cases hk : x ∈ K
    · exact (hqK t x hk).1.2
    · rw [hq0 t x hk]
      exact hcT hx
  let P : I × M → N := fun p ↦ if p.2 ∈ K then c.symm (q p) else h p.2
  have hPU : EqOn P (fun p ↦ c.symm (q p)) (Prod.snd ⁻¹' U) := by
    rintro ⟨t, x⟩ hx
    by_cases hk : x ∈ K
    · simp [P, hk]
    · simp [P, hk, hq0, c.left_inv (show h x ∈ c.source from hx)]
  have hPout : ∀ (t : I) (x : M), x ∉ K → P (t, x) = h x := by
    intro t x hx
    simp [P, hx]
  have hP : Continuous P := by
    apply continuous_iff_continuousAt.mpr
    rintro ⟨t, x⟩
    by_cases hx : x ∈ K
    · have ho := hU.preimage (continuous_snd : Continuous (Prod.snd : I × M → M))
      exact ((((continuousOn_extChartAt_symm («I» := 𝓘(ℝ, F)) y).comp hq hqT).congr hPU) (t, x) (hKU hx)).continuousAt
        (ho.mem_nhds (hKU hx))
    · apply (h.continuous.comp continuous_snd).continuousAt.congr
      filter_upwards [(hK.isClosed.isOpen_compl.preimage
        (continuous_snd : Continuous (Prod.snd : I × M → M))).mem_nhds
        (show (t, x) ∈ Prod.snd ⁻¹' Kᶜ from hx)] with p hp
      exact (hPout p.1 p.2 hp).symm
  let g : C(M, N) := ⟨fun x ↦ P (1, x), hP.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨g, ⟨⟨P, hP⟩, ?_, fun _ ↦ rfl⟩, hPout, ?_, ?_⟩
  · intro x
    change P (0, x) = h x
    by_cases hx : x ∈ K
    · simp [P, hx, q, c.left_inv (hchart hx)]
    · exact hPout 0 x hx
  · intro x
    change (h x, P (1, x)) ∈ R
    by_cases hx : x ∈ K
    · have hp := (hqK 1 x hx).2
      change (c.symm (a x), c.symm (q (1, x))) ∈ R at hp
      simpa [P, hx, haK x hx, c.left_inv (hchart hx)] using hp
    · rw [hPout 1 x hx]
      exact hdiag _
  · intro x hx
    by_cases hk : x ∈ K
    · let q₁ : M → F := fun z ↦ q (1, z)
      have hq₁ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ q₁ x := by
        rcases hx with hx | hx
        · apply (b.contMDiff x).congr_of_eventuallyEq
          filter_upwards [(mem_nhdsSet_iff_forall.mp hχ1) x hx] with z hz
          simp [q₁, q, hz]
        · have hc₁ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (fun z ↦ c (h z)) x :=
            (contMDiffAt_extChartAt' («I» := 𝓘(ℝ, F)) (x := y) (by simpa only [extChartAt_source] using hchart hk)).comp x hx
          have hformula : q₁ = fun z ↦ c (h z) + χ z • (b z - c (h z)) := by
            funext z
            simp [q₁, q]
          rw [hformula]
          exact hc₁.add ((χ.contMDiff x).smul ((b.contMDiff x).sub hc₁))
      have hsymm : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ c.symm (q₁ x) :=
        (contMDiffOn_extChartAt_symm («I» := 𝓘(ℝ, F)) y _ (hqK 1 x hk).1.2).contMDiffAt
          (hT.mem_nhds (hqK 1 x hk).1.2)
      apply (hsymm.comp x hq₁).congr_of_eventuallyEq
      filter_upwards [hU.mem_nhds (hKU hk)] with z hz
      exact hPU (show (1, z) ∈ Prod.snd ⁻¹' U from hz)
    · have hs := hx.resolve_left (fun hl ↦ hk (interior_subset (hLK hl)))
      apply hs.congr_of_eventuallyEq
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds (show x ∈ Kᶜ from hk)] with z hz
      exact hPout 1 z hz

end LocalCorrection

private def stageTime (n : ℕ) : ℝ := 1 - (1 / 2 : ℝ) ^ n

private theorem stageTime_zero : stageTime 0 = 0 := by simp [stageTime]

private theorem stageTime_lt_one (n : ℕ) : stageTime n < 1 := by
  unfold stageTime
  have : 0 < (1 / 2 : ℝ) ^ n := by positivity
  linarith

private theorem stageTime_succ (n : ℕ) :
    stageTime n + (1 / 2 : ℝ) ^ (n + 1) = stageTime (n + 1) := by
  simp only [stageTime, pow_succ]
  ring

private theorem stageTime_lt_succ (n : ℕ) : stageTime n < stageTime (n + 1) := by
  rw [← stageTime_succ]
  have : 0 < (1 / 2 : ℝ) ^ (n + 1) := by positivity
  linarith

private theorem stageTime_nonneg (n : ℕ) : 0 ≤ stageTime n := by
  induction n with
  | zero => rw [stageTime_zero]
  | succ n ih => exact ih.trans (stageTime_lt_succ n).le

private theorem locallyStationary {X : Type*} [TopologicalSpace X] {K : ℕ → Set X}
    (hK : LocallyFinite K) (x : X) :
    ∃ V ∈ 𝓝 x, ∃ n : ℕ, ∀ y ∈ V, ∀ m ≥ n, y ∉ K m := by
  obtain ⟨V, hV, hfinite⟩ := hK x
  obtain ⟨n, hn⟩ := hfinite.bddAbove
  refine ⟨V, hV, n + 1, ?_⟩
  intro y hy m hm hmy
  have hmn : m ≤ n := hn ⟨y, hmy, hy⟩
  omega

private theorem telescope {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (a : ℕ → C(X, Y)) (H : ∀ n, (a n).Homotopy (a (n + 1)))
    {K : ℕ → Set X} (hK : LocallyFinite K)
    (hH : ∀ n t x, x ∉ K n → H n (t, x) = a n x) :
    ∃ g : C(X, Y), (a 0).Homotopic g ∧
      ∀ x, ∃ n : ℕ, ∀ m ≥ n, (g : X → Y) =ᶠ[𝓝 x] a m := by
  classical
  let r (n : ℕ) (t : I) : I :=
    projIcc 0 1 zero_le_one (((t : ℝ) - stageTime n) / (stageTime (n + 1) - stageTime n))
  have hr (n : ℕ) : Continuous (r n) :=
    continuous_projIcc.comp ((continuous_subtype_val.sub continuous_const).div_const _)
  have hr0 (n : ℕ) (t : I) (ht : (t : ℝ) = stageTime n) : r n t = 0 := by
    unfold r
    apply (Set.projIcc_eq_left zero_lt_one).2
    simp [ht]
  have hr1 (n : ℕ) (t : I) (ht : stageTime (n + 1) ≤ (t : ℝ)) : r n t = 1 := by
    unfold r
    apply (Set.projIcc_eq_right zero_lt_one).2
    rw [le_div_iff₀ (sub_pos.mpr (stageTime_lt_succ n))]
    linarith
  let P : ℕ → I × X → Y := fun n ↦ Nat.rec (fun p : I × X ↦ a 0 p.2)
    (fun n prev p ↦ if (p.1 : ℝ) ≤ stageTime n then prev p else H n (r n p.1, p.2)) n
  have hpEnd (n : ℕ) (t : I) (x : X) (ht : stageTime n ≤ (t : ℝ)) :
      P n (t, x) = a n x := by
    cases n with
    | zero => rfl
    | succ n =>
      have hn : ¬ (t : ℝ) ≤ stageTime n := not_le.mpr ((stageTime_lt_succ n).trans_le ht)
      change (if (t : ℝ) ≤ stageTime n then P n (t, x) else H n (r n t, x)) = _
      rw [if_neg hn, hr1 n t ht, ContinuousMap.Homotopy.apply_one]
  have hpStart (n : ℕ) (x : X) : P n (0, x) = a 0 x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hnonneg : ((0 : I) : ℝ) ≤ stageTime n := stageTime_nonneg n
      change (if ((0 : I) : ℝ) ≤ stageTime n then P n (0, x) else H n (r n 0, x)) = _
      rw [if_pos hnonneg, ih]
  have hP (n : ℕ) : Continuous (P n) := by
    induction n with
    | zero => exact (a 0).continuous.comp continuous_snd
    | succ n ih =>
      change Continuous (fun p : I × X ↦
        if (p.1 : ℝ) ≤ stageTime n then P n p else H n (r n p.1, p.2))
      refine ih.if_le ((map_continuous (H n)).comp
        (((hr n).comp continuous_fst).prodMk continuous_snd))
        (continuous_subtype_val.comp continuous_fst) continuous_const ?_
      rintro ⟨t, x⟩ ht
      change (t : ℝ) = stageTime n at ht
      rw [hpEnd n t x ht.ge, hr0 n t ht, ContinuousMap.Homotopy.apply_zero]
  have hpStep (n : ℕ) (t : I) (x : X) (hx : x ∉ K n) : P (n + 1) (t, x) = P n (t, x) := by
    change (if (t : ℝ) ≤ stageTime n then P n (t, x) else H n (r n t, x)) = _
    split_ifs with ht
    · rfl
    · rw [hH n (r n t) x hx, hpEnd n t x (le_of_not_ge ht)]
  have hpStay (n : ℕ) (t : I) (x : X) (hx : ∀ m ≥ n, x ∉ K m)
      (m : ℕ) (hm : n ≤ m) : P m (t, x) = P n (t, x) := by
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih => exact (hpStep m t x (hx m hm)).trans ih
  have hstop (x : X) : ∃ n : ℕ, ∀ m ≥ n, x ∉ K m := by
    obtain ⟨V, hV, n, hn⟩ := locallyStationary hK x
    exact ⟨n, hn x (mem_of_mem_nhds hV)⟩
  -- On a neighborhood of each point, one finite homotopy represents every later stage.
  let Q : I × X → Y := fun p ↦ P (Nat.find (hstop p.2)) p
  have hQagree (n : ℕ) (t : I) (x : X) (hx : ∀ m ≥ n, x ∉ K m) :
      Q (t, x) = P n (t, x) := by
    let k := Nat.find (hstop x)
    change P k (t, x) = P n (t, x)
    exact (hpStay k t x (Nat.find_spec (hstop x)) (max n k) (le_max_right _ _)).symm.trans
      (hpStay n t x hx (max n k) (le_max_left _ _))
  have hQ : Continuous Q := by
    apply continuous_iff_continuousAt.mpr
    rintro ⟨t, x⟩
    obtain ⟨V, hV, n, hn⟩ := locallyStationary hK x
    apply (hP n).continuousAt.congr
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (x := (t, x)) hV] with p hp
    exact (hQagree n p.1 p.2 (hn p.2 hp)).symm
  let g : C(X, Y) := ⟨fun x ↦ Q (1, x), hQ.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨g, ⟨⟨⟨Q, hQ⟩, ?_, fun _ ↦ rfl⟩⟩, ?_⟩
  · intro x
    exact hpStart _ x
  · intro x
    obtain ⟨V, hV, n, hn⟩ := locallyStationary hK x
    refine ⟨n, fun m hm ↦ ?_⟩
    filter_upwards [hV] with y hy
    exact (hQagree m 1 y (fun k hk ↦ hn y hy k (hm.trans hk))).trans
      (hpEnd m 1 y (stageTime_lt_one m).le)


private theorem compactChartCover {M F N : Type*}
    [TopologicalSpace M] [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace N] [ChartedSpace F N] [Nonempty M] (f : C(M, N)) :
    ∃ (K L : ℕ → Set M) (y : ℕ → N),
      LocallyFinite K ∧ (∀ i, IsCompact (K i)) ∧ (∀ i, IsClosed (L i)) ∧
      (∀ i, L i ⊆ interior (K i)) ∧ (⋃ i, L i) = univ ∧
      ∀ i, MapsTo f (K i) (extChartAt 𝓘(ℝ, F) (y i)).source := by
  classical
  have hlocal (x : M) : ∃ B : Set M,
      IsCompact B ∧ x ∈ interior B ∧ B ⊆ f ⁻¹' (extChartAt 𝓘(ℝ, F) (f x)).source := by
    apply exists_compact_subset ((isOpen_extChartAt_source (f x)).preimage f.continuous)
    exact mem_extChartAt_source (f x)
  choose B hBc hBx hBs using hlocal
  obtain ⟨s, hs⟩ := isLindelof_univ.indexed_countable_subcover
    (fun x ↦ interior (B x)) (fun _ ↦ isOpen_interior)
    (fun x _ ↦ mem_iUnion.mpr ⟨x, hBx x⟩)
  let _ : ParacompactSpace M := paracompact_of_locallyCompact_sigmaCompact
  obtain ⟨U, hUo, hUcover, hUlf, hUB⟩ := precise_refinement
    (fun i ↦ interior (B (s i))) (fun _ ↦ isOpen_interior) (univ_subset_iff.mp hs)
  obtain ⟨L, hLcover, hLclosed, hLU⟩ :=
    exists_iUnion_eq_closed_subset hUo hUlf.point_finite hUcover
  refine ⟨fun i ↦ closure (U i), L, fun i ↦ f (s i), hUlf.closure, ?_,
    hLclosed, ?_, hLcover, ?_⟩
  · intro i
    exact (hBc (s i)).of_isClosed_subset isClosed_closure
      (closure_minimal ((hUB i).trans interior_subset) (hBc (s i)).isClosed)
  · intro i
    exact (hLU i).trans (interior_maximal subset_closure (hUo i))
  · intro i x hx
    exact hBs (s i) (closure_minimal ((hUB i).trans interior_subset) (hBc (s i)).isClosed hx)

private theorem smoothFromCover {E F M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [TopologicalSpace N] [T2Space N] [NormalSpace N]
    [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
    [Nonempty M] (f : C(M, N)) :
    ∃ g : C(M, N), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ g ∧ f.Homotopic g := by
  classical
  let _ : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
  obtain ⟨K, L, y, hKlf, hK, hL, hLK, hLcover, hKchart⟩ := compactChartCover (F := F) f
  let A (i : ℕ) := (extChartAt 𝓘(ℝ, F) (y i)).source
  have hcutoff (i : ℕ) : ∃ p : C(N, ℝ), EqOn p 0 (f '' K i) ∧ EqOn p 1 (A i)ᶜ := by
    obtain ⟨p, hp0, hp1, -⟩ := exists_continuous_zero_one_of_isClosed
      ((hK i).image f.continuous).isClosed (isOpen_extChartAt_source (y i)).isClosed_compl
      (disjoint_left.mpr (fun _ hp hq ↦ hq ((hKchart i).image_subset hp)))
    exact ⟨p, hp0, hp1⟩
  choose p hp0 hp1 using hcutoff
  have hfinite (n : ℕ) : {j | (K j ∩ K n).Nonempty}.Finite :=
    hKlf.finite_nonempty_inter_compact (hK n)
  -- Keep every cutoff below one on its compact support while smoothing a new closed set.
  let Good (n : ℕ) := { h : C(M, N) //
    (∀ i x, x ∈ K i → p i (h x) ≤ stageTime n) ∧
    (∀ i < n, ∀ x ∈ L i, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ h x) }
  let initial : Good 0 := by
    refine ⟨f, ?_, by simp⟩
    intro i x hx
    have hz := hp0 i (mem_image_of_mem f hx)
    change p i (f x) = 0 at hz
    simp [hz, stageTime_zero]
  have step (n : ℕ) (h : Good n) :
      ∃ (g : Good (n + 1)) (H : h.1.Homotopy g.1),
        ∀ t x, x ∉ K n → H (t, x) = h.1 x := by
    have hchart : MapsTo h.1 (K n) (A n) := by
      intro x hx
      by_contra hx'
      have hone := hp1 n hx'
      change p n (h.1 x) = 1 at hone
      have hbound := h.2.1 n x hx
      rw [hone] at hbound
      exact (not_le_of_gt (stageTime_lt_one n)) hbound
    let ε : ℝ := (1 / 2 : ℝ) ^ (n + 1)
    have hε : 0 < ε := by dsimp [ε]; positivity
    let R : Set (N × N) := ⋂ j ∈ {j | (K j ∩ K n).Nonempty},
      {q | p j q.2 - p j q.1 < ε}
    have hR : IsOpen R := (hfinite n).isOpen_biInter fun j _ ↦
      isOpen_lt (((p j).continuous.comp continuous_snd).sub
        ((p j).continuous.comp continuous_fst)) continuous_const
    have hdiag (q : N) : (q, q) ∈ R := by
      simpa [R] using fun (_j : ℕ) (_hj : (K _j ∩ K n).Nonempty) ↦ hε
    obtain ⟨g, H, hH, hclose, hsmooth⟩ :=
      smoothInChart (E := E) (F := F) h.1 (y n) (hK n) (hL n) (hLK n) hchart hR hdiag
    have hgCutoff (i : ℕ) (x : M) (hx : x ∈ K i) :
        p i (g x) ≤ stageTime (n + 1) := by
      have hmove : p i (g x) - p i (h.1 x) ≤ ε := by
        by_cases hxn : x ∈ K n
        · exact (mem_iInter₂.mp (hclose x) i ⟨x, hx, hxn⟩).le
        · have he : g x = h.1 x := by simpa using hH 1 x hxn
          rw [he, sub_self]
          exact hε.le
      have hold := h.2.1 i x hx
      rw [← stageTime_succ]
      change p i (g x) ≤ stageTime n + ε
      linarith
    have hgSmooth (i : ℕ) (hi : i < n + 1) (x : M) (hx : x ∈ L i) :
        ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ g x := by
      by_cases he : i = n
      · exact hsmooth x (.inl (he ▸ hx))
      · exact hsmooth x (.inr (h.2.2 i (by omega) x hx))
    exact ⟨⟨g, hgCutoff, hgSmooth⟩, H, hH⟩
  choose next Hnext Hfixed using step
  let a : ∀ n, Good n := Nat.rec initial next
  let maps (n : ℕ) : C(M, N) := (a n).1
  let hom (n : ℕ) : (maps n).Homotopy (maps (n + 1)) := Hnext n (a n)
  have hhom (n : ℕ) (t : I) (x : M) (hx : x ∉ K n) : hom n (t, x) = maps n x :=
    Hfixed n (a n) t x hx
  obtain ⟨g, hfg, hg⟩ := telescope maps hom hKlf hhom
  refine ⟨g, ?_, hfg⟩
  intro x
  obtain ⟨i, hi⟩ := mem_iUnion.mp (show x ∈ ⋃ i, L i by rw [hLcover]; trivial)
  obtain ⟨n, hn⟩ := hg x
  let m := max n (i + 1)
  exact ContMDiffAt.congr_of_eventuallyEq
    ((a m).2.2 i (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)) x hi)
    (hn m (le_max_left _ _))

end
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_433113.main := by
  intro E _ _ _ F _ _ _ M _ _ _ _ _ N _ _ _ _ _ f
  rcases isEmpty_or_nonempty M with hM | hM
  · let _ := hM
    exact ⟨f, (fun x ↦ isEmptyElim x), ⟨.refl f⟩⟩
  · let _ := hM
    let _ : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
    exact OMA.smoothFromCover f
