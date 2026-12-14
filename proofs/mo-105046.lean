import OMAStatements.S_mo_105046

-- Crux: For every W : Set Sphere, if W is open and simply connected
-- and ∞ is outside the closure of W, then Wᶜ is connected.

open OMA.S_mo_105046
open Set Filter Function Topology
open scoped OnePoint Topology

private theorem noSquareRootAtInfinity (a : ℂ) (r : ℝ) (g : ℂ → ℂ)
    (hg : Continuous g) (he : ∀ z, r ≤ dist z a → g z ^ 2 = z - a) : False := by
  let R : ℝ := max r 1
  have hR : 1 ≤ R := le_max_right _ _
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hrR : r ≤ R ^ 2 := (le_max_left r 1).trans (by
    simpa only [mul_one, pow_two] using mul_le_mul_of_nonneg_left hR hR0.le)
  let u : ℝ → ℂ := fun t => (R : ℂ) * Complex.exp ((t : ℂ) * Complex.I)
  have hu : Continuous u := by fun_prop
  have hu0 (t : ℝ) : u t ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hR0.ne') (Complex.exp_ne_zero _)
  have hnorm (t : ℝ) : ‖u t‖ = R := by
    simp [u, norm_mul, Complex.norm_exp_ofReal_mul_I, abs_of_pos hR0]
  let v : ℝ → ℂ := fun t => g (a + u t ^ 2) / u t
  have hv : Continuous v := (hg.comp (continuous_const.add (hu.pow 2))).div hu hu0
  have hv2 (t : ℝ) : v t ^ 2 = 1 := by
    have hd : dist (a + u t ^ 2) a = R ^ 2 := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_pow, hnorm]
    unfold v
    rw [div_pow, he _ (hd ▸ hrR), add_sub_cancel_left, div_self (pow_ne_zero _ (hu0 t))]
  have hfin : (range v).Finite := by
    refine (finite_singleton (1 : ℂ)).insert (-1) |>.subset ?_
    rintro _ ⟨t, rfl⟩
    have ht : v t = 1 ∨ v t = -1 := by
      simpa only [one_pow] using
        (sq_eq_sq_iff_eq_or_eq_neg.mp (show v t ^ 2 = (1 : ℂ) ^ 2 by simpa using hv2 t))
    simpa [or_comm] using ht
  have hsub : (range v).Subsingleton := by
    by_contra hn
    exact ((isPreconnected_range hv).infinite_of_nontrivial
      (not_subsingleton_iff.mp hn)) hfin
  have hvEq := hsub (mem_range_self (0 : ℝ)) (mem_range_self Real.pi)
  have h0 : u 0 = (R : ℂ) := by simp [u]
  have hp : u Real.pi = -(R : ℂ) := by simp [u, Complex.exp_pi_mul_I]
  have hneg : v Real.pi = -v 0 := by simp [v, hp, h0, div_neg]
  have hv0 : v 0 = 0 := by
    have hh : v 0 = -v 0 := hvEq.trans hneg
    linear_combination hh / 2
  simpa [hv0] using hv2 0

private theorem noSeparatedPlaneComplement {W A B : Set ℂ} (hW : IsOpen W)
    (hs : IsSimplyConnected W) (hA : IsClosed A) (hB : IsClosed B)
    (hd : Disjoint A B) (hcover : Wᶜ = A ∪ B) (ha : A.Nonempty)
    (hb : Bornology.IsBounded Bᶜ) : False := by
  classical
  obtain ⟨a, ha⟩ := ha
  have hAW : A ⊆ Wᶜ := hcover ▸ subset_union_left
  have hBW : B ⊆ Wᶜ := hcover ▸ subset_union_right
  have hza : 0 ∉ (fun z : ℂ => z - a) '' W := by
    rintro ⟨z, hz, h⟩
    exact hAW ha (sub_eq_zero.mp h ▸ hz)
  obtain ⟨L, hL, hLexp⟩ := Complex.exists_continuousOn_eqOn_exp_comp hs hW
    (continuous_id.sub continuous_const).continuousOn hza
  obtain ⟨P, Q, hP, hQ, hAP, hBQ, hPQ⟩ := normal_separation hA hB hd
  obtain ⟨P', hP', hAP', hPP⟩ := normal_exists_closure_subset hA hP hAP
  obtain ⟨Q', hQ', hBQ', hQQ⟩ := normal_exists_closure_subset hB hQ hBQ
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_closure : IsClosed (closure P')) isClosed_closure
    (hPQ.mono hPP hQQ)
  let F : ℂ → ℂ := fun z => if z ∈ A then 1 else if z ∈ B then z - a
    else Complex.exp ((χ z : ℂ) * L z)
  have hFP : EqOn F (fun _ => 1) P' := by
    intro z hz
    have hnB : z ∉ B := fun hzB =>
      disjoint_left.mp hPQ (hPP (subset_closure hz)) (hBQ hzB)
    have hc : χ z = 0 := hχ0 (subset_closure hz)
    simp [F, hnB, hc]
  have hFQ : EqOn F (fun z => z - a) Q' := by
    intro z hz
    have hnA : z ∉ A := fun hzA =>
      disjoint_left.mp hPQ (hAP hzA) (hQQ (subset_closure hz))
    have hc : χ z = 1 := hχ1 (subset_closure hz)
    by_cases hzB : z ∈ B
    · simp [F, hnA, hzB]
    · have hzW : z ∈ W := by
        by_contra hn
        exact (hcover ▸ (show z ∈ Wᶜ from hn)).elim hnA hzB
      simpa [F, hnA, hzB, hc, Function.comp_apply] using hLexp hzW
  have hFW : EqOn F (fun z => Complex.exp ((χ z : ℂ) * L z)) W := by
    intro z hz
    simp [F, show z ∉ A from fun hzA => hAW hzA hz,
      show z ∉ B from fun hzB => hBW hzB hz]
  have hF : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hzW : z ∈ W
    · have hcont : ContinuousOn (fun z => Complex.exp ((χ z : ℂ) * L z)) W :=
        Complex.continuous_exp.comp_continuousOn
          ((Complex.continuous_ofReal.comp χ.continuous).continuousOn.mul hL)
      exact ((hcont.congr hFW).continuousAt (hW.mem_nhds hzW))
    · rcases (hcover ▸ (show z ∈ Wᶜ from hzW)) with hzA | hzB
      · exact (continuous_const.continuousOn.congr hFP).continuousAt (hP'.mem_nhds (hAP' hzA))
      · exact ((continuous_id.sub continuous_const).continuousOn.congr hFQ).continuousAt
          (hQ'.mem_nhds (hBQ' hzB))
  have hF0 : 0 ∉ F '' univ := by
    rintro ⟨z, -, h⟩
    by_cases hzA : z ∈ A
    · simpa [F, hzA] using h
    by_cases hzB : z ∈ B
    · exact disjoint_left.mp hd (sub_eq_zero.mp (by simpa [F, hzA, hzB] using h) ▸ ha) hzB
    · exact Complex.exp_ne_zero ((χ z : ℂ) * L z) (by simpa [F, hzA, hzB] using h)
  have hsc : IsSimplyConnected (univ : Set ℂ) :=
    (Homeomorph.Set.univ ℂ).toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨G, hG, hG2⟩ := Complex.exists_continuousOn_pow_eq hsc isOpen_univ
    hF.continuousOn hF0 two_ne_zero
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_ball a).mp hb
  refine noSquareRootAtInfinity a r G (continuousOn_univ.mp hG) fun z hz => ?_
  have hzB : z ∈ B := by
    by_contra hn
    exact (not_lt_of_ge hz) (hr hn)
  rw [hG2, hFQ (hBQ' hzB)]

private theorem connected_sphere_complement (W : Set Sphere)
    (hW : IsOpen W) (hs : IsSimplyConnected W) (hInf : ∞ ∉ closure W) :
    IsConnected Wᶜ := by
  let e : ℂ → Sphere := OnePoint.some
  have he : IsOpenEmbedding e := OnePoint.isOpenEmbedding_coe
  have hi : ∞ ∈ Wᶜ := fun hw => hInf (subset_closure hw)
  refine ⟨⟨∞, hi⟩, (isPreconnected_iff_subset_of_fully_disjoint_closed hW.isClosed_compl).2 ?_⟩
  intro A B hA hB hcover hAB
  have aux (A B : Set Sphere) (hA : IsClosed A) (hB : IsClosed B)
      (hcover : Wᶜ ⊆ A ∪ B) (hAB : Disjoint A B) (hiB : ∞ ∈ B) : Wᶜ ⊆ B := by
    by_contra hn
    obtain ⟨a, haW, haB⟩ := not_subset.mp hn
    have haA : a ∈ A := (hcover haW).resolve_right haB
    have haInf : a ≠ ∞ := fun h => haB (h ▸ hiB)
    obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.mp haInf
    let W' := e ⁻¹' W
    let A' := e ⁻¹' (Wᶜ ∩ A)
    let B' := e ⁻¹' (Wᶜ ∩ B)
    have hBW : IsClosed (Wᶜ ∩ B) := hW.isClosed_compl.inter hB
    have hW' : IsOpen W' := hW.preimage he.continuous
    have hEW : e '' W' = W := image_preimage_eq_of_subset (fun x hx =>
      OnePoint.ne_infty_iff_exists.mp (fun hh => hi (hh ▸ hx)))
    have hsW' : IsSimplyConnected W' :=
      he.isEmbedding.isSimplyConnected_image.mp (hEW.symm ▸ hs)
    have hcover' : W'ᶜ = A' ∪ B' := by
      ext x
      change e x ∈ Wᶜ ↔ (e x ∈ Wᶜ ∧ e x ∈ A) ∨ (e x ∈ Wᶜ ∧ e x ∈ B)
      exact ⟨fun hx => (hcover hx).imp (And.intro hx) (And.intro hx),
        fun hx => hx.elim And.left And.left⟩
    have hnA : ∞ ∉ Wᶜ ∩ A := fun h => disjoint_left.mp hAB h.2 hiB
    have hAc : IsCompact A' :=
      (OnePoint.isClosed_iff_of_notMem hnA).mp (hW.isClosed_compl.inter hA) |>.2
    have hWc : IsCompact (e ⁻¹' closure W) :=
      (OnePoint.isClosed_iff_of_notMem hInf).mp isClosed_closure |>.2
    have hbound : Bornology.IsBounded B'ᶜ := by
      apply (hWc.union hAc).isBounded.subset
      intro x hx
      by_cases hw : e x ∈ W
      · exact Or.inl (subset_closure hw)
      · have hxc : e x ∈ Wᶜ := hw
        exact Or.inr ⟨hxc, (hcover hxc).resolve_right (fun hxB => hx ⟨hxc, hxB⟩)⟩
    exact noSeparatedPlaneComplement hW' hsW'
      ((hW.isClosed_compl.inter hA).preimage he.continuous) (hBW.preimage he.continuous)
      (disjoint_left.mpr fun _ hx hy => disjoint_left.mp hAB hx.2 hy.2)
      hcover' ⟨z, haW, haA⟩ hbound
  rcases hcover hi with hiA | hiB
  · exact Or.inl (aux B A hB hA (by simpa [union_comm] using hcover) hAB.symm hiA)
  · exact Or.inr (aux A B hA hB hcover hAB hiB)

open Polynomial

private noncomputable def invSphere : Sphere → Sphere
  | ∞ => OnePoint.some 0
  | OnePoint.some z => if z = 0 then ∞ else OnePoint.some z⁻¹

private theorem invSphere_involutive : Involutive invSphere := by
  intro z
  induction z using OnePoint.rec with
  | infty => simp [invSphere]
  | coe z =>
    by_cases hz : z = 0 <;> simp [invSphere, hz]

private theorem continuous_invSphere : Continuous invSphere := by
  refine OnePoint.continuous_iff _ |>.mpr ⟨?_, ?_⟩
  · have ht : Tendsto (Inv.inv : ℂ → ℂ) (coclosedCompact ℂ) (𝓝 0) := by
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
      exact Filter.tendsto_inv₀_cobounded
    apply (OnePoint.continuous_coe.tendsto (0 : ℂ)).comp ht |>.congr'
    have hne : ∀ᶠ z : ℂ in coclosedCompact ℂ, z ≠ 0 := by
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
      have he : {z : ℂ | z ≠ 0} = ({0} : Set ℂ)ᶜ := by ext z; simp
      change {z : ℂ | z ≠ 0} ∈ Bornology.cobounded ℂ
      rw [he]
      exact Bornology.isBounded_compl_iff.mp (by simpa only [compl_compl] using
        (Bornology.isBounded_singleton (x := (0 : ℂ))))
    filter_upwards [hne] with z hz
    simp [invSphere, hz]
  · rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z = 0
    · subst z
      change Tendsto (invSphere ∘ OnePoint.some) (𝓝 (0 : ℂ)) (𝓝 (invSphere (OnePoint.some 0)))
      rw [← nhdsNE_sup_pure (0 : ℂ), tendsto_sup]
      refine ⟨?_, tendsto_pure_nhds _ _⟩
      have ht : Tendsto (Inv.inv : ℂ → ℂ) (𝓝[≠] 0) (coclosedCompact ℂ) := by
        rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
        exact Filter.tendsto_inv₀_nhdsNE_zero
      rw [show invSphere (OnePoint.some (0 : ℂ)) = ∞ by simp [invSphere]]
      apply (OnePoint.tendsto_coe_infty.comp ht).congr'
      filter_upwards [self_mem_nhdsWithin] with x (hx : x ∉ ({0} : Set ℂ))
      simp [invSphere, show x ≠ 0 from hx]
    · have ht : Tendsto (OnePoint.some ∘ Inv.inv) (𝓝 z) (𝓝 (OnePoint.some z⁻¹)) :=
        (OnePoint.continuous_coe.tendsto _).comp (tendsto_inv₀ hz)
      change Tendsto (invSphere ∘ OnePoint.some) (𝓝 z) (𝓝 (invSphere (OnePoint.some z)))
      rw [show invSphere (OnePoint.some z) = OnePoint.some z⁻¹ by simp [invSphere, hz]]
      apply ht.congr'
      filter_upwards [eventually_ne_nhds hz] with x hx
      simp [invSphere, hx]

private noncomputable def invSphereHomeo : Sphere ≃ₜ Sphere where
  toEquiv := invSphere_involutive.toPerm invSphere
  continuous_toFun := continuous_invSphere
  continuous_invFun := continuous_invSphere

private noncomputable def projectiveValue (p q : ℂ) : Sphere :=
  if q = 0 then ∞ else OnePoint.some (p / q)

private theorem projectiveValue_swap {p q : ℂ} (h : q ≠ 0 ∨ p ≠ 0) :
    projectiveValue p q = invSphere (projectiveValue q p) := by
  rcases eq_or_ne q 0 with rfl | hq
  · have hp := h.resolve_left (not_not_intro rfl)
    simp [projectiveValue, invSphere, hp]
  · by_cases hp : p = 0
    · simp [projectiveValue, invSphere, hp, hq]
    · simp [projectiveValue, invSphere, hp, hq, div_ne_zero, inv_div]

private theorem projectiveValue_cancel {p q c : ℂ} (hc : c ≠ 0) :
    projectiveValue (p * c) (q * c) = projectiveValue p q := by
  by_cases hq : q = 0 <;> simp [projectiveValue, hq, hc, mul_div_mul_right]

private theorem chartRegular (p q : ℂ[X]) (x : ℂ) (hq : q.eval x ≠ 0)
    (hpq : ∀ c : ℂ, p ≠ C c * q) :
    ContinuousAt (fun z => projectiveValue (p.eval z) (q.eval z)) x ∧
      𝓝 (projectiveValue (p.eval x) (q.eval x)) ≤
        map (fun z => projectiveValue (p.eval z) (q.eval z)) (𝓝 x) := by
  let g : ℂ → ℂ := fun z => p.eval z / q.eval z
  have hpa := AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) p
  have hqa := AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) q
  have hg : AnalyticAt ℂ g x := (hpa x (mem_univ x)).div (hqa x (mem_univ x)) hq
  have hne : ∀ᶠ z in 𝓝 x, q.eval z ≠ 0 :=
    (hqa x (mem_univ x)).continuousAt.tendsto.eventually (eventually_ne_nhds hq)
  have hopen : 𝓝 (g x) ≤ map g (𝓝 x) := by
    refine hg.eventually_constant_or_nhds_le_map_nhds.resolve_left ?_
    intro h
    let P := p - C (g x) * q
    have hzero : P.eval =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [h, hne] with z hz hn
      have heq : p.eval z = g x * q.eval z := (div_eq_iff hn).mp hz
      simp [P, heq]
    have hglobal : EqOn P.eval (fun _ => 0) (univ : Set ℂ) :=
      (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) P).eqOn_of_preconnected_of_eventuallyEq
        analyticOnNhd_const isPreconnected_univ (mem_univ x) hzero
    apply hpq (g x)
    apply sub_eq_zero.mp
    apply Polynomial.funext
    intro z
    change P.eval z = (0 : ℂ[X]).eval z
    rw [eval_zero]
    exact hglobal (mem_univ z)
  have he : (fun z => projectiveValue (p.eval z) (q.eval z)) =ᶠ[𝓝 x]
      (OnePoint.some ∘ g) := by
    filter_upwards [hne] with z hz
    simp [projectiveValue, hz, g]
  have hx : projectiveValue (p.eval x) (q.eval x) = OnePoint.some (g x) := by
    simp [projectiveValue, hq, g]
  constructor
  · change Filter.map _ (𝓝 x) ≤ 𝓝 (projectiveValue (p.eval x) (q.eval x))
    rw [hx, Filter.map_congr he]
    exact (OnePoint.continuous_coe.tendsto _).comp hg.continuousAt
  · rw [hx, Filter.map_congr he, ← Filter.map_map, OnePoint.nhds_coe_eq]
    exact map_mono hopen

private theorem chartRegular' (p q : ℂ[X])
    (h : ∀ z, q.eval z ≠ 0 ∨ p.eval z ≠ 0)
    (hpq : ∀ c : ℂ, p ≠ C c * q) (hqp : ∀ c : ℂ, q ≠ C c * p) (x : ℂ) :
    ContinuousAt (fun z => projectiveValue (p.eval z) (q.eval z)) x ∧
      𝓝 (projectiveValue (p.eval x) (q.eval x)) ≤
        map (fun z => projectiveValue (p.eval z) (q.eval z)) (𝓝 x) := by
  rcases h x with hq | hp
  · exact chartRegular p q x hq hpq
  · obtain ⟨hc, ho⟩ := chartRegular q p x hp hqp
    simp_rw [fun z => projectiveValue_swap (h z)]
    constructor
    · exact (continuous_invSphere.continuousAt (x := _)).comp hc
    · change 𝓝 (invSphereHomeo _) ≤ map (invSphereHomeo ∘ _) _
      rw [← invSphereHomeo.isOpenEmbedding.map_nhds_eq, ← Filter.map_map]
      exact map_mono ho

private theorem eval_reflect_mul (p : ℂ[X]) {N : ℕ} (hN : p.natDegree ≤ N)
    {z : ℂ} (hz : z ≠ 0) :
    (p.reflect N).eval z * (z⁻¹) ^ N = p.eval z⁻¹ := by
  letI := invertibleOfNonzero (inv_ne_zero hz)
  simpa only [invOf_eq_inv, inv_inv, eval₂_id] using
    p.eval₂_reflect_mul_pow (RingHom.id ℂ) z⁻¹ N hN

private theorem eval_reflect_zero (p : ℂ[X]) (N : ℕ) :
    (p.reflect N).eval 0 = p.coeff N := by
  rw [← eval₂_id, eval₂_at_zero, RingHom.id_apply, coeff_reflect, revAt_zero]

private theorem noCommonSpherePolynomials (f : RatFunc ℂ) (z : ℂ) :
    f.denom.eval z ≠ 0 ∨ f.num.eval z ≠ 0 := by
  by_contra h
  push_neg at h
  have hc := f.isCoprime_num_denom.map (evalRingHom z)
  change IsCoprime (f.num.eval z) (f.denom.eval z) at hc
  simp [h.1, h.2, isCoprime_zero_left] at hc

private theorem sphereMap_const_or_open (f : RatFunc ℂ) :
    (∃ y, ∀ x, sphereMap f x = y) ∨ (Continuous (sphereMap f) ∧ IsOpenMap (sphereMap f)) := by
  classical
  let p := f.num
  let q := f.denom
  have hq0 : q ≠ 0 := f.denom_ne_zero
  have hql : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq0
  have hsFin (z : ℂ) : sphereMap f (OnePoint.some z) = projectiveValue (p.eval z) (q.eval z) := by
    simp [sphereMap, projectiveValue, p, q]
  by_cases hconst : ∃ c : ℂ, p = C c * q
  · obtain ⟨c, hc⟩ := hconst
    have hq (z : ℂ) : q.eval z ≠ 0 := by
      intro hz
      exact (noCommonSpherePolynomials f z).elim (fun h => h hz)
        (fun h => h (by change p.eval z = 0; simp [hc, hz]))
    left
    refine ⟨OnePoint.some c, fun x => ?_⟩
    induction x using OnePoint.rec with
    | infty =>
      by_cases h : c = 0
      · have hp0 : p = 0 := by simpa [h] using hc
        have hf0 : f = 0 := RatFunc.num_eq_zero_iff.mp hp0
        simp [sphereMap, hf0, h]
      · have hd : p.natDegree = q.natDegree := by rw [hc, natDegree_C_mul h]
        have hl : p.leadingCoeff = c * q.leadingCoeff := by
          rw [hc, leadingCoeff_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr h)]
        change (if q.natDegree < p.natDegree then ∞ else
          if p.natDegree = q.natDegree then OnePoint.some (p.leadingCoeff / q.leadingCoeff)
          else OnePoint.some 0) = OnePoint.some c
        simp [hd, hl, mul_div_cancel_right₀ _ hql]
    | coe z => simp [hsFin, projectiveValue, hc, hq z, mul_div_cancel_right₀ _ (hq z)]
  · have hpq (c : ℂ) : p ≠ C c * q := fun h => hconst ⟨c, h⟩
    have hqp (c : ℂ) : q ≠ C c * p := by
      intro h
      have hc : c ≠ 0 := fun hz => hq0 (by simpa [hz] using h)
      apply hpq c⁻¹
      rw [h, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul]
    let N := max p.natDegree q.natDegree
    let P := p.reflect N
    let Q := q.reflect N
    have hP (c : ℂ) : P ≠ C c * Q := by
      intro h
      apply hpq c
      simpa [P, Q, reflect_C_mul] using congrArg (reflect N) h
    have hQ (c : ℂ) : Q ≠ C c * P := by
      intro h
      apply hqp c
      simpa [P, Q, reflect_C_mul] using congrArg (reflect N) h
    have hn (z : ℂ) (hz : z ≠ 0) :
        P.eval z * (z⁻¹) ^ N = p.eval z⁻¹ ∧ Q.eval z * (z⁻¹) ^ N = q.eval z⁻¹ :=
      ⟨eval_reflect_mul p (le_max_left _ _) hz, eval_reflect_mul q (le_max_right _ _) hz⟩
    have hinf : sphereMap f ∞ = projectiveValue (P.eval 0) (Q.eval 0) ∧
        (Q.eval 0 ≠ 0 ∨ P.eval 0 ≠ 0) := by
      have hp0 : p ≠ 0 := by simpa using hpq 0
      rcases lt_trichotomy p.natDegree q.natDegree with h | he | h
      · have hnP : P.eval 0 = 0 := by
          simpa [P, N, eval_reflect_zero, max_eq_right h.le] using coeff_eq_zero_of_natDegree_lt h
        have hnQ : Q.eval 0 = q.leadingCoeff := by
          simp only [Q, N, eval_reflect_zero, max_eq_right h.le]
          rfl
        simp [sphereMap, projectiveValue, hnP, hnQ, hql, p, q, h.ne, h.not_gt]
      · have hnP : P.eval 0 = p.leadingCoeff := by
          simp only [P, N, eval_reflect_zero, max_eq_left he.ge]
          rfl
        have hnQ : Q.eval 0 = q.leadingCoeff := by
          simp only [Q, N, eval_reflect_zero, max_eq_right he.le]
          rfl
        simp [sphereMap, projectiveValue, hnP, hnQ, hql, p, q, he, he.ge.not_gt]
      · have hnP : P.eval 0 = p.leadingCoeff := by
          simp only [P, N, eval_reflect_zero, max_eq_left h.le]
          rfl
        have hnQ : Q.eval 0 = 0 := by
          simpa [Q, N, eval_reflect_zero, max_eq_left h.le] using coeff_eq_zero_of_natDegree_lt h
        simp [sphereMap, projectiveValue, hnP, hnQ, p, q, h,
          leadingCoeff_ne_zero.mpr hp0]
    have hPQ (z : ℂ) : Q.eval z ≠ 0 ∨ P.eval z ≠ 0 := by
      by_cases hz : z = 0
      · simpa [hz] using hinf.2
      · obtain ⟨hPz, hQz⟩ := hn z hz
        rcases noCommonSpherePolynomials f z⁻¹ with h | h
        · exact Or.inl fun hh => h (by simpa [hh] using hQz.symm)
        · exact Or.inr fun hh => h (by simpa [hh] using hPz.symm)
    let i : ℂ → Sphere := invSphereHomeo ∘ OnePoint.some
    have hi : IsOpenEmbedding i :=
      invSphereHomeo.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe
    have hcompFin : sphereMap f ∘ (OnePoint.some : ℂ → Sphere) =
        fun z => projectiveValue (p.eval z) (q.eval z) := funext hsFin
    have hcompInf : sphereMap f ∘ i = fun z => projectiveValue (P.eval z) (Q.eval z) := by
      funext z
      by_cases hz : z = 0
      · subst z
        change sphereMap f (invSphere (OnePoint.some (0 : ℂ))) = _
        rw [show invSphere (OnePoint.some (0 : ℂ)) = ∞ by simp [invSphere]]
        exact hinf.1
      · change sphereMap f (invSphere (OnePoint.some z)) = _
        obtain ⟨hPz, hQz⟩ := hn z hz
        rw [show invSphere (OnePoint.some z) = OnePoint.some z⁻¹ by simp [invSphere, hz],
          hsFin, ← hPz, ← hQz, projectiveValue_cancel (pow_ne_zero _ (inv_ne_zero hz))]
    have hloc {j : ℂ → Sphere} (hj : IsOpenEmbedding j) {x : ℂ}
        {F : ℂ → Sphere} (hF : sphereMap f ∘ j = F)
        (h : ContinuousAt F x ∧ 𝓝 (F x) ≤ map F (𝓝 x)) :
        ContinuousAt (sphereMap f) (j x) ∧
          𝓝 (sphereMap f (j x)) ≤ map (sphereMap f) (𝓝 (j x)) := by
      rw [← hF] at h
      exact ⟨hj.continuousAt_iff.mp h.1, by
        rw [← hj.map_nhds_eq, Filter.map_map]
        exact h.2⟩
    have hall (z : Sphere) : ContinuousAt (sphereMap f) z ∧
        𝓝 (sphereMap f z) ≤ map (sphereMap f) (𝓝 z) := by
      induction z using OnePoint.rec with
      | infty =>
        have hi0 : i 0 = ∞ := by
          change invSphere (OnePoint.some (0 : ℂ)) = ∞
          simp [invSphere]
        rw [← hi0]
        exact hloc hi hcompInf (chartRegular' P Q hPQ hP hQ 0)
      | coe z =>
        exact hloc OnePoint.isOpenEmbedding_coe hcompFin
          (chartRegular' p q (noCommonSpherePolynomials f) hpq hqp z)
    exact Or.inr ⟨continuous_iff_continuousAt.mpr (fun z => (hall z).1),
      isOpenMap_iff_nhds_le.mpr (fun z => (hall z).2)⟩

private theorem iterationSubsequence (n : ℕ → ℕ) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ((∀ j, n (k j) = 0) ∨ (∀ j, 0 < n (k j))) := by
  by_cases h : ∃ᶠ j in atTop, n j = 0
  · obtain ⟨k, hk, hz⟩ := extraction_of_frequently_atTop h
    exact ⟨k, hk, Or.inl hz⟩
  · have hp : ∀ᶠ j in atTop, 0 < n j := by
      simpa only [not_frequently, Nat.pos_iff_ne_zero] using h
    obtain ⟨k, hk, hp⟩ := extraction_of_eventually_atTop hp
    exact ⟨k, hk, Or.inr hp⟩

private theorem locallyUniform_constant {F : ℕ → Sphere → Sphere} {g : Sphere → Sphere}
    {V : Set Sphere} (h : ∀ j, EqOn (F j) g V) :
    letI : UniformSpace Sphere := uniformSpaceOfCompactR1
    TendstoLocallyUniformlyOn F g atTop V := by
  letI : UniformSpace Sphere := uniformSpaceOfCompactR1
  apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
  intro u hu
  exact Eventually.of_forall fun j x hx => (h j hx).symm ▸ refl_mem_uniformity hu

private theorem fatou_image {F : Sphere → Sphere} (hFo : IsOpenMap F) {x : Sphere}
    (hx : x ∈ fatouSet F) : F x ∈ fatouSet F := by
  letI : UniformSpace Sphere := uniformSpaceOfCompactR1
  obtain ⟨V, ho, hxV, hn⟩ := hx
  refine ⟨F '' V, hFo V ho, mem_image_of_mem F hxV, fun n => ?_⟩
  obtain ⟨k, hk, g, hg⟩ := hn (fun j => (n j).succ)
  let G : Sphere → Sphere := fun y => limUnder atTop (fun j => F^[n (k j)] y)
  have hlim (a : Sphere) (ha : a ∈ V) : G (F a) = g a := by
    have ht : Tendsto (fun j => F^[n (k j)] (F a)) atTop (𝓝 (g a)) := by
      simpa only [Function.iterate_succ_apply] using hg.tendsto_at ha
    exact (tendsto_nhds_unique ht (tendsto_nhds_limUnder ⟨g a, ht⟩)).symm
  refine ⟨k, hk, G, ?_⟩
  rintro u hu _ ⟨a, ha, rfl⟩
  obtain ⟨t, ht, htu⟩ := hg u hu a ha
  refine ⟨F '' (t ∩ V), ?_, ?_⟩
  · rw [(hFo V ho).nhdsWithin_eq (mem_image_of_mem F ha)]
    apply hFo.nhds_le a
    change F ⁻¹' (F '' (t ∩ V)) ∈ 𝓝 a
    apply mem_of_superset _ (subset_preimage_image F (t ∩ V))
    rw [← ho.nhdsWithin_eq ha]
    exact inter_mem ht self_mem_nhdsWithin
  · filter_upwards [htu] with j hj
    rintro _ ⟨b, hb, rfl⟩
    rw [hlim b hb.2, ← Function.iterate_succ_apply]
    exact hj b hb.1

private theorem fatou_preimage {F : Sphere → Sphere} (hF : Continuous F) {x : Sphere}
    (hx : F x ∈ fatouSet F) : x ∈ fatouSet F := by
  letI : UniformSpace Sphere := uniformSpaceOfCompactR1
  obtain ⟨V, ho, hxV, hn⟩ := hx
  refine ⟨F ⁻¹' V, ho.preimage hF, hxV, fun n => ?_⟩
  obtain ⟨l, hl, hz | hp⟩ := iterationSubsequence n
  · exact ⟨l, hl, id, locallyUniform_constant (by
      intro j y _
      simp [hz j])⟩
  · obtain ⟨k, hk, g, hg⟩ := hn (fun j => n (l j) - 1)
    refine ⟨l ∘ k, hl.comp hk, g ∘ F, ?_⟩
    have hc := hg.comp F (mapsTo_preimage F V) hF.continuousOn
    apply hc.congr
    intro j y _
    change F^[n (l (k j)) - 1] (F y) = F^[n (l (k j))] y
    have he := Function.iterate_succ_apply F (n (l (k j)) - 1) y
    change F^[(n (l (k j)) - 1) + 1] y = _ at he
    rw [Nat.sub_add_cancel (hp (k j))] at he
    exact he.symm

private theorem fatou_constant {F : Sphere → Sphere} {c : Sphere}
    (hc : ∀ x, F x = c) (x : Sphere) : x ∈ fatouSet F := by
  refine ⟨univ, isOpen_univ, mem_univ x, fun n => ?_⟩
  obtain ⟨k, hk, hz | hp⟩ := iterationSubsequence n
  · exact ⟨k, hk, id, locallyUniform_constant (by
      intro j y _
      simp [hz j])⟩
  · refine ⟨k, hk, fun _ => c, locallyUniform_constant ?_⟩
    intro j y _
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (hp j).ne'
    simp [hm, Function.iterate_succ_apply', hc]

private theorem existsClopenAvoiding {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (z : X) (K : Set X) (hK : IsClosed K)
    (hd : K ∩ connectedComponent z = ∅) :
    ∃ T : Set X, IsClopen T ∧ connectedComponent z ⊆ T ∧ K ∩ T = ∅ := by
  let I := { T : Set X // IsClopen T ∧ z ∈ T }
  rw [connectedComponent_eq_iInter_isClopen] at hd
  obtain ⟨s, hs⟩ := hK.isCompact.elim_finite_subfamily_closed (fun T : I => T.val)
    (fun T => T.2.1.1) hd
  refine ⟨⋂ T ∈ s, T.val, isClopen_biInter_finset (fun T _ => T.2.1), ?_, hs⟩
  exact subset_iInter₂ fun T _ => T.2.1.connectedComponent_subset T.2.2

theorem OMA.solution : type_of% @OMA.S_mo_105046.main := by
  classical
  intro f U hU _ _ hfat hsim hInf z hz hmeet
  let F := sphereMap f
  obtain ⟨x, hxC, hxJ⟩ := hmeet
  rcases sphereMap_const_or_open f with ⟨c, hc⟩ | ⟨hF, hFo⟩
  · exact (hxJ (fatou_constant hc x)).elim
  by_contra hn
  let W := F '' U
  have hWo : IsOpen W := hFo _ hU
  have hWc := connected_sphere_complement W hWo hsim hInf
  let X := (Uᶜ : Set Sphere)
  letI : CompactSpace X := isCompact_iff_compactSpace.mp hU.isClosed_compl.isCompact
  let v : X → Sphere := Subtype.val
  let z' : X := ⟨z, hz⟩
  have hcomp : connectedComponentIn Uᶜ z = v '' connectedComponent z' :=
    connectedComponentIn_eq_image hz
  let K := (F ∘ v) ⁻¹' {∞}
  have hK : IsClosed K := isClosed_singleton.preimage (hF.comp continuous_subtype_val)
  have hd : K ∩ connectedComponent z' = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    exact hn ⟨v p, hcomp.symm ▸ mem_image_of_mem v hp.2, hp.1⟩
  obtain ⟨T, hT, hTC, hTK⟩ := existsClopenAvoiding z' K hK hd
  let D := v '' T
  have hD : IsCompact D := hT.1.isCompact.image continuous_subtype_val
  have hUD : IsOpen (U ∪ D) := by
    have heq : U ∪ D = (v '' Tᶜ)ᶜ := by
      ext p
      constructor
      · rintro (hp | ⟨y, hy, rfl⟩) ⟨w, hw, hwEq⟩
        · apply w.property
          change v w ∈ U
          rw [hwEq]
          exact hp
        · exact hw ((Subtype.val_injective hwEq).symm ▸ hy)
      · intro hp
        by_cases hpU : p ∈ U
        · exact Or.inl hpU
        · exact Or.inr ⟨⟨p, hpU⟩, by
            by_contra ht
            exact hp ⟨⟨p, hpU⟩, ht, rfl⟩, rfl⟩
    rw [heq]
    exact (hU.isClosed_compl.isClosedMap_subtype_val _ hT.2.isClosed_compl).isOpen_compl
  have hDF : IsClosed (F '' D) := (hD.image hF).isClosed
  have hcover : Wᶜ ⊆ (F '' D) ∪ (F '' (U ∪ D))ᶜ := by
    rw [image_union]
    intro y hy
    by_cases hd : y ∈ F '' D
    · exact Or.inl hd
    · exact Or.inr fun h => h.elim hy hd
  have hdis : Disjoint (F '' D) (F '' (U ∪ D))ᶜ :=
    disjoint_left.mpr fun _ hy hn => hn (image_mono subset_union_right hy)
  have hWside :=
    (isPreconnected_iff_subset_of_fully_disjoint_closed hWo.isClosed_compl).mp
      hWc.isPreconnected _ _ hDF (hFo _ hUD).isClosed_compl hcover hdis
  have hInfD : ∞ ∉ F '' D := by
    rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
    exact (eq_empty_iff_forall_notMem.mp hTK y) ⟨he, hy⟩
  have hWext := hWside.resolve_left (fun h => hInfD (h (fun hw => hInf (subset_closure hw))))
  have hxD : x ∈ D := by
    rw [hcomp] at hxC
    exact image_mono hTC hxC
  have hxW : F x ∈ W := by
    by_contra hh
    exact hWext hh ⟨x, Or.inr hxD, rfl⟩
  obtain ⟨y, hy, hyx⟩ := hxW
  have hyF : F y ∈ fatouSet F := fatou_image hFo (hfat hy)
  rw [hyx] at hyF
  exact hxJ (fatou_preimage hF hyF)
