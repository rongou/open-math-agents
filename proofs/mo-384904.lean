import OMAStatements.S_mo_384904

open Set
open scoped InnerProductSpace

namespace RWidth
abbrev E := EuclideanSpace ℝ (Fin 2)

noncomputable def wid (P : ConvexBody E) (u : E) : ℝ :=
  OMA.S_mo_384904.directionalWidth P.carrier u

noncomputable def leastWidth (P : ConvexBody E) : ℝ :=
  OMA.S_mo_384904.leastWidth P.carrier

lemma least_def (P : ConvexBody E) : leastWidth P = sInf (wid P '' {u : E | ‖u‖ = 1}) := by
  change sInf (wid P '' Metric.sphere (0 : E) 1) = _
  simp only [Metric.sphere, dist_zero_right]

lemma least_empty : OMA.S_mo_384904.leastWidth (∅ : Set E) = 0 := by
  unfold OMA.S_mo_384904.leastWidth
  by_cases h : (Metric.sphere (0 : E) 1).Nonempty
  · obtain ⟨u, hu⟩ := h
    have he : OMA.S_mo_384904.directionalWidth (∅ : Set E) '' Metric.sphere (0 : E) 1 = {0} := by
      ext r
      constructor
      · rintro ⟨x, hx, rfl⟩
        simp [OMA.S_mo_384904.directionalWidth]
      · intro hr
        rw [mem_singleton_iff.mp hr]
        exact ⟨u, hu, by simp [OMA.S_mo_384904.directionalWidth]⟩
    rw [he, csInf_singleton]
  · rw [not_nonempty_iff_eq_empty.mp h, image_empty, Real.sInf_empty]

lemma extrema (P : ConvexBody E) (u : E) :
    ∃ x ∈ P.carrier, ∃ y ∈ P.carrier,
      (∀ z ∈ P.carrier, ⟪u,x⟫_ℝ ≤ ⟪u,z⟫_ℝ ∧ ⟪u,z⟫_ℝ ≤ ⟪u,y⟫_ℝ) ∧
      wid P u = ⟪u,y⟫_ℝ - ⟪u,x⟫_ℝ := by
  have hc : Continuous (fun z : E => ⟪u,z⟫_ℝ) := continuous_const.inner continuous_id
  obtain ⟨x,hx,hm⟩ := P.isCompact.exists_isMinOn P.nonempty hc.continuousOn
  obtain ⟨y,hy,hM⟩ := P.isCompact.exists_isMaxOn P.nonempty hc.continuousOn
  have him : IsLeast ((fun z => ⟪u,z⟫_ℝ) '' P.carrier) ⟪u,x⟫_ℝ :=
    ⟨mem_image_of_mem _ hx, by rintro _ ⟨z,hz,rfl⟩; exact hm hz⟩
  have hiM : IsGreatest ((fun z => ⟪u,z⟫_ℝ) '' P.carrier) ⟪u,y⟫_ℝ :=
    ⟨mem_image_of_mem _ hy, by rintro _ ⟨z,hz,rfl⟩; exact hM hz⟩
  exact ⟨x,hx,y,hy,fun z hz => ⟨hm hz,hM hz⟩, by
    rw [wid, OMA.S_mo_384904.directionalWidth, hiM.csSup_eq, him.csInf_eq]⟩

lemma wid_neg (P : ConvexBody E) (u : E) : wid P (-u) = wid P u := by
  obtain ⟨x,hx,y,hy,h,he⟩ := extrema P u
  obtain ⟨a,ha,b,hb,h',he'⟩ := extrema P (-u)
  have h1 := h a ha
  have h2 := h b hb
  have h3 := h' x hx
  have h4 := h' y hy
  simp only [inner_neg_left] at h3 h4 he'
  linarith only [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,he,he']

lemma least_le (P : ConvexBody E) {u : E} (hu : ‖u‖ = 1) : leastWidth P ≤ wid P u := by
  rw [least_def]
  apply csInf_le _ (mem_image_of_mem (wid P) hu)
  refine ⟨0, ?_⟩
  rintro _ ⟨w,_,rfl⟩
  obtain ⟨x,hx,y,hy,hxy,he⟩ := extrema P w
  rw [he]; exact sub_nonneg.mpr (hxy y hy).1

lemma normalize (w : E) (hw : w ≠ 0) : ‖‖w‖⁻¹ • w‖ = 1 := by
  have hp := norm_pos_iff.mpr hw
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']

lemma interior_ne (P : ConvexBody E) (hp : (1/2 : ℝ) ≤ leastWidth P) : (interior P.carrier).Nonempty := by
  have hcv : Convex ℝ P.carrier := P.convex
  rw [hcv.interior_nonempty_iff_affineSpan_eq_top]
  by_contra hn
  let A := affineSpan ℝ P.carrier
  obtain ⟨p,hp'⟩ := P.nonempty
  have hpa : p ∈ A := subset_affineSpan ℝ P.carrier hp'
  have hdir : A.direction ≠ ⊤ := by
    intro he
    apply hn
    apply top_unique
    intro x _
    have hxd : x -ᵥ p ∈ A.direction := by rw [he]; trivial
    simpa using AffineSubspace.vadd_mem_of_mem_direction hxd hpa
  obtain ⟨w,hw,hwn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (mt Submodule.orthogonal_eq_bot_iff.mp hdir)
  let u := ‖w‖⁻¹ • w
  have hu : ‖u‖ = 1 := normalize w hwn
  obtain ⟨x,hx,y,hy,_,he⟩ := extrema P u
  have hd : y - x ∈ A.direction :=
    AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ P.carrier hy) (subset_affineSpan ℝ P.carrier hx)
  have ho : ⟪u, y - x⟫_ℝ = 0 := by
    rw [show u = ‖w‖⁻¹ • w by rfl, real_inner_smul_left, Submodule.inner_left_of_mem_orthogonal hd hw, mul_zero]
  rw [inner_sub_right, ← he] at ho
  linarith [least_le P hu]

lemma separate (P Q : ConvexBody E) (hp : (1/2 : ℝ) ≤ leastWidth P) (hq : (1/2 : ℝ) ≤ leastWidth Q)
    (hd : Disjoint (interior P.carrier) (interior Q.carrier)) :
    ∃ (u : E) (d : ℝ), ‖u‖ = 1 ∧ (∀ z ∈ P.carrier, ⟪u,z⟫_ℝ ≤ d) ∧
      (∀ z ∈ Q.carrier, d ≤ ⟪u,z⟫_ℝ) := by
  obtain ⟨f,d,hp',hq'⟩ := geometric_hahn_banach_open_open P.convex.interior isOpen_interior
    Q.convex.interior isOpen_interior hd
  have hP := interior_ne P hp
  have hQ := interior_ne Q hq
  have hf : f ≠ 0 := by
    rintro rfl
    obtain ⟨p,hhp⟩ := hP
    obtain ⟨q,hhq⟩ := hQ
    have hh1 := hp' p hhp
    have hh2 := hq' q hhq
    simp at hh1 hh2
    linarith
  have hlo (x : E) (hx : x ∈ P.carrier) : f x ≤ d := by
    apply closure_minimal (s := interior P.carrier) (t := {z | f z ≤ d})
      (fun z hz => (hp' z hz).le) (isClosed_Iic.preimage f.continuous)
    change x ∈ closure (interior (P : Set E))
    rw [P.convex.closure_interior_eq_closure_of_nonempty_interior hP]
    exact subset_closure hx
  have hhi (x : E) (hx : x ∈ Q.carrier) : d ≤ f x := by
    apply closure_minimal (s := interior Q.carrier) (t := {z | d ≤ f z})
      (fun z hz => (hq' z hz).le) (isClosed_Ici.preimage f.continuous)
    change x ∈ closure (interior (Q : Set E))
    rw [Q.convex.closure_interior_eq_closure_of_nonempty_interior hQ]
    exact subset_closure hx
  let w := (InnerProductSpace.toDual ℝ E).symm f
  have hw : w ≠ 0 := by
    intro hz
    apply hf
    simpa [w] using congrArg (InnerProductSpace.toDual ℝ E) hz
  refine ⟨‖w‖⁻¹ • w, ‖w‖⁻¹ * d, normalize w hw, ?_, ?_⟩
  · intro x hx
    rw [real_inner_smul_left, show ⟪w,x⟫_ℝ = f x from InnerProductSpace.toDual_symm_apply]
    gcongr; exact hlo x hx
  · intro x hx
    rw [real_inner_smul_left, show ⟪w,x⟫_ℝ = f x from InnerProductSpace.toDual_symm_apply]
    gcongr; exact hhi x hx

noncomputable def v : Fin 3 → E := ![0, WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1/2, Real.sqrt 3 / 2]]

lemma dot (x y : E) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

lemma side (i j : Fin 3) (h : i ≠ j) : ‖v j - v i‖ = 1 := by
  have hh : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have he : ‖v j - v i‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, dot]
    fin_cases i <;> fin_cases j <;> try contradiction
    all_goals simp [v, PiLp.sub_apply] <;> nlinarith only [hh]
  nlinarith [norm_nonneg (v j - v i)]

lemma edges {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ⟪v b - v a, v c - v a⟫_ℝ = 1/2 := by
  have hh := norm_sub_sq_real (v b - v a) (v c - v a)
  rw [show (v b - v a) - (v c - v a) = v b - v c by abel, side c b hbc.symm,
    side a b hab, side a c hac] at hh
  linarith

lemma edgeSelf {a b : Fin 3} (h : a ≠ b) : ⟪v b - v a, v b - v a⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, side a b h]; norm_num

structure Cone (u : E) (a b c : Fin 3) : Prop where
  hab : a ≠ b
  hac : a ≠ c
  hbc : b ≠ c
  unit : ‖u‖ = 1
  rep : ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ u = s • (v b - v a) + t • (v c - v a)

lemma Cone.swap {u a b c} (h : Cone u a b c) : Cone u a c b := by
  obtain ⟨s,t,hs,ht,he⟩ := h.rep
  exact ⟨h.hac,h.hab,h.hbc.symm,h.unit,t,s,ht,hs,he.trans (add_comm _ _)⟩

lemma sum_ge {a b c : Fin 3} {s t : ℝ} (hab : a ≠ b) (hac : a ≠ c)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : ‖s • (v b - v a) + t • (v c - v a)‖ = 1) : 1 ≤ s + t := by
  have h := norm_add_le (s • (v b - v a)) (t • (v c - v a))
  simpa [hu, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs, abs_of_nonneg ht, side a b hab, side a c hac] using h

lemma Cone.edge {u a b c} (h : Cone u a b c) :
    1/2 ≤ ⟪u, v b - v a⟫_ℝ ∧ (⟪u, v b - v a⟫_ℝ ≤ 1/2 → u = v c - v a) := by
  obtain ⟨s,t,hs,ht,he⟩ := h.rep
  have hst := sum_ge h.hab h.hac hs ht (he ▸ h.unit)
  have hd : ⟪u, v b - v a⟫_ℝ = s + t / 2 := by
    rw [he, inner_add_left, real_inner_smul_left, real_inner_smul_left, edgeSelf h.hab, edges h.hac h.hab h.hbc.symm]
    ring
  constructor
  · linarith
  · intro hle
    have hs0 : s = 0 := by linarith
    have ht1 : t = 1 := by linarith
    simpa [hs0, ht1] using he

lemma cover (u : E) (hu : ‖u‖ = 1) : (∃ a b c, Cone u a b c) ∨ (∃ a b c, Cone (-u) a b c) := by
  have hq : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  let t := 2 * u 1 / Real.sqrt 3
  let s := u 0 - t / 2
  have hr : u = s • (v 1 - v 0) + t • (v 2 - v 0) := by
    ext i
    fin_cases i <;> simp [v, PiLp.smul_apply, PiLp.add_apply, s, t] <;> field_simp <;> ring
  have hn : ‖-u‖ = 1 := by simpa using hu
  have hA (p q : ℝ) (z : E) (hz : ‖z‖ = 1) (hp : 0 ≤ p) (hq : 0 ≤ q)
      (h : z = p • (v 1 - v 0) + q • (v 2 - v 0)) : ∃ a b c, Cone z a b c :=
    ⟨0, 1, 2, by decide, by decide, by decide, hz, p, q, hp, hq, h⟩
  have hB (p q : ℝ) (z : E) (hz : ‖z‖ = 1) (hp : p + q ≤ 0) (hq : 0 ≤ q)
      (h : z = p • (v 1 - v 0) + q • (v 2 - v 0)) : ∃ a b c, Cone z a b c := by
    refine ⟨1, 0, 2, by decide, by decide, by decide, hz, -(p+q), q, by linarith, hq, ?_⟩
    rw [h]; module
  have hC (p q : ℝ) (z : E) (hz : ‖z‖ = 1) (hp : 0 ≤ p) (hq : p + q ≤ 0)
      (h : z = p • (v 1 - v 0) + q • (v 2 - v 0)) : ∃ a b c, Cone z a b c := by
    refine ⟨2, 1, 0, by decide, by decide, by decide, hz, p, -(p+q), hp, by linarith, ?_⟩
    rw [h]; module
  have hnr : -u = (-s) • (v 1 - v 0) + (-t) • (v 2 - v 0) := by
    nth_rw 1 [hr]; module
  by_cases hs : 0 ≤ s <;> by_cases ht : 0 ≤ t <;> by_cases hst : s + t ≤ 0
  all_goals first
    | exact Or.inl (hA s t u hu (by linarith) (by linarith) hr)
    | exact Or.inr (hA (-s) (-t) (-u) hn (by linarith) (by linarith) hnr)
    | exact Or.inl (hB s t u hu (by linarith) (by linarith) hr)
    | exact Or.inr (hB (-s) (-t) (-u) hn (by linarith) (by linarith) hnr)
    | exact Or.inl (hC s t u hu (by linarith) (by linarith) hr)
    | exact Or.inr (hC (-s) (-t) (-u) hn (by linarith) (by linarith) hnr)

lemma three {a b c k : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : k = a ∨ k = b ∨ k = c := by omega

noncomputable def body : ConvexBody E where
  carrier := ⋂ i : Fin 3, Metric.closedBall (v i) 1
  convex' := convex_iInter fun _ => convex_closedBall _ _
  isCompact' := isCompact_closedBall _ _ |>.of_isClosed_subset
    (isClosed_iInter fun _ => Metric.isClosed_closedBall) (iInter_subset _ (0 : Fin 3))
  nonempty' := by
    refine ⟨v 0, mem_iInter.2 fun i => ?_⟩
    by_cases h : i = 0
    · simp [h]
    · rw [Metric.mem_closedBall, dist_eq_norm, side i 0 h]

lemma mem_body (x : E) : x ∈ body.carrier ↔ ∀ i, ‖x - v i‖ ≤ 1 := by
  change x ∈ (⋂ i : Fin 3, Metric.closedBall (v i) 1) ↔ _
  simp [Metric.mem_closedBall, dist_eq_norm]

lemma v_mem (a : Fin 3) : v a ∈ body.carrier := by
  apply (mem_body _).2
  intro i
  by_cases h : i = a
  · simp [h]
  · rw [side i a h]

lemma Cone.far {u a b c} (h : Cone u a b c) : v a + u ∈ body.carrier := by
  apply (mem_body _).2
  intro i
  rcases three (k := i) h.hab h.hac h.hbc with rfl | rfl | rfl
  · simpa using h.unit.le
  all_goals
    rw [show v a + u - v i = u - (v i - v a) by abel]
    have hh := norm_sub_sq_real u (v i - v a)
    rw [h.unit, side a i (by first | exact h.hab | exact h.hac)] at hh
    have hh' : (1 : ℝ)/2 ≤ ⟪u, v i - v a⟫_ℝ := by first | exact h.edge.1 | exact h.swap.edge.1
    nlinarith [norm_nonneg (u - (v i - v a))]

lemma Cone.bounds {u a b c} (h : Cone u a b c) {x : E} (hx : x ∈ body.carrier) :
    let d := ⟪u, x - v a⟫_ℝ
    (0 ≤ d ∧ d ≤ 1) ∧ (d = 0 → x = v a) ∧ (d = 1 → x = v a + u) := by
  dsimp
  have hb := (mem_body _).1 hx b
  have hc := (mem_body _).1 hx c
  have ha := (mem_body _).1 hx a
  have hpos (i : Fin 3) (hi : a ≠ i) (hxi : ‖x - v i‖ ≤ 1) :
      ‖x - v a‖ ^ 2 / 2 ≤ ⟪v i - v a, x - v a⟫_ℝ := by
    have hh := norm_sub_sq_real (x - v a) (v i - v a)
    rw [show x - v a - (v i - v a) = x - v i by abel, side a i hi,
        real_inner_comm (v i - v a) (x - v a)] at hh
    nlinarith [norm_nonneg (x - v i)]
  obtain ⟨s,t,hs,ht,he⟩ := h.rep
  have hst := sum_ge h.hab h.hac hs ht (he ▸ h.unit)
  have hlo : ‖x - v a‖ ^ 2 / 2 ≤ ⟪u, x - v a⟫_ℝ := by
    rw [he, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    nlinarith only [mul_le_mul_of_nonneg_left (hpos b h.hab hb) hs,
      mul_le_mul_of_nonneg_left (hpos c h.hac hc) ht,
      mul_le_mul_of_nonneg_right hst (sq_nonneg ‖x - v a‖)]
  have hhi : ⟪u, x - v a⟫_ℝ ≤ 1 := by
    simpa [h.unit] using (real_inner_le_norm u (x - v a)).trans (by simpa [h.unit] using ha)
  refine ⟨⟨by nlinarith [sq_nonneg ‖x - v a‖], hhi⟩, ?_, ?_⟩
  · intro hz
    have hh : ‖x - v a‖ = 0 := by nlinarith [norm_nonneg (x - v a)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hh)
  · intro hz
    have hh := norm_sub_sq_real (x - v a) u
    rw [real_inner_comm u (x - v a), hz, h.unit] at hh
    have hh' : ‖x - v a - u‖ = 0 := by
      nlinarith [norm_nonneg (x - v a - u), norm_nonneg (x - v a)]
    have hh'' := norm_eq_zero.mp hh'
    rw [show x - v a - u = x - (v a + u) by abel] at hh''
    exact sub_eq_zero.mp hh''

lemma body_width : leastWidth body = 1 := by
  have hc {u a b c} (h : Cone u a b c) : wid body u = 1 := by
    obtain ⟨x,hx,y,hy,hxy,he⟩ := extrema body u
    have h1 := (h.bounds hx).1.1
    have h2 := (h.bounds hy).1.2
    have h3 := (hxy _ (v_mem a)).1
    have h4 := (hxy _ h.far).2
    simp only [inner_sub_right] at h1 h2
    simp only [inner_add_right, real_inner_self_eq_norm_sq, h.unit, one_pow] at h4
    linarith only [h1,h2,h3,h4,he]
  have hw (u : E) (hu : ‖u‖ = 1) : wid body u = 1 := by
    rcases cover u hu with ⟨a,b,c,h⟩ | ⟨a,b,c,h⟩
    · exact hc h
    · rw [← wid_neg]; exact hc h
  rw [least_def]
  have hset : wid body '' {u : E | ‖u‖ = 1} = {1} := by
    ext r
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact mem_singleton_iff.mpr (hw u hu)
    · intro hr
      rw [mem_singleton_iff.mp hr]
      exact ⟨v 1 - v 0,side 0 1 (by decide),hw _ (side 0 1 (by decide))⟩
  rw [hset, csInf_singleton]

structure Split (P Q : ConvexBody E) (u : E) (a b c : Fin 3) : Prop where
  cone : Cone u a b c
  near : v a ∈ P.carrier
  far : v a + u ∈ Q.carrier
  low : ∀ x ∈ P.carrier, ⟪u, x - v a⟫_ℝ ≤ 1/2
  high : ∀ x ∈ Q.carrier, 1/2 ≤ ⟪u, x - v a⟫_ℝ

lemma Split.swap {P Q u a b c} (h : Split P Q u a b c) : Split P Q u a c b :=
  ⟨h.cone.swap,h.near,h.far,h.low,h.high⟩

lemma make_split {P Q : ConvexBody E} (hP : P.carrier ⊆ body.carrier) (hQ : Q.carrier ⊆ body.carrier)
    (hp : (1/2 : ℝ) ≤ leastWidth P) (hq : (1/2 : ℝ) ≤ leastWidth Q)
    {u : E} {a b c : Fin 3} (hu : Cone u a b c) {d : ℝ}
    (hlo : ∀ z ∈ P.carrier, ⟪u,z⟫_ℝ ≤ d) (hhi : ∀ z ∈ Q.carrier, d ≤ ⟪u,z⟫_ℝ) :
    Split P Q u a b c := by
  obtain ⟨x,hx,y,hy,_,he⟩ := extrema P u
  obtain ⟨z,hz,w,hw,_,hf⟩ := extrema Q u
  have hx0 := (hu.bounds (hP hx)).1.1
  have hw1 := (hu.bounds (hQ hw)).1.2
  rw [inner_sub_right] at hx0 hw1
  have hy' := hlo y hy
  have hz' := hhi z hz
  have hp' := hp.trans (least_le P hu.unit)
  have hq' := hq.trans (least_le Q hu.unit)
  rw [he] at hp'
  rw [hf] at hq'
  have hd : d = ⟪u,v a⟫_ℝ + 1/2 := by linarith only [hx0,hw1,hy',hz',hp',hq']
  have hex : ⟪u,x-v a⟫_ℝ = 0 := by rw [inner_sub_right]; linarith only [hx0,hy',hp',hd]
  have hew : ⟪u,w-v a⟫_ℝ = 1 := by rw [inner_sub_right]; linarith only [hw1,hz',hq',hd]
  refine ⟨hu, ((hu.bounds (hP hx)).2.1 hex) ▸ hx, ((hu.bounds (hQ hw)).2.2 hew) ▸ hw, ?_, ?_⟩
  · intro p hp'
    have hh := hlo p hp'
    rw [inner_sub_right]; linarith only [hh,hd]
  · intro q hq'
    have hh := hhi q hq'
    rw [inner_sub_right]; linarith only [hh,hd]

lemma split_pair {P Q : ConvexBody E} (hP : P.carrier ⊆ body.carrier) (hQ : Q.carrier ⊆ body.carrier)
    (hp : (1/2 : ℝ) ≤ leastWidth P) (hq : (1/2 : ℝ) ≤ leastWidth Q)
    (hd : Disjoint (interior P.carrier) (interior Q.carrier)) :
    (∃ u a b c, Split P Q u a b c) ∨ (∃ u a b c, Split Q P u a b c) := by
  obtain ⟨u,d,hu,hlo,hhi⟩ := separate P Q hp hq hd
  rcases cover u hu with ⟨a,b,c,h⟩ | ⟨a,b,c,h⟩
  · exact Or.inl ⟨u,a,b,c,make_split hP hQ hp hq h hlo hhi⟩
  · exact Or.inr ⟨-u,a,b,c,make_split hQ hP hq hp h (d := -d)
      (fun x hx => by simpa only [inner_neg_left, neg_le_neg_iff] using hhi x hx)
      (fun x hx => by simpa only [inner_neg_left, neg_le_neg_iff] using hlo x hx)⟩

lemma Split.not_high_start {P Q u a b c} (h : Split P Q u a b c) : v a ∉ Q.carrier := by
  intro hh
  have hz := h.high _ hh
  norm_num at hz

lemma Split.not_low_far {P Q u a b c} (h : Split P Q u a b c) : v a + u ∉ P.carrier := by
  intro hh
  have hz := h.low _ hh
  norm_num [real_inner_self_eq_norm_sq, h.cone.unit] at hz

lemma Split.low_other {P Q u a b c} (h : Split P Q u a b c) {k : Fin 3}
    (hak : a ≠ k) (hk : v k ∈ P.carrier) :
    ∃ m : Fin 3, k ≠ m ∧ a ≠ m ∧ v m ∈ Q.carrier ∧ v m ∉ P.carrier := by
  rcases three (k := k) h.cone.hab h.cone.hac h.cone.hbc with rfl | rfl | rfl
  · exact (hak rfl).elim
  · have he : v a + u = v c := by rw [h.cone.edge.2 (h.low _ hk)]; abel
    exact ⟨c,h.cone.hbc,h.cone.hac,he ▸ h.far,he ▸ h.not_low_far⟩
  · have he : v a + u = v b := by rw [h.cone.swap.edge.2 (h.low _ hk)]; abel
    exact ⟨b,h.cone.hbc.symm,h.cone.hab,he ▸ h.far,he ▸ h.not_low_far⟩

lemma Split.shared {P Q u a b c} (h : Split P Q u a b c) {k : Fin 3}
    (hk : v k ∈ P.carrier) (hk' : v k ∈ Q.carrier) :
    ∃ i j, k ≠ i ∧ k ≠ j ∧ i ≠ j ∧ v i ∈ P.carrier ∧ v i ∉ Q.carrier ∧
      v j ∈ Q.carrier ∧ v j ∉ P.carrier := by
  have hak : a ≠ k := by rintro rfl; exact h.not_high_start hk'
  obtain ⟨m,hkm,ham,hm,hm'⟩ := h.low_other hak hk
  exact ⟨a,m,hak.symm,hkm,ham,h.near,h.not_high_start,hm,hm'⟩

lemma arc_lt {u w : E} {a b c : Fin 3} {s t : ℝ} (hu : Cone u a b c) (hw : Cone w b a c)
    (hs : 0 < s) (ht : 0 < t) (he : u = s • (v b - v a) + t • (v c - v a))
    (hle : t ≤ s) (hwne : w ≠ v c - v b) : ⟪w, v a + u - v b⟫_ℝ < 1/2 := by
  have hsum := sum_ge hu.hab hu.hac hs.le ht.le (he ▸ hu.unit)
  have hsq : s^2 + s*t + t^2 = 1 := by
    have h := real_inner_self_eq_norm_sq u
    rw [hu.unit] at h
    rw [he] at h
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      edgeSelf hu.hab, edgeSelf hu.hac, edges hu.hab hu.hac hu.hbc, edges hu.hac hu.hab hu.hbc.symm] at h
    linarith
  have hsum' : 0 < s+t-1 := by
    by_contra! h
    have heq : s+t = 1 := by linarith
    nlinarith only [hsq, mul_pos hs ht, congrArg (fun x : ℝ => x ^ 2) heq]
  obtain ⟨p,q,hp,hq,hw'⟩ := hw.rep
  have hp' : 0 < p := by
    by_contra! h
    have hp0 : p = 0 := by linarith
    have hw'' : w = q • (v c - v b) := by simpa [hp0] using hw'
    have hn := hw.unit
    rw [hw'', norm_smul, Real.norm_eq_abs, abs_of_nonneg hq, side b c hw.hac, mul_one] at hn
    exact hwne (by simpa [hn] using hw'')
  have hex : v a + u - v b = (1-s-t) • (v a - v b) + t • (v c - v b) := by
    rw [he]; module
  have hdot : ⟪w, v c - v b⟫_ℝ = p / 2 + q := by
    rw [hw', inner_add_left, real_inner_smul_left, real_inner_smul_left,
      edges hw.hab hw.hac hw.hbc, edgeSelf hw.hac]
    ring
  have hd := real_inner_le_norm w (v c - v b)
  rw [hdot, hw.unit, side b c hw.hac, one_mul] at hd
  have hcalc : ⟪w, v a + u - v b⟫_ℝ = (p/2+q) * ((1-s+t)/2) - (3/4)*p*(s+t-1) := by
    rw [hex, hw']
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      edgeSelf hw.hab, edgeSelf hw.hac, edges hw.hab hw.hac hw.hbc, edges hw.hac hw.hab hw.hbc.symm]
    ring
  nlinarith only [hcalc, hd, mul_le_mul_of_nonneg_left (show (1-s+t)/2 ≤ 1/2 by linarith) (show 0 ≤ p/2+q by positivity), mul_pos hp' hsum']

lemma coeff_pos {u a b c} (h : Cone u a b c) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (he : u = s • (v b - v a) + t • (v c - v a)) (hne : u ≠ v c - v a) : 0 < s := by
  by_contra! h'
  have hs0 : s = 0 := by linarith
  have hu : u = t • (v c - v a) := by simpa [hs0] using he
  have hn := h.unit
  rw [hu, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, side a c h.hac, mul_one] at hn
  exact hne (by simpa [hn] using hu)

lemma all_have_vertex (P : Fin 4 → ConvexBody E)
    (hcover : ∀ a : Fin 3, ∃ i, v a ∈ (P i).carrier)
    (hpair : ∀ i j : Fin 4, i ≠ j →
      (∃ u a b c, Split (P i) (P j) u a b c) ∨ (∃ u a b c, Split (P j) (P i) u a b c)) :
    ∀ i, ∃ a : Fin 3, v a ∈ (P i).carrier := by
  intro l
  by_contra! hl
  have get (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      ∃ u i, Split (P i) (P l) u a b c := by
    obtain ⟨i,hi⟩ := hcover a
    have hil : i ≠ l := by rintro rfl; exact hl a hi
    rcases hpair i l hil with ⟨u,d,e,f,h⟩ | ⟨u,d,e,f,h⟩
    · have hda : d = a := by
        by_contra hd
        obtain ⟨m,_,_,hm,_⟩ := h.low_other hd hi
        exact hl m hm
      subst d
      rcases three (k := b) h.cone.hab h.cone.hac h.cone.hbc with hba | hbe | hbf
      · exact (hab hba.symm).elim
      · subst e
        have hef := h.cone.hbc
        have haf := h.cone.hac
        have hfc : f = c := by omega
        subst f
        exact ⟨u,i,h⟩
      · subst f
        have hec := h.cone.hbc
        have hae := h.cone.hab
        have hec' : e = c := by omega
        subst e
        exact ⟨u,i,h.swap⟩
    · exact (hl d h.near).elim
  have hne {u i a b c} (h : Split (P i) (P l) u a b c) (k : Fin 3) : u ≠ v k - v a := by
    intro he
    have hh : v a + u = v k := by rw [he]; abel
    exact hl k (hh ▸ h.far)
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  obtain ⟨u,i,hu⟩ := get 0 1 2 h01 h02 h12
  obtain ⟨w,j,hw⟩ := get 1 0 2 h01.symm h12 h02
  obtain ⟨z,k,hz⟩ := get 2 0 1 h02.symm h12.symm h01
  obtain ⟨s,t,hs,ht,he⟩ := hu.cone.rep
  have he' : u = t • (v 2 - v 0) + s • (v 1 - v 0) := he.trans (add_comm _ _)
  have hs' := coeff_pos hu.cone hs ht he (hne hu 2)
  have ht' := coeff_pos hu.cone.swap ht hs he' (hne hu 1)
  rcases le_total t s with hh | hh
  · exact (arc_lt hu.cone hw.cone hs' ht' he hh (hne hw 2)).not_ge (hw.high _ hu.far)
  · exact (arc_lt hu.cone.swap hz.cone ht' hs' he' hh (hne hz 1)).not_ge (hz.high _ hu.far)

lemma no_inj (f : Fin 4 → Fin 3) : ¬ Function.Injective f := by
  intro hf
  have hh := Fintype.card_le_of_injective f hf
  simp at hh

lemma four (C : Fin 4 → Fin 3 → Prop) (hne : ∀ i, ∃ a, C i a)
    (hshare : ∀ {i j k}, i ≠ j → C i k → C j k →
      ∃ a b, k ≠ a ∧ k ≠ b ∧ a ≠ b ∧ C i a ∧ ¬ C j a ∧ C j b ∧ ¬ C i b) : False := by
  classical
  choose f hf using hne
  have hex : ∃ i j : Fin 4, i ≠ j ∧ f i = f j := by
    by_contra! hn
    exact no_inj f (fun i j h => by by_contra hne'; exact hn i j hne' h)
  obtain ⟨i,j,hij,he⟩ := hex
  let k := f i
  have hki : C i k := hf i
  have hkj : C j k := by change C j (f i); rw [he]; exact hf j
  obtain ⟨a,b,hka,hkb,hab,hia,hjna,hjb,hinb⟩ := hshare hij hki hkj
  have htwo (l : Fin 4) : ∃ m : Fin 3, ∀ n : Fin 3, n ≠ m → C l n := by
    have haux (x y : Fin 3) (hxy : x ≠ y) (hx : C l x) (hy : C l y) :
        ∃ m : Fin 3, ∀ n : Fin 3, n ≠ m → C l n := by
      have hm : ∃ m : Fin 3, x ≠ m ∧ y ≠ m := by
        by_contra! hn
        have h0 := hn 0
        have h1 := hn 1
        have h2 := hn 2
        omega
      obtain ⟨m,hxm,hym⟩ := hm
      refine ⟨m, fun n hn => ?_⟩
      rcases three (k := n) hxy hxm hym with rfl | rfl | rfl
      · exact hx
      · exact hy
      · exact (hn rfl).elim
    by_cases hli : l = i
    · subst l; exact haux k a hka hki hia
    by_cases hlj : l = j
    · subst l; exact haux k b hkb hkj hjb
    have hh : C i (f l) ∨ C j (f l) := by
      rcases three (k := f l) hka hkb hab with h | h | h
      · rw [h]; exact Or.inl hki
      · rw [h]; exact Or.inl hia
      · rw [h]; exact Or.inr hjb
    rcases hh with hh | hh
    · obtain ⟨a',b',ha',_,_,h',_⟩ := hshare hli (hf l) hh
      exact haux (f l) a' ha' (hf l) h'
    · obtain ⟨a',b',ha',_,_,h',_⟩ := hshare hlj (hf l) hh
      exact haux (f l) a' ha' (hf l) h'
  choose m hm using htwo
  apply no_inj m
  intro l l' heq
  by_contra hll'
  have hn : ∃ n : Fin 3, n ≠ m l := by
    by_cases h : m l = 0
    · exact ⟨1, by omega⟩
    · exact ⟨0, Ne.symm h⟩
  obtain ⟨n,hn⟩ := hn
  obtain ⟨a',b',ha',hb',hab',_,hnja',_,hnib'⟩ :=
    hshare hll' (hm l n hn) (hm l' n (heq ▸ hn))
  have h1 : a' = m l' := by by_contra h; exact hnja' (hm l' a' h)
  have h2 : b' = m l := by by_contra h; exact hnib' (hm l b' h)
  exact hab' (h1.trans (heq.symm.trans h2.symm))

end RWidth

open RWidth in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_384904.main) := by
  intro h
  obtain ⟨S,hcv,hS,hdis,hwidth⟩ := h body.carrier body.isCompact body.convex body_width
  have hne (i : Fin 4) : (S i).Nonempty := by
    by_contra hn
    have hi := hwidth i
    rw [not_nonempty_iff_eq_empty.mp hn, least_empty] at hi
    norm_num at hi
  let P : Fin 4 → ConvexBody E := fun i => ⟨S i, (hcv i).2, (hcv i).1, hne i⟩
  have hunion : (⋃ i, (P i).carrier) = body.carrier := hS
  have hsub (i : Fin 4) : (P i).carrier ⊆ body.carrier := by
    rw [← hunion]; exact subset_iUnion (fun j => (P j).carrier) i
  have hcover (a : Fin 3) : ∃ i, v a ∈ (P i).carrier := by
    have hh := v_mem a
    rw [← hunion] at hh
    exact mem_iUnion.mp hh
  have hpair (i j : Fin 4) (hij : i ≠ j) :=
    split_pair (hsub i) (hsub j) (hwidth i) (hwidth j) (hdis hij)
  apply four (fun i a => v a ∈ (P i).carrier) (all_have_vertex P hcover hpair)
  intro i j k hij hik hjk
  rcases hpair i j hij with ⟨u,a,b,c,hs⟩ | ⟨u,a,b,c,hs⟩
  · exact hs.shared hik hjk
  · obtain ⟨p,q,hkp,hkq,hpq,hjp,hip,hiq,hjq⟩ := hs.shared hjk hik
    exact ⟨q,p,hkq,hkp,hpq.symm,hiq,hjq,hjp,hip⟩
