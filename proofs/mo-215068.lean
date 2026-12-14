import OMAStatements.S_mo_215068
open OMA.S_mo_215068 Set EuclideanGeometry NormedSpace Filter
open scoped RealInnerProductSpace Topology
namespace Sliver

structure Cutter where
  cut : Tetrahedron → Fin 4 → Tetrahedron
  spec : ∀ T i, (cut T i).points = Function.update T.points i T.incenter
lemma canCut : Nonempty Cutter := by
  have h (T : Tetrahedron) (i : Fin 4) : ∃ U : Tetrahedron, U.points = Function.update T.points i T.incenter := by
    refine ⟨⟨_, T.independent.affineIndependent_update_of_notMem_affineSpan ?_⟩, rfl⟩
    intro h
    have H : T.signedInfDist i T.incenter = 0 := AffineSubspace.signedInfDist_apply_of_mem _ h
    rw [T.signedInfDist_incenter] at H
    exact T.inradius_pos.ne' H
  choose c hc using h
  exact ⟨⟨c,hc⟩⟩
lemma baseRange {T U : Tetrahedron} {i : Fin 4} (h : U.points = Function.update T.points i T.incenter) : range (U.faceOpposite i).points = range (T.faceOpposite i).points := by
  rw [U.range_faceOpposite_points,T.range_faceOpposite_points,h]
  exact Set.image_congr fun j hj => Function.update_of_ne hj ..
lemma halfRad {T U : Tetrahedron} {i : Fin 4} (h : U.points = Function.update T.points i T.incenter) : 2 * U.inradius ≤ T.inradius := by
  have hp : U.points i = T.incenter := by simp [h]
  have ht : ‖U.points i -ᵥ (U.faceOpposite i).orthogonalProjectionSpan (U.points i)‖ = T.inradius := by
    rw [hp,Affine.Simplex.orthogonalProjectionSpan_congr (baseRange h) rfl,← dist_eq_norm_vsub]
    exact T.dist_incenter i
  have H := U.signedInfDist_affineCombination i U.excenterExists_empty.sum_excenterWeights_eq_one
  change U.signedInfDist i U.incenter = _ at H
  rw [U.signedInfDist_incenter,ht] at H
  have := U.excenterWeights_empty_lt_inv_two i
  have := T.inradius_pos
  nlinarith
lemma inner_gen (T : Tetrahedron) {n : ℕ} {U : Tetrahedron} (h : U ∈ generation T n) : U.incenter ∈ limitHull T := subset_closure (subset_convexHull _ _ ⟨n,U,h,rfl⟩)
lemma gen_trans (T : Tetrahedron) {k n : ℕ} {U V : Tetrahedron} (hu : U ∈ generation T k) (hv : V ∈ generation U n) : V ∈ generation T (k+n) := by
  induction n generalizing V with
  | zero => obtain rfl : V = U := hv;exact hu
  | succ n ih => obtain ⟨A,hA,i,hi⟩ := hv;exact ⟨A,ih hA,i,hi⟩
lemma hull_sub (T : Tetrahedron) {n : ℕ} {U : Tetrahedron} (h : U ∈ generation T n) : limitHull U ⊆ limitHull T := by
  apply closure_mono
  apply convexHull_mono
  rintro _ ⟨k,V,hV,rfl⟩
  exact ⟨_,V,gen_trans T h hV,rfl⟩
abbrev branch (C : Cutter) (T : Tetrahedron) (i : Fin 4) (n : ℕ) := (fun S => C.cut S i)^[n] T
lemma stays (C : Cutter) (T : Tetrahedron) (i : Fin 4) (n : ℕ) (k : Fin 4) (h : k≠i) : (branch C T i n).points k = T.points k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [branch,Function.iterate_succ_apply', C.spec,Function.update_of_ne h];exact ih
lemma fixgen (C : Cutter) (T : Tetrahedron) (i : Fin 4) (n : ℕ) : branch C T i n ∈ generation T n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [branch,Function.iterate_succ_apply'];exact ⟨_,ih,i,C.spec _ i⟩
lemma fixspan (C : Cutter) (T : Tetrahedron) (i : Fin 4) (n : ℕ) : range (((branch C T i n).faceOpposite i).points) = range (T.faceOpposite i).points := by
  rw [Affine.Simplex.range_faceOpposite_points,Affine.Simplex.range_faceOpposite_points]
  exact Set.image_congr (stays C T i n)
lemma fixrad (C : Cutter) (T : Tetrahedron) (i : Fin 4) (n : ℕ) : (branch C T i n).inradius ≤ (1/2 : ℝ)^n*T.inradius := by
  induction n with
  | zero => simp [branch]
  | succ n ih => rw [branch,Function.iterate_succ_apply',pow_succ];change (C.cut (branch C T i n) i).inradius ≤ _;linarith [halfRad (C.spec (branch C T i n) i)]
lemma contact (T : Tetrahedron) (i : Fin 4) : ∃ p ∈ limitHull T, p ∈ (T.faceOpposite i).closedInterior := by
  obtain ⟨C⟩ := canCut
  let U := branch C T i
  let c (n : ℕ) := (U n).incenter
  let q (n : ℕ) := (U n).touchpoint ∅ i
  have hr (n) : q n ∈ (T.faceOpposite i).closedInterior := by
    have hh := ((U n).faceOpposite i).interior_subset_closedInterior ((U n).touchpoint_empty_mem_interior_faceOpposite i)
    rw [← Affine.Simplex.convexHull_eq_closedInterior, fixspan C T i n, Affine.Simplex.convexHull_eq_closedInterior] at hh
    exact hh
  obtain ⟨p,hp,k,hk,hkp⟩ := (T.faceOpposite i).isCompact_closedInterior.tendsto_subseq hr
  refine ⟨p,?_,hp⟩
  have hd : Tendsto (fun n => dist (q n) (c n)) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => dist_nonneg) (fun n => ((dist_comm _ _).trans ((U n).dist_incenter i)).le.trans (fixrad C T i n))
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ)<1)).mul_const T.inradius
  have H : Tendsto (c ∘ k) atTop (𝓝 p) := hkp.congr_dist (hd.comp hk.tendsto_atTop)
  apply isClosed_closure.mem_of_tendsto H
  exact Eventually.of_forall fun n => inner_gen T (fixgen C T i (k n))

structure Grad (T : Tetrahedron) where
  f : Fin 4 → E →ᵃ[ℝ] ℝ
  g : Fin 4 → E
  hf : ∀ i j, f i (T.points j) = if j=i then 1 else 0
  hg : ∀ i x y, f i x - f i y = ⟪g i,x-y⟫
lemma tetra_span (T : Tetrahedron) : affineSpan ℝ (range T.points) = ⊤ := T.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)
lemma hasNormal (T : Tetrahedron) (i : Fin 4) : ∃ n : E, ‖n‖ = 1 ∧ ∀ x y : E, T.signedInfDist i x - T.signedInfDist i y = ⟪n,x-y⟫ := by
  let F := affineSpan ℝ (T.points '' ({i}ᶜ : Set (Fin 4)))
  let q : E := (orthogonalProjection F (T.points i) : F)
  let v := T.points i - q
  have hv : v ≠ 0 := by
    intro e
    have h' : T.points i = q := sub_eq_zero.mp e
    have hmem : q ∈ F := (orthogonalProjection F (T.points i)).property
    rw [← h'] at hmem
    exact (T.mem_affineSpan_image_iff.mp hmem) rfl
  refine ⟨normalize v, norm_normalize hv, ?_⟩
  intro x y
  simp only [Affine.Simplex.signedInfDist, AffineSubspace.signedInfDist_def, signedDist_apply_apply, vsub_eq_sub, ← inner_sub_right, sub_sub_sub_cancel_right]
  rfl
lemma vertexHeight (T : Tetrahedron) (i : Fin 4) : T.signedInfDist i (T.points i) = T.height i := by rw [T.signedInfDist_apply_self, Affine.Simplex.height, dist_eq_norm_vsub];rfl
lemma gradSize {T} (G : Grad T) (i : Fin 4) : ‖G.g i‖ = (T.height i)⁻¹ := by
  have he : (T.signedInfDist i).toAffineMap = T.height i • G.f i := by
    apply AffineMap.ext_on (tetra_span T)
    rintro _ ⟨j,rfl⟩
    change T.signedInfDist i (T.points j) = T.height i * G.f i (T.points j)
    by_cases h : j=i
    · subst j; simp [G.hf,vertexHeight]
    · simp [h,G.hf,T.signedInfDist_apply_of_ne h]
  obtain ⟨n,hn,hd⟩ := hasNormal T i
  have eq (x) : T.signedInfDist i x = T.height i * G.f i x := DFunLike.congr_fun he x
  have inner_eq (x : E) : ⟪n,x⟫ = ⟪T.height i • G.g i,x⟫ := by
    simpa [eq, ← mul_sub, G.hg, real_inner_smul_left] using (hd x 0).symm
  have H : n = T.height i • G.g i := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [inner_sub_left,inner_eq,sub_self]
  rw [H, norm_smul, Real.norm_eq_abs,abs_of_pos (T.height_pos i)] at hn
  exact eq_inv_of_mul_eq_one_left (by simpa [mul_comm] using hn)
lemma faceWeight {T} (G : Grad T) (i : Fin 4) : T.excenterWeights ∅ i = ‖G.g i‖ / ∑ j, ‖G.g j‖ := by simp [Affine.Simplex.excenterWeights,gradSize,div_eq_inv_mul]
lemma coordCenter {T : Tetrahedron} (f : E →ᵃ[ℝ] ℝ) : f T.incenter = ∑ j, T.excenterWeights ∅ j * f (T.points j) := by
  have hs := T.excenterExists_empty.sum_excenterWeights_eq_one
  change f (Finset.univ.affineCombination ℝ T.points (T.excenterWeights ∅)) = _
  rw [Finset.map_affineCombination _ _ _ hs, Finset.affineCombination_eq_linear_combination _ _ _ hs]
  rfl
lemma fcenter {T} (G : Grad T) (i : Fin 4) : G.f i T.incenter = T.excenterWeights ∅ i := by simp [coordCenter,G.hf]
lemma cutGrad {T U : Tetrahedron} (G : Grad T) (i : Fin 4) (hu : U.points = Function.update T.points i T.incenter) : ∃ G' : Grad U, ∀ j, G'.g j = if j=i then (T.excenterWeights ∅ i)⁻¹ • G.g i else G.g j - (T.excenterWeights ∅ j / T.excenterWeights ∅ i) • G.g i := by
  let w := T.excenterWeights ∅
  let g (j : Fin 4) := if j=i then (w i)⁻¹ • G.g i else G.g j - (w j/w i) • G.g i
  let f (j : Fin 4) : E →ᵃ[ℝ] ℝ := if j=i then (w i)⁻¹ • G.f i else G.f j - (w j/w i) • G.f i
  have hw : w i ≠ 0 := T.excenterExists_empty.excenterWeights_ne_zero i
  refine ⟨⟨f,g,?_,?_⟩,fun _ => rfl⟩
  · intro j k
    by_cases h : k=i <;> by_cases h' : j=i
    all_goals simp [hu, Function.update,f,h,h',fcenter,G.hf,w] <;> first | field_simp [show T.excenterWeights ∅ i ≠ 0 from hw] | grind
    all_goals simp_all [ne_comm]
  · intro j x y
    by_cases h : j = i <;> simp [g,f,h,inner_sub_left,real_inner_smul_left, ← G.hg,smul_eq_mul] <;> ring
lemma gsum {T} (G : Grad T) (x : E) : ∑ j,G.f j x = 1 := by
  have H : ∑ j,G.f j = AffineMap.const ℝ E 1 := by
    apply AffineMap.ext_on (tetra_span T)
    rintro _ ⟨k,rfl⟩
    fin_cases k <;> norm_num +decide [Fin.sum_univ_succ,G.hf]
  simpa [Fin.sum_univ_succ] using DFunLike.congr_fun H x
lemma inherit {T U : Tetrahedron} (G : Grad T) (G' : Grad U) (i : Fin 4) (h : ∀ k ≠ i, U.points k = T.points k) {p : E} (hp : p ∈ (U.faceOpposite i).closedInterior) (j : Fin 4) : G.f j p = G'.f j p ∧ (j=i → G.f j p=0) := by
  have hm := (U.faceOpposite i).setInterior_subset_affineSpan hp
  rw [U.range_faceOpposite_points] at hm
  constructor
  · apply AffineMap.eqOn_affineSpan (s := U.points '' {i}ᶜ) (f:=G.f j) (g:=G'.f j) _ hm
    rintro _ ⟨k,hk,rfl⟩
    rw [G'.hf,h k hk,G.hf]
  · intro hj
    subst j
    apply AffineMap.eqOn_affineSpan (s := U.points '' {i}ᶜ) (f:=G.f i) (g:=AffineMap.const ℝ E 0) _ hm
    rintro _ ⟨k,hk,rfl⟩
    simp [h k hk,G.hf,show k≠i from hk]
lemma gen_lower {T : Tetrahedron} (f : E →ᵃ[ℝ] ℝ) (hv : ∀ j,0 ≤ f (T.points j)) : ∀ x ∈ limitHull T, 0 ≤ f x := by
  have cenN (U : Tetrahedron) (hh : ∀ j,0 ≤ f (U.points j)) : 0 ≤ f U.incenter := by
    have B : convexHull ℝ (range U.points) ⊆ f ⁻¹' Ici 0 := convexHull_min (by rintro _ ⟨j,rfl⟩;exact hh j) ((convex_Ici _).affine_preimage f)
    exact B (U.convexHull_eq_closedInterior ▸ U.interior_subset_closedInterior U.incenter_mem_interior)
  have hU {n : ℕ} {U : Tetrahedron} (hn : U ∈ generation T n) : ∀ j,0 ≤ f (U.points j) := by
    induction n generalizing U with
    | zero => obtain rfl : U=T := hn;exact hv
    | succ n ih =>
      obtain ⟨V,hV,i,hU⟩ := hn
      intro j
      by_cases h : j=i
      · rw [hU,h,Function.update_self];exact cenN V (ih hV)
      · rw [hU,Function.update_of_ne h];exact ih hV j
  apply closure_minimal _ (isClosed_Ici.preimage f.continuous_of_finiteDimensional)
  apply convexHull_min _ ((convex_Ici _).affine_preimage f)
  rintro _ ⟨k,U,hU',rfl⟩
  exact cenN U (hU hU')
lemma faceBound (T : Tetrahedron) (i : Fin 4) (f : E →ᵃ[ℝ] ℝ) (L : ℝ) (hl : ∀ x y, f x - f y ≤ L * dist x y) (b : ℝ) (hb : ∀ j ≠ i, f (T.points j) ≤ b) : f T.incenter ≤ b + L*T.inradius := by
  have hmem := (T.faceOpposite i).interior_subset_closedInterior (T.touchpoint_empty_mem_interior_faceOpposite i)
  rw [← Affine.Simplex.convexHull_eq_closedInterior, T.range_faceOpposite_points] at hmem
  have cv : Convex ℝ (f ⁻¹' Iic b) := (convex_Iic b).affine_preimage f
  have hh : T.points '' {i}ᶜ ⊆ f ⁻¹' Iic b := by rintro _ ⟨j,hj,rfl⟩;exact hb j hj
  have hp : f (T.touchpoint ∅ i) ≤ b := convexHull_min hh cv hmem
  have hd := hl T.incenter (T.touchpoint ∅ i)
  rw [T.dist_incenter] at hd
  linarith
lemma boundGrad {T} (G : Grad T) (i : Fin 4) : ∀ x ∈ limitHull T, G.f i x ≤ 2*T.excenterWeights ∅ i := by
  let f := G.f i
  let L := ‖G.g i‖
  have hEq : L*T.inradius = T.excenterWeights ∅ i := by
    change ‖G.g i‖*_ = _
    rw [gradSize]
    have H := T.signedInfDist_affineCombination i T.excenterExists_empty.sum_excenterWeights_eq_one
    change T.signedInfDist i T.incenter = _ at H
    rw [T.signedInfDist_incenter] at H
    have ht : ‖T.points i -ᵥ (T.faceOpposite i).orthogonalProjectionSpan (T.points i)‖ = T.height i := by rw [Affine.Simplex.height,dist_eq_norm_vsub];rfl
    rw [ht] at H
    rw [H];field_simp [(T.height_pos i).ne']
  have hL : 0 ≤ L := norm_nonneg _
  have hl (x y) : f x - f y ≤ L * dist x y := by rw [G.hg,dist_eq_norm];exact real_inner_le_norm _ _
  have he {n : ℕ} {U : Tetrahedron} (hU : U ∈ generation T n) : ∀ j ≠ i, f (U.points j) ≤ 2*L*T.inradius - 2*L*U.inradius := by
    induction n generalizing U with
    | zero => obtain rfl : U=T := hU;intro j hj;simp [f,G.hf,hj]
    | succ n ih =>
      obtain ⟨V,hV,l,h⟩ := hU
      have prev := ih hV
      have hc := faceBound V i f L hl _ prev
      have hh := mul_le_mul_of_nonneg_left (halfRad h) hL
      have hr := mul_nonneg hL V.inradius_pos.le
      intro j hj
      by_cases e : j=l
      · rw [h,e,Function.update_self];linarith
      · rw [h,Function.update_of_ne e];linarith [prev j hj]
  apply closure_minimal _ (isClosed_Iic.preimage f.continuous_of_finiteDimensional)
  apply convexHull_min _ ((convex_Iic _).affine_preimage f)
  rintro _ ⟨k,U,hU,rfl⟩
  have hc := faceBound U i f L hl _ (he hU)
  change f U.incenter ≤ _
  linarith [mul_nonneg hL U.inradius_pos.le]

abbrev D : ℚ := 10^22
structure Box where
  l : ℚ
  u : ℚ
def pt (q : ℚ) : Box := ⟨q,q⟩
def box (p q : ℚ) : Box := ⟨(⌊p*D⌋:ℤ)/D,(⌈q*D⌉:ℤ)/D⟩
def add (a b : Box) : Box := ⟨a.l+b.l,a.u+b.u⟩
def sub (a b : Box) : Box := ⟨a.l-b.u,a.u-b.l⟩
def mul (a b : Box) : Box := box (min (min (a.l*b.l) (a.l*b.u)) (min (a.u*b.l) (a.u*b.u))) (max (max (a.l*b.l) (a.l*b.u)) (max (a.u*b.l) (a.u*b.u)))
def inv (b : Box) : Box := box b.u⁻¹ b.l⁻¹
def rt (x : ℚ) : ℚ := (Int.sqrt ⌊x*D*D⌋:ℤ)/D
def sqr (a : Box) : Box := ⟨rt (max 0 a.l), rt (max 0 a.u)+1/D⟩
def sum3 (v : Fin 3 → Box) := add (v 0) (add (v 1) (v 2))
def sum4 (v : Fin 4 → Box) := add (v 0) (add (v 1) (add (v 2) (v 3)))
def Has (a : Box) (x : ℝ) := (a.l:ℝ) ≤ x ∧ x ≤ (a.u:ℝ)
lemma boxH {a b : ℚ} {x : ℝ} (ha : (a:ℝ) ≤ x) (hb : x ≤ (b:ℝ)) : Has (box a b) x := by
  have hD : (0:ℚ)<D := by norm_num [D]
  refine ⟨le_trans ?_ ha, le_trans hb ?_⟩
  · exact_mod_cast (div_le_iff₀ hD).mpr (Int.floor_le (a*D))
  · exact_mod_cast (le_div_iff₀ hD).mpr (Int.le_ceil (b*D))
lemma addH {a b x y} (h : Has a x) (k : Has b y) : Has (add a b) (x+y) := by simpa [Has,add] using And.intro (add_le_add h.1 k.1) (add_le_add h.2 k.2)
lemma subH {a b x y} (h : Has a x) (k : Has b y) : Has (sub a b) (x-y) := by simpa [Has,sub] using And.intro (sub_le_sub h.1 k.2) (sub_le_sub h.2 k.1)
lemma mulH {a b x y} (h : Has a x) (k : Has b y) : Has (mul a b) (x*y) := by
  apply boxH <;> push_cast
  · rcases le_total 0 y with hy|hy
    · apply le_trans (min_le_left ..); apply le_trans _ (mul_le_mul_of_nonneg_right h.1 hy)
      rcases le_total 0 (a.l:ℝ) with ha|ha
      · exact (min_le_left ..).trans (mul_le_mul_of_nonneg_left k.1 ha)
      · exact (min_le_right ..).trans (mul_le_mul_of_nonpos_left k.2 ha)
    · apply le_trans (min_le_right ..); apply le_trans _ (mul_le_mul_of_nonpos_right h.2 hy)
      rcases le_total 0 (a.u:ℝ) with ha|ha
      · exact (min_le_left ..).trans (mul_le_mul_of_nonneg_left k.1 ha)
      · exact (min_le_right ..).trans (mul_le_mul_of_nonpos_left k.2 ha)
  · rcases le_total 0 y with hy|hy
    · apply le_trans (mul_le_mul_of_nonneg_right h.2 hy); apply le_trans _ (le_max_right ..)
      rcases le_total 0 (a.u:ℝ) with ha|ha
      · exact (mul_le_mul_of_nonneg_left k.2 ha).trans (le_max_right ..)
      · exact (mul_le_mul_of_nonpos_left k.1 ha).trans (le_max_left ..)
    · apply le_trans (mul_le_mul_of_nonpos_right h.1 hy); apply le_trans _ (le_max_left ..)
      rcases le_total 0 (a.l:ℝ) with ha|ha
      · exact (mul_le_mul_of_nonneg_left k.2 ha).trans (le_max_right ..)
      · exact (mul_le_mul_of_nonpos_left k.1 ha).trans (le_max_left ..)
lemma invH {a x} (h : Has a x) (hp : 0 < a.l) : Has (inv a) x⁻¹ := by
  apply boxH <;> push_cast
  · exact inv_anti₀ (lt_of_lt_of_le (by exact_mod_cast hp) h.1) h.2
  · exact inv_anti₀ (by exact_mod_cast hp) h.1
lemma sum3H {a : Fin 3 → Box} {x : Fin 3 → ℝ} (h : ∀ i, Has (a i) (x i)) : Has (sum3 a) (∑ i,x i) := by simpa [sum3,Fin.sum_univ_succ,add_assoc] using addH (h 0) (addH (h 1) (h 2))
lemma sum4H {a : Fin 4 → Box} {x : Fin 4 → ℝ} (h : ∀ i, Has (a i) (x i)) : Has (sum4 a) (∑ i,x i) := by simpa [sum4,Fin.sum_univ_succ,add_assoc] using addH (h 0) (addH (h 1) (addH (h 2) (h 3)))
structure Num where
  g : Fin 4 → Fin 3 → Box
  a : Fin 4 → Fin 4 → Box
def ss (s : Num) (i : Fin 4) := sum3 fun j => mul (s.g i j) (s.g i j)
def mag (s : Num) (i : Fin 4) := sqr (ss s i)
def tot (s : Num) := sum4 (mag s)
def w (s : Num) (j : Fin 4) := mul (mag s j) (inv (tot s))
def cen (s : Num) (j : Fin 4) := sum4 fun k => mul (w s k) (s.a k j)
def next (s : Num) (i : Fin 4) : Num :=
  ⟨fun j k => if j=i then mul (inv (w s i)) (s.g i k) else sub (s.g j k) (mul (mul (mag s j) (inv (mag s i))) (s.g i k)), Function.update s.a i (cen s)⟩
def ok (s : Num) : Bool := decide (0 < (tot s).l ∧ ∀ i, 0 < (mag s i).l ∧ 0 < (w s i).l ∧ (mag s i).l^2 ≤ (ss s i).l ∧ 0 ≤ (mag s i).u ∧ (ss s i).u ≤ (mag s i).u^2)
lemma magH {s : Num} {g : Fin 4 → E} (hs : ok s) (h : ∀ i j, Has (s.g i j) (g i j)) (i : Fin 4) : Has (mag s i) ‖g i‖ := by
  have hb := sum3H (fun j => mulH (h i j) (h i j))
  have hnorm : ∑ j, g i j * g i j = ‖g i‖^2 := by rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct];simp [dotProduct]
  rw [hnorm] at hb
  have hx := (of_decide_eq_true hs).2 i
  have lo : ((mag s i).l:ℝ)^2 ≤ ((ss s i).l:ℝ) := by exact_mod_cast hx.2.2.1
  have hi : ((ss s i).u:ℝ) ≤ ((mag s i).u:ℝ)^2 := by exact_mod_cast hx.2.2.2.2
  have hp : 0 ≤ ((mag s i).u:ℝ) := by exact_mod_cast hx.2.2.2.1
  exact ⟨le_of_sq_le_sq (lo.trans hb.1) (norm_nonneg _),le_of_sq_le_sq (hb.2.trans hi) hp⟩
def Models (F : Fin 4 → E →ᵃ[ℝ] ℝ) {T} (G : Grad T) (s : Num) := (∀ i j, Has (s.g i j) (G.g i j)) ∧ ∀ k j, Has (s.a k j) (F j (T.points k))
lemma weightsH {F T} {G : Grad T} {s} (h : Models F G s) (hs : ok s) (i : Fin 4) : Has (w s i) (T.excenterWeights ∅ i) := by
  rw [faceWeight G,div_eq_mul_inv]
  exact mulH (magH hs h.1 i) (invH (sum4H (magH hs h.1)) (of_decide_eq_true hs).1)
lemma centersH {F T} {G : Grad T} {s} (h : Models F G s) (hs : ok s) (j : Fin 4) : Has (cen s j) (F j T.incenter) := by
  rw [coordCenter];exact sum4H fun k => mulH (weightsH h hs k) (h.2 k j)
lemma stepModel {F T U} {G : Grad T} {s} (h : Models F G s) (hs : ok s) (i : Fin 4) (hu : U.points = Function.update T.points i T.incenter) : ∃ H : Grad U, Models F H (next s i) := by
  obtain ⟨H,hg⟩ := cutGrad G i hu
  refine ⟨H,?_,?_⟩
  · intro j k
    by_cases e : j=i
    · subst j
      simpa [next,hg,PiLp.smul_apply,smul_eq_mul] using mulH (invH (weightsH h hs i) ((of_decide_eq_true hs).2 i).2.1) (h.1 i k)
    · have hr : T.excenterWeights ∅ j / T.excenterWeights ∅ i = ‖G.g j‖ * ‖G.g i‖⁻¹ := by
        have hp := (of_decide_eq_true hs).1
        have hv : 0 < ∑ j, ‖G.g j‖ := lt_of_lt_of_le (by exact_mod_cast hp) (sum4H (magH hs h.1)).1
        rw [faceWeight G,faceWeight G,div_div_div_cancel_right₀ hv.ne',div_eq_mul_inv]
      simpa [next,hg,e,hr,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul] using subH (h.1 j k) (mulH (mulH (magH hs h.1 j) (invH (magH hs h.1 i) ((of_decide_eq_true hs).2 i).1)) (h.1 i k))
  · intro k j
    by_cases e : k=i
    · subst k; simpa [next,hu] using centersH h hs j
    · simpa [next,hu,Function.update_of_ne e] using h.2 k j
lemma encl {F U} {H : Grad U} {s} (h : Models F H s) (hs : ok s) (x) (hx : x ∈ limitHull U) (k) : H.f k x ≤ 2*((w s k).u:ℝ) := (boundGrad H k x hx).trans (mul_le_mul_of_nonneg_left (weightsH h hs k).2 (by norm_num))

def start : Num := ⟨fun i k => pt (if i=0 then 1/3000 else ((if i=k.succ then 1 else 0)-1001/3000)/3), fun i j => pt (if i=j then 1 else 0)⟩
def steps (s : Num) (i : Fin 4) : ℕ → Num
  | 0 => s
  | n+1 => next (steps s i n) i
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma certified : (∀ i (n : Fin 9), ok (steps start i n.val)) ∧ ok (next (next start 1) 2) ∧ (∀ i : Fin 4, 2*((w start 0).u+(w start i).u) < 1) ∧ (∀ i j : Fin 4, i≠j → (∑ k : Fin 4, if k=i ∨ k=j then 0 else 2*(w (steps start i 8) k).u) < 1) ∧ (∀ i : Fin 4, i≠0 → 2*(w (steps start i 8) 0).u < 84/100000) ∧ 84/100000 < (cen (next (next start 1) 2) 0).l := by decide +kernel
lemma root : ∃ (T : Tetrahedron) (G : Grad T), ¬T.Equilateral ∧ (∀ i (k : Fin 3), G.g i k = if i=0 then 1/3000 else ((if i=k.succ then 1 else 0)-1001/3000)/3) := by
  let p (i : Fin 4) : E := WithLp.toLp 2 (fun j : Fin 3 => if i=0 then 1000 else if i=j.succ then 2 else -1)
  let g (i : Fin 4) : E := WithLp.toLp 2 (fun j : Fin 3 => if i=0 then 1/3000 else ((if i=j.succ then 1 else 0)-1001/3000)/3)
  let f (i : Fin 4) := (innerₗ E (g i)).toAffineMap + AffineMap.const ℝ E (if i=0 then (0:ℝ) else 1/3)
  have ea (i x) : f i x = ⟪g i,x⟫ + (if i=0 then 0 else 1/3) := rfl
  have hval (i j : Fin 4) : f i (p j) = if j=i then 1 else 0 := by
    rw [ea,EuclideanSpace.inner_eq_star_dotProduct]
    fin_cases i <;> fin_cases j <;> norm_num +decide [g,p,dotProduct,Fin.sum_univ_succ]
  have hind : AffineIndependent ℝ p := by
    rw [affineIndependent_iff_of_fintype]
    intro w hw h i
    rw [Finset.weightedVSub_eq_linear_combination _ hw] at h
    have he (k : Fin 3) := congrArg (fun v : E => v k) h
    have h0 := he 0
    have h1 := he 1
    have h2 := he 2
    simp +decide [Fin.sum_univ_succ,p,PiLp.add_apply,PiLp.smul_apply, smul_eq_mul] at h0 h1 h2 hw
    fin_cases i <;> dsimp <;> linarith
  let T : Tetrahedron := ⟨p,hind⟩
  refine ⟨T,⟨f,g,hval,?_⟩,?_,fun _ _ => rfl⟩
  · intro i x y;simp [ea,inner_sub_right]
  · intro he
    have h := he.dist_eq (i₁:=0) (i₂:=1) (i₃:=1) (i₄:=2) (by decide) (by decide)
    change dist (p 0) (p 1) = dist (p 1) (p 2) at h
    simp +decide [dist_eq_norm,EuclideanSpace.norm_eq,p,Fin.sum_univ_succ] at h
    norm_num at h

lemma noPair (a b : Fin 4 → ℝ) (hs : ∑ k,a k = 1) (hb : ∀ k,a k ≤ b k) (hc : ∀ k,b 0+b k<1) (i j : Fin 4) (hi : i≠0) (hj : j≠0) (hh : a i=0) (hj' : a j=0) : i=j := by
  simp [Fin.sum_univ_succ] at hs
  fin_cases i <;> fin_cases j <;> first | contradiction | rfl | exfalso; dsimp at *; linarith [hb 0,hb 1,hb 2,hb 3,hc 1,hc 2,hc 3]
lemma otherPos (a : Fin 4 → ℝ) (b : Fin 4 → ℚ) (hs : ∑ k,a k = 1) (hb : ∀ k,a k ≤ 2*(b k:ℝ)) (i j : Fin 4) (hi : a i=0) (hh : (∑ k : Fin 4, if k=i ∨ k=j then 0 else 2*(b k)) < 1) : 0 < a j := by
  by_contra! h
  have H : (∑ k,a k) ≤ ∑ k, if k=i ∨ k=j then 0 else 2*(b k:ℝ) := by
    apply Finset.sum_le_sum
    intro k _
    split_ifs with e
    · rcases e with rfl|rfl <;> linarith
    · exact hb k
  rw [hs] at H
  apply (not_lt.mpr H)
  fin_cases i <;> fin_cases j <;> norm_num +decide [Fin.sum_univ_succ] at hh ⊢ <;> exact_mod_cast hh
lemma reprHull (S : Tetrahedron) {x : E} (hx : x ∈ convexHull ℝ (range S.points)) : ∃ w : Fin 4 → ℝ, (∀ k, 0 ≤ w k) ∧ ∑ k,w k = 1 ∧ ∀ f : E →ᵃ[ℝ] ℝ, f x = ∑ k,w k * f (S.points k) := by
  rw [S.convexHull_eq_closedInterior] at hx
  obtain ⟨w,hs,hw,hx⟩ := hx
  refine ⟨w,fun i => (hw i).1,hs,?_⟩
  intro f
  rw [← hx,Finset.map_affineCombination _ _ _ hs,Finset.affineCombination_eq_linear_combination _ _ _ hs]
  rfl
lemma uniqueness {w : Fin 4 → ℝ} {k : Fin 4} (h0 : ∀ j, 0 ≤ w j) (hs : ∑ j,w j = 1) (h : ∀ j, 0 < w j → j=k) : ∀ x : Fin 4 → ℝ, ∑ j, w j * x j = x k := by
  have hw (j) (hj : j≠k) : w j = 0 := le_antisymm (not_lt.mp fun hp => hj (h j hp)) (h0 _)
  rw [Finset.sum_eq_single k (by intro j _ hj; exact hw j hj) (by simp)] at hs
  intro x
  rw [Finset.sum_eq_single k (by intro j _ hj; simp [hw j hj]) (by simp),hs,one_mul]
lemma single_pos {a : Fin 4 → ℝ} (h : 0 < ∑ j,a j) : ∃ j,0 < a j := by
  by_contra! hn
  exact h.not_ge (Finset.sum_nonpos fun j _ => hn j)
lemma incompatible (T S : Tetrahedron) (eqh : limitHull T = convexHull ℝ (range S.points)) (F : Fin 4 → E →ᵃ[ℝ] ℝ) (hn : ∀ x ∈ limitHull T, ∀ j, 0 ≤ F j x) (he : ∀ x ∈ limitHull T, ∀ i j : Fin 4, i≠0 → j≠0 → F i x=0 → F j x=0 → i=j) (p : Fin 4 → E) (hp : ∀ i,p i ∈ limitHull T) (hz : ∀ i,F i (p i)=0) (hpos : ∀ i j, i ≠ j → 0 < F j (p i)) (b : ℝ) (hb : ∀ i, F 0 (p i) ≤ b) (q : E) (hq : q ∈ limitHull T) (hh : b < F 0 q) : False := by
  have hS (k) : S.points k ∈ limitHull T := eqh ▸ subset_convexHull _ _ (mem_range_self _)
  choose w hw hs hf using fun i => reprHull S (eqh ▸ hp i)
  have supp (i k) (hk : 0 < w i k) : F i (S.points k) = 0 := by
    have hz' := hz i
    rw [hf i] at hz'
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hw i j) (hn _ (hS j) i))).mp hz' k (Finset.mem_univ _)
    exact (mul_eq_zero.mp h0).resolve_left hk.ne'
  have ex (i : Fin 4) : ∃ k, 0 < w i k ∧ (i≠0 → 0 < F 0 (S.points k)) := by
    by_cases hi : i=0
    · have ha : 0 < ∑ j,w i j := by rw [hs]; norm_num
      obtain ⟨k,hk⟩ := single_pos ha
      exact ⟨k,hk,fun h => False.elim (h hi)⟩
    · have ha := hpos i 0 hi
      rw [hf i] at ha
      obtain ⟨k,hk⟩ := single_pos ha
      exact ⟨k,pos_of_mul_pos_left hk (hn _ (hS k) 0),fun _ => pos_of_mul_pos_right hk (hw i k)⟩
  choose d hd hpz using ex
  have hinj : Function.Injective d := by
    intro i j hij
    have h1 := supp i (d i) (hd i)
    have h2 := supp j (d j) (hd j)
    rw [hij] at h1
    by_cases hi : i=0
    · subst i; by_contra H; exact (hpz j (Ne.symm H)).ne' h1
    by_cases hj : j=0
    · subst j; exact False.elim ((hpz i hi).ne' (hij ▸ h2))
    exact he _ (hS _) i j hi hj h1 h2
  have hsur := Finite.surjective_of_injective hinj
  have baseOnly (k) (hk : 0 < w 0 k) : k=d 0 := by
    obtain ⟨j,rfl⟩ := hsur k
    by_contra hj
    exact (hpz j (fun H => hj (congrArg d H))).ne' (supp 0 _ hk)
  have baseEq (j) : F j (p 0) = F j (S.points (d 0)) := (hf 0 (F j)).trans (uniqueness (hw 0) (hs 0) baseOnly _)
  have only (i k) (hk : 0 < w i k) : k=d i := by
    by_cases hi : i=0
    · subst i; exact baseOnly k hk
    obtain ⟨j,rfl⟩ := hsur k
    have h1 := supp i _ hk
    by_cases hj : j=0
    · subst j; exact False.elim ((hpos 0 i (Ne.symm hi)).ne' ((baseEq i).trans h1))
    exact congrArg d (he _ (hS _) j i hj hi (supp j _ (hd j)) h1)
  have hbV (k) : F 0 (S.points k) ≤ b := by
    obtain ⟨i,rfl⟩ := hsur k
    have h := (hf i (F 0)).trans (uniqueness (hw i) (hs i) (only i) _)
    exact h ▸ hb i
  have H : convexHull ℝ (range S.points) ⊆ (F 0) ⁻¹' Iic b := convexHull_min (by rintro _ ⟨j,rfl⟩;exact hbV j) ((convex_Iic _).affine_preimage _)
  exact hh.not_ge (H (eqh ▸ hq))
end Sliver
open Sliver
set_option maxHeartbeats 2000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_215068.main) := by
  intro all_shapes
  obtain ⟨T,G,hir,hg⟩ := Sliver.root
  obtain ⟨S,eqh,_⟩ := all_shapes T hir
  obtain ⟨C⟩ := canCut
  obtain ⟨hOK,h2,hr,hpos,hlo,hhi⟩ := certified
  let b : ℝ := ((84/100000:ℚ):ℝ)
  have init : Models G.f G start := by
    constructor
    · intro i k; rw [hg]; simp only [start,Has,pt]; split_ifs <;> norm_num
    · intro k j; rw [G.hf]; simp only [start,Has,pt]; split_ifs <;> norm_num
  have hm (i : Fin 4) (n : ℕ) (hn : n≤8) : ∃ H : Grad (branch C T i n), Models G.f H (steps start i n) := by
    induction n with
    | zero => exact ⟨G,init⟩
    | succ n ih =>
      obtain ⟨H,hH⟩ := ih (by omega)
      rw [branch,Function.iterate_succ_apply']
      exact stepModel hH (hOK i ⟨n,by omega⟩) i (C.spec _ i)
  have existsP (i : Fin 4) : ∃ p ∈ limitHull T, G.f i p=0 ∧ (∀ j,i≠j → 0<G.f j p) ∧ G.f 0 p ≤ b := by
    obtain ⟨H,hH⟩ := hm i 8 le_rfl
    obtain ⟨p,hp,hface⟩ := contact (branch C T i 8) i
    have he := inherit G H i (stays C T i 8) hface
    have ze := (he i).2 rfl
    have hb (k) := (he k).1.trans_le (encl hH (hOK i 8) p hp k)
    refine ⟨p,hull_sub T (fixgen C T i 8) hp,ze,fun j h => otherPos _ _ (gsum G p) hb i j ze (hpos i j h),?_⟩
    by_cases e : i=0
    · subst i;rw [ze];norm_num [b]
    · apply (hb 0).trans (le_of_lt ?_);dsimp only [b];exact_mod_cast hlo i e
  choose p hp hz hP hb using existsP
  let U := C.cut T 1
  let V := C.cut U 2
  obtain ⟨GU,hU⟩ := stepModel init (hOK 1 0) 1 (C.spec T 1)
  obtain ⟨GV,hV⟩ := stepModel hU (hOK 1 1) 2 (C.spec U 2)
  have hq : V ∈ generation T 2 := ⟨U,⟨T,rfl,1,C.spec T 1⟩,2,C.spec U 2⟩
  apply incompatible T S eqh G.f _ _ p hp hz hP b hb V.incenter (inner_gen T hq) ((show b<((cen (next (next start 1) 2) 0).l:ℝ) by dsimp only [b];exact_mod_cast hhi).trans_le (centersH hV h2 0).1)
  · intro x hx j
    exact gen_lower (G.f j) (fun k => by rw [G.hf];split_ifs <;> norm_num) x hx
  · intro x hx
    apply noPair _ _ (gsum G x) (encl init (hOK 0 0) x hx)
    intro k
    have H : 2*(((w start 0).u:ℝ)+(w start k).u)<1 := by exact_mod_cast hr k
    linarith