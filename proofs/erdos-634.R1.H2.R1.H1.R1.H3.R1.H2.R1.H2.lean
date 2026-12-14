import OMAReductions.R_erdos_634_R1_H2_R1_H1_R1_H3_R1_H2_R1

/-!
# Erdos 634, step R1.H2.R1.H1.R1.H3.R1.H2.R1.H2: notprime120 via Harries's flux proof

If an equilateral triangle is tiled by p copies of a triangle with angles (alpha, beta, 2*pi/3),
alpha not in Q * pi, and integer coprime side lengths (A', B', C') with p prime and p | A',
we derive a contradiction.

Method:
* Reuses the dissection / signed-direction flux (Dissection.flux_cancel, Dissection.adjConnected,
  
ankMap, Tri.four_detTri_sq_sym) and OMA.E634S bridge from the merged sibling step
  proofs/erdos-634.R1.H2.R1.H1.R1.H2.R1.H2.lean (Bonfioli / Beeson-Rosu, MIT / Apache-2.0).
* Implements J. P. Harries's Theorem (	heorem:abdividesX and corollary:abdividesN in Beeson,
  arXiv:1812.07014): for each integer m, the odd direction weight harriesPhi m extracts the
  coefficient of z^m in the Laurent-polynomial flux Phi(dT) = sum_i Phi(dT_i), yielding
  3 * X0 * delta_{m,0} = sum_i eps_i * ((A' - B') * delta_{m, k_i} + C' * delta_{m, k_i + eta_i}).
* Evaluating at u = -(A' - B') * C'^{-1} in (ZMod (3 * A' * B'))* vanishes on every tile
  since (A' - B')^2 - C'^2 = -3 * A' * B' = 0, giving A' * B' | X0, hence A' * B' | p.
* Combined with p | A' and p prime, this forces A' = p and B' = 1, contradicting
  C'^2 = p^2 + p + 1 (strictly between p^2 and (p + 1)^2).
-/
section
namespace Erdos634.SupportFace
open Finset
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem mem_convexHull_max (f : E →ₗ[ℝ] ℝ) (c : ℝ) (s : Finset E)
    (hle : ∀ v ∈ s, f v ≤ c) {x : E} (hx : x ∈ convexHull ℝ (s : Set E)) (hfx : f x = c) :
    x ∈ convexHull ℝ ((s.filter (fun v => f v = c) : Finset E) : Set E) := by
  classical
  rw [Finset.convexHull_eq] at hx
  obtain ⟨w, hw0, hw1, hcm⟩ := hx
  have hcomb : ∑ v ∈ s, w v • v = x := by
    rw [← hcm, Finset.centerMass_eq_of_sum_1 _ _ hw1]; rfl
  have hdef : ∑ v ∈ s, w v * (c - f v) = 0 := by
    have hfsum : ∑ v ∈ s, w v * f v = c := by
      have : f (∑ v ∈ s, w v • v) = ∑ v ∈ s, w v * f v := by
        rw [map_sum]; simp [map_smul, smul_eq_mul]
      rw [hcomb] at this; rw [← this, hfx]
    calc ∑ v ∈ s, w v * (c - f v)
        = (∑ v ∈ s, w v) * c - ∑ v ∈ s, w v * f v := by
          rw [Finset.sum_mul]; rw [← Finset.sum_sub_distrib]; ring_nf
          exact Finset.sum_congr rfl (fun v _ => by ring)
      _ = 0 := by rw [hw1, hfsum]; ring
  have hterm : ∀ v ∈ s, w v * (c - f v) = 0 := by
    refine (Finset.sum_eq_zero_iff_of_nonneg ?_).mp hdef
    intro v hv
    exact mul_nonneg (hw0 v hv) (by linarith [hle v hv])
  have hsupp : ∀ v ∈ s, w v ≠ 0 → f v = c := by
    intro v hv hne
    rcases mul_eq_zero.mp (hterm v hv) with h | h
    · exact absurd h hne
    · linarith
  have hzero : ∀ v ∈ s, v ∉ s.filter (fun v => f v = c) → w v = 0 := by
    intro v hv hnot
    by_contra hne
    exact hnot (Finset.mem_filter.mpr ⟨hv, hsupp v hv hne⟩)
  have hsub : s.filter (fun v => f v = c) ⊆ s := Finset.filter_subset _ _
  have hsum1 : ∑ v ∈ s.filter (fun v => f v = c), w v = 1 := by
    rw [Finset.sum_subset hsub hzero]; exact hw1
  rw [Finset.convexHull_eq]
  refine ⟨w, ?_, hsum1, ?_⟩
  · intro v hv; exact hw0 v (Finset.mem_filter.mp hv).1
  · rw [Finset.centerMass_eq_of_sum_1 _ _ hsum1]
    have : ∑ v ∈ s.filter (fun v => f v = c), w v • id v = ∑ v ∈ s, w v • v := by
      refine Finset.sum_subset hsub ?_
      intro v hv hnot; simp [hzero v hv hnot]
    rw [this]; exact hcomb
theorem contact_eq_face (f : E →ₗ[ℝ] ℝ) (c : ℝ) (s : Finset E)
    (hle : ∀ v ∈ s, f v ≤ c) :
    {x ∈ convexHull ℝ (s : Set E) | f x = c}
      = convexHull ℝ ((s.filter (fun v => f v = c) : Finset E) : Set E) := by
  classical
  ext x
  constructor
  · rintro ⟨hx, hfx⟩
    exact mem_convexHull_max f c s hle hx hfx
  · intro hx
    have hsub : ((s.filter (fun v => f v = c) : Finset E) : Set E) ⊆ (s : Set E) := by
      intro v hv; exact (Finset.mem_filter.mp hv).1
    refine ⟨convexHull_mono hsub hx, ?_⟩
    have : convexHull ℝ ((s.filter (fun v => f v = c) : Finset E) : Set E) ⊆ {y | f y = c} := by
      refine convexHull_min ?_ ?_
      · intro v hv; exact (Finset.mem_filter.mp hv).2
      · intro a ha b hb ta tb hta htb htab
        simp only [Set.mem_setOf_eq] at *
        rw [map_add, map_smul, map_smul, ha, hb, smul_eq_mul, smul_eq_mul]
        linear_combination c * htab
    exact this hx
end Erdos634.SupportFace
end

section
namespace Erdos634.SegmentDense
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private noncomputable def par (x b : E) (t : ℝ) : E := (1 - t) • x + t • b
private theorem par_mem_segment {x b : E} {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    par x b t ∈ segment ℝ x b := by
  rw [segment_eq_image]
  exact ⟨t, ht, rfl⟩
private theorem par_dist {x b : E} (t : ℝ) : ‖par x b t - x‖ = |t| * ‖b - x‖ := by
  have : par x b t - x = t • (b - x) := by
    simp only [par, smul_sub, sub_smul, one_smul]; abel
  rw [this, norm_smul, Real.norm_eq_abs]
private theorem par_injOn {x b : E} (hxb : x ≠ b) : Function.Injective (par x b) := by
  intro s t hst
  have h : (s - t) • (b - x) = 0 := by
    have : par x b s - par x b t = (s - t) • (b - x) := by
      simp only [par, smul_sub, sub_smul, one_smul]; abel
    rw [← this, hst, sub_self]
  rcases smul_eq_zero.mp h with h1 | h2
  · linarith [sub_eq_zero.mp (by linarith [h1] : s - t = 0)]
  · exact absurd (sub_eq_zero.mp h2).symm hxb
theorem subset_closure_diff_finite {a b : E} (hab : a ≠ b) {F : Set E} (hF : F.Finite) :
    segment ℝ a b ⊆ closure (segment ℝ a b \ F) := by
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨p, hp, hxp⟩ : ∃ p, p ∈ ({a, b} : Set E) ∧ x ≠ p := by
    by_cases h : x = a
    · exact ⟨b, by simp, by rw [h]; exact hab⟩
    · exact ⟨a, by simp, h⟩
  have hpmem : p ∈ segment ℝ a b := by
    rcases hp with h | h
    · rw [h]; exact left_mem_segment ℝ a b
    · rw [h]; exact right_mem_segment ℝ a b
  have hseg : segment ℝ x p ⊆ segment ℝ a b :=
    (convex_segment a b).segment_subset hx hpmem
  have hnorm : 0 < ‖p - x‖ := by
    rw [norm_pos_iff]
    exact sub_ne_zero.mpr (Ne.symm hxp)
  set δ : ℝ := min 1 (ε / (2 * ‖p - x‖)) with hδdef
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hinf : (Set.Ioo (0:ℝ) δ).Infinite := Set.Ioo_infinite hδ
  have himg : ((par x p) '' Set.Ioo (0:ℝ) δ).Infinite :=
    hinf.image ((par_injOn hxp).injOn)
  obtain ⟨y, hy, hyF⟩ := (himg.diff hF).nonempty
  obtain ⟨t, ht, rfl⟩ := hy
  refine ⟨par x p t, ⟨hseg (par_mem_segment ⟨le_of_lt ht.1, le_trans (le_of_lt ht.2) (min_le_left _ _)⟩), hyF⟩, ?_⟩
  rw [dist_comm, dist_eq_norm, par_dist, abs_of_pos ht.1]
  have h1 : t < ε / (2 * ‖p - x‖) := lt_of_lt_of_le ht.2 (min_le_right _ _)
  calc t * ‖p - x‖ < (ε / (2 * ‖p - x‖)) * ‖p - x‖ := by
        exact mul_lt_mul_of_pos_right h1 hnorm
    _ = ε / 2 := by field_simp
    _ < ε := by linarith
end Erdos634.SegmentDense
end

section
open scoped ENNReal
namespace Erdos634.Geometry
open MeasureTheory Set
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)
structure Tri where
  pts : Fin 3 → Plane
  indep : AffineIndependent ℝ pts
namespace Tri
def carrier (T : Tri) : Set Plane := convexHull ℝ (Set.range T.pts)
theorem convex (T : Tri) : Convex ℝ T.carrier := convex_convexHull ℝ _
theorem isCompact (T : Tri) : IsCompact T.carrier :=
  (Set.finite_range _).isCompact_convexHull ℝ
theorem measurableSet (T : Tri) : MeasurableSet T.carrier := T.isCompact.measurableSet
theorem nullMeasurableSet (T : Tri) : NullMeasurableSet T.carrier volume :=
  T.measurableSet.nullMeasurableSet
theorem volume_frontier (T : Tri) : volume (frontier T.carrier) = 0 :=
  T.convex.addHaar_frontier volume
theorem affineSpan_eq_top (T : Tri) : affineSpan ℝ T.carrier = ⊤ := by
  have h : affineSpan ℝ T.carrier = affineSpan ℝ (Set.range T.pts) :=
    affineSpan_convexHull _
  rw [h]
  exact T.indep.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)
theorem interior_nonempty (T : Tri) : (interior T.carrier).Nonempty :=
  T.convex.interior_nonempty_iff_affineSpan_eq_top.mpr T.affineSpan_eq_top
theorem volume_pos (T : Tri) : 0 < volume T.carrier :=
  (isOpen_interior.measure_pos volume T.interior_nonempty).trans_le
    (measure_mono interior_subset)
theorem volume_ne_top (T : Tri) : volume T.carrier ≠ ⊤ := T.isCompact.measure_lt_top.ne
end Tri
structure Dissection (N : ℕ) where
  target : Tri
  tile : Fin N → Tri
  covers : (⋃ i, (tile i).carrier) = target.carrier
  interiors_disjoint :
    Pairwise fun i j => Disjoint (interior (tile i).carrier) (interior (tile j).carrier)
namespace Dissection
variable {N : ℕ}
theorem aedisjoint (D : Dissection N) {i j : Fin N} (hij : i ≠ j) :
    AEDisjoint volume (D.tile i).carrier (D.tile j).carrier := by
  have hsub : (D.tile i).carrier ∩ (D.tile j).carrier ⊆
      frontier (D.tile i).carrier ∪ frontier (D.tile j).carrier := by
    rintro x ⟨hxi, hxj⟩
    by_cases h1 : x ∈ interior (D.tile i).carrier
    · by_cases h2 : x ∈ interior (D.tile j).carrier
      · exfalso
        have hd : Disjoint (interior (D.tile i).carrier) (interior (D.tile j).carrier) :=
          D.interiors_disjoint hij
        exact Set.disjoint_left.mp hd h1 h2
      · exact Or.inr ⟨subset_closure hxj, h2⟩
    · exact Or.inl ⟨subset_closure hxi, h1⟩
  refine measure_mono_null hsub ?_
  exact measure_union_null (D.tile i).volume_frontier (D.tile j).volume_frontier
theorem volume_target (D : Dissection N) :
    volume D.target.carrier = ∑ i, volume (D.tile i).carrier := by
  have h := measure_biUnion_finset₀ (μ := volume)
    (s := (Finset.univ : Finset (Fin N))) (f := fun i => (D.tile i).carrier)
    (fun _ _ _ _ hij => D.aedisjoint hij)
    (fun i _ => (D.tile i).nullMeasurableSet)
  have hU : (⋃ i ∈ (Finset.univ : Finset (Fin N)), (D.tile i).carrier) = D.target.carrier := by
    rw [← D.covers]; simp
  rw [hU] at h
  exact h
theorem volume_target_of_congruent (D : Dissection N) (v : ℝ≥0∞)
    (hv : ∀ i, volume (D.tile i).carrier = v) :
    volume D.target.carrier = (N : ℝ≥0∞) * v := by
  rw [D.volume_target]
  simp [hv]
theorem pos (D : Dissection N) : 0 < N := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h
    have hz := D.volume_target
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hz
    exact absurd hz D.target.volume_pos.ne'
  · exact h
end Dissection
noncomputable def cornerAngle (p q r : Plane) : ℝ :=
  EuclideanGeometry.angle (V := Plane) p q r
theorem cornerAngle_sum (T : Tri) :
    cornerAngle (T.pts 1) (T.pts 0) (T.pts 2)
      + cornerAngle (T.pts 2) (T.pts 1) (T.pts 0)
      + cornerAngle (T.pts 0) (T.pts 2) (T.pts 1) = Real.pi := by
  have h10 : T.pts 1 ≠ T.pts 0 := by
    intro h
    have : (1 : Fin 3) = 0 := T.indep.injective h
    exact absurd this (by decide)
  have key := EuclideanGeometry.angle_add_angle_add_angle_eq_pi
    (V := Plane) (p₁ := T.pts 0) (p₂ := T.pts 1) (T.pts 2) h10
  unfold cornerAngle
  rw [EuclideanGeometry.angle_comm (V := Plane) (T.pts 1) (T.pts 0) (T.pts 2),
      EuclideanGeometry.angle_comm (V := Plane) (T.pts 2) (T.pts 1) (T.pts 0),
      EuclideanGeometry.angle_comm (V := Plane) (T.pts 0) (T.pts 2) (T.pts 1)]
  linarith [key]
def HasEdgeChains {N : ℕ} (D : Dissection N) (edgeOf : Fin N → Fin 3 → Set Plane) : Prop :=
  ∀ i : Fin 3, ∃ (part : Finset (Fin N × Fin 3)),
    (⋃ e ∈ part, edgeOf e.1 e.2) = segment ℝ (D.target.pts i) (D.target.pts (i + 1))
def Tri.edge (T : Tri) (i : Fin 3) : Set Plane := segment ℝ (T.pts i) (T.pts (i + 1))
theorem tile_contact_face (T : Tri) (f : Plane →ₗ[ℝ] ℝ) (c : ℝ)
    (hle : ∀ x ∈ T.carrier, f x ≤ c) :
    {x ∈ T.carrier | f x = c}
      = convexHull ℝ (((Finset.univ.image T.pts).filter (fun v => f v = c) : Finset Plane) :
          Set Plane) := by
  classical
  have hmem : ∀ v ∈ (Finset.univ.image T.pts), f v ≤ c := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact hle _ (subset_convexHull ℝ _ ⟨i, rfl⟩)
  have hcar : T.carrier = convexHull ℝ ((Finset.univ.image T.pts : Finset Plane) : Set Plane) := by
    rw [Tri.carrier]; congr 1
    ext x; constructor
    · rintro ⟨i, rfl⟩; exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    · intro hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      exact ⟨i, rfl⟩
  rw [hcar]
  exact Erdos634.SupportFace.contact_eq_face f c _ hmem
theorem two_vertices_on_line (T : Tri) (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) (hf : f ≠ 0)
    (hall : ∀ i, f (T.pts i) = c) : False := by
  have hsub : T.carrier ⊆ {x | f x = c} := by
    rw [Tri.carrier]
    refine convexHull_min ?_ ?_
    · rintro x ⟨i, rfl⟩; exact hall i
    · intro a ha b hb ta tb hta htb htab
      simp only [Set.mem_setOf_eq] at *
      rw [map_add, map_smul, map_smul, ha, hb, smul_eq_mul, smul_eq_mul]
      linear_combination c * htab
  obtain ⟨x, hx⟩ := T.interior_nonempty
  have hxc : f x = c := hsub (interior_subset hx)
  obtain ⟨y, hy⟩ : ∃ y, f y ≠ 0 := by
    by_contra h
    push_neg at h
    exact hf (LinearMap.ext fun z => by simp [h z])
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  set t : ℝ := ε / (2 * ‖y‖) with ht
  have hynorm : 0 < ‖y‖ := by
    rcases eq_or_ne y 0 with rfl | hy0
    · simp at hy
    · exact norm_pos_iff.mpr hy0
  have htpos : 0 < t := by positivity
  have hdist : dist (x + t • y) x = t * ‖y‖ := by
    rw [dist_eq_norm]
    have hxy : x + t • y - x = t • y := by abel
    rw [hxy, norm_smul, Real.norm_eq_abs, abs_of_pos htpos]
  have hmemball : x + t • y ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, hdist]
    have hhalf : t * ‖y‖ = ε / 2 := by rw [ht]; field_simp
    rw [hhalf]; linarith
  have : f (x + t • y) = c := hsub (interior_subset (hball hmemball))
  rw [map_add, map_smul, hxc, smul_eq_mul] at this
  have : t * f y = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h (ne_of_gt htpos)
  · exact hy h
theorem tile_subset_target (D : Dissection N) (j : Fin N) :
    (D.tile j).carrier ⊆ D.target.carrier := by
  rw [← D.covers]; exact Set.subset_iUnion (fun i => (D.tile i).carrier) j
theorem Tri.isClosed_edge (T : Tri) (k : Fin 3) : IsClosed (T.edge k) := by
  have hc : IsCompact (T.edge k) := by
    rw [Tri.edge, segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  exact hc.isClosed
theorem Tri.pair_eq_edge (T : Tri) {p q : Fin 3} (hpq : p ≠ q) :
    ∃ k, segment ℝ (T.pts p) (T.pts q) = T.edge k := by
  simp only [Tri.edge]
  fin_cases p <;> fin_cases q <;> simp_all <;>
    [ exact ⟨0, rfl⟩;
      exact ⟨2, segment_symm ℝ _ _⟩;
      exact ⟨0, segment_symm ℝ _ _⟩;
      exact ⟨1, rfl⟩;
      exact ⟨2, rfl⟩;
      exact ⟨1, segment_symm ℝ _ _⟩ ]
noncomputable def Tri.basis (T : Tri) : AffineBasis (Fin 3) ℝ Plane :=
  AffineBasis.mk T.pts T.indep (by
    have := T.affineSpan_eq_top
    rwa [Tri.carrier, affineSpan_convexHull] at this)
theorem exists_supporting (T : Tri) (i : Fin 3) :
    ∃ (f : Plane →ₗ[ℝ] ℝ) (c : ℝ), f ≠ 0 ∧ (∀ x ∈ T.carrier, f x ≤ c) ∧
      f (T.pts i) = c ∧ f (T.pts (i + 1)) = c ∧ f (T.pts (i + 2)) < c := by
  classical
  set g : Plane →ᵃ[ℝ] ℝ := T.basis.coord (i + 2) with hg
  have hdecomp : ∀ x, g x = g.linear x + g 0 := by
    intro x; simpa using congrFun (AffineMap.decomp g) x
  have hb : ∀ j, g (T.pts j) = if i + 2 = j then 1 else 0 := by
    intro j; exact AffineBasis.coord_apply T.basis (i + 2) j
  have hne1 : i + 2 ≠ i := by fin_cases i <;> decide
  have hne2 : i + 2 ≠ i + 1 := by fin_cases i <;> decide
  have h0 : g (T.pts i) = 0 := by rw [hb]; simp [hne1]
  have h1 : g (T.pts (i + 1)) = 0 := by rw [hb]; simp [hne2]
  have h2 : g (T.pts (i + 2)) = 1 := by rw [hb]; simp
  have hnonneg : ∀ j, (0:ℝ) ≤ g (T.pts j) := by
    intro j; rw [hb]; split <;> norm_num
  refine ⟨-g.linear, g 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro hzero
    have hlin0 : g.linear = 0 := by
      have := congrArg Neg.neg hzero; simpa using this
    have ha := hdecomp (T.pts i)
    have hc := hdecomp (T.pts (i + 2))
    rw [hlin0] at ha hc
    simp only [LinearMap.zero_apply, zero_add] at ha hc
    rw [h0] at ha; rw [h2] at hc
    linarith
  · intro x hx
    rw [Tri.carrier] at hx
    show x ∈ {y : Plane | (-g.linear) y ≤ g 0}
    refine convexHull_min ?_ ?_ hx
    · rintro y ⟨j, rfl⟩
      simp only [Set.mem_setOf_eq, LinearMap.neg_apply]
      linarith [hdecomp (T.pts j), hnonneg j]
    · intro a ha b hb ta tb hta htb htab
      simp only [Set.mem_setOf_eq, LinearMap.neg_apply] at ha hb ⊢
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have key : -(ta * g.linear a + tb * g.linear b)
               = ta * (-g.linear a) + tb * (-g.linear b) := by ring
      rw [key]
      calc ta * (-g.linear a) + tb * (-g.linear b)
          ≤ ta * g 0 + tb * g 0 :=
            add_le_add (mul_le_mul_of_nonneg_left ha hta) (mul_le_mul_of_nonneg_left hb htb)
        _ = g 0 := by rw [← add_mul, htab, one_mul]
  · simp only [LinearMap.neg_apply]; linarith [hdecomp (T.pts i), h0]
  · simp only [LinearMap.neg_apply]; linarith [hdecomp (T.pts (i + 1)), h1]
  · simp only [LinearMap.neg_apply]; linarith [hdecomp (T.pts (i + 2)), h2]
theorem contact_is_edge (T : Tri) (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) (hf : f ≠ 0)
    (hle : ∀ x ∈ T.carrier, f x ≤ c) {x : Plane} (hx : x ∈ T.carrier) (hfx : f x = c)
    (hxv : ∀ k, x ≠ T.pts k) :
    ∃ k, {y ∈ T.carrier | f y = c} = T.edge k := by
  classical
  set V : Finset (Fin 3) := Finset.univ.filter (fun k => f (T.pts k) = c) with hV
  have himg : (((Finset.univ.image T.pts).filter (fun v => f v = c) : Finset Plane) : Set Plane)
            = T.pts '' (V : Set (Fin 3)) := by
    ext v
    constructor
    · intro hv
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_image] at hv
      obtain ⟨⟨k, _, hk⟩, hfv⟩ := hv
      refine ⟨k, ?_, hk⟩
      rw [Finset.mem_coe, hV, Finset.mem_filter]
      exact ⟨Finset.mem_univ k, by rw [hk]; exact hfv⟩
    · rintro ⟨k, hkV, rfl⟩
      rw [Finset.mem_coe, hV, Finset.mem_filter] at hkV
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_image]
      exact ⟨⟨k, Finset.mem_univ k, rfl⟩, hkV.2⟩
  have hcontact : {y ∈ T.carrier | f y = c} = convexHull ℝ (T.pts '' (V : Set (Fin 3))) := by
    rw [tile_contact_face T f c hle, himg]
  have hxc : x ∈ convexHull ℝ (T.pts '' (V : Set (Fin 3))) := by
    rw [← hcontact]; exact ⟨hx, hfx⟩
  have hcard3 : V.card ≤ 3 := by
    have := Finset.card_le_card (Finset.subset_univ V)
    simpa using this
  interval_cases h : V.card
  · 
    rw [Finset.card_eq_zero] at h
    rw [h] at hxc; simp at hxc
  · 
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp h
    rw [hk] at hxc
    simp only [Finset.coe_singleton, Set.image_singleton, convexHull_singleton,
      Set.mem_singleton_iff] at hxc
    exact absurd hxc (hxv k)
  · 
    obtain ⟨p, q, hpq, hV2⟩ := Finset.card_eq_two.mp h
    obtain ⟨k, hk⟩ := T.pair_eq_edge hpq
    refine ⟨k, ?_⟩
    rw [hcontact, hV2]
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]
    rw [convexHull_pair, hk]
  · 
    exfalso
    have hall : ∀ k, f (T.pts k) = c := by
      intro k
      have hmem : k ∈ V := by
        have : V = Finset.univ := Finset.eq_univ_of_card V (by simpa using h)
        rw [this]; exact Finset.mem_univ k
      simpa [hV, Finset.mem_filter] using hmem
    exact two_vertices_on_line T f c hf hall
theorem target_contact_side (T : Tri) (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) {i : Fin 3}
    (hle : ∀ x ∈ T.carrier, f x ≤ c) (hi : f (T.pts i) = c) (hi1 : f (T.pts (i + 1)) = c)
    (hi2 : f (T.pts (i + 2)) < c) :
    {x ∈ T.carrier | f x = c} = segment ℝ (T.pts i) (T.pts (i + 1)) := by
  classical
  set V : Finset (Fin 3) := Finset.univ.filter (fun k => f (T.pts k) = c) with hV
  have hexh : ∀ k : Fin 3, k = i ∨ k = i + 1 ∨ k = i + 2 := by
    intro k; fin_cases i <;> fin_cases k <;> decide
  have hVeq : V = {i, i + 1} := by
    apply Finset.Subset.antisymm
    · intro k hk
      rw [hV, Finset.mem_filter] at hk
      rcases hexh k with rfl | rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · exact absurd hk.2 (by linarith)
    · intro k hk
      rw [hV, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · exact hi
      · rw [Finset.mem_singleton.mp hk']; exact hi1
  have himg : (((Finset.univ.image T.pts).filter (fun v => f v = c) : Finset Plane) : Set Plane)
            = T.pts '' (V : Set (Fin 3)) := by
    ext v
    constructor
    · intro hv
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_image] at hv
      obtain ⟨⟨k, _, hk⟩, hfv⟩ := hv
      refine ⟨k, ?_, hk⟩
      rw [Finset.mem_coe, hV, Finset.mem_filter]
      exact ⟨Finset.mem_univ k, by rw [hk]; exact hfv⟩
    · rintro ⟨k, hkV, rfl⟩
      rw [Finset.mem_coe, hV, Finset.mem_filter] at hkV
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_image]
      exact ⟨⟨k, Finset.mem_univ k, rfl⟩, hkV.2⟩
  rw [tile_contact_face T f c hle, himg, hVeq]
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]
  rw [convexHull_pair]
theorem hasEdgeChains_edge (D : Dissection N) :
    HasEdgeChains D (fun j k => (D.tile j).edge k) := by
  classical
  intro i
  obtain ⟨f, c, hf, hle, hi, hi1, hi2⟩ := exists_supporting D.target i
  set S : Set Plane := segment ℝ (D.target.pts i) (D.target.pts (i + 1)) with hSdef
  have hS : {x ∈ D.target.carrier | f x = c} = S :=
    target_contact_side D.target f c hle hi hi1 hi2
  set part : Finset (Fin N × Fin 3) :=
    Finset.univ.filter (fun e : Fin N × Fin 3 => (D.tile e.1).edge e.2 ⊆ S) with hpart
  refine ⟨part, ?_⟩
  apply Set.Subset.antisymm
  · 
    intro x hx
    obtain ⟨e, he, hxe⟩ := Set.mem_iUnion₂.mp hx
    have : (D.tile e.1).edge e.2 ⊆ S := by
      rw [hpart, Finset.mem_filter] at he; exact he.2
    exact this hxe
  · 
    have hFfin : (Set.range fun (jk : Fin N × Fin 3) => (D.tile jk.1).pts jk.2).Finite :=
      Set.finite_range _
    have hUclosed : IsClosed (⋃ e ∈ part, (D.tile e.1).edge e.2) :=
      Set.Finite.isClosed_biUnion (Finset.finite_toSet part)
        (fun e _ => (D.tile e.1).isClosed_edge e.2)
    have hnd : D.target.pts i ≠ D.target.pts (i + 1) := by
      intro h
      have hij : i = i + 1 := D.target.indep.injective h
      fin_cases i <;> exact absurd hij (by decide)
    have hkey : S \ (Set.range fun (jk : Fin N × Fin 3) => (D.tile jk.1).pts jk.2)
              ⊆ ⋃ e ∈ part, (D.tile e.1).edge e.2 := by
      rintro x ⟨hxS, hxF⟩
      have hxt : x ∈ D.target.carrier ∧ f x = c := by rw [← hS] at hxS; exact hxS
      obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp (by rw [D.covers]; exact hxt.1)
      have hlej : ∀ y ∈ (D.tile j).carrier, f y ≤ c :=
        fun y hy => hle y (tile_subset_target D j hy)
      have hxv : ∀ k, x ≠ (D.tile j).pts k := by
        intro k hk; exact hxF ⟨(j, k), hk.symm⟩
      obtain ⟨k, hk⟩ := contact_is_edge (D.tile j) f c hf hlej hxj hxt.2 hxv
      have hsub : (D.tile j).edge k ⊆ S := by
        rw [← hk, ← hS]
        rintro y ⟨hy1, hy2⟩
        exact ⟨tile_subset_target D j hy1, hy2⟩
      refine Set.mem_iUnion₂.mpr ⟨(j, k), ?_, ?_⟩
      · rw [hpart, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hsub⟩
      · rw [← hk]; exact ⟨hxj, hxt.2⟩
    calc S ⊆ closure (S \ (Set.range fun (jk : Fin N × Fin 3) => (D.tile jk.1).pts jk.2)) :=
          Erdos634.SegmentDense.subset_closure_diff_finite hnd hFfin
      _ ⊆ closure (⋃ e ∈ part, (D.tile e.1).edge e.2) := closure_mono hkey
      _ = _ := hUclosed.closure_eq
theorem Tri.hausdorff_edge (T : Tri) (k : Fin 3) :
    (MeasureTheory.Measure.hausdorffMeasure 1) (T.edge k) = edist (T.pts k) (T.pts (k + 1)) := by
  rw [Tri.edge]
  exact MeasureTheory.hausdorffMeasure_segment _ _
theorem Tri.carrier_eq_nonneg_coord (T : Tri) :
    T.carrier = {y | ∀ i, 0 ≤ T.basis.coord i y} := by
  have h : Set.range T.pts = Set.range (T.basis : Fin 3 → Plane) := rfl
  rw [Tri.carrier, h]
  exact T.basis.convexHull_eq_nonneg_coord
theorem Tri.inter_ball_eq_halfplane (T : Tri) (k : Fin 3) {x : Plane}
    (h1 : 0 < T.basis.coord (k + 1) x) (h2 : 0 < T.basis.coord (k + 2) x) :
    ∃ r > 0, T.carrier ∩ Metric.ball x r
           = {y | 0 ≤ T.basis.coord k y} ∩ Metric.ball x r := by
  have hfin : ∀ j i : Fin 3, i = j ∨ i = j + 1 ∨ i = j + 2 := by decide
  have hc1 : Continuous (T.basis.coord (k + 1)) := AffineMap.continuous_of_finiteDimensional _
  have hc2 : Continuous (T.basis.coord (k + 2)) := AffineMap.continuous_of_finiteDimensional _
  have hopen : IsOpen {y | 0 < T.basis.coord (k + 1) y ∧ 0 < T.basis.coord (k + 2) y} :=
    (isOpen_lt continuous_const hc1).inter (isOpen_lt continuous_const hc2)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen x ⟨h1, h2⟩
  refine ⟨r, hr, ?_⟩
  ext y
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, T.carrier_eq_nonneg_coord]
  constructor
  · rintro ⟨hy, hyb⟩; exact ⟨hy k, hyb⟩
  · rintro ⟨hyk, hyb⟩
    refine ⟨fun i => ?_, hyb⟩
    obtain ⟨hp1, hp2⟩ := hball hyb
    rcases hfin k i with rfl | rfl | rfl
    · exact hyk
    · exact hp1.le
    · exact hp2.le
theorem Tri.ball_subset_of_pos (T : Tri) {x : Plane}
    (hpos : ∀ i, 0 < T.basis.coord i x) :
    ∃ r > 0, Metric.ball x r ⊆ T.carrier := by
  have hopen : IsOpen {y : Plane | ∀ i, 0 < T.basis.coord i y} := by
    have : {y : Plane | ∀ i, 0 < T.basis.coord i y} = ⋂ i, {y | 0 < T.basis.coord i y} := by
      ext y; simp [Set.mem_iInter]
    rw [this]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const (AffineMap.continuous_of_finiteDimensional _)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen x hpos
  refine ⟨r, hr, fun y hy => ?_⟩
  rw [T.carrier_eq_nonneg_coord]
  exact fun i => (hball hy i).le
theorem Tri.ball_disjoint_of_neg (T : Tri) {x : Plane} {k : Fin 3}
    (hneg : T.basis.coord k x < 0) :
    ∃ r > 0, Metric.ball x r ∩ T.carrier = ∅ := by
  have hopen : IsOpen {y : Plane | T.basis.coord k y < 0} :=
    isOpen_lt (AffineMap.continuous_of_finiteDimensional _) continuous_const
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen x hneg
  refine ⟨r, hr, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
  rintro y ⟨hy1, hy2⟩
  rw [T.carrier_eq_nonneg_coord] at hy2
  exact absurd (hy2 k) (not_le.mpr (hball hy1))
theorem volume_halfspace_inter_ball (L : Plane →ₗ[ℝ] ℝ) (hL : L ≠ 0) (r : ℝ) :
    2 * volume ({v : Plane | 0 ≤ L v} ∩ Metric.ball 0 r) = volume (Metric.ball (0 : Plane) r) := by
  classical
  have hcont : Continuous L := L.continuous_of_finiteDimensional
  set A : Set Plane := {v | 0 ≤ L v} ∩ Metric.ball 0 r with hAdef
  set B : Set Plane := {v | L v ≤ 0} ∩ Metric.ball 0 r with hBdef
  have hBmeas : MeasurableSet B :=
    ((isClosed_le hcont continuous_const).measurableSet).inter Metric.isOpen_ball.measurableSet
  have hBA : B = (fun v : Plane => (-1 : ℝ) • v) ⁻¹' A := by
    ext v
    simp only [hAdef, hBdef, Set.mem_preimage, Set.mem_inter_iff, Set.mem_setOf_eq,
      Metric.mem_ball, dist_zero_right, neg_one_smul, map_neg, norm_neg, neg_nonneg]
  have hvolB : volume B = volume A := by
    rw [hBA, Measure.addHaar_preimage_smul volume (by norm_num : (-1 : ℝ) ≠ 0)]
    simp
  have hunion : A ∪ B = Metric.ball (0 : Plane) r := by
    ext v
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    · intro hv
      rcases le_total (0 : ℝ) (L v) with h | h
      · exact Or.inl ⟨h, hv⟩
      · exact Or.inr ⟨h, hv⟩
  have hker : LinearMap.ker L ≠ ⊤ := fun h => hL (LinearMap.ker_eq_top.mp h)
  have hinter : volume (A ∩ B) = 0 := by
    refine measure_mono_null (fun v hv => ?_) (Measure.addHaar_submodule volume _ hker)
    exact le_antisymm hv.2.1 hv.1.1
  have hie := measure_union_add_inter (μ := volume) A hBmeas
  rw [hunion, hinter, hvolB, add_zero] at hie
  rw [hie, two_mul]
theorem volume_halfplane_inter_ball_at (g : Plane →ᵃ[ℝ] ℝ) (hL : g.linear ≠ 0)
    {x : Plane} (hx : g x = 0) (r : ℝ) :
    2 * volume ({y : Plane | 0 ≤ g y} ∩ Metric.ball x r) = volume (Metric.ball x r) := by
  have hg : ∀ v : Plane, g (x + v) = g.linear v := by
    intro v
    have h := g.map_vadd x v
    simpa [add_comm, hx] using h
  have hballpre : (fun v : Plane => x + v) ⁻¹' Metric.ball x r = Metric.ball 0 r := by
    ext v; simp [Metric.mem_ball, dist_eq_norm, dist_zero_right]
  have hpre : (fun v : Plane => x + v) ⁻¹' ({y : Plane | 0 ≤ g y} ∩ Metric.ball x r)
            = {v : Plane | 0 ≤ g.linear v} ∩ Metric.ball 0 r := by
    rw [Set.preimage_inter, hballpre]
    congr 1
    ext v; simp only [Set.mem_preimage, Set.mem_setOf_eq, hg]
  calc 2 * volume ({y : Plane | 0 ≤ g y} ∩ Metric.ball x r)
      = 2 * volume ((fun v : Plane => x + v) ⁻¹' ({y : Plane | 0 ≤ g y} ∩ Metric.ball x r)) := by
        rw [measure_preimage_add]
    _ = 2 * volume ({v : Plane | 0 ≤ g.linear v} ∩ Metric.ball 0 r) := by rw [hpre]
    _ = volume (Metric.ball (0 : Plane) r) := volume_halfspace_inter_ball _ hL r
    _ = volume (Metric.ball x r) := by rw [← hballpre, measure_preimage_add]
theorem Tri.coord_linear_ne_zero (T : Tri) (k : Fin 3) : (T.basis.coord k).linear ≠ 0 := by
  intro h
  have hne : ∀ j : Fin 3, j ≠ j + 1 := by decide
  have e1 : T.basis.coord k (T.pts k) = 1 := T.basis.coord_apply_eq k
  have e2 : T.basis.coord k (T.pts (k + 1)) = 0 := T.basis.coord_apply_ne (hne k)
  have hdiff : T.basis.coord k (T.pts k) - T.basis.coord k (T.pts (k + 1)) = 0 := by
    have hv := (T.basis.coord k).linearMap_vsub (T.pts k) (T.pts (k + 1))
    rw [h] at hv
    simpa using hv.symm
  rw [e1, e2] at hdiff
  norm_num at hdiff
theorem inter_ball_mono {A B : Set Plane} {x : Plane} {r : ℝ}
    (h : A ∩ Metric.ball x r = B ∩ Metric.ball x r) {r' : ℝ} (hr' : r' ≤ r) :
    A ∩ Metric.ball x r' = B ∩ Metric.ball x r' := by
  have hsub : Metric.ball x r' ⊆ Metric.ball x r := Metric.ball_subset_ball hr'
  ext y
  simp only [Set.mem_inter_iff]
  constructor
  · rintro ⟨hy, hb⟩; exact ⟨((Set.ext_iff.mp h y).mp ⟨hy, hsub hb⟩).1, hb⟩
  · rintro ⟨hy, hb⟩; exact ⟨((Set.ext_iff.mp h y).mpr ⟨hy, hsub hb⟩).1, hb⟩
theorem Tri.volume_inter_ball_edge (T : Tri) (k : Fin 3) {x : Plane}
    (h0 : T.basis.coord k x = 0)
    (h1 : 0 < T.basis.coord (k + 1) x) (h2 : 0 < T.basis.coord (k + 2) x) :
    ∃ r > 0, ∀ r', 0 < r' → r' ≤ r →
      2 * volume (T.carrier ∩ Metric.ball x r') = volume (Metric.ball x r') := by
  obtain ⟨r, hr, hEq⟩ := T.inter_ball_eq_halfplane k h1 h2
  refine ⟨r, hr, fun r' _ hle => ?_⟩
  rw [inter_ball_mono hEq hle]
  exact volume_halfplane_inter_ball_at (T.basis.coord k) (T.coord_linear_ne_zero k) h0 r'
theorem Tri.volume_inter_ball_interior (T : Tri) {x : Plane}
    (hpos : ∀ i, 0 < T.basis.coord i x) :
    ∃ r > 0, ∀ r', 0 < r' → r' ≤ r →
      volume (T.carrier ∩ Metric.ball x r') = volume (Metric.ball x r') := by
  obtain ⟨r, hr, hsub⟩ := T.ball_subset_of_pos hpos
  refine ⟨r, hr, fun r' _ hle => ?_⟩
  congr 1
  exact Set.inter_eq_self_of_subset_right
    (fun y hy => hsub (Metric.ball_subset_ball hle hy))
theorem Tri.volume_inter_ball_exterior (T : Tri) {x : Plane} {k : Fin 3}
    (hneg : T.basis.coord k x < 0) :
    ∃ r > 0, ∀ r', 0 < r' → r' ≤ r →
      volume (T.carrier ∩ Metric.ball x r') = 0 := by
  obtain ⟨r, hr, hemp⟩ := T.ball_disjoint_of_neg hneg
  refine ⟨r, hr, fun r' _ hle => ?_⟩
  have : T.carrier ∩ Metric.ball x r' = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro y ⟨hy1, hy2⟩
    have : y ∈ Metric.ball x r ∩ T.carrier := ⟨Metric.ball_subset_ball hle hy2, hy1⟩
    rw [hemp] at this
    exact this
  rw [this, measure_empty]
theorem Dissection.volume_ball_eq_sum {N : ℕ} (D : Dissection N) {x : Plane} {r : ℝ}
    (hball : Metric.ball x r ⊆ D.target.carrier) :
    volume (Metric.ball x r) = ∑ i, volume ((D.tile i).carrier ∩ Metric.ball x r) := by
  have h := measure_biUnion_finset₀ (μ := volume)
    (s := (Finset.univ : Finset (Fin N)))
    (f := fun i => (D.tile i).carrier ∩ Metric.ball x r)
    (fun i _ j _ hij => measure_mono_null
      (Set.inter_subset_inter Set.inter_subset_left Set.inter_subset_left) (D.aedisjoint hij))
    (fun i _ => ((D.tile i).nullMeasurableSet).inter
      Metric.isOpen_ball.measurableSet.nullMeasurableSet)
  have hU : (⋃ i ∈ (Finset.univ : Finset (Fin N)), ((D.tile i).carrier ∩ Metric.ball x r))
          = Metric.ball x r := by
    simp only [Finset.mem_univ, Set.iUnion_true]
    rw [← Set.iUnion_inter, D.covers]
    exact Set.inter_eq_self_of_subset_right hball
  rw [hU] at h
  exact h
theorem local_degree_eq {V : ℝ≥0∞} (hV0 : V ≠ 0) (hVt : V ≠ ⊤) {k m : ℕ}
    (h : (k : ℝ≥0∞) * V + (m : ℝ≥0∞) * (2 * V) = 2 * V) :
    k + 2 * m = 2 := by
  have hcast : ((k + 2 * m : ℕ) : ℝ≥0∞) * V = ((2 : ℕ) : ℝ≥0∞) * V := by
    push_cast
    rw [← h]; ring
  exact_mod_cast (ENNReal.mul_left_inj hV0 hVt).mp hcast
theorem local_degree_two {k m : ℕ} (hk : 1 ≤ k) (h : k + 2 * m = 2) : k = 2 ∧ m = 0 := by
  omega
theorem Tri.eq_vertex_of_two_coords_zero (T : Tri) {x : Plane} {j k : Fin 3} (hjk : j ≠ k)
    (hj : T.basis.coord j x = 0) (hk : T.basis.coord k x = 0) :
    ∃ m, x = T.pts m := by
  classical
  have key : ∀ u v : Fin 3, u ≠ v →
      ∃ m : Fin 3, m ≠ u ∧ m ≠ v ∧ ∀ b : Fin 3, b ≠ m → b = u ∨ b = v := by decide
  obtain ⟨m, hmj, hmk, hall⟩ := key j k hjk
  have hzero : ∀ b : Fin 3, b ≠ m → T.basis.coord b x = 0 := by
    intro b hb; rcases hall b hb with rfl | rfl
    · exact hj
    · exact hk
  have hm : T.basis.coord m x = 1 := by
    rw [← T.basis.sum_coord_apply_eq_one x]
    exact (Finset.sum_eq_single_of_mem m (Finset.mem_univ m)
      (fun b _ hb => hzero b hb)).symm
  refine ⟨m, T.basis.ext_elem (fun i => ?_)⟩
  by_cases hi : i = m
  · rw [hi, hm]; exact (T.basis.coord_apply_eq m).symm
  · rw [hzero i hi]; exact (T.basis.coord_apply_ne hi).symm
theorem Tri.classify (T : Tri) {x : Plane} (hx : ∀ k, x ≠ T.pts k) :
    (∀ i, 0 < T.basis.coord i x)
  ∨ (∃ k, T.basis.coord k x = 0 ∧ ∀ j, j ≠ k → 0 < T.basis.coord j x)
  ∨ (∃ k, T.basis.coord k x < 0) := by
  classical
  by_cases hneg : ∃ k, T.basis.coord k x < 0
  · exact Or.inr (Or.inr hneg)
  push_neg at hneg
  by_cases hpos : ∀ i, 0 < T.basis.coord i x
  · exact Or.inl hpos
  push_neg at hpos
  obtain ⟨k, hk⟩ := hpos
  have hk0 : T.basis.coord k x = 0 := le_antisymm hk (hneg k)
  refine Or.inr (Or.inl ⟨k, hk0, fun j hj => ?_⟩)
  rcases (hneg j).lt_or_eq with h | h
  · exact h
  · 
    exact absurd (T.eq_vertex_of_two_coords_zero hj h.symm hk0) (by
      rintro ⟨m, rfl⟩; exact hx m rfl)
theorem exists_common_radius {N : ℕ} (hN : 0 < N) (f : Fin N → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ r > 0, ∀ i, r ≤ f i := by
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  refine ⟨Finset.univ.inf' hne f, ?_, fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩
  rw [gt_iff_lt, Finset.lt_inf'_iff]
  exact fun i _ => hf i
theorem Dissection.local_balance {N : ℕ} (D : Dissection N) {x : Plane} {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball x r ⊆ D.target.carrier)
    (E I : Finset (Fin N)) (hdisj : Disjoint E I)
    (hE : ∀ i ∈ E, 2 * volume ((D.tile i).carrier ∩ Metric.ball x r) = volume (Metric.ball x r))
    (hI : ∀ i ∈ I, volume ((D.tile i).carrier ∩ Metric.ball x r) = volume (Metric.ball x r))
    (hrest : ∀ i ∈ (Finset.univ : Finset (Fin N)), i ∉ E ∪ I →
      volume ((D.tile i).carrier ∩ Metric.ball x r) = 0)
    (hEne : E.Nonempty) :
    E.card = 2 ∧ I.card = 0 := by
  classical
  set V : ℝ≥0∞ := volume (Metric.ball x r) with hV
  have hV0 : V ≠ 0 := (Metric.measure_ball_pos volume x hr).ne'
  have hVt : V ≠ ⊤ := measure_ball_lt_top.ne
  have hsum : ∑ i ∈ E ∪ I, volume ((D.tile i).carrier ∩ Metric.ball x r) = V := by
    rw [Finset.sum_subset (Finset.subset_univ (E ∪ I)) hrest]
    exact (D.volume_ball_eq_sum hball).symm
  have hsplit : ∑ i ∈ E ∪ I, volume ((D.tile i).carrier ∩ Metric.ball x r)
      = (∑ i ∈ E, volume ((D.tile i).carrier ∩ Metric.ball x r))
        + ∑ i ∈ I, volume ((D.tile i).carrier ∩ Metric.ball x r) :=
    Finset.sum_union hdisj
  have hEsum : 2 * ∑ i ∈ E, volume ((D.tile i).carrier ∩ Metric.ball x r) = (E.card : ℝ≥0∞) * V := by
    rw [Finset.mul_sum, Finset.sum_congr rfl hE, Finset.sum_const, nsmul_eq_mul]
  have hIsum : ∑ i ∈ I, volume ((D.tile i).carrier ∩ Metric.ball x r) = (I.card : ℝ≥0∞) * V := by
    rw [Finset.sum_congr rfl hI, Finset.sum_const, nsmul_eq_mul]
  rw [hsplit] at hsum
  have hkey : (E.card : ℝ≥0∞) * V + (I.card : ℝ≥0∞) * (2 * V) = 2 * V := by
    have h1 : (I.card : ℝ≥0∞) * (2 * V) = 2 * ((I.card : ℝ≥0∞) * V) := by ring
    rw [h1, ← hEsum, ← hIsum, ← mul_add, hsum]
  have hcount : E.card + 2 * I.card = 2 := local_degree_eq hV0 hVt hkey
  exact local_degree_two (Finset.card_pos.mpr hEne) hcount
def OnEdge {N : ℕ} (D : Dissection N) (x : Plane) (i : Fin N) : Prop :=
  ∃ k, (D.tile i).basis.coord k x = 0 ∧ ∀ j, j ≠ k → 0 < (D.tile i).basis.coord j x
def Inside {N : ℕ} (D : Dissection N) (x : Plane) (i : Fin N) : Prop :=
  ∀ j, 0 < (D.tile i).basis.coord j x
theorem Dissection.local_contribution {N : ℕ} (D : Dissection N) {x : Plane} (i : Fin N)
    (hxv : ∀ k, x ≠ (D.tile i).pts k) :
    ∃ ri > 0, ∀ r', 0 < r' → r' ≤ ri →
      (OnEdge D x i →
        2 * volume ((D.tile i).carrier ∩ Metric.ball x r') = volume (Metric.ball x r'))
    ∧ (Inside D x i →
        volume ((D.tile i).carrier ∩ Metric.ball x r') = volume (Metric.ball x r'))
    ∧ (¬ OnEdge D x i → ¬ Inside D x i →
        volume ((D.tile i).carrier ∩ Metric.ball x r') = 0) := by
  classical
  rcases (D.tile i).classify hxv with hpos | ⟨k, hk0, hkpos⟩ | ⟨k, hkneg⟩
  · 
    obtain ⟨r, hr, h⟩ := (D.tile i).volume_inter_ball_interior hpos
    refine ⟨r, hr, fun r' h1 h2 => ⟨fun hE => ?_, fun _ => h r' h1 h2, fun _ hI => absurd hpos hI⟩⟩
    obtain ⟨m, hm, -⟩ := hE
    exact absurd hm (ne_of_gt (hpos m))
  · 
    have hne : ∀ j : Fin 3, j + 1 ≠ j ∧ j + 2 ≠ j := by decide
    obtain ⟨r, hr, h⟩ := (D.tile i).volume_inter_ball_edge k hk0
      (hkpos _ (hne k).1) (hkpos _ (hne k).2)
    refine ⟨r, hr, fun r' h1 h2 => ⟨fun _ => h r' h1 h2, fun hI => ?_, fun hE _ => ?_⟩⟩
    · exact absurd hk0 (ne_of_gt (hI k))
    · exact absurd ⟨k, hk0, hkpos⟩ hE
  · 
    obtain ⟨r, hr, h⟩ := (D.tile i).volume_inter_ball_exterior hkneg
    refine ⟨r, hr, fun r' h1 h2 => ⟨fun hE => ?_, fun hI => ?_, fun _ _ => h r' h1 h2⟩⟩
    · obtain ⟨m, hm, hrest⟩ := hE
      by_cases hmk : k = m
      · rw [hmk] at hkneg; exact absurd hm (ne_of_lt hkneg)
      · exact absurd (hrest k hmk) (not_lt.mpr hkneg.le)
    · exact absurd (hI k) (not_lt.mpr hkneg.le)
open scoped Classical in
theorem Dissection.two_tiles_at_edge_point {N : ℕ} (D : Dissection N) (hN : 0 < N) {x : Plane}
    (hxv : ∀ i k, x ≠ (D.tile i).pts k)
    {R : ℝ} (hR : 0 < R) (hRt : Metric.ball x R ⊆ D.target.carrier)
    (hEne : (Finset.univ.filter (fun i => OnEdge D x i)).Nonempty) :
    (Finset.univ.filter (fun i => OnEdge D x i)).card = 2
      ∧ (Finset.univ.filter (fun i => Inside D x i)).card = 0 := by
  classical
  choose ri hri hcontrib using fun i => D.local_contribution i (hxv i)
  obtain ⟨r0, hr0, hr0le⟩ := exists_common_radius hN ri hri
  refine D.local_balance (x := x) (r := min R r0) (lt_min hR hr0) ?_ _ _ ?_ ?_ ?_ ?_ hEne
  · exact (Metric.ball_subset_ball (min_le_left _ _)).trans hRt
  · 
    rw [Finset.disjoint_left]
    intro i hiE hiI
    obtain ⟨m, hm, -⟩ := (Finset.mem_filter.mp hiE).2
    exact absurd hm (ne_of_gt ((Finset.mem_filter.mp hiI).2 m))
  · exact fun i hi => (hcontrib i _ (lt_min hR hr0)
      ((min_le_right R r0).trans (hr0le i))).1 (Finset.mem_filter.mp hi).2
  · exact fun i hi => (hcontrib i _ (lt_min hR hr0)
      ((min_le_right R r0).trans (hr0le i))).2.1 (Finset.mem_filter.mp hi).2
  · intro i _ hi
    rw [Finset.mem_union, not_or] at hi
    exact (hcontrib i _ (lt_min hR hr0) ((min_le_right R r0).trans (hr0le i))).2.2
      (fun h => hi.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
      (fun h => hi.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
noncomputable def Tri.det (T : Tri) : ℝ :=
  (T.pts 1 - T.pts 0) 0 * (T.pts 2 - T.pts 0) 1 - (T.pts 1 - T.pts 0) 1 * (T.pts 2 - T.pts 0) 0
noncomputable def Tri.leftDir (T : Tri) (k : Fin 3) : Plane :=
  if 0 < T.det then T.pts (k + 1) - T.pts k else T.pts k - T.pts (k + 1)
theorem Tri.leftDir_ne_zero (T : Tri) (k : Fin 3) : T.leftDir k ≠ 0 := by
  have hsucc : ∀ j : Fin 3, j ≠ j + 1 := by decide
  have hne : T.pts k ≠ T.pts (k + 1) := fun h => hsucc k (T.indep.injective h)
  unfold Tri.leftDir
  split
  · exact sub_ne_zero.mpr (Ne.symm hne)
  · exact sub_ne_zero.mpr hne
def cross (u v : Plane) : ℝ := u 0 * v 1 - u 1 * v 0
@[simp] theorem cross_neg_left (u v : Plane) : cross (-u) v = - cross u v := by
  simp only [cross]; simp; ring
@[simp] theorem cross_self (u : Plane) : cross u u = 0 := by simp only [cross]; ring
@[simp] theorem cross_zero_right (u : Plane) : cross u 0 = 0 := by simp only [cross]; simp
theorem cross_add_right (u v w : Plane) : cross u (v + w) = cross u v + cross u w := by
  simp only [cross]; simp; ring
theorem cross_smul_right (t : ℝ) (u v : Plane) : cross u (t • v) = t * cross u v := by
  simp only [cross]; simp; ring
theorem cross_sum_right {n : ℕ} (u : Plane) (g : Fin n → Plane) :
    cross u (∑ i, g i) = ∑ i, cross u (g i) := by
  classical
  induction n with
  | zero => simp
  | succ m ih =>
      rw [Fin.sum_univ_castSucc, cross_add_right, ih, Fin.sum_univ_castSucc]
theorem Tri.det_cyclic (T : Tri) (k : Fin 3) :
    cross (T.pts (k + 1) - T.pts k) (T.pts (k + 2) - T.pts k) = T.det := by
  fin_cases k <;> simp [cross, Tri.det] <;> ring
theorem Tri.coord_mul_det (T : Tri) (k : Fin 3) (y : Plane) :
    T.basis.coord (k + 2) y * T.det = cross (T.pts (k + 1) - T.pts k) (y - T.pts k) := by
  have hsum : ∑ i, T.basis.coord i y = 1 := T.basis.sum_coord_apply_eq_one y
  have hy : ∑ i, T.basis.coord i y • T.pts i = y := T.basis.linear_combination_coord_eq_self y
  have hdec : y - T.pts k = ∑ i, T.basis.coord i y • (T.pts i - T.pts k) := by
    simp only [smul_sub, Finset.sum_sub_distrib, hy, ← Finset.sum_smul, hsum, one_smul]
  rw [hdec, cross_sum_right]
  have hk   : cross (T.pts (k + 1) - T.pts k) (T.pts k - T.pts k) = 0 := by simp
  have hk1  : cross (T.pts (k + 1) - T.pts k) (T.pts (k + 1) - T.pts k) = 0 := cross_self _
  have hk2  := T.det_cyclic k
  have hfin : ∀ j : Fin 3, j = k ∨ j = k + 1 ∨ j = k + 2 := by
    have : ∀ u v : Fin 3, v = u ∨ v = u + 1 ∨ v = u + 2 := by decide
    exact fun j => this k j
  rw [Finset.sum_eq_single (k + 2)]
  · rw [cross_smul_right, hk2]
  · intro j _ hj
    rcases hfin j with rfl | rfl | rfl
    · rw [cross_smul_right, hk, mul_zero]
    · rw [cross_smul_right, hk1, mul_zero]
    · exact absurd rfl hj
  · intro h; exact absurd (Finset.mem_univ _) h
theorem Tri.leftDir_eq_or (T : Tri) (k : Fin 3) :
    T.leftDir k = T.pts (k + 1) - T.pts k ∨ T.leftDir k = -(T.pts (k + 1) - T.pts k) := by
  unfold Tri.leftDir; split
  · exact Or.inl rfl
  · right; abel
theorem Tri.det_ne_zero (T : Tri) : T.det ≠ 0 := by
  intro h
  have hall : ∀ w : Plane, cross (T.pts 1 - T.pts 0) w = 0 := by
    intro w
    have hid := T.coord_mul_det 0 (T.pts 0 + w)
    simp only [h, mul_zero, add_sub_cancel_left] at hid
    exact hid.symm
  have h0 : (T.pts 1 - T.pts 0) 0 = 0 := by
    have hw := hall (EuclideanSpace.single 1 (1 : ℝ))
    simpa [cross] using hw
  have h1 : (T.pts 1 - T.pts 0) 1 = 0 := by
    have hw := hall (EuclideanSpace.single 0 (1 : ℝ))
    simp [cross] at hw
    simp only [PiLp.sub_apply]
    linarith
  have hzero : T.pts 1 - T.pts 0 = 0 := by
    ext i; fin_cases i
    · simpa using h0
    · simpa using h1
  have hne : (0 : Fin 3) ≠ 1 := by decide
  exact hne (T.indep.injective (sub_eq_zero.mp hzero).symm)
theorem Tri.interior_left_of_leftDir (T : Tri) (k : Fin 3) {y : Plane}
    (hy : ∀ i, 0 < T.basis.coord i y) :
    0 < cross (T.leftDir k) (y - T.pts k) := by
  have hdet : T.det ≠ 0 := T.det_ne_zero
  have hid := T.coord_mul_det k y
  have hc : 0 < T.basis.coord (k + 2) y := hy _
  unfold Tri.leftDir
  split
  · rename_i hpos
    rw [← hid]; exact mul_pos hc hpos
  · rename_i hnpos
    have hneg : T.det < 0 := lt_of_le_of_ne (not_lt.mp hnpos) hdet
    have hflip : T.pts k - T.pts (k + 1) = -(T.pts (k + 1) - T.pts k) := (neg_sub _ _).symm
    rw [hflip, cross_neg_left, ← hid]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg hc hneg)
def Dir : Type := {v : Plane // ‖v‖ = 1}
def Dir.neg (d : Dir) : Dir := ⟨-d.1, by rw [norm_neg]; exact d.2⟩
theorem Dir.neg_involutive : Function.Involutive Dir.neg := by
  intro d; apply Subtype.ext; simp [Dir.neg]
noncomputable def Tri.leftUnit (T : Tri) (k : Fin 3) : Dir :=
  ⟨‖T.leftDir k‖⁻¹ • T.leftDir k, by
    rw [norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (T.leftDir_ne_zero k))⟩
theorem proportional_of_ker_le (f g : Plane →ₗ[ℝ] ℝ) (hf : f ≠ 0)
    (h : ∀ v, f v = 0 → g v = 0) : ∃ c : ℝ, ∀ w, g w = c * f w := by
  obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hf (LinearMap.ext fun w => by simpa using hcon w)
  refine ⟨g v / f v, fun w => ?_⟩
  have hker : f (w - (f w / f v) • v) = 0 := by
    simp [map_sub, map_smul, smul_eq_mul]
    field_simp
    ring
  have := h _ hker
  simp only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at this
  rw [this]
  field_simp
theorem proportional_of_disjoint_pos (L₁ L₂ : Plane →ₗ[ℝ] ℝ) (h₁ : L₁ ≠ 0) (h₂ : L₂ ≠ 0)
    (hdisj : ∀ v, ¬(0 < L₁ v ∧ 0 < L₂ v)) :
    ∃ c : ℝ, c < 0 ∧ ∀ v, L₂ v = c * L₁ v := by
  obtain ⟨u, hu⟩ : ∃ u, 0 < L₁ u := by
    obtain ⟨w, hw⟩ : ∃ w, L₁ w ≠ 0 := by
      by_contra hc; push_neg at hc
      exact h₁ (LinearMap.ext fun w => by simpa using hc w)
    rcases lt_or_gt_of_ne hw with hneg | hpos
    · exact ⟨-w, by simpa using hneg⟩
    · exact ⟨w, hpos⟩
  have hker : ∀ v, L₁ v = 0 → L₂ v = 0 := by
    intro v hv
    by_contra hne
    obtain ⟨v', hv1, hv2⟩ : ∃ v', L₁ v' = 0 ∧ 0 < L₂ v' := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨-v, by simpa using hv, by simpa using hlt⟩
      · exact ⟨v, hv, hgt⟩
    by_cases hpos : 0 ≤ L₂ u
    · refine hdisj (u + v') ⟨?_, ?_⟩
      · rw [map_add, hv1, add_zero]; exact hu
      · rw [map_add]; linarith
    · have hnegu : L₂ u < 0 := not_le.mp hpos
      have hepos : 0 < L₂ v' / (-2 * L₂ u) := div_pos hv2 (by linarith)
      refine hdisj ((L₂ v' / (-2 * L₂ u)) • u + v') ⟨?_, ?_⟩
      · rw [map_add, map_smul, hv1, smul_eq_mul, add_zero]
        exact mul_pos hepos hu
      · rw [map_add, map_smul, smul_eq_mul]
        have hune : L₂ u ≠ 0 := ne_of_lt hnegu
        have hcalc : L₂ v' / (-2 * L₂ u) * L₂ u = -(L₂ v') / 2 := by
          field_simp
        rw [hcalc]; linarith
  obtain ⟨c, hc⟩ := proportional_of_ker_le L₁ L₂ h₁ hker
  have hcne : c ≠ 0 := by
    intro h; subst h
    exact h₂ (LinearMap.ext fun v => by simpa using hc v)
  refine ⟨c, ?_, hc⟩
  rcases lt_or_gt_of_ne hcne with hlt | hgt
  · exact hlt
  · exact absurd ⟨hu, by rw [hc u]; exact mul_pos hgt hu⟩ (hdisj u)
theorem Tri.mem_interior_of_cross_pos (T : Tri) {x : Plane} {m : Fin 3}
    (hm : T.basis.coord m x = 0) (hother : ∀ j, j ≠ m → 0 < T.basis.coord j x)
    {v : Plane} (hv : 0 < cross (T.leftDir (m + 1)) v) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → x + ε • v ∈ interior T.carrier := by
  have hidx : (m + 1) + 2 = m := by fin_cases m <;> rfl
  set w : Plane := T.pts ((m + 1) + 1) - T.pts (m + 1) with hw
  have hcoord : ∀ ε : ℝ, T.basis.coord m (x + ε • v) * T.det = ε * cross w v := by
    intro ε
    have h1 := T.coord_mul_det (m + 1) (x + ε • v)
    have h2 := T.coord_mul_det (m + 1) x
    rw [hidx] at h1 h2
    rw [hm, zero_mul] at h2
    have hsplit : x + ε • v - T.pts (m + 1) = (x - T.pts (m + 1)) + ε • v := by abel
    rw [hsplit, cross_add_right, cross_smul_right, ← hw, ← h2, zero_add] at h1
    exact h1
  have hvne : v ≠ 0 := by rintro rfl; simp at hv
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hvne
  have hmpos : ∀ ε : ℝ, 0 < ε → 0 < T.basis.coord m (x + ε • v) := by
    intro ε hε
    have hdet := T.det_ne_zero
    rcases lt_or_gt_of_ne hdet with hneg | hpos
    · have hlv : T.leftDir (m + 1) = -w := by
        unfold Tri.leftDir; rw [if_neg (not_lt.mpr hneg.le), hw]; abel
      rw [hlv, cross_neg_left] at hv
      have hcw : cross w v < 0 := by linarith
      have := hcoord ε
      nlinarith [mul_pos hε (neg_pos.mpr hcw)]
    · have hlv : T.leftDir (m + 1) = w := by
        unfold Tri.leftDir; rw [if_pos hpos, hw]
      rw [hlv] at hv
      have := hcoord ε
      nlinarith [mul_pos hε hv]
  have hopen : IsOpen {y : Plane | ∀ j, j ≠ m → 0 < T.basis.coord j y} := by
    have heq : {y : Plane | ∀ j, j ≠ m → 0 < T.basis.coord j y}
        = ⋂ j : Fin 3, {y : Plane | j ≠ m → 0 < T.basis.coord j y} := by
      ext y; simp [Set.mem_iInter]
    rw [heq]
    refine isOpen_iInter_of_finite fun j => ?_
    by_cases hj : j = m
    · have : {y : Plane | j ≠ m → 0 < T.basis.coord j y} = Set.univ := by ext y; simp [hj]
      rw [this]; exact isOpen_univ
    · have : {y : Plane | j ≠ m → 0 < T.basis.coord j y} = {y | 0 < T.basis.coord j y} := by
        ext y; simp [hj]
      rw [this]
      exact isOpen_lt continuous_const (AffineMap.continuous_of_finiteDimensional _)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen x hother
  refine ⟨r / ‖v‖, div_pos hr hvpos, fun ε hε hlt => ?_⟩
  have hin : x + ε • v ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : x + ε • v - x = ε • v := by abel
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    calc ε * ‖v‖ < (r / ‖v‖) * ‖v‖ := by
          exact mul_lt_mul_of_pos_right hlt hvpos
      _ = r := div_mul_cancel₀ r (ne_of_gt hvpos)
  have hallpos : ∀ j, 0 < T.basis.coord j (x + ε • v) := by
    intro j
    by_cases hj : j = m
    · rw [hj]; exact hmpos ε hε
    · exact hball hin j hj
  obtain ⟨ρ, hρ, hρsub⟩ := T.ball_subset_of_pos hallpos
  exact mem_interior.mpr ⟨Metric.ball (x + ε • v) ρ, hρsub, Metric.isOpen_ball,
    Metric.mem_ball_self hρ⟩
theorem Dissection.cross_disjoint_of_onEdge {N : ℕ} (D : Dissection N)
    {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂) {x : Plane} {m₁ m₂ : Fin 3}
    (hm₁ : (D.tile i₁).basis.coord m₁ x = 0)
    (ho₁ : ∀ j, j ≠ m₁ → 0 < (D.tile i₁).basis.coord j x)
    (hm₂ : (D.tile i₂).basis.coord m₂ x = 0)
    (ho₂ : ∀ j, j ≠ m₂ → 0 < (D.tile i₂).basis.coord j x)
    (v : Plane) :
    ¬(0 < cross ((D.tile i₁).leftDir (m₁ + 1)) v
      ∧ 0 < cross ((D.tile i₂).leftDir (m₂ + 1)) v) := by
  rintro ⟨hv₁, hv₂⟩
  obtain ⟨ε₁, hε₁, h₁⟩ := (D.tile i₁).mem_interior_of_cross_pos hm₁ ho₁ hv₁
  obtain ⟨ε₂, hε₂, h₂⟩ := (D.tile i₂).mem_interior_of_cross_pos hm₂ ho₂ hv₂
  set ε := min ε₁ ε₂ / 2 with hεdef
  have hεpos : 0 < ε := by
    rw [hεdef]; exact half_pos (lt_min hε₁ hε₂)
  have hlt₁ : ε < ε₁ := by
    rw [hεdef]; have := min_le_left ε₁ ε₂; linarith
  have hlt₂ : ε < ε₂ := by
    rw [hεdef]; have := min_le_right ε₁ ε₂; linarith
  exact Set.disjoint_left.mp (D.interiors_disjoint hne)
    (h₁ ε hεpos hlt₁) (h₂ ε hεpos hlt₂)
noncomputable def crossL (u : Plane) : Plane →ₗ[ℝ] ℝ where
  toFun := cross u
  map_add' := cross_add_right u
  map_smul' := fun t v => cross_smul_right t u v
@[simp] theorem crossL_apply (u v : Plane) : crossL u v = cross u v := rfl
theorem eq_zero_of_cross_eq_zero {u : Plane} (h : ∀ v, cross u v = 0) : u = 0 := by
  have h0 : u 0 = 0 := by
    have := h (EuclideanSpace.single 1 (1 : ℝ)); simpa [cross] using this
  have h1 : u 1 = 0 := by
    have := h (EuclideanSpace.single 0 (1 : ℝ))
    simp [cross] at this
    linarith
  ext i; fin_cases i
  · simpa using h0
  · simpa using h1
theorem crossL_ne_zero {u : Plane} (hu : u ≠ 0) : crossL u ≠ 0 := by
  intro h
  exact hu (eq_zero_of_cross_eq_zero fun v => by
    have := LinearMap.congr_fun h v; simpa using this)
theorem Dissection.leftDir_antiparallel {N : ℕ} (D : Dissection N)
    {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂) {x : Plane} {m₁ m₂ : Fin 3}
    (hm₁ : (D.tile i₁).basis.coord m₁ x = 0)
    (ho₁ : ∀ j, j ≠ m₁ → 0 < (D.tile i₁).basis.coord j x)
    (hm₂ : (D.tile i₂).basis.coord m₂ x = 0)
    (ho₂ : ∀ j, j ≠ m₂ → 0 < (D.tile i₂).basis.coord j x) :
    ∃ c : ℝ, c < 0 ∧ (D.tile i₂).leftDir (m₂ + 1) = c • (D.tile i₁).leftDir (m₁ + 1) := by
  obtain ⟨c, hcneg, hc⟩ := proportional_of_disjoint_pos
    (crossL ((D.tile i₁).leftDir (m₁ + 1))) (crossL ((D.tile i₂).leftDir (m₂ + 1)))
    (crossL_ne_zero ((D.tile i₁).leftDir_ne_zero _))
    (crossL_ne_zero ((D.tile i₂).leftDir_ne_zero _))
    (fun v => by
      simpa using D.cross_disjoint_of_onEdge hne hm₁ ho₁ hm₂ ho₂ v)
  refine ⟨c, hcneg, ?_⟩
  have hzero : ∀ v, cross ((D.tile i₂).leftDir (m₂ + 1) - c • (D.tile i₁).leftDir (m₁ + 1)) v = 0 := by
    intro v
    have h1 : cross ((D.tile i₂).leftDir (m₂ + 1)) v = c * cross ((D.tile i₁).leftDir (m₁ + 1)) v := by
      simpa using hc v
    simp only [cross, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    simp only [cross] at h1
    linarith [h1]
  exact sub_eq_zero.mp (eq_zero_of_cross_eq_zero hzero)
theorem exists_second_of_card_two {α : Type*} {s : Finset α} (h : s.card = 2) (a : α) :
    ∃ b ∈ s, b ≠ a :=
  Finset.exists_mem_ne (by omega) a
theorem Dissection.second_tile_at_edge_point {N : ℕ} (D : Dissection N) (hN : 0 < N) {x : Plane}
    (hxv : ∀ i k, x ≠ (D.tile i).pts k)
    {R : ℝ} (hR : 0 < R) (hRt : Metric.ball x R ⊆ D.target.carrier)
    {i₀ : Fin N} (hi₀ : OnEdge D x i₀) :
    ∃ i₁, i₁ ≠ i₀ ∧ OnEdge D x i₁ := by
  classical
  have hmem : i₀ ∈ Finset.univ.filter (fun i => OnEdge D x i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩
  have hcard := (D.two_tiles_at_edge_point hN hxv hR hRt ⟨i₀, hmem⟩).1
  obtain ⟨i₁, hi₁mem, hne⟩ := exists_second_of_card_two hcard i₀
  exact ⟨i₁, hne, (Finset.mem_filter.mp hi₁mem).2⟩
noncomputable def Dissection.dirSet {N : ℕ} (D : Dissection N) (d : Dir) : Set Plane :=
  (⋃ i : Fin N, ⋃ k : Fin 3, ⋃ (_ : (D.tile i).leftUnit k = d), (D.tile i).edge k)
    ∩ interior D.target.carrier
theorem Dissection.mem_dirSet {N : ℕ} (D : Dissection N) (d : Dir) {x : Plane}
    (hx : x ∈ D.dirSet d) :
    ∃ i k, (D.tile i).leftUnit k = d ∧ x ∈ (D.tile i).edge k := by
  obtain ⟨hu, -⟩ := hx
  simp only [Set.mem_iUnion] at hu
  obtain ⟨i, k, hik, hmem⟩ := hu
  exact ⟨i, k, hik, hmem⟩
theorem Tri.edge_subset_carrier (T : Tri) (k : Fin 3) : T.edge k ⊆ T.carrier := by
  refine (convex_convexHull ℝ _).segment_subset ?_ ?_ <;>
    exact subset_convexHull ℝ _ ⟨_, rfl⟩
theorem Tri.coord_eq_zero_of_mem_edge (T : Tri) (k : Fin 3) {x : Plane} (hx : x ∈ T.edge k) :
    T.basis.coord (k + 2) x = 0 := by
  have hne1 : (k + 2) ≠ k := by fin_cases k <;> decide
  have hne2 : (k + 2) ≠ (k + 1) := by fin_cases k <;> decide
  have hconv : Convex ℝ ((T.basis.coord (k + 2)) ⁻¹' {(0 : ℝ)}) :=
    (convex_singleton (0 : ℝ)).affine_preimage _
  have hb : ∀ i : Fin 3, T.pts i = (T.basis : Fin 3 → Plane) i := fun _ => rfl
  refine hconv.segment_subset ?_ ?_ hx
  · simp only [Set.mem_preimage, Set.mem_singleton_iff, hb, AffineBasis.coord_apply]
    simp [hne1]
  · simp only [Set.mem_preimage, Set.mem_singleton_iff, hb, AffineBasis.coord_apply]
    simp [hne2]
theorem Tri.onEdge_data (T : Tri) {k : Fin 3} {x : Plane} (hx : x ∈ T.edge k)
    (hxv : ∀ m, x ≠ T.pts m) :
    T.basis.coord (k + 2) x = 0 ∧ ∀ j, j ≠ k + 2 → 0 < T.basis.coord j x := by
  refine ⟨T.coord_eq_zero_of_mem_edge k hx, fun j hj => ?_⟩
  have hnn : 0 ≤ T.basis.coord j x := by
    have := T.edge_subset_carrier k hx
    rw [T.carrier_eq_nonneg_coord] at this; exact this j
  refine lt_of_le_of_ne hnn (Ne.symm fun hzero => ?_)
  obtain ⟨m, hm⟩ := T.eq_vertex_of_two_coords_zero hj hzero (T.coord_eq_zero_of_mem_edge k hx)
  exact hxv m hm
theorem Tri.mem_edge_of_coord_zero (T : Tri) {m : Fin 3} {x : Plane}
    (hm : T.basis.coord m x = 0) (ho : ∀ j, j ≠ m → 0 < T.basis.coord j x) :
    x ∈ T.edge (m + 1) := by
  have hsum := T.basis.sum_coord_apply_eq_one x
  have hcomb := T.basis.linear_combination_coord_eq_self x
  have h1 : (m + 1) ≠ m := by fin_cases m <;> decide
  have h2 : (m + 2) ≠ m := by fin_cases m <;> decide
  refine ⟨T.basis.coord (m + 1) x, T.basis.coord (m + 1 + 1) x,
    (ho _ h1).le, ?_, ?_, ?_⟩
  · have : (m + 1 + 1) = m + 2 := by fin_cases m <;> rfl
    rw [this]; exact (ho _ h2).le
  · have hthree : ∀ c : Fin 3 → ℝ, ∑ i, c i = c m + c (m + 1) + c (m + 1 + 1) := by
      intro c; fin_cases m <;> simp [Fin.sum_univ_three] <;> ring
    rw [hthree] at hsum; rw [hm, zero_add] at hsum; exact hsum
  · have hthree : ∀ c : Fin 3 → Plane, ∑ i, c i = c m + c (m + 1) + c (m + 1 + 1) := by
      intro c; fin_cases m <;> simp [Fin.sum_univ_three] <;> abel
    rw [hthree] at hcomb
    have hb : ∀ i, T.basis i = T.pts i := fun _ => rfl
    simpa [hm, zero_smul, hb] using hcomb
theorem unit_smul_of_neg {u v : Plane} {c : ℝ} (hc : c < 0) (hu : u ≠ 0) (hv : v = c • u) :
    ‖v‖⁻¹ • v = -(‖u‖⁻¹ • u) := by
  have hun : (0 : ℝ) < ‖u‖ := norm_pos_iff.mpr hu
  have hcne : c ≠ 0 := ne_of_lt hc
  have hune : ‖u‖ ≠ 0 := ne_of_gt hun
  subst hv
  have hnv : ‖c • u‖ = -c * ‖u‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_neg hc]
  rw [hnv, smul_smul, ← neg_smul]
  congr 1
  field_simp
theorem Dissection.leftUnit_neg {N : ℕ} (D : Dissection N)
    {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂) {x : Plane} {m₁ m₂ : Fin 3}
    (hm₁ : (D.tile i₁).basis.coord m₁ x = 0)
    (ho₁ : ∀ j, j ≠ m₁ → 0 < (D.tile i₁).basis.coord j x)
    (hm₂ : (D.tile i₂).basis.coord m₂ x = 0)
    (ho₂ : ∀ j, j ≠ m₂ → 0 < (D.tile i₂).basis.coord j x) :
    (D.tile i₂).leftUnit (m₂ + 1) = Dir.neg ((D.tile i₁).leftUnit (m₁ + 1)) := by
  obtain ⟨c, hcneg, hc⟩ := D.leftDir_antiparallel hne hm₁ ho₁ hm₂ ho₂
  apply Subtype.ext
  simpa [Tri.leftUnit, Dir.neg] using
    unit_smul_of_neg hcneg ((D.tile i₁).leftDir_ne_zero (m₁ + 1)) hc
def Dissection.vertexSet {N : ℕ} (D : Dissection N) : Set Plane :=
  ⋃ i : Fin N, ⋃ k : Fin 3, {(D.tile i).pts k}
theorem Dissection.vertexSet_finite {N : ℕ} (D : Dissection N) : D.vertexSet.Finite :=
  Set.finite_iUnion fun _ => Set.finite_iUnion fun _ => Set.finite_singleton _
theorem Dissection.notMem_vertexSet {N : ℕ} (D : Dissection N) {x : Plane}
    (hx : x ∉ D.vertexSet) : ∀ i k, x ≠ (D.tile i).pts k := by
  intro i k h
  exact hx (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨k, by simp [h]⟩⟩)
theorem Dissection.dirSet_sub {N : ℕ} (D : Dissection N) (hN : 0 < N) (d : Dir) :
    D.dirSet d \ D.vertexSet ⊆ D.dirSet (Dir.neg d) \ D.vertexSet := by
  rintro x ⟨hxd, hxv⟩
  refine ⟨?_, hxv⟩
  have hxint : x ∈ interior D.target.carrier := hxd.2
  obtain ⟨i₀, k₀, hk₀, hmem⟩ := D.mem_dirSet d hxd
  have hnv := D.notMem_vertexSet hxv
  obtain ⟨hz₀, hp₀⟩ := (D.tile i₀).onEdge_data hmem (hnv i₀)
  obtain ⟨R, hR, hRt⟩ := Metric.isOpen_iff.mp isOpen_interior x hxint
  have hRt' : Metric.ball x R ⊆ D.target.carrier := hRt.trans interior_subset
  obtain ⟨i₁, hne, hi₁⟩ := D.second_tile_at_edge_point hN hnv hR hRt' ⟨k₀ + 2, hz₀, hp₀⟩
  obtain ⟨m₁, hz₁, hp₁⟩ := hi₁
  have hkey := D.leftUnit_neg (Ne.symm hne) hz₀ hp₀ hz₁ hp₁
  have hshift : (k₀ + 2 + 1 : Fin 3) = k₀ := by fin_cases k₀ <;> rfl
  rw [hshift, hk₀] at hkey
  refine ⟨?_, hxint⟩
  exact Set.mem_iUnion.mpr ⟨i₁, Set.mem_iUnion.mpr ⟨m₁ + 1, Set.mem_iUnion.mpr
    ⟨hkey, (D.tile i₁).mem_edge_of_coord_zero hz₁ hp₁⟩⟩⟩
end Erdos634.Geometry
end

section
namespace Erdos634.Geometry
def Tri.Congruent (T U : Tri) : Prop :=
  ∃ (f : Plane ≃ᵢ Plane) (σ : Equiv.Perm (Fin 3)), ∀ k, f (T.pts k) = U.pts (σ k)
theorem Tri.Congruent.dist_eq {T U : Tri} (h : T.Congruent U) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ i j, dist (T.pts i) (T.pts j) = dist (U.pts (σ i)) (U.pts (σ j)) := by
  obtain ⟨f, σ, hf⟩ := h
  exact ⟨σ, fun i j => by rw [← hf i, ← hf j, f.dist_eq]⟩
theorem Tri.det_pos_or_neg (T : Tri) : 0 < T.det ∨ T.det < 0 :=
  (lt_or_gt_of_ne T.det_ne_zero).symm
structure CongruentDissection (N : ℕ) extends Dissection N where
  model : Tri
  tiles_congruent : ∀ i, (tile i).Congruent model
namespace CongruentDissection
end CongruentDissection
end Erdos634.Geometry
end

section
namespace Erdos634.CongruentArea
open Erdos634.Geometry MeasureTheory
open scoped ENNReal
theorem measurePreserving_isometryEquiv (f : Plane ≃ᵢ Plane) :
    MeasurePreserving f volume volume := by
  have hdecomp : (f : Plane → Plane) = (fun y => y + f 0) ∘ (f.toRealLinearIsometryEquiv) := by
    funext x
    simp
  have hlin : MeasurePreserving (f.toRealLinearIsometryEquiv) volume volume :=
    LinearIsometryEquiv.measurePreserving _
  have htr : MeasurePreserving (fun y : Plane => y + f 0) volume volume :=
    measurePreserving_add_right volume (f 0)
  rw [show (f : Plane → Plane) = (fun y => y + f 0) ∘ (f.toRealLinearIsometryEquiv) from hdecomp]
  exact htr.comp hlin
theorem volume_image_isometryEquiv (f : Plane ≃ᵢ Plane) (s : Set Plane)
    (hs : NullMeasurableSet s volume) :
    volume (f '' s) = volume s := by
  have himg : f '' s = (f.symm) ⁻¹' s := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa using hx
    · intro hy; exact ⟨f.symm y, hy, by simp⟩
  rw [himg]
  exact (measurePreserving_isometryEquiv f.symm).measure_preimage hs
theorem image_carrier_of_congruent {T U : Tri} {f : Plane ≃ᵢ Plane} {σ : Equiv.Perm (Fin 3)}
    (hf : ∀ k, f (T.pts k) = U.pts (σ k)) :
    f '' T.carrier = U.carrier := by
  have hpts : f '' (Set.range T.pts) = Set.range U.pts := by
    ext y
    constructor
    · rintro ⟨x, ⟨k, rfl⟩, rfl⟩
      exact ⟨σ k, (hf k).symm⟩
    · rintro ⟨j, rfl⟩
      refine ⟨T.pts (σ.symm j), ⟨σ.symm j, rfl⟩, ?_⟩
      rw [hf (σ.symm j), Equiv.apply_symm_apply]
  have haff : ⇑f.toRealAffineIsometryEquiv.toAffineMap = ⇑f := rfl
  rw [Erdos634.Geometry.Tri.carrier, Erdos634.Geometry.Tri.carrier, ← hpts, ← haff,
    AffineMap.image_convexHull]
theorem volume_congruent {T U : Tri} (h : T.Congruent U) :
    volume T.carrier = volume U.carrier := by
  obtain ⟨f, σ, hf⟩ := h
  rw [← image_carrier_of_congruent hf, volume_image_isometryEquiv f _ T.nullMeasurableSet]
theorem congruentDissection_volume_target {N : ℕ} (D : CongruentDissection N) :
    volume D.target.carrier = (N : ℝ≥0∞) * volume D.model.carrier :=
  D.toDissection.volume_target_of_congruent (volume D.model.carrier)
    (fun i => volume_congruent (D.tiles_congruent i))
end Erdos634.CongruentArea
end

section
namespace Erdos634.AreaDet
open Erdos634.Geometry MeasureTheory
noncomputable def pb : Module.Basis (Fin 2) ℝ Plane := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
noncomputable def edgeMap (T : Tri) : Plane →ₗ[ℝ] Plane :=
  pb.constr ℝ (fun i : Fin 2 => T.pts i.succ - T.pts 0)
noncomputable def detTri (T : Tri) : ℝ := LinearMap.det (edgeMap T)
noncomputable def stdCarrier : Set Plane :=
  convexHull ℝ (Set.range ![(0 : Plane), pb 0, pb 1])
noncomputable def placeMap (T : Tri) : Plane →ᵃ[ℝ] Plane :=
  (AffineEquiv.constVAdd ℝ Plane (T.pts 0)).toAffineMap.comp (edgeMap T).toAffineMap
theorem placeMap_apply (T : Tri) (x : Plane) : placeMap T x = T.pts 0 + edgeMap T x := by
  rfl
theorem edgeMap_basis (T : Tri) (i : Fin 2) : edgeMap T (pb i) = T.pts i.succ - T.pts 0 := by
  simp [edgeMap, Module.Basis.constr_basis]
theorem placeMap_range (T : Tri) :
    (placeMap T) '' (Set.range ![(0 : Plane), pb 0, pb 1]) = Set.range T.pts := by
  have htri : ∀ y : Fin 3, y = 0 ∨ y = 1 ∨ y = 2 := by decide
  have hv : ∀ i : Fin 3, placeMap T (![(0 : Plane), pb 0, pb 1] i) = T.pts i := by
    intro i
    rcases htri i with rfl | rfl | rfl
    · show placeMap T 0 = T.pts 0
      simp [placeMap_apply]
    · show placeMap T (pb 0) = T.pts 1
      rw [placeMap_apply, edgeMap_basis]
      show T.pts 0 + (T.pts 1 - T.pts 0) = T.pts 1
      abel
    · show placeMap T (pb 1) = T.pts 2
      rw [placeMap_apply, edgeMap_basis]
      show T.pts 0 + (T.pts 2 - T.pts 0) = T.pts 2
      abel
  rw [← Set.range_comp]
  exact congrArg Set.range (funext hv)
theorem placeMap_stdCarrier (T : Tri) : (placeMap T) '' stdCarrier = T.carrier := by
  rw [stdCarrier, AffineMap.image_convexHull, placeMap_range, Erdos634.Geometry.Tri.carrier]
theorem volume_eq_det_mul (T : Tri) :
    volume T.carrier = ENNReal.ofReal |detTri T| * volume stdCarrier := by
  rw [← placeMap_stdCarrier T]
  have hcomp : (placeMap T) '' stdCarrier
      = (fun h => T.pts 0 + h) '' (edgeMap T '' stdCarrier) := by
    rw [← Set.image_comp]
    exact congrArg (· '' stdCarrier) (funext fun x => placeMap_apply T x)
  have hpre : (fun h : Plane => T.pts 0 + h) '' (edgeMap T '' stdCarrier)
      = (fun h : Plane => (-T.pts 0) + h) ⁻¹' (edgeMap T '' stdCarrier) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa using hx
    · intro hy; exact ⟨(-T.pts 0) + y, hy, by abel⟩
  rw [hcomp, hpre, measure_preimage_add, Measure.addHaar_image_linearMap]
  rfl
theorem pb_repr (v : Plane) (i : Fin 2) : pb.repr v i = v i := by
  simp [pb]
theorem detTri_eq (T : Tri) :
    detTri T = (T.pts 1 - T.pts 0) 0 * (T.pts 2 - T.pts 0) 1
             - (T.pts 2 - T.pts 0) 0 * (T.pts 1 - T.pts 0) 1 := by
  rw [detTri, ← LinearMap.det_toMatrix pb, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, edgeMap_basis, pb_repr]
end Erdos634.AreaDet
end

section
namespace Erdos634.Geometry
open MeasureTheory Set
theorem cross_sub_right (u a b : Plane) : cross u (a - b) = cross u a - cross u b := by
  simp only [cross, PiLp.sub_apply]; ring
theorem cross_eq_zero_of_common_ker {n u v : Plane} (hn : n ≠ 0)
    (hu : cross n u = 0) (hv : cross n v = 0) : cross u v = 0 := by
  have hcomp : n 0 ≠ 0 ∨ n 1 ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hn (by ext i; fin_cases i <;> simp [hc.1, hc.2])
  simp only [cross] at hu hv ⊢
  rcases hcomp with h | h
  · have key : n 0 * (u 0 * v 1 - u 1 * v 0) = 0 := by
      linear_combination u 0 * hv - v 0 * hu
    rcases mul_eq_zero.mp key with h' | h'
    · exact absurd h' h
    · exact h'
  · have key : n 1 * (u 0 * v 1 - u 1 * v 0) = 0 := by
      linear_combination u 1 * hv - v 1 * hu
    rcases mul_eq_zero.mp key with h' | h'
    · exact absurd h' h
    · exact h'
theorem plane_decomp (y : Plane) :
    y = EuclideanSpace.single (0 : Fin 2) (y 0) + EuclideanSpace.single (1 : Fin 2) (y 1) := by
  ext i
  fin_cases i <;> simp
theorem single_eq_smul (i : Fin 2) (a : ℝ) :
    EuclideanSpace.single i a = a • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  by_cases h : j = i <;> simp [h]
noncomputable def rotVec (f : Plane →ₗ[ℝ] ℝ) : Plane :=
  EuclideanSpace.single (0 : Fin 2) (f (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
    + EuclideanSpace.single (1 : Fin 2) (-(f (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))))
theorem rotVec_spec (f : Plane →ₗ[ℝ] ℝ) (y : Plane) : f y = cross (rotVec f) y := by
  have h0 : EuclideanSpace.single (0 : Fin 2) (y 0)
      = y 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := single_eq_smul 0 (y 0)
  have h1 : EuclideanSpace.single (1 : Fin 2) (y 1)
      = y 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := single_eq_smul 1 (y 1)
  have hf : f y = y 0 * f (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      + y 1 * f (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
    conv_lhs => rw [plane_decomp y, h0, h1]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hcross : cross (rotVec f) y
      = f (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) * y 1
        + f (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) * y 0 := by
    simp only [cross, rotVec, PiLp.add_apply]
    simp
  rw [hf, hcross]; ring
theorem rotVec_ne_zero {f : Plane →ₗ[ℝ] ℝ} (hf : f ≠ 0) : rotVec f ≠ 0 := by
  intro h
  apply hf
  apply LinearMap.ext
  intro y
  rw [rotVec_spec f y, h]
  simp [cross]
theorem move_in_ball {x v : Plane} (hv : v ≠ 0) {r : ℝ} (hr : 0 < r) :
    x + (r / (2 * ‖v‖)) • v ∈ Metric.ball x r ∧ 0 < r / (2 * ‖v‖) := by
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have htpos : 0 < r / (2 * ‖v‖) := by positivity
  refine ⟨?_, htpos⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hxy : x + (r / (2 * ‖v‖)) • v - x = (r / (2 * ‖v‖)) • v := by abel
  rw [hxy, norm_smul, Real.norm_eq_abs, abs_of_pos htpos]
  have hval : r / (2 * ‖v‖) * ‖v‖ = r / 2 := by field_simp
  rw [hval]; linarith
theorem Tri.interior_coord_pos (T : Tri) {y : Plane} (hy : y ∈ interior T.carrier) :
    ∀ j, 0 < T.basis.coord j y := by
  intro j
  have hnn : 0 ≤ T.basis.coord j y := by
    have hmem := interior_subset hy
    rw [T.carrier_eq_nonneg_coord] at hmem
    exact hmem j
  rcases hnn.lt_or_eq with h | h
  · exact h
  · exfalso
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
    obtain ⟨w, hw⟩ : ∃ w, (T.basis.coord j).linear w ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact T.coord_linear_ne_zero j (LinearMap.ext fun w => by simpa using hc w)
    obtain ⟨v, hv⟩ : ∃ v, (T.basis.coord j).linear v < 0 := by
      rcases lt_or_gt_of_ne hw with h' | h'
      · exact ⟨w, h'⟩
      · exact ⟨-w, by rw [map_neg]; linarith⟩
    have hvne : v ≠ 0 := by
      rintro rfl
      rw [map_zero] at hv
      exact absurd hv (lt_irrefl 0)
    obtain ⟨hmem, htpos⟩ := move_in_ball (x := y) hvne hr
    have hin : y + (r / (2 * ‖v‖)) • v ∈ T.carrier := interior_subset (hball hmem)
    rw [T.carrier_eq_nonneg_coord] at hin
    have hcoord : T.basis.coord j (y + (r / (2 * ‖v‖)) • v)
        = (T.basis.coord j).linear ((r / (2 * ‖v‖)) • v) + T.basis.coord j y := by
      have h1 := (T.basis.coord j).map_vadd y ((r / (2 * ‖v‖)) • v)
      simp only [vadd_eq_add] at h1
      rw [add_comm ((r / (2 * ‖v‖)) • v) y] at h1
      exact h1
    have hneg : T.basis.coord j (y + (r / (2 * ‖v‖)) • v) < 0 := by
      rw [hcoord, map_smul, smul_eq_mul, h.symm, add_zero]
      exact mul_neg_of_pos_of_neg htpos hv
    exact absurd (hin j) (not_le.mpr hneg)
theorem Tri.interior_lt_of_le (T : Tri) (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) (hf : f ≠ 0)
    (hle : ∀ y ∈ T.carrier, f y ≤ c) {y : Plane} (hy : y ∈ interior T.carrier) : f y < c := by
  rcases (hle y (interior_subset hy)).lt_or_eq with h | h
  · exact h
  · exfalso
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
    obtain ⟨w, hw⟩ : ∃ w, f w ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact hf (LinearMap.ext fun z => by simpa using hc z)
    obtain ⟨v, hv⟩ : ∃ v, 0 < f v := by
      rcases lt_or_gt_of_ne hw with h' | h'
      · exact ⟨-w, by rw [map_neg]; linarith⟩
      · exact ⟨w, h'⟩
    have hvne : v ≠ 0 := by
      rintro rfl
      rw [map_zero] at hv
      exact absurd hv (lt_irrefl 0)
    obtain ⟨hmem, htpos⟩ := move_in_ball (x := y) hvne hr
    have hin : f (y + (r / (2 * ‖v‖)) • v) ≤ c := hle _ (interior_subset (hball hmem))
    rw [map_add, map_smul, smul_eq_mul, h] at hin
    nlinarith [mul_pos htpos hv]
theorem Tri.onEdge_param (T : Tri) {k : Fin 3} {x : Plane} (hx : x ∈ T.edge k)
    (h1 : x ≠ T.pts k) (h2 : x ≠ T.pts (k + 1)) :
    T.basis.coord (k + 2) x = 0 ∧ ∀ j, j ≠ k + 2 → 0 < T.basis.coord j x := by
  have hz := T.coord_eq_zero_of_mem_edge k hx
  rw [Tri.edge] at hx
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hx
  have hca : T.basis.coord k x = a := by
    rw [← hcomb, Convex.combo_affine_apply hab, smul_eq_mul, smul_eq_mul]
    have e1 : T.basis.coord k (T.pts k) = 1 := T.basis.coord_apply_eq k
    have e2 : T.basis.coord k (T.pts (k + 1)) = 0 :=
      T.basis.coord_apply_ne (by fin_cases k <;> decide)
    rw [e1, e2]; ring
  have hcb : T.basis.coord (k + 1) x = b := by
    rw [← hcomb, Convex.combo_affine_apply hab, smul_eq_mul, smul_eq_mul]
    have e1 : T.basis.coord (k + 1) (T.pts k) = 0 :=
      T.basis.coord_apply_ne (by fin_cases k <;> decide)
    have e2 : T.basis.coord (k + 1) (T.pts (k + 1)) = 1 := T.basis.coord_apply_eq (k + 1)
    rw [e1, e2]; ring
  have hapos : 0 < a := by
    rcases ha.lt_or_eq with h | h
    · exact h
    · exfalso
      apply h2
      have hb1 : b = 1 := by linarith
      rw [← hcomb, ← h, hb1]
      simp
  have hbpos : 0 < b := by
    rcases hb.lt_or_eq with h | h
    · exact h
    · exfalso
      apply h1
      have ha1 : a = 1 := by linarith
      rw [← hcomb, ← h, ha1]
      simp
  refine ⟨hz, fun j hj => ?_⟩
  have hcases : j = k ∨ j = k + 1 := by
    have hall : ∀ j k : Fin 3, j ≠ k + 2 → j = k ∨ j = k + 1 := by decide
    exact hall j k hj
  rcases hcases with rfl | rfl
  · rw [hca]; exact hapos
  · rw [hcb]; exact hbpos
theorem mem_ne_ends_of_avg {A B p q : Plane} (hpq : p ≠ q)
    (hp : p ∈ segment ℝ A B) (hq : q ∈ segment ℝ A B) :
    ((1:ℝ)/2) • p + ((1:ℝ)/2) • q ∈ segment ℝ A B
      ∧ ((1:ℝ)/2) • p + ((1:ℝ)/2) • q ≠ A ∧ ((1:ℝ)/2) • p + ((1:ℝ)/2) • q ≠ B := by
  have hmem : ((1:ℝ)/2) • p + ((1:ℝ)/2) • q ∈ segment ℝ A B :=
    (convex_segment A B) hp hq (by norm_num) (by norm_num) (by norm_num)
  have hAB : A ≠ B := by
    rintro rfl
    rw [segment_same] at hp hq
    rw [Set.mem_singleton_iff] at hp hq
    exact hpq (hp.trans hq.symm)
  rw [segment_eq_image' ℝ A B] at hp hq
  obtain ⟨s, hs, rfl⟩ := hp
  obtain ⟨t, ht, rfl⟩ := hq
  have hmid : ((1:ℝ)/2) • (A + s • (B - A)) + ((1:ℝ)/2) • (A + t • (B - A))
      = A + ((s + t)/2) • (B - A) := by module
  refine ⟨hmem, ?_, ?_⟩
  · intro hcon
    rw [hmid] at hcon
    have hkey : ((s + t)/2) • (B - A) = 0 := by
      have h1 := congrArg (fun y => y - A) hcon
      simpa using h1
    rcases smul_eq_zero.mp hkey with h | h
    · have hs0 : s = 0 := by
        have := hs.1; have := ht.1
        have h2 : s + t = 0 := by linarith
        linarith
      have ht0 : t = 0 := by
        have := hs.1
        have h2 : s + t = 0 := by linarith
        linarith
      exact hpq (by rw [hs0, ht0])
    · exact hAB (sub_eq_zero.mp h).symm
  · intro hcon
    rw [hmid] at hcon
    have hB : A + (1:ℝ) • (B - A) = B := by module
    rw [← hB] at hcon
    have h2 : ((s + t)/2) • (B - A) = (1:ℝ) • (B - A) := by
      have h1 := congrArg (fun y => y - A) hcon
      simpa using h1
    have h3 : ((s + t)/2 - 1) • (B - A) = 0 := by
      rw [sub_smul, h2, sub_self]
    rcases smul_eq_zero.mp h3 with h | h
    · have hs1 : s = 1 := by
        have := hs.2; have := ht.2
        have h4 : s + t = 2 := by linarith
        linarith
      have ht1 : t = 1 := by
        have := hs.2
        have h4 : s + t = 2 := by linarith
        linarith
      exact hpq (by rw [hs1, ht1])
    · exact hAB (sub_eq_zero.mp h).symm
theorem Tri.edge_endpoints_on_line (T : Tri) (f : Plane →ₗ[ℝ] ℝ) (c : ℝ)
    {x : Plane} {m : Fin 3}
    (hm : T.basis.coord m x = 0) (ho : ∀ j, j ≠ m → 0 < T.basis.coord j x)
    (hfx : f x = c) (hle1 : f (T.pts (m + 1)) ≤ c) (hle2 : f (T.pts (m + 2)) ≤ c) :
    f (T.pts (m + 1)) = c ∧ f (T.pts (m + 2)) = c := by
  have hxe := T.mem_edge_of_coord_zero hm ho
  have hidx : (m + 1) + 1 = m + 2 := by fin_cases m <;> rfl
  rw [Tri.edge, hidx] at hxe
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hxe
  have hfxc : a * f (T.pts (m + 1)) + b * f (T.pts (m + 2)) = c := by
    rw [← hfx, ← hcomb, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hca : T.basis.coord (m + 1) x = a := by
    rw [← hcomb, Convex.combo_affine_apply hab, smul_eq_mul, smul_eq_mul]
    have e1 : T.basis.coord (m + 1) (T.pts (m + 1)) = 1 := T.basis.coord_apply_eq (m + 1)
    have e2 : T.basis.coord (m + 1) (T.pts (m + 2)) = 0 :=
      T.basis.coord_apply_ne (by fin_cases m <;> decide)
    rw [e1, e2]; ring
  have hcb : T.basis.coord (m + 2) x = b := by
    rw [← hcomb, Convex.combo_affine_apply hab, smul_eq_mul, smul_eq_mul]
    have e1 : T.basis.coord (m + 2) (T.pts (m + 1)) = 0 :=
      T.basis.coord_apply_ne (by fin_cases m <;> decide)
    have e2 : T.basis.coord (m + 2) (T.pts (m + 2)) = 1 := T.basis.coord_apply_eq (m + 2)
    rw [e1, e2]; ring
  have hapos : 0 < a := by
    rw [← hca]; exact ho _ (by fin_cases m <;> decide)
  have hbpos : 0 < b := by
    rw [← hcb]; exact ho _ (by fin_cases m <;> decide)
  have habc : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
  constructor
  · by_contra hne
    have hlt : f (T.pts (m + 1)) < c := lt_of_le_of_ne hle1 hne
    have h1 : a * f (T.pts (m + 1)) < a * c := mul_lt_mul_of_pos_left hlt hapos
    have h2 : b * f (T.pts (m + 2)) ≤ b * c := mul_le_mul_of_nonneg_left hle2 hb
    linarith
  · by_contra hne
    have hlt : f (T.pts (m + 2)) < c := lt_of_le_of_ne hle2 hne
    have h1 : a * f (T.pts (m + 1)) ≤ a * c := mul_le_mul_of_nonneg_left hle1 ha
    have h2 : b * f (T.pts (m + 2)) < b * c := mul_lt_mul_of_pos_left hlt hbpos
    linarith
theorem Tri.edge_inward (T : Tri) (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) (hf : f ≠ 0)
    (hle : ∀ y ∈ T.carrier, f y ≤ c) {x : Plane} {m : Fin 3}
    (hm : T.basis.coord m x = 0) (ho : ∀ j, j ≠ m → 0 < T.basis.coord j x)
    (hfx : f x = c) {v : Plane} (hv : f v < 0) :
    0 < cross (T.leftDir (m + 1)) v := by
  have hmem : ∀ i, T.pts i ∈ T.carrier := fun i => subset_convexHull ℝ _ ⟨i, rfl⟩
  obtain ⟨hP, hQ⟩ := T.edge_endpoints_on_line f c hm ho hfx
    (hle _ (hmem _)) (hle _ (hmem _))
  have hidx : (m + 1) + 1 = m + 2 := by fin_cases m <;> rfl
  have hfdir : f (T.leftDir (m + 1)) = 0 := by
    rcases T.leftDir_eq_or (m + 1) with h | h
    · rw [h, hidx, map_sub, hP, hQ, sub_self]
    · rw [h, hidx, map_neg, map_sub, hP, hQ, sub_self, neg_zero]
  have hker : ∀ w, f w = 0 → crossL (T.leftDir (m + 1)) w = 0 := by
    intro w hw
    have hn := rotVec_ne_zero hf
    have h1 : cross (rotVec f) (T.leftDir (m + 1)) = 0 := by
      rw [← rotVec_spec]; exact hfdir
    have h2 : cross (rotVec f) w = 0 := by rw [← rotVec_spec]; exact hw
    rw [crossL_apply]
    exact cross_eq_zero_of_common_ker hn h1 h2
  obtain ⟨c₀, hc₀⟩ := proportional_of_ker_le f (crossL (T.leftDir (m + 1))) hf hker
  obtain ⟨y₀, hy₀⟩ := T.interior_nonempty
  have hy₀pos := T.interior_coord_pos hy₀
  have hcpos : 0 < cross (T.leftDir (m + 1)) (y₀ - T.pts (m + 1)) :=
    T.interior_left_of_leftDir (m + 1) hy₀pos
  have hylt : f y₀ < c := T.interior_lt_of_le f c hf hle hy₀
  have hval : cross (T.leftDir (m + 1)) (y₀ - T.pts (m + 1)) = c₀ * (f y₀ - c) := by
    have h1 := hc₀ (y₀ - T.pts (m + 1))
    rw [crossL_apply] at h1
    rw [h1, map_sub, hP]
  have hc₀neg : c₀ < 0 := by
    by_contra hcon
    push_neg at hcon
    have h1 : 0 < c₀ * (f y₀ - c) := hval ▸ hcpos
    nlinarith
  have h2 := hc₀ v
  rw [crossL_apply] at h2
  rw [h2]
  exact mul_pos_of_neg_of_neg hc₀neg hv
theorem Dissection.no_second_tile_same_side {N : ℕ} (D : Dissection N)
    {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂) (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) (hf : f ≠ 0)
    (hle₁ : ∀ y ∈ (D.tile i₁).carrier, f y ≤ c) (hle₂ : ∀ y ∈ (D.tile i₂).carrier, f y ≤ c)
    {x : Plane} (hfx : f x = c) {m₁ m₂ : Fin 3}
    (hm₁ : (D.tile i₁).basis.coord m₁ x = 0)
    (ho₁ : ∀ j, j ≠ m₁ → 0 < (D.tile i₁).basis.coord j x)
    (hm₂ : (D.tile i₂).basis.coord m₂ x = 0)
    (ho₂ : ∀ j, j ≠ m₂ → 0 < (D.tile i₂).basis.coord j x) : False := by
  obtain ⟨w, hw⟩ : ∃ w, f w ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hf (LinearMap.ext fun z => by simpa using hc z)
  obtain ⟨v, hv⟩ : ∃ v, f v < 0 := by
    rcases lt_or_gt_of_ne hw with h' | h'
    · exact ⟨w, h'⟩
    · exact ⟨-w, by rw [map_neg]; linarith⟩
  exact D.cross_disjoint_of_onEdge hne hm₁ ho₁ hm₂ ho₂ v
    ⟨(D.tile i₁).edge_inward f c hf hle₁ hm₁ ho₁ hfx hv,
     (D.tile i₂).edge_inward f c hf hle₂ hm₂ ho₂ hfx hv⟩
theorem Dissection.two_edge_data_clash {N : ℕ} (D : Dissection N)
    (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) (hf : f ≠ 0) {j₁ j₂ : Fin N} {k₁ k₂ : Fin 3}
    (hne : (j₁, k₁) ≠ (j₂, k₂))
    (hle₁ : ∀ y ∈ (D.tile j₁).carrier, f y ≤ c) (hle₂ : ∀ y ∈ (D.tile j₂).carrier, f y ≤ c)
    {x : Plane} (hfx : f x = c)
    (hz₁ : (D.tile j₁).basis.coord (k₁ + 2) x = 0)
    (hp₁ : ∀ j, j ≠ k₁ + 2 → 0 < (D.tile j₁).basis.coord j x)
    (hz₂ : (D.tile j₂).basis.coord (k₂ + 2) x = 0)
    (hp₂ : ∀ j, j ≠ k₂ + 2 → 0 < (D.tile j₂).basis.coord j x) : False := by
  by_cases hsame : j₁ = j₂
  · subst hsame
    have hk : k₁ ≠ k₂ := fun h => hne (by rw [h])
    have hk2 : k₁ + 2 ≠ k₂ + 2 := fun h => hk (add_right_cancel h)
    exact absurd hz₁ (ne_of_gt (hp₂ _ hk2))
  · exact D.no_second_tile_same_side hsame f c hf hle₁ hle₂ hfx hz₁ hp₁ hz₂ hp₂
theorem Dissection.sameside_edges_subsingleton {N : ℕ} (D : Dissection N)
    (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) (hf : f ≠ 0)
    {e₁ e₂ : Fin N × Fin 3} (hne : e₁ ≠ e₂)
    (hle₁ : ∀ y ∈ (D.tile e₁.1).carrier, f y ≤ c)
    (hle₂ : ∀ y ∈ (D.tile e₂.1).carrier, f y ≤ c)
    (hE₁ : ∀ y ∈ (D.tile e₁.1).edge e₁.2, f y = c)
    (hE₂ : ∀ y ∈ (D.tile e₂.1).edge e₂.2, f y = c) :
    ((D.tile e₁.1).edge e₁.2 ∩ (D.tile e₂.1).edge e₂.2).Subsingleton := by
  intro p hp q hq
  by_contra hpq
  obtain ⟨hm1, hn1A, hn1B⟩ := mem_ne_ends_of_avg hpq hp.1 hq.1
  obtain ⟨hm2, hn2A, hn2B⟩ := mem_ne_ends_of_avg hpq hp.2 hq.2
  obtain ⟨hz₁, hp₁⟩ := (D.tile e₁.1).onEdge_param hm1 hn1A hn1B
  obtain ⟨hz₂, hp₂⟩ := (D.tile e₂.1).onEdge_param hm2 hn2A hn2B
  have hne' : (e₁.1, e₁.2) ≠ (e₂.1, e₂.2) := by simpa using hne
  exact D.two_edge_data_clash f c hf hne' hle₁ hle₂ (hE₁ _ hm1) hz₁ hp₁ hz₂ hp₂
theorem sum_hausdorff_of_partition {ι : Type*} (part : Finset ι)
    (E : ι → Set Plane) (S : Set Plane) (F : Set Plane) (hF : F.Finite)
    (hmeas : ∀ e ∈ part, MeasurableSet (E e))
    (hdisj : ∀ e₁ ∈ part, ∀ e₂ ∈ part, e₁ ≠ e₂ → (E e₁ ∩ E e₂).Subsingleton)
    (hsub : ∀ e ∈ part, E e ⊆ S)
    (hcov : S \ F ⊆ ⋃ e ∈ part, E e) :
    ∑ e ∈ part, (MeasureTheory.Measure.hausdorffMeasure 1 : Measure Plane) (E e)
      = (MeasureTheory.Measure.hausdorffMeasure 1 : Measure Plane) S := by
  classical
  haveI : MeasureTheory.NullSingletonClass
      (MeasureTheory.Measure.hausdorffMeasure 1 : Measure Plane) :=
    MeasureTheory.Measure.nullSingletonClass_hausdorff Plane (by norm_num)
  set μ := (MeasureTheory.Measure.hausdorffMeasure 1 : Measure Plane) with hμ
  have hadd := MeasureTheory.measure_biUnion_finset₀ (μ := μ) (s := part) (f := E)
    (fun e₁ h₁ e₂ h₂ hne => ((hdisj e₁ h₁ e₂ h₂ hne).finite.measure_zero μ))
    (fun e he => (hmeas e he).nullMeasurableSet)
  have hle1 : μ (⋃ e ∈ part, E e) ≤ μ S := measure_mono (Set.iUnion₂_subset hsub)
  have hFnull : μ F = 0 := hF.measure_zero μ
  have hle2 : μ S ≤ μ (⋃ e ∈ part, E e) := by
    calc μ S ≤ μ ((⋃ e ∈ part, E e) ∪ F) := by
          refine measure_mono fun x hx => ?_
          by_cases hxF : x ∈ F
          · exact Or.inr hxF
          · exact Or.inl (hcov ⟨hx, hxF⟩)
      _ ≤ μ (⋃ e ∈ part, E e) + μ F := measure_union_le _ _
      _ = μ (⋃ e ∈ part, E e) := by rw [hFnull, add_zero]
  rw [← hadd]
  exact le_antisymm hle1 hle2
end Erdos634.Geometry
end

section
namespace Erdos634.Geometry
open EuclideanGeometry
theorem angle_of_sss {p q r p' q' r' : Plane}
    (hpq : dist p q = dist p' q') (hqr : dist q r = dist q' r') (hpr : dist p r = dist p' r')
    (hp : p ≠ q) (hr : r ≠ q) :
    EuclideanGeometry.angle (V := Plane) p q r = EuclideanGeometry.angle (V := Plane) p' q' r' := by
  have hd1 : (0:ℝ) < dist p q := dist_pos.mpr hp
  have hd2 : (0:ℝ) < dist r q := dist_pos.mpr hr
  have law1 := EuclideanGeometry.law_cos (V := Plane) p q r
  have law2 := EuclideanGeometry.law_cos (V := Plane) p' q' r'
  have hqr'' : dist r q = dist r' q' := by rw [dist_comm r q, dist_comm r' q']; exact hqr
  have hcos : Real.cos (EuclideanGeometry.angle (V := Plane) p q r)
      = Real.cos (EuclideanGeometry.angle (V := Plane) p' q' r') := by
    rw [← hpq, ← hqr'', ← hpr] at law2
    have h2d : (0:ℝ) < 2 * dist p q * dist r q := by positivity
    have hmul : 2 * dist p q * dist r q * Real.cos (EuclideanGeometry.angle (V := Plane) p q r)
        = 2 * dist p q * dist r q * Real.cos (EuclideanGeometry.angle (V := Plane) p' q' r') := by
      nlinarith [law1, law2]
    exact mul_left_cancel₀ (ne_of_gt h2d) hmul
  have hmem1 : EuclideanGeometry.angle (V := Plane) p q r ∈ Set.Icc 0 Real.pi :=
    ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
  have hmem2 : EuclideanGeometry.angle (V := Plane) p' q' r' ∈ Set.Icc 0 Real.pi :=
    ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
  exact Real.injOn_cos hmem1 hmem2 hcos
theorem fin3_cases (a k : Fin 3) (h : a ≠ k) : a = k + 1 ∨ a = k + 2 := by
  fin_cases a <;> fin_cases k <;> simp_all <;> decide
end Erdos634.Geometry
end

section
namespace Erdos634.BaseSelection
open Erdos634.Geometry
theorem coord_zero_mem_segment (T : Tri) (k : Fin 3) (x : Plane)
    (h0 : T.basis.coord k x = 0) (hnn : ∀ j, 0 ≤ T.basis.coord j x) :
    x ∈ segment ℝ (T.pts (k+1)) (T.pts (k+2)) := by
  have hx : x = (T.basis.coord 0 x) • T.pts 0 + (T.basis.coord 1 x) • T.pts 1
        + (T.basis.coord 2 x) • T.pts 2 := by
    have h := T.basis.affineCombination_coord_eq_self (k := ℝ) x
    rw [Finset.affineCombination_eq_linear_combination] at h
    · rw [Fin.sum_univ_three] at h; exact h.symm
    · exact T.basis.sum_coord_apply_eq_one x
  have hsum : T.basis.coord 0 x + T.basis.coord 1 x + T.basis.coord 2 x = 1 := by
    have := T.basis.sum_coord_apply_eq_one (k := ℝ) x
    rwa [Fin.sum_univ_three] at this
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl
  · refine ⟨T.basis.coord 1 x, T.basis.coord 2 x, hnn 1, hnn 2, by linarith [h0, hsum], ?_⟩
    simp only [show ((0:Fin 3)+1) = 1 from rfl, show ((0:Fin 3)+2) = 2 from rfl]
    conv_rhs => rw [hx]
    rw [h0]; module
  · refine ⟨T.basis.coord 2 x, T.basis.coord 0 x, hnn 2, hnn 0, by linarith [h0, hsum], ?_⟩
    simp only [show ((1:Fin 3)+1) = 2 from rfl, show ((1:Fin 3)+2) = 0 from rfl]
    conv_rhs => rw [hx]
    rw [h0]; module
  · refine ⟨T.basis.coord 0 x, T.basis.coord 1 x, hnn 0, hnn 1, by linarith [h0, hsum], ?_⟩
    simp only [show ((2:Fin 3)+1) = 0 from rfl, show ((2:Fin 3)+2) = 1 from rfl]
    conv_rhs => rw [hx]
    rw [h0]; module
end Erdos634.BaseSelection
end

section
open scoped Classical
namespace Erdos634.Geometry
open MeasureTheory Set
variable {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
noncomputable def Tri.flux (T : Tri) (f : Dir → E) : E :=
  ∑ k : Fin 3, dist (T.pts k) (T.pts (k + 1)) • f (T.leftUnit k)
theorem Dir.neg_ne_self (d : Dir) : Dir.neg d ≠ d := by
  intro h
  have h1 : -d.1 = d.1 := congrArg Subtype.val h
  have h2 : (2:ℝ) • d.1 = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h1]
    exact neg_add_cancel _
  have h3 : d.1 = 0 := by
    rcases smul_eq_zero.mp h2 with h | h
    · norm_num at h
    · exact h
  have h4 := d.2
  rw [h3, norm_zero] at h4
  norm_num at h4
namespace Dissection
noncomputable def eLen (D : Dissection N) (e : Fin N × Fin 3) : ℝ :=
  dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1))
noncomputable def eDir (D : Dissection N) (e : Fin N × Fin 3) : Dir := (D.tile e.1).leftUnit e.2
def eSet (D : Dissection N) (e : Fin N × Fin 3) : Set Plane := (D.tile e.1).edge e.2
noncomputable def sideEdges (D : Dissection N) (j : Fin 3) : Finset (Fin N × Fin 3) :=
  Finset.univ.filter fun e => D.eSet e ⊆ D.target.edge j
noncomputable def intEdges (D : Dissection N) : Finset (Fin N × Fin 3) :=
  Finset.univ.filter fun e => ∀ j, ¬ D.eSet e ⊆ D.target.edge j
theorem flux_sum_eq (D : Dissection N) (f : Dir → E) :
    ∑ i, (D.tile i).flux f = ∑ e : Fin N × Fin 3, D.eLen e • f (D.eDir e) := by
  rw [Fintype.sum_prod_type]
  rfl
end Dissection
theorem Tri.notMem_interior_of_mem_edge (T : Tri) {j : Fin 3} {x : Plane}
    (hx : x ∈ T.edge j) : x ∉ interior T.carrier := by
  intro hint
  have h0 := T.coord_eq_zero_of_mem_edge j hx
  have hpos := T.interior_coord_pos hint (j + 2)
  rw [h0] at hpos
  exact lt_irrefl _ hpos
theorem Tri.coord_zero_mem_segment' (T : Tri) (k : Fin 3) (x : Plane)
    (h0 : T.basis.coord k x = 0) (hnn : ∀ j, 0 ≤ T.basis.coord j x) :
    x ∈ segment ℝ (T.pts (k+1)) (T.pts (k+2)) := by
  have hx : x = (T.basis.coord 0 x) • T.pts 0 + (T.basis.coord 1 x) • T.pts 1
        + (T.basis.coord 2 x) • T.pts 2 := by
    have h := T.basis.affineCombination_coord_eq_self (k := ℝ) x
    rw [Finset.affineCombination_eq_linear_combination] at h
    · rw [Fin.sum_univ_three] at h; exact h.symm
    · exact T.basis.sum_coord_apply_eq_one x
  have hsum : T.basis.coord 0 x + T.basis.coord 1 x + T.basis.coord 2 x = 1 := by
    have := T.basis.sum_coord_apply_eq_one (k := ℝ) x
    rwa [Fin.sum_univ_three] at this
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl
  · refine ⟨T.basis.coord 1 x, T.basis.coord 2 x, hnn 1, hnn 2, by linarith [h0, hsum], ?_⟩
    simp only [show ((0:Fin 3)+1) = 1 from rfl, show ((0:Fin 3)+2) = 2 from rfl]
    conv_rhs => rw [hx]
    rw [h0]; module
  · refine ⟨T.basis.coord 2 x, T.basis.coord 0 x, hnn 2, hnn 0, by linarith [h0, hsum], ?_⟩
    simp only [show ((1:Fin 3)+1) = 2 from rfl, show ((1:Fin 3)+2) = 0 from rfl]
    conv_rhs => rw [hx]
    rw [h0]; module
  · refine ⟨T.basis.coord 0 x, T.basis.coord 1 x, hnn 0, hnn 1, by linarith [h0, hsum], ?_⟩
    simp only [show ((2:Fin 3)+1) = 0 from rfl, show ((2:Fin 3)+2) = 1 from rfl]
    conv_rhs => rw [hx]
    rw [h0]; module
theorem Tri.mem_edge_of_coord_zero_nonneg (T : Tri) {m : Fin 3} {x : Plane}
    (h0 : T.basis.coord m x = 0) (hnn : ∀ j, 0 ≤ T.basis.coord j x) :
    x ∈ T.edge (m + 1) := by
  have h := T.coord_zero_mem_segment' m x h0 hnn
  have hidx : m + 1 + 1 = m + 2 := by fin_cases m <;> rfl
  rw [Tri.edge, hidx]
  exact h
theorem Dissection.edge_interior_or_side (D : Dissection N) (e : Fin N × Fin 3) {x : Plane}
    (hx : x ∈ D.eSet e) (hx1 : x ≠ (D.tile e.1).pts e.2) (hx2 : x ≠ (D.tile e.1).pts (e.2 + 1)) :
    x ∈ interior D.target.carrier ∨ ∃ j, D.eSet e ⊆ D.target.edge j := by
  by_cases hint : x ∈ interior D.target.carrier
  · exact Or.inl hint
  right
  have hnnT : ∀ y ∈ (D.tile e.1).carrier, ∀ i, 0 ≤ D.target.basis.coord i y := by
    intro y hy i
    have := tile_subset_target D e.1 hy
    rw [D.target.carrier_eq_nonneg_coord] at this
    exact this i
  have haT : (D.tile e.1).pts e.2 ∈ (D.tile e.1).carrier := subset_convexHull ℝ _ ⟨e.2, rfl⟩
  have hbT : (D.tile e.1).pts (e.2 + 1) ∈ (D.tile e.1).carrier :=
    subset_convexHull ℝ _ ⟨e.2 + 1, rfl⟩
  have hxT : x ∈ (D.tile e.1).carrier := (D.tile e.1).edge_subset_carrier e.2 hx
  obtain ⟨m, hm⟩ : ∃ m, D.target.basis.coord m x = 0 := by
    by_contra hcon
    push Not at hcon
    apply hint
    have hpos : ∀ i, 0 < D.target.basis.coord i x := fun i =>
      lt_of_le_of_ne (hnnT x hxT i) (Ne.symm (hcon i))
    obtain ⟨r, hr, hsub⟩ := D.target.ball_subset_of_pos hpos
    exact mem_interior.mpr ⟨Metric.ball x r, hsub, Metric.isOpen_ball, Metric.mem_ball_self hr⟩
  have hx' : x ∈ segment ℝ ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) := hx
  obtain ⟨s, t, hs, ht, hst, hxst⟩ := hx'
  have hspos : 0 < s := by
    rcases hs.lt_or_eq with h | h
    · exact h
    · exfalso; apply hx2
      have ht1 : t = 1 := by linarith
      rw [← hxst, ← h, ht1, zero_smul, one_smul, zero_add]
  have htpos : 0 < t := by
    rcases ht.lt_or_eq with h | h
    · exact h
    · exfalso; apply hx1
      have hs1 : s = 1 := by linarith
      rw [← hxst, ← h, hs1, zero_smul, one_smul, add_zero]
  have hcomb : D.target.basis.coord m x
      = s * D.target.basis.coord m ((D.tile e.1).pts e.2)
        + t * D.target.basis.coord m ((D.tile e.1).pts (e.2 + 1)) := by
    rw [← hxst, Convex.combo_affine_apply hst, smul_eq_mul, smul_eq_mul]
  have hga := hnnT _ haT m
  have hgb := hnnT _ hbT m
  have h1 : 0 ≤ s * D.target.basis.coord m ((D.tile e.1).pts e.2) := mul_nonneg hs hga
  have h2 : 0 ≤ t * D.target.basis.coord m ((D.tile e.1).pts (e.2 + 1)) := mul_nonneg ht hgb
  have h3 : s * D.target.basis.coord m ((D.tile e.1).pts e.2) = 0 := by linarith
  have h4 : t * D.target.basis.coord m ((D.tile e.1).pts (e.2 + 1)) = 0 := by linarith
  have hza := (mul_eq_zero.mp h3).resolve_left hspos.ne'
  have hzb := (mul_eq_zero.mp h4).resolve_left htpos.ne'
  have haE := D.target.mem_edge_of_coord_zero_nonneg hza (hnnT _ haT)
  have hbE := D.target.mem_edge_of_coord_zero_nonneg hzb (hnnT _ hbT)
  exact ⟨m + 1, (convex_segment _ _).segment_subset haE hbE⟩
theorem Dissection.mem_interior_of_mem_intEdges (D : Dissection N) {e : Fin N × Fin 3}
    (he : e ∈ D.intEdges) {x : Plane} (hx : x ∈ D.eSet e)
    (hx1 : x ≠ (D.tile e.1).pts e.2) (hx2 : x ≠ (D.tile e.1).pts (e.2 + 1)) :
    x ∈ interior D.target.carrier := by
  rcases D.edge_interior_or_side e hx hx1 hx2 with h | ⟨j, hj⟩
  · exact h
  · unfold Dissection.intEdges at he
    exact absurd hj ((Finset.mem_filter.mp he).2 j)
theorem Dissection.mem_intEdges_of_interior (D : Dissection N) {e : Fin N × Fin 3} {x : Plane}
    (hx : x ∈ D.eSet e) (hxi : x ∈ interior D.target.carrier) : e ∈ D.intEdges := by
  unfold Dissection.intEdges
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ _, fun j hj => D.target.notMem_interior_of_mem_edge (hj hx) hxi⟩
theorem Tri.edge_inter_edge_subsingleton (T : Tri) {j j' : Fin 3} (h : j ≠ j') :
    (T.edge j ∩ T.edge j').Subsingleton := by
  have h2 : j + 2 ≠ j' + 2 := fun h' => h (add_right_cancel h')
  have key : ∀ y ∈ T.edge j ∩ T.edge j', ∃ m, y = T.pts m ∧ m ≠ j + 2 ∧ m ≠ j' + 2 := by
    rintro y ⟨hy, hy'⟩
    have hz := T.coord_eq_zero_of_mem_edge j hy
    have hz' := T.coord_eq_zero_of_mem_edge j' hy'
    obtain ⟨m, rfl⟩ := T.eq_vertex_of_two_coords_zero h2 hz hz'
    have e1 : T.basis.coord m (T.pts m) = 1 := T.basis.coord_apply_eq m
    refine ⟨m, rfl, ?_, ?_⟩
    · intro hm; rw [← hm, e1] at hz; exact one_ne_zero hz
    · intro hm; rw [← hm, e1] at hz'; exact one_ne_zero hz'
  intro y hy z hz
  obtain ⟨m, rfl, hm1, hm2⟩ := key y hy
  obtain ⟨m', rfl, hm1', hm2'⟩ := key z hz
  have hall : ∀ a b c d : Fin 3, a ≠ b → c ≠ a → c ≠ b → d ≠ a → d ≠ b → c = d := by decide
  rw [hall _ _ _ _ h2 hm1 hm2 hm1' hm2']
theorem Dissection.sideEdges_disjoint (D : Dissection N) {j j' : Fin 3} (h : j ≠ j') :
    Disjoint (D.sideEdges j) (D.sideEdges j') := by
  rw [Finset.disjoint_left]
  intro e he he'
  unfold Dissection.sideEdges at he he'
  have hj := (Finset.mem_filter.mp he).2
  have hj' := (Finset.mem_filter.mp he').2
  have ha : (D.tile e.1).pts e.2 ∈ D.eSet e := left_mem_segment ℝ _ _
  have hb : (D.tile e.1).pts (e.2 + 1) ∈ D.eSet e := right_mem_segment ℝ _ _
  have hsucc : ∀ i : Fin 3, i ≠ i + 1 := by decide
  have hne : (D.tile e.1).pts e.2 ≠ (D.tile e.1).pts (e.2 + 1) := fun hh =>
    hsucc e.2 ((D.tile e.1).indep.injective hh)
  exact hne (D.target.edge_inter_edge_subsingleton h ⟨hj ha, hj' ha⟩ ⟨hj hb, hj' hb⟩)
omit [Module ℝ E] in
theorem Dissection.sum_split (D : Dissection N) (g : Fin N × Fin 3 → E) :
    ∑ e, g e = ∑ e ∈ D.intEdges, g e + ∑ j : Fin 3, ∑ e ∈ D.sideEdges j, g e := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 3))) D.sideEdges :=
    fun j _ j' _ hjj' => D.sideEdges_disjoint hjj'
  rw [← Finset.sum_biUnion hdisj]
  have hunion : D.intEdges ∪ (Finset.univ : Finset (Fin 3)).biUnion D.sideEdges
      = Finset.univ := by
    ext e
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true,
      Dissection.intEdges, Dissection.sideEdges, Finset.mem_filter]
    by_cases h : ∀ j, ¬ D.eSet e ⊆ D.target.edge j
    · exact Or.inl h
    · push Not at h; exact Or.inr h
  have hdis2 : Disjoint D.intEdges ((Finset.univ : Finset (Fin 3)).biUnion D.sideEdges) := by
    rw [Finset.disjoint_left]
    intro e he he'
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Dissection.sideEdges,
      Finset.mem_filter] at he'
    simp only [Dissection.intEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨j, hj⟩ := he'
    exact he j hj
  rw [← Finset.sum_union hdis2, hunion]
theorem Dissection.sameDir_subsingleton (D : Dissection N) {e₁ e₂ : Fin N × Fin 3}
    (hne : e₁ ≠ e₂) (hdir : D.eDir e₁ = D.eDir e₂) :
    (D.eSet e₁ ∩ D.eSet e₂).Subsingleton := by
  intro p hp q hq
  by_contra hpq
  obtain ⟨hm1, hn1A, hn1B⟩ := mem_ne_ends_of_avg hpq hp.1 hq.1
  obtain ⟨hm2, hn2A, hn2B⟩ := mem_ne_ends_of_avg hpq hp.2 hq.2
  obtain ⟨hz₁, hp₁⟩ := (D.tile e₁.1).onEdge_param (k := e₁.2) hm1 hn1A hn1B
  obtain ⟨hz₂, hp₂⟩ := (D.tile e₂.1).onEdge_param (k := e₂.2) hm2 hn2A hn2B
  have hshift : ∀ k : Fin 3, k + 2 + 1 = k := by decide
  by_cases hsame : e₁.1 = e₂.1
  · have hk : e₁.2 ≠ e₂.2 := fun h => hne (Prod.ext hsame h)
    have hk2 : e₁.2 + 2 ≠ e₂.2 + 2 := fun h => hk (add_right_cancel h)
    rw [hsame] at hz₁
    exact absurd hz₁ (ne_of_gt (hp₂ _ hk2))
  · have hkey := D.leftUnit_neg hsame hz₁ hp₁ hz₂ hp₂
    simp only [hshift] at hkey
    exact Dir.neg_ne_self _ (hkey.symm.trans hdir.symm)
end Erdos634.Geometry
end

section
open scoped Classical
namespace Erdos634.Geometry
noncomputable def toC : Plane ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
theorem toC_apply (v : Plane) : toC v = (v 0 : ℂ) + (v 1 : ℂ) * Complex.I :=
  Complex.orthonormalBasisOneI_repr_symm_apply v
theorem toC_re (v : Plane) : (toC v).re = v 0 := by simp [toC_apply]
theorem toC_im (v : Plane) : (toC v).im = v 1 := by simp [toC_apply]
theorem toC_ne_zero {v : Plane} (hv : v ≠ 0) : toC v ≠ 0 := by
  intro h
  apply hv
  exact toC.injective (h.trans (map_zero toC).symm)
theorem toC_div_im (u v : Plane) :
    (toC v / toC u).im = cross u v / Complex.normSq (toC u) := by
  rw [Complex.div_im, toC_re, toC_re, toC_im, toC_im]
  unfold cross
  ring
theorem arg_turn {u v : Plane} (hu : u ≠ 0) (hv : v ≠ 0) (hc : 0 < cross u v) :
    ((Complex.arg (toC v) : ℝ) : Real.Angle)
      = (Complex.arg (toC u) : Real.Angle)
        + ((InnerProductGeometry.angle u v : ℝ) : Real.Angle) := by
  have hu' := toC_ne_zero hu
  have hv' := toC_ne_zero hv
  have him : 0 ≤ (toC v / toC u).im := by
    rw [toC_div_im]
    exact div_nonneg hc.le (Complex.normSq_nonneg _)
  have h1 : InnerProductGeometry.angle (toC u) (toC v) = InnerProductGeometry.angle u v :=
    toC.toLinearIsometry.angle_map u v
  have hang : InnerProductGeometry.angle u v = Complex.arg (toC v / toC u) := by
    rw [← h1, InnerProductGeometry.angle_comm, Complex.angle_eq_abs_arg hv' hu',
      abs_of_nonneg (Complex.arg_nonneg_iff.mpr him)]
  rw [hang, Complex.arg_div_coe_angle hv' hu']
  abel
noncomputable def Dir.angle (d : Dir) : Real.Angle := (Complex.arg (toC d.1) : Real.Angle)
theorem Dir.ne_zero (d : Dir) : d.1 ≠ 0 := by
  intro h
  have h2 := d.2
  rw [h, norm_zero] at h2
  norm_num at h2
theorem Dir.angle_neg (d : Dir) :
    (Dir.neg d).angle = d.angle + ((Real.pi : ℝ) : Real.Angle) := by
  unfold Dir.angle
  have h : toC (Dir.neg d).1 = - toC d.1 := map_neg toC d.1
  rw [h, Complex.arg_neg_coe_angle (toC_ne_zero d.ne_zero)]
theorem Tri.leftUnit_angle (T : Tri) (k : Fin 3) :
    (T.leftUnit k).angle = (Complex.arg (toC (T.leftDir k)) : Real.Angle) := by
  unfold Dir.angle
  show ((Complex.arg (toC (‖T.leftDir k‖⁻¹ • T.leftDir k)) : ℝ) : Real.Angle) = _
  rw [map_smul, Complex.real_smul,
    Complex.arg_real_mul _ (inv_pos.mpr (norm_pos_iff.mpr (T.leftDir_ne_zero k)))]
noncomputable def Tri.angleAt (T : Tri) (k : Fin 3) : ℝ :=
  cornerAngle (T.pts (k + 1)) (T.pts k) (T.pts (k + 2))
noncomputable def Tri.oppLen (T : Tri) (k : Fin 3) : ℝ := dist (T.pts (k + 1)) (T.pts (k + 2))
theorem Tri.angleAt_sum (T : Tri) : T.angleAt 0 + T.angleAt 1 + T.angleAt 2 = Real.pi := by
  have h := cornerAngle_sum T
  unfold Tri.angleAt
  simp only [show (0:Fin 3) + 1 = 1 from rfl, show (0:Fin 3) + 2 = 2 from rfl,
    show (1:Fin 3) + 1 = 2 from rfl, show (1:Fin 3) + 2 = 0 from rfl,
    show (2:Fin 3) + 1 = 0 from rfl, show (2:Fin 3) + 2 = 1 from rfl]
  exact h
theorem Tri.pi_sub_angleAt (T : Tri) (k : Fin 3) :
    Real.pi - T.angleAt (k + 1)
      = InnerProductGeometry.angle (T.pts (k + 1) - T.pts k) (T.pts (k + 2) - T.pts (k + 1)) := by
  have h1 : k + 1 + 1 = k + 2 := by fin_cases k <;> rfl
  have h2 : k + 1 + 2 = k := by fin_cases k <;> rfl
  unfold Tri.angleAt cornerAngle EuclideanGeometry.angle
  rw [h1, h2]
  simp only [vsub_eq_sub]
  rw [InnerProductGeometry.angle_comm,
    show T.pts k - T.pts (k + 1) = -(T.pts (k + 1) - T.pts k) by abel,
    InnerProductGeometry.angle_neg_left]
  ring
theorem Tri.cross_consecutive (T : Tri) (k : Fin 3) :
    cross (T.pts (k + 1) - T.pts k) (T.pts (k + 2) - T.pts (k + 1)) = T.det := by
  have h := T.det_cyclic k
  have e : T.pts (k + 2) - T.pts (k + 1) = (T.pts (k + 2) - T.pts k) - (T.pts (k + 1) - T.pts k) := by
    abel
  rw [e, cross_sub_right, h, cross_self, sub_zero]
theorem Tri.leftUnit_turn_of_pos (T : Tri) (hT : 0 < T.det) (k : Fin 3) :
    (T.leftUnit (k + 1)).angle
      = (T.leftUnit k).angle + ((Real.pi - T.angleAt (k + 1) : ℝ) : Real.Angle) := by
  have h1 : k + 1 + 1 = k + 2 := by fin_cases k <;> rfl
  have hk : T.leftDir k = T.pts (k + 1) - T.pts k := by unfold Tri.leftDir; rw [if_pos hT]
  have hk1 : T.leftDir (k + 1) = T.pts (k + 2) - T.pts (k + 1) := by
    unfold Tri.leftDir; rw [if_pos hT, h1]
  rw [Tri.leftUnit_angle, Tri.leftUnit_angle, T.pi_sub_angleAt k, hk, hk1]
  refine arg_turn ?_ ?_ ?_
  · rw [← hk]; exact T.leftDir_ne_zero k
  · rw [← hk1]; exact T.leftDir_ne_zero (k + 1)
  · rw [T.cross_consecutive k]; exact hT
theorem Tri.leftUnit_turn_of_neg (T : Tri) (hT : T.det < 0) (k : Fin 3) :
    (T.leftUnit k).angle
      = (T.leftUnit (k + 1)).angle + ((Real.pi - T.angleAt (k + 1) : ℝ) : Real.Angle) := by
  have h1 : k + 1 + 1 = k + 2 := by fin_cases k <;> rfl
  have hn : ¬ 0 < T.det := not_lt.mpr hT.le
  have hk : T.leftDir k = -(T.pts (k + 1) - T.pts k) := by
    unfold Tri.leftDir; rw [if_neg hn]; abel
  have hk1 : T.leftDir (k + 1) = -(T.pts (k + 2) - T.pts (k + 1)) := by
    unfold Tri.leftDir; rw [if_neg hn, h1]; abel
  have hang : InnerProductGeometry.angle (T.pts (k + 1) - T.pts k) (T.pts (k + 2) - T.pts (k + 1))
      = InnerProductGeometry.angle (-(T.pts (k + 2) - T.pts (k + 1))) (-(T.pts (k + 1) - T.pts k)) := by
    rw [InnerProductGeometry.angle_neg_neg, InnerProductGeometry.angle_comm]
  rw [Tri.leftUnit_angle, Tri.leftUnit_angle, T.pi_sub_angleAt k, hk, hk1, hang]
  refine arg_turn ?_ ?_ ?_
  · rw [← hk1]; exact T.leftDir_ne_zero (k + 1)
  · rw [← hk]; exact T.leftDir_ne_zero k
  · have hc := T.cross_consecutive k
    simp only [cross, PiLp.neg_apply] at hc ⊢
    linarith
end Erdos634.Geometry
end

section
open scoped Classical
namespace Erdos634.Geometry
structure GridChar (R : Type*) [CommRing R] where
  L : AddSubgroup Real.Angle
  pi_mem : ((Real.pi : ℝ) : Real.Angle) ∈ L
  ψ : AddChar L R
  ψ_pi : ψ ⟨((Real.pi : ℝ) : Real.Angle), pi_mem⟩ = -1
  anchor : Real.Angle
namespace GridChar
variable {R : Type*} [CommRing R] (G : GridChar R)
noncomputable def chi (θ : Real.Angle) : R := if h : θ ∈ G.L then G.ψ ⟨θ, h⟩ else 0
noncomputable def rep (θ : Real.Angle) : Real.Angle :=
  if θ - G.anchor ∈ G.L then G.anchor else (QuotientAddGroup.mk θ : Real.Angle ⧸ G.L).out
noncomputable def val (θ : Real.Angle) : R := G.chi (θ - G.rep θ)
noncomputable def weight (d : Dir) : R := G.val d.angle
end GridChar
end Erdos634.Geometry
end

section
open scoped Classical
namespace Erdos634.Geometry
open MeasureTheory Set
variable {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
noncomputable def Dissection.overlap (D : Dissection N) (e e' : Fin N × Fin 3) : ℝ :=
  ((Measure.hausdorffMeasure 1 : Measure Plane) (D.eSet e ∩ D.eSet e')).toReal
theorem Dissection.overlap_comm (D : Dissection N) (e e' : Fin N × Fin 3) :
    D.overlap e e' = D.overlap e' e := by
  unfold Dissection.overlap
  rw [Set.inter_comm]
theorem Dissection.opposite_cover (D : Dissection N) {e : Fin N × Fin 3} (he : e ∈ D.intEdges) :
    ∑ e' ∈ D.intEdges.filter (fun e' => D.eDir e' = Dir.neg (D.eDir e)),
        (Measure.hausdorffMeasure 1 : Measure Plane) (D.eSet e' ∩ D.eSet e)
      = (Measure.hausdorffMeasure 1 : Measure Plane) (D.eSet e) := by
  refine sum_hausdorff_of_partition _ (fun e' => D.eSet e' ∩ D.eSet e) (D.eSet e) D.vertexSet
    D.vertexSet_finite ?_ ?_ ?_ ?_
  · intro e' _
    exact (((D.tile e'.1).isClosed_edge e'.2).inter
      ((D.tile e.1).isClosed_edge e.2)).measurableSet
  · intro e₁ h₁ e₂ h₂ hne
    have hd₁ := (Finset.mem_filter.mp h₁).2
    have hd₂ := (Finset.mem_filter.mp h₂).2
    exact (D.sameDir_subsingleton hne (hd₁.trans hd₂.symm)).anti
      (fun y hy => ⟨hy.1.1, hy.2.1⟩)
  · intro e' _
    exact Set.inter_subset_right
  · rintro x ⟨hx, hxv⟩
    have hnv := D.notMem_vertexSet hxv
    have hxint : x ∈ interior D.target.carrier :=
      D.mem_interior_of_mem_intEdges he hx (hnv _ _) (hnv _ _)
    have hxd : x ∈ D.dirSet (D.eDir e) := by
      unfold Dissection.dirSet
      exact ⟨Set.mem_iUnion.mpr ⟨e.1, Set.mem_iUnion.mpr ⟨e.2, Set.mem_iUnion.mpr ⟨rfl, hx⟩⟩⟩,
        hxint⟩
    have hxd' := (D.dirSet_sub D.pos (D.eDir e) ⟨hxd, hxv⟩).1
    obtain ⟨i, k, hik, hxik⟩ := D.mem_dirSet _ hxd'
    refine Set.mem_iUnion₂.mpr ⟨(i, k), ?_, hxik, hx⟩
    rw [Finset.mem_filter]
    exact ⟨D.mem_intEdges_of_interior (e := (i, k)) hxik hxint, hik⟩
theorem Dissection.opposite_cover_real (D : Dissection N) {e : Fin N × Fin 3}
    (he : e ∈ D.intEdges) :
    ∑ e' ∈ D.intEdges, (if D.eDir e' = Dir.neg (D.eDir e) then D.overlap e' e else 0)
      = D.eLen e := by
  rw [← Finset.sum_filter]
  have hfin : ∀ e' ∈ D.intEdges.filter (fun e' => D.eDir e' = Dir.neg (D.eDir e)),
      (Measure.hausdorffMeasure 1 : Measure Plane) (D.eSet e' ∩ D.eSet e) ≠ ⊤ := by
    intro e' _
    refine ne_top_of_le_ne_top ?_ (measure_mono Set.inter_subset_right)
    rw [show D.eSet e = (D.tile e.1).edge e.2 from rfl, Tri.hausdorff_edge]
    exact edist_ne_top _ _
  unfold Dissection.overlap
  rw [← ENNReal.toReal_sum hfin, D.opposite_cover he,
    show D.eSet e = (D.tile e.1).edge e.2 from rfl, Tri.hausdorff_edge, edist_dist,
    ENNReal.toReal_ofReal dist_nonneg]
  rfl
theorem Dissection.interior_flux_zero (D : Dissection N) (f : Dir → E)
    (hodd : ∀ d, f (Dir.neg d) = - f d) :
    ∑ e ∈ D.intEdges, D.eLen e • f (D.eDir e) = 0 := by
  set I := D.intEdges with hI
  let A : Fin N × Fin 3 → Fin N × Fin 3 → ℝ := fun e e' =>
    if D.eDir e' = Dir.neg (D.eDir e) then D.overlap e' e else 0
  set X := ∑ e ∈ I, D.eLen e • f (D.eDir e) with hX
  have h1 : X = ∑ e ∈ I, ∑ e' ∈ I, A e e' • f (D.eDir e) := by
    refine Finset.sum_congr rfl fun e he => ?_
    rw [← Finset.sum_smul]
    congr 1
    exact (D.opposite_cover_real he).symm
  have hterm : ∀ e e', A e e' • f (D.eDir e) = -(A e' e • f (D.eDir e')) := by
    intro e e'
    by_cases h : D.eDir e' = Dir.neg (D.eDir e)
    · have h' : D.eDir e = Dir.neg (D.eDir e') := by rw [h, Dir.neg_involutive (D.eDir e)]
      have hA : A e e' = D.overlap e' e := if_pos h
      have hA' : A e' e = D.overlap e e' := if_pos h'
      rw [hA, hA', h', hodd, D.overlap_comm e' e, smul_neg]
    · have h' : ¬ D.eDir e = Dir.neg (D.eDir e') := fun h'' =>
        h (by rw [h'', Dir.neg_involutive (D.eDir e')])
      have hA : A e e' = 0 := if_neg h
      have hA' : A e' e = 0 := if_neg h'
      rw [hA, hA', zero_smul, zero_smul, neg_zero]
  have h2 : X = -X := by
    calc X = ∑ e ∈ I, ∑ e' ∈ I, A e e' • f (D.eDir e) := h1
      _ = ∑ e' ∈ I, ∑ e ∈ I, A e e' • f (D.eDir e) := Finset.sum_comm
      _ = ∑ e' ∈ I, ∑ e ∈ I, -(A e' e • f (D.eDir e')) :=
          Finset.sum_congr rfl fun e' _ => Finset.sum_congr rfl fun e _ => hterm e e'
      _ = -∑ e' ∈ I, ∑ e ∈ I, A e' e • f (D.eDir e') := by
          simp only [Finset.sum_neg_distrib]
      _ = -X := by rw [h1]
  have h3 : (2:ℝ) • X = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h2]
    exact neg_add_cancel X
  calc X = (2:ℝ)⁻¹ • ((2:ℝ) • X) := by
        rw [smul_smul, inv_mul_cancel₀ (two_ne_zero), one_smul]
    _ = 0 := by rw [h3, smul_zero]
end Erdos634.Geometry
end

section
open scoped Classical
namespace Erdos634.Geometry
open MeasureTheory Set
variable {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
theorem unit_smul_of_pos {u v : Plane} {c : ℝ} (hc : 0 < c) (hu : u ≠ 0) (hv : v = c • u) :
    ‖v‖⁻¹ • v = ‖u‖⁻¹ • u := by
  have hun : (0 : ℝ) < ‖u‖ := norm_pos_iff.mpr hu
  have hcne : c ≠ 0 := ne_of_gt hc
  have hune : ‖u‖ ≠ 0 := ne_of_gt hun
  subst hv
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, smul_smul]
  congr 1
  field_simp
theorem Dissection.eDir_of_side (D : Dissection N) {e : Fin N × Fin 3} {j : Fin 3}
    (h : D.eSet e ⊆ D.target.edge j) : D.eDir e = D.target.leftUnit j := by
  have hsucc : ∀ i : Fin 3, i ≠ i + 1 := by decide
  have hshift : ∀ i : Fin 3, i + 2 + 1 = i := by decide
  have hab : (D.tile e.1).pts e.2 ≠ (D.tile e.1).pts (e.2 + 1) := fun hh =>
    hsucc e.2 ((D.tile e.1).indep.injective hh)
  have ha : (D.tile e.1).pts e.2 ∈ (D.tile e.1).edge e.2 := left_mem_segment ℝ _ _
  have hb : (D.tile e.1).pts (e.2 + 1) ∈ (D.tile e.1).edge e.2 := right_mem_segment ℝ _ _
  obtain ⟨hxT, hxa, hxb⟩ := mem_ne_ends_of_avg hab ha hb
  obtain ⟨hzT, hpT⟩ := (D.tile e.1).onEdge_param (k := e.2) hxT hxa hxb
  have haS : (D.tile e.1).pts e.2 ∈ D.target.edge j := h ha
  have hbS : (D.tile e.1).pts (e.2 + 1) ∈ D.target.edge j := h hb
  obtain ⟨hxS, hxA, hxB⟩ := mem_ne_ends_of_avg hab haS hbS
  obtain ⟨hzS, hpS⟩ := D.target.onEdge_param (k := j) hxS hxA hxB
  obtain ⟨g, c, hg, hle, hj, hj1, hj2⟩ := exists_supporting D.target j
  have hgx : g (((1:ℝ)/2) • (D.tile e.1).pts e.2 + ((1:ℝ)/2) • (D.tile e.1).pts (e.2 + 1))
      = c := by
    have hS := target_contact_side D.target g c hle hj hj1 hj2
    have hmem : ((1:ℝ)/2) • (D.tile e.1).pts e.2 + ((1:ℝ)/2) • (D.tile e.1).pts (e.2 + 1)
        ∈ {y ∈ D.target.carrier | g y = c} := by
      rw [hS]; exact hxS
    exact hmem.2
  have hleT : ∀ y ∈ (D.tile e.1).carrier, g y ≤ c := fun y hy =>
    hle y (tile_subset_target D e.1 hy)
  have hinT : ∀ v, g v < 0 → 0 < cross ((D.tile e.1).leftDir e.2) v := by
    intro v hv
    have := (D.tile e.1).edge_inward g c hg hleT hzT hpT hgx hv
    rwa [hshift] at this
  have hinS : ∀ v, g v < 0 → 0 < cross (D.target.leftDir j) v := by
    intro v hv
    have := D.target.edge_inward g c hg hle hzS hpS hgx hv
    rwa [hshift] at this
  have hnegcross : ∀ w v : Plane, cross w (-v) = - cross w v := by
    intro w v; simp only [cross, PiLp.neg_apply]; ring
  have hdisjT : ∀ v, ¬ (0 < crossL ((D.tile e.1).leftDir e.2) v ∧ 0 < g v) := by
    rintro v ⟨h1, h2⟩
    have h3 := hinT (-v) (by rw [map_neg]; linarith)
    rw [crossL_apply] at h1
    rw [hnegcross] at h3
    linarith
  have hdisjS : ∀ v, ¬ (0 < crossL (D.target.leftDir j) v ∧ 0 < g v) := by
    rintro v ⟨h1, h2⟩
    have h3 := hinS (-v) (by rw [map_neg]; linarith)
    rw [crossL_apply] at h1
    rw [hnegcross] at h3
    linarith
  obtain ⟨c₁, hc₁, hgT⟩ := proportional_of_disjoint_pos (crossL ((D.tile e.1).leftDir e.2)) g
    (crossL_ne_zero ((D.tile e.1).leftDir_ne_zero e.2)) hg hdisjT
  obtain ⟨c₂, hc₂, hgS⟩ := proportional_of_disjoint_pos (crossL (D.target.leftDir j)) g
    (crossL_ne_zero (D.target.leftDir_ne_zero j)) hg hdisjS
  have hc₂ne : c₂ ≠ 0 := ne_of_lt hc₂
  have hprop : D.target.leftDir j = (c₁ / c₂) • (D.tile e.1).leftDir e.2 := by
    have hzero : ∀ v, cross (D.target.leftDir j - (c₁ / c₂) • (D.tile e.1).leftDir e.2) v = 0 := by
      intro v
      have e1 := hgT v
      have e2 := hgS v
      rw [crossL_apply] at e1 e2
      have hrel : cross (D.target.leftDir j) v = (c₁ / c₂) * cross ((D.tile e.1).leftDir e.2) v := by
        rw [div_mul_eq_mul_div, eq_div_iff hc₂ne]
        linear_combination e1 - e2
      simp only [cross, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hrel ⊢
      linear_combination hrel
    exact sub_eq_zero.mp (eq_zero_of_cross_eq_zero hzero)
  have hpos : 0 < c₁ / c₂ := div_pos_of_neg_of_neg hc₁ hc₂
  have hunit := unit_smul_of_pos hpos ((D.tile e.1).leftDir_ne_zero e.2) hprop
  apply Subtype.ext
  show ‖(D.tile e.1).leftDir e.2‖⁻¹ • (D.tile e.1).leftDir e.2
    = ‖D.target.leftDir j‖⁻¹ • D.target.leftDir j
  exact hunit.symm
theorem Dissection.side_len_sum (D : Dissection N) (j : Fin 3) :
    ∑ e ∈ D.sideEdges j, D.eLen e = dist (D.target.pts j) (D.target.pts (j + 1)) := by
  obtain ⟨g, c, hg, hle, hj, hj1, hj2⟩ := exists_supporting D.target j
  have hS : {x ∈ D.target.carrier | g x = c} = D.target.edge j :=
    target_contact_side D.target g c hle hj hj1 hj2
  have hmemS : ∀ e ∈ D.sideEdges j, D.eSet e ⊆ D.target.edge j := fun e he => by
    unfold Dissection.sideEdges at he
    exact (Finset.mem_filter.mp he).2
  have hon : ∀ e ∈ D.sideEdges j, ∀ y ∈ (D.tile e.1).edge e.2, g y = c := by
    intro e he y hy
    have hy' : y ∈ {x ∈ D.target.carrier | g x = c} := by rw [hS]; exact hmemS e he hy
    exact hy'.2
  have hleT : ∀ e : Fin N × Fin 3, ∀ y ∈ (D.tile e.1).carrier, g y ≤ c :=
    fun e y hy => hle y (tile_subset_target D e.1 hy)
  have hcov : D.target.edge j \ ∅ ⊆ ⋃ e ∈ D.sideEdges j, D.eSet e := by
    rintro y ⟨hy, -⟩
    obtain ⟨part, hpart⟩ := hasEdgeChains_edge D j
    have hy' := (Set.ext_iff.mp hpart y).mpr hy
    obtain ⟨e, he, hye⟩ := Set.mem_iUnion₂.mp hy'
    refine Set.mem_iUnion₂.mpr ⟨e, ?_, hye⟩
    unfold Dissection.sideEdges
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun z hz => ?_⟩
    exact (Set.ext_iff.mp hpart z).mp (Set.mem_iUnion₂.mpr ⟨e, he, hz⟩)
  have hsum := sum_hausdorff_of_partition (D.sideEdges j) D.eSet (D.target.edge j) ∅
    Set.finite_empty
    (fun e _ => ((D.tile e.1).isClosed_edge e.2).measurableSet)
    (fun e₁ h₁ e₂ h₂ hne => D.sameside_edges_subsingleton g c hg hne (hleT e₁) (hleT e₂)
      (hon e₁ h₁) (hon e₂ h₂))
    hmemS hcov
  have hfin : ∀ e ∈ D.sideEdges j,
      (Measure.hausdorffMeasure 1 : Measure Plane) (D.eSet e) ≠ ⊤ := by
    intro e _
    rw [show D.eSet e = (D.tile e.1).edge e.2 from rfl, Tri.hausdorff_edge]
    exact edist_ne_top _ _
  have hreal := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_sum hfin, Tri.hausdorff_edge, edist_dist,
    ENNReal.toReal_ofReal dist_nonneg] at hreal
  rw [← hreal]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [show D.eSet e = (D.tile e.1).edge e.2 from rfl, Tri.hausdorff_edge, edist_dist,
    ENNReal.toReal_ofReal dist_nonneg]
  rfl
theorem Dissection.side_flux (D : Dissection N) (f : Dir → E) :
    ∑ j : Fin 3, ∑ e ∈ D.sideEdges j, D.eLen e • f (D.eDir e) = D.target.flux f := by
  unfold Tri.flux
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : ∑ e ∈ D.sideEdges j, D.eLen e • f (D.eDir e)
      = ∑ e ∈ D.sideEdges j, D.eLen e • f (D.target.leftUnit j) := by
    refine Finset.sum_congr rfl fun e he => ?_
    unfold Dissection.sideEdges at he
    rw [D.eDir_of_side (Finset.mem_filter.mp he).2]
  rw [h1, ← Finset.sum_smul, D.side_len_sum j]
end Erdos634.Geometry
end

section
open scoped Classical
namespace Erdos634.Geometry
variable {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
theorem Dissection.flux_cancel (D : Dissection N) (f : Dir → E)
    (hodd : ∀ d, f (Dir.neg d) = - f d) :
    ∑ i, (D.tile i).flux f = D.target.flux f := by
  rw [D.flux_sum_eq, D.sum_split, D.interior_flux_zero f hodd, zero_add, D.side_flux]
theorem CongruentDissection.flux_cancel (D : CongruentDissection N) (f : Dir → E)
    (hodd : ∀ d, f (Dir.neg d) = - f d) :
    ∑ i, (D.tile i).flux f = D.target.flux f :=
  D.toDissection.flux_cancel f hodd
end Erdos634.Geometry
end

section
namespace Erdos634.InvariantCore
open Finset
end Erdos634.InvariantCore
end

section
open scoped Classical
namespace Erdos634.Geometry
variable {N : ℕ}
theorem Tri.Congruent.exists_perm {T U : Tri} (h : T.Congruent U) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ k, T.angleAt k = U.angleAt (σ k) ∧ T.oppLen k = U.oppLen (σ k) := by
  obtain ⟨σ, hd⟩ := h.dist_eq
  refine ⟨σ, fun k => ?_⟩
  have hne1 : k + 1 ≠ k := by fin_cases k <;> decide
  have hne2 : k + 2 ≠ k := by fin_cases k <;> decide
  have hne12 : k + 1 ≠ k + 2 := by fin_cases k <;> decide
  have hT1 : T.pts (k + 1) ≠ T.pts k := fun hh => hne1 (T.indep.injective hh)
  have hT2 : T.pts (k + 2) ≠ T.pts k := fun hh => hne2 (T.indep.injective hh)
  have hs1 : σ (k + 1) ≠ σ k := fun hh => hne1 (σ.injective hh)
  have hs2 : σ (k + 2) ≠ σ k := fun hh => hne2 (σ.injective hh)
  have hs12 : σ (k + 1) ≠ σ (k + 2) := fun hh => hne12 (σ.injective hh)
  have hang : T.angleAt k = cornerAngle (U.pts (σ (k + 1))) (U.pts (σ k)) (U.pts (σ (k + 2))) := by
    unfold Tri.angleAt cornerAngle
    exact angle_of_sss (hd (k + 1) k) (hd k (k + 2)) (hd (k + 1) (k + 2)) hT1 hT2
  have hopp : T.oppLen k = dist (U.pts (σ (k + 1))) (U.pts (σ (k + 2))) := hd (k + 1) (k + 2)
  have hsum : σ k + 1 ≠ σ k + 2 := by
    intro hh
    have := add_left_cancel hh
    exact absurd this (by decide)
  rcases fin3_cases _ _ hs1 with ha | ha
  · rcases fin3_cases _ _ hs2 with hb | hb
    · exact absurd (ha.trans hb.symm) hs12
    · refine ⟨?_, ?_⟩
      · rw [hang, ha, hb]; rfl
      · rw [hopp, ha, hb]; rfl
  · rcases fin3_cases _ _ hs2 with hb | hb
    · refine ⟨?_, ?_⟩
      · rw [hang, ha, hb]
        unfold Tri.angleAt cornerAngle
        exact EuclideanGeometry.angle_comm _ _ _
      · rw [hopp, ha, hb, dist_comm]; rfl
    · exact absurd (ha.trans hb.symm) hs12
end Erdos634.Geometry
end

section
open scoped Classical
namespace Erdos634.Geometry
variable {N : ℕ}
namespace GridChar
variable (G : GridChar ℝ)
end GridChar
end Erdos634.Geometry
end

section
open scoped Classical
namespace Erdos634.Geometry
open Set
variable {N : ℕ}
def Dissection.Adj (D : Dissection N) (i j : Fin N) : Prop :=
  i ≠ j ∧ ∃ (k l : Fin 3) (p q : Plane), p ≠ q ∧ p ∈ (D.tile i).edge k ∧ q ∈ (D.tile i).edge k ∧
    p ∈ (D.tile j).edge l ∧ q ∈ (D.tile j).edge l
theorem Dissection.Adj.leftUnit_neg {D : Dissection N} {i j : Fin N} (h : D.Adj i j) :
    ∃ k l : Fin 3, (D.tile j).leftUnit l = Dir.neg ((D.tile i).leftUnit k) := by
  obtain ⟨hne, k, l, p, q, hpq, h1, h2, h3, h4⟩ := h
  obtain ⟨-, hn1A, hn1B⟩ := mem_ne_ends_of_avg hpq h1 h2
  obtain ⟨-, hn2A, hn2B⟩ := mem_ne_ends_of_avg hpq h3 h4
  have hm1 : ((1:ℝ)/2) • p + ((1:ℝ)/2) • q ∈ (D.tile i).edge k :=
    (mem_ne_ends_of_avg hpq h1 h2).1
  have hm2 : ((1:ℝ)/2) • p + ((1:ℝ)/2) • q ∈ (D.tile j).edge l :=
    (mem_ne_ends_of_avg hpq h3 h4).1
  obtain ⟨hz₁, hp₁⟩ := (D.tile i).onEdge_param hm1 hn1A hn1B
  obtain ⟨hz₂, hp₂⟩ := (D.tile j).onEdge_param hm2 hn2A hn2B
  have hshift : ∀ k : Fin 3, k + 2 + 1 = k := by decide
  have hkey := D.leftUnit_neg hne hz₁ hp₁ hz₂ hp₂
  simp only [hshift] at hkey
  exact ⟨k, l, hkey⟩
end Erdos634.Geometry
end

section
open scoped Classical
namespace Erdos634.Geometry
open Set
variable {N : ℕ}
theorem Tri.edge_of_not_interior (T : Tri) {x : Plane} (hx : x ∈ T.carrier)
    (hn : x ∉ interior T.carrier) : ∃ k : Fin 3, x ∈ T.edge k := by
  have hnn : ∀ j, 0 ≤ T.basis.coord j x := by
    have h : x ∈ T.carrier := hx
    rw [T.carrier_eq_nonneg_coord] at h
    exact h
  by_cases hpos : ∀ j, 0 < T.basis.coord j x
  · exfalso
    obtain ⟨r, hr, hsub⟩ := T.ball_subset_of_pos hpos
    exact hn (mem_interior.mpr ⟨Metric.ball x r, hsub, Metric.isOpen_ball, Metric.mem_ball_self hr⟩)
  · push_neg at hpos
    obtain ⟨k, hk⟩ := hpos
    have h0 : T.basis.coord k x = 0 := le_antisymm hk (hnn k)
    refine ⟨k + 1, ?_⟩
    rw [Tri.edge, show k + 1 + 1 = k + 2 from by omega]
    exact Erdos634.BaseSelection.coord_zero_mem_segment T k x h0 hnn
theorem Tri.closure_interior_eq (T : Tri) : closure (interior T.carrier) = T.carrier := by
  rw [T.convex.closure_interior_eq_closure_of_nonempty_interior T.interior_nonempty]
  exact T.isCompact.isClosed.closure_eq
theorem Dissection.not_mem_interior_of_inter (D : Dissection N) {i j : Fin N} (hij : i ≠ j) {x : Plane}
    (hxi : x ∈ (D.tile i).carrier) (hxj : x ∈ (D.tile j).carrier) :
    x ∉ interior (D.tile i).carrier := by
  intro hint
  have hcl : x ∈ closure (interior (D.tile j).carrier) := by
    rw [(D.tile j).closure_interior_eq]; exact hxj
  obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.mp hcl _ isOpen_interior hint
  exact Set.disjoint_left.mp (D.interiors_disjoint hij) hy1 hy2
theorem Dissection.mem_edges_of_inter (D : Dissection N) {i j : Fin N} (hij : i ≠ j) {x : Plane}
    (hxi : x ∈ (D.tile i).carrier) (hxj : x ∈ (D.tile j).carrier) :
    (∃ k, x ∈ (D.tile i).edge k) ∧ ∃ l, x ∈ (D.tile j).edge l :=
  ⟨(D.tile i).edge_of_not_interior hxi (D.not_mem_interior_of_inter hij hxi hxj),
   (D.tile j).edge_of_not_interior hxj (D.not_mem_interior_of_inter hij.symm hxj hxi)⟩
theorem Dissection.inter_finite_of_not_adj (D : Dissection N) {i j : Fin N} (hij : i ≠ j)
    (hna : ¬ D.Adj i j) : ((D.tile i).carrier ∩ (D.tile j).carrier).Finite := by
  by_contra hinf
  have hinf' : ((D.tile i).carrier ∩ (D.tile j).carrier).Infinite := hinf
  obtain ⟨s, hs, hcard⟩ := hinf'.exists_subset_card_eq 10
  let f : Plane → Fin 3 × Fin 3 := fun x =>
    if h : x ∈ (D.tile i).carrier ∩ (D.tile j).carrier then
      ((D.mem_edges_of_inter hij h.1 h.2).1.choose, (D.mem_edges_of_inter hij h.1 h.2).2.choose)
    else (0, 0)
  have hmaps : ∀ x ∈ s, f x ∈ (Finset.univ : Finset (Fin 3 × Fin 3)) := fun x _ => Finset.mem_univ _
  have hlt : (Finset.univ : Finset (Fin 3 × Fin 3)).card < s.card := by
    rw [hcard]; simp
  obtain ⟨p, hp, q, hq, hpq, hfe⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
  have hpm : p ∈ (D.tile i).carrier ∩ (D.tile j).carrier := hs hp
  have hqm : q ∈ (D.tile i).carrier ∩ (D.tile j).carrier := hs hq
  simp only [f, dif_pos hpm, dif_pos hqm, Prod.mk.injEq] at hfe
  obtain ⟨hk, hl⟩ := hfe
  apply hna
  refine ⟨hij, (D.mem_edges_of_inter hij hpm.1 hpm.2).1.choose, (D.mem_edges_of_inter hij hpm.1 hpm.2).2.choose,
    p, q, hpq, (D.mem_edges_of_inter hij hpm.1 hpm.2).1.choose_spec, ?_,
    (D.mem_edges_of_inter hij hpm.1 hpm.2).2.choose_spec, ?_⟩
  · rw [hk]; exact (D.mem_edges_of_inter hij hqm.1 hqm.2).1.choose_spec
  · rw [hl]; exact (D.mem_edges_of_inter hij hqm.1 hqm.2).2.choose_spec
end Erdos634.Geometry
end

section
namespace Erdos634.Geometry
open MeasureTheory Set
private theorem line_ne_top (x f : Plane) : affineSpan ℝ ({x, f} : Set Plane) ≠ ⊤ := by
  intro h
  have hc : Collinear ℝ ({x, f} : Set Plane) := collinear_pair ℝ x f
  have hd : vectorSpan ℝ ({x, f} : Set Plane) = ⊤ := by
    rw [← direction_affineSpan, h, AffineSubspace.direction_top]
  have h1 : Module.rank ℝ (vectorSpan ℝ ({x, f} : Set Plane)) ≤ 1 := hc
  rw [hd, rank_top] at h1
  have h2 : Module.rank ℝ Plane = 2 := by
    rw [← Module.finrank_eq_rank]; simp
  rw [h2] at h1
  norm_num at h1
private theorem mem_line_of_seg {u v w : Plane} (hw : w ∈ segment ℝ u v) (hne : w ≠ u) :
    v ∈ affineSpan ℝ ({u, w} : Set Plane) := by
  obtain ⟨a, b, ha, hb, hab, hw⟩ := hw
  have hb0 : b ≠ 0 := by
    rintro rfl
    apply hne
    have : a = 1 := by linarith
    rw [← hw, this]; simp
  have ha' : a = 1 - b := by linarith
  have e : w -ᵥ u = b • (v - u) := by
    rw [← hw, vsub_eq_sub, ha', sub_smul, one_smul, smul_sub]; abel
  have : v = AffineMap.lineMap u w b⁻¹ := by
    rw [AffineMap.lineMap_apply, e, smul_smul, inv_mul_cancel₀ hb0, one_smul]
    simp [vadd_eq_add]
  rw [this]
  exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
theorem no_split {R UA UB : Set Plane} (hR : Convex ℝ R) (hint : (interior R).Nonempty)
    (hA : IsClosed UA) (hB : IsClosed UB) (hU : UA ∪ UB = R) (hF : (UA ∩ UB).Finite) :
    UA ⊆ UB ∨ UB ⊆ UA := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hAB, hBA⟩ := hcon
  obtain ⟨x, hxA, hxB⟩ := Set.not_subset.mp hAB
  obtain ⟨y, hyB, hyA⟩ := Set.not_subset.mp hBA
  set F := UA ∩ UB with hFdef
  set bad : Set Plane := ⋃ f ∈ F, ((affineSpan ℝ ({x, f} : Set Plane) : Set Plane) ∪
    (affineSpan ℝ ({y, f} : Set Plane) : Set Plane)) with hbad
  have hbad0 : volume bad = 0 := by
    refine (measure_biUnion_null_iff hF.countable).2 fun f _ => ?_
    exact measure_union_null (Measure.addHaar_affineSubspace _ _ (line_ne_top _ _))
      (Measure.addHaar_affineSubspace _ _ (line_ne_top _ _))
  obtain ⟨z, hzint, hzbad⟩ : ∃ z ∈ interior R, z ∉ bad := by
    by_contra h
    push Not at h
    have := measure_mono_null h hbad0
    exact (isOpen_interior.measure_pos volume hint).ne' this
  have hxR : x ∈ R := hU ▸ Or.inl hxA
  have hyR : y ∈ R := hU ▸ Or.inr hyB
  have hzR : z ∈ R := interior_subset hzint
  have hxF : x ∉ F := fun h => hxB h.2
  have hyF : y ∉ F := fun h => hyA h.1
  set S : Set Plane := segment ℝ x z ∪ segment ℝ z y with hS
  have hSR : S ⊆ R := union_subset (hR.segment_subset hxR hzR) (hR.segment_subset hzR hyR)
  have hSF : S ∩ F = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr ?_
    rintro w ⟨hw, hwF⟩
    rcases hw with hw | hw
    · have hwx : w ≠ x := fun h => hxF (h ▸ hwF)
      exact hzbad (Set.mem_biUnion hwF (Or.inl (mem_line_of_seg hw hwx)))
    · have hwy : w ≠ y := fun h => hyF (h ▸ hwF)
      exact hzbad (Set.mem_biUnion hwF (Or.inr (mem_line_of_seg (segment_symm ℝ z y ▸ hw) hwy)))
  have hpre : IsPreconnected S :=
    ((convex_segment x z).isPreconnected).union z (right_mem_segment ℝ x z) (left_mem_segment ℝ z y)
      (convex_segment z y).isPreconnected
  have hsub : S ⊆ UA ∪ UB := hU ▸ hSR
  have hxS : x ∈ S := Or.inl (left_mem_segment ℝ x z)
  have hyS : y ∈ S := Or.inr (right_mem_segment ℝ z y)
  have := (isPreconnected_closed_iff.mp hpre) UA UB hA hB hsub ⟨x, hxS, hxA⟩ ⟨y, hyS, hyB⟩
  obtain ⟨w, hwS, hwA, hwB⟩ := this
  have : w ∈ S ∩ F := ⟨hwS, hwA, hwB⟩
  rw [hSF] at this
  exact this
end Erdos634.Geometry
end

section
namespace Erdos634.Geometry
variable {N : ℕ}
def Dissection.AdjConnected (D : Dissection N) : Prop :=
  ∀ i j : Fin N, Relation.ReflTransGen (fun a b => D.Adj a b) i j
end Erdos634.Geometry
end

section
open scoped Classical
namespace Erdos634.Geometry
open MeasureTheory Set
variable {N : ℕ}
theorem Dissection.adjConnected (D : Dissection N) : D.AdjConnected := by
  intro i j
  by_contra hij
  set A : Set (Fin N) := {a | Relation.ReflTransGen (fun a b => D.Adj a b) i a} with hA
  set UA : Set Plane := ⋃ a ∈ A, (D.tile a).carrier with hUA
  set UB : Set Plane := ⋃ b ∈ Aᶜ, (D.tile b).carrier with hUB
  have hiA : i ∈ A := Relation.ReflTransGen.refl
  have hjA : j ∈ Aᶜ := hij
  have hU : UA ∪ UB = D.target.carrier := by
    rw [← D.covers]
    ext x
    simp only [hUA, hUB, mem_union, mem_iUnion, exists_prop]
    constructor
    · rintro (⟨a, _, h⟩ | ⟨a, _, h⟩) <;> exact ⟨a, h⟩
    · rintro ⟨a, h⟩
      by_cases ha : a ∈ A
      · exact Or.inl ⟨a, ha, h⟩
      · exact Or.inr ⟨a, ha, h⟩
  have hclA : IsClosed UA :=
    Set.Finite.isClosed_biUnion (Set.toFinite _) fun a _ => (D.tile a).isCompact.isClosed
  have hclB : IsClosed UB :=
    Set.Finite.isClosed_biUnion (Set.toFinite _) fun a _ => (D.tile a).isCompact.isClosed
  have hF : (UA ∩ UB).Finite := by
    have hfin : (⋃ a ∈ A, ⋃ b ∈ Aᶜ, ((D.tile a).carrier ∩ (D.tile b).carrier)).Finite := by
      refine Set.Finite.biUnion (Set.toFinite _) fun a ha => Set.Finite.biUnion (Set.toFinite _) fun b hb => ?_
      have hab : a ≠ b := fun h => hb (h ▸ ha)
      refine D.inter_finite_of_not_adj hab fun hadj => hb ?_
      exact Relation.ReflTransGen.tail ha hadj
    refine hfin.subset ?_
    rintro x ⟨hxA, hxB⟩
    simp only [hUA, hUB, mem_iUnion, exists_prop] at hxA hxB
    obtain ⟨a, ha, hxa⟩ := hxA
    obtain ⟨b, hb, hxb⟩ := hxB
    simp only [mem_iUnion, exists_prop]
    exact ⟨a, ha, b, hb, hxa, hxb⟩
  have hnull : ∀ k : Fin N, (D.tile k).carrier ⊆ UA ∩ UB → False := by
    intro k hk
    have h0 : volume (UA ∩ UB) = 0 := hF.measure_zero volume
    have := measure_mono_null hk h0
    exact (D.tile k).volume_pos.ne' this
  rcases no_split D.target.convex D.target.interior_nonempty hclA hclB hU hF with h | h
  · refine hnull i fun x hx => ?_
    have hxA : x ∈ UA := mem_biUnion hiA hx
    exact ⟨hxA, h hxA⟩
  · refine hnull j fun x hx => ?_
    have hxB : x ∈ UB := mem_biUnion hjA hx
    exact ⟨h hxB, hxB⟩
end Erdos634.Geometry
end

section
open scoped Classical
namespace Erdos634.Geometry
end Erdos634.Geometry
end

section
namespace Erdos634.TilePlacement
open Erdos634.Geometry Finset
noncomputable def sideOpp (T : Tri) (j : Fin 3) : ℝ := dist (T.pts (j + 1)) (T.pts (j + 2))
noncomputable def angleAt (T : Tri) (j : Fin 3) : ℝ :=
  cornerAngle (T.pts (j + 1)) (T.pts j) (T.pts (j + 2))
end Erdos634.TilePlacement
end

section
namespace Erdos634.TriLawSin
open Erdos634.Geometry Erdos634.TilePlacement
theorem sin_angleAt_mul_sideOpp (T : Tri) (j : Fin 3) :
    Real.sin (angleAt T (j + 1)) * sideOpp T j
      = Real.sin (angleAt T j) * sideOpp T (j + 1) := by
  fin_cases j
  · simpa [angleAt, sideOpp, cornerAngle, EuclideanGeometry.angle_comm] using
      EuclideanGeometry.law_sin (T.pts 0) (T.pts 1) (T.pts 2)
  · simpa [angleAt, sideOpp, cornerAngle, EuclideanGeometry.angle_comm] using
      EuclideanGeometry.law_sin (T.pts 1) (T.pts 2) (T.pts 0)
  · simpa [angleAt, sideOpp, cornerAngle, EuclideanGeometry.angle_comm] using
      EuclideanGeometry.law_sin (T.pts 2) (T.pts 0) (T.pts 1)
end Erdos634.TriLawSin
end

section
open scoped Classical
namespace Erdos634.Geometry
variable {N : ℕ}
theorem Tri.lawSin (T : Tri) (i j : Fin 3) :
    Real.sin (T.angleAt i) * T.oppLen j = Real.sin (T.angleAt j) * T.oppLen i := by
  have h0 : Real.sin (T.angleAt 1) * T.oppLen 0 = Real.sin (T.angleAt 0) * T.oppLen 1 :=
    Erdos634.TriLawSin.sin_angleAt_mul_sideOpp T 0
  have h1 : Real.sin (T.angleAt 2) * T.oppLen 1 = Real.sin (T.angleAt 1) * T.oppLen 2 :=
    Erdos634.TriLawSin.sin_angleAt_mul_sideOpp T 1
  have h2 : Real.sin (T.angleAt 0) * T.oppLen 2 = Real.sin (T.angleAt 2) * T.oppLen 0 :=
    Erdos634.TriLawSin.sin_angleAt_mul_sideOpp T 2
  fin_cases i <;> fin_cases j
  · rfl
  · exact h0.symm
  · exact h2
  · exact h0
  · rfl
  · exact h1.symm
  · exact h2.symm
  · exact h1
  · rfl
theorem Tri.oppLen_pos (T : Tri) (k : Fin 3) : 0 < T.oppLen k := by
  unfold Tri.oppLen
  have hne : k + 1 ≠ k + 2 := by fin_cases k <;> decide
  exact dist_pos.mpr fun h => hne (T.indep.injective h)
end Erdos634.Geometry
end

section
open scoped Classical
namespace Erdos634.Geometry
open MeasureTheory
variable {N : ℕ}
theorem dist_sq_coord' (x y : Plane) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]
theorem Tri.four_detTri_sq (T : Tri) :
    4 * Erdos634.AreaDet.detTri T ^ 2
      = 4 * T.oppLen 2 ^ 2 * T.oppLen 1 ^ 2 - (T.oppLen 2 ^ 2 + T.oppLen 1 ^ 2 - T.oppLen 0 ^ 2) ^ 2 := by
  rw [Erdos634.AreaDet.detTri_eq]
  unfold Tri.oppLen
  simp only [show (0:Fin 3) + 1 = 1 from rfl, show (0:Fin 3) + 2 = 2 from rfl,
    show (1:Fin 3) + 1 = 2 from rfl, show (1:Fin 3) + 2 = 0 from rfl,
    show (2:Fin 3) + 1 = 0 from rfl, show (2:Fin 3) + 2 = 1 from rfl]
  rw [dist_sq_coord' (T.pts 0) (T.pts 1), dist_sq_coord' (T.pts 2) (T.pts 0),
    dist_sq_coord' (T.pts 1) (T.pts 2)]
  simp only [PiLp.sub_apply]
  ring
theorem CongruentDissection.abs_detTri_target (D : CongruentDissection N) :
    |Erdos634.AreaDet.detTri D.target| = N * |Erdos634.AreaDet.detTri D.model| := by
  have h := Erdos634.CongruentArea.congruentDissection_volume_target D
  have hm := D.model.volume_pos
  have hmt := D.model.volume_ne_top
  rw [Erdos634.AreaDet.volume_eq_det_mul, Erdos634.AreaDet.volume_eq_det_mul] at h
  rw [Erdos634.AreaDet.volume_eq_det_mul] at hm hmt
  set V := volume Erdos634.AreaDet.stdCarrier with hVdef
  have hV0 : V ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hm; exact lt_irrefl _ hm
  have hd0 : ENNReal.ofReal |Erdos634.AreaDet.detTri D.model| ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hm; exact lt_irrefl _ hm
  have hVt : V ≠ ⊤ := by
    intro ht; apply hmt; rw [ht, ENNReal.mul_top hd0]
  rw [← mul_assoc, ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)] at h
  have h2 := (ENNReal.mul_left_inj hV0 hVt).mp h
  exact (ENNReal.ofReal_eq_ofReal_iff (abs_nonneg _) (by positivity)).mp h2
end Erdos634.Geometry
end

section
open scoped Classical
namespace Erdos634.Geometry
noncomputable def rankMap (n : ℕ) (θ : ℝ) : ℤ × ℤ →+ Real.Angle where
  toFun p := p.1 • ((Real.pi / n : ℝ) : Real.Angle) + p.2 • ((θ : ℝ) : Real.Angle)
  map_zero' := by simp
  map_add' := by
    intro p q
    simp only [Prod.fst_add, Prod.snd_add, add_zsmul]
    abel
theorem rankMap_apply (n : ℕ) (θ : ℝ) (j k : ℤ) :
    rankMap n θ (j, k) = (((j : ℝ) * (Real.pi / n) + (k : ℝ) * θ : ℝ) : Real.Angle) := by
  show j • ((Real.pi / n : ℝ) : Real.Angle) + k • ((θ : ℝ) : Real.Angle) = _
  rw [Real.Angle.coe_add, ← Real.Angle.coe_zsmul, ← Real.Angle.coe_zsmul, zsmul_eq_mul,
    zsmul_eq_mul]
end Erdos634.Geometry
end

section
open scoped Classical
namespace Erdos634.Geometry
variable {N : ℕ}
theorem Tri.oppLen_succ (T : Tri) (v : Fin 3) : T.oppLen (v + 1) = dist (T.pts (v + 2)) (T.pts v) := by
  unfold Tri.oppLen
  rw [show v + 1 + 1 = v + 2 by fin_cases v <;> rfl, show v + 1 + 2 = v by fin_cases v <;> rfl]
theorem Tri.oppLen_succ2 (T : Tri) (v : Fin 3) : T.oppLen (v + 2) = dist (T.pts (v + 1)) (T.pts v) := by
  unfold Tri.oppLen
  rw [show v + 2 + 1 = v by fin_cases v <;> rfl, show v + 2 + 2 = v + 1 by fin_cases v <;> rfl,
    dist_comm]
theorem Tri.sum_rot (T : Tri) (n : ℕ) (v : Fin 3) :
    ∑ k, T.oppLen k ^ n = T.oppLen v ^ n + T.oppLen (v + 1) ^ n + T.oppLen (v + 2) ^ n := by
  rw [Fin.sum_univ_three]
  have hv : v = 0 ∨ v = 1 ∨ v = 2 := by fin_cases v <;> simp
  rcases hv with rfl | rfl | rfl
  · rfl
  · show _ = T.oppLen 1 ^ n + T.oppLen 2 ^ n + T.oppLen 0 ^ n; ring
  · show _ = T.oppLen 2 ^ n + T.oppLen 0 ^ n + T.oppLen 1 ^ n; ring
theorem Tri.sum_perm (T : Tri) (n : ℕ) (σ : Equiv.Perm (Fin 3)) :
    ∑ k, T.oppLen k ^ n = T.oppLen (σ 0) ^ n + T.oppLen (σ 1) ^ n + T.oppLen (σ 2) ^ n := by
  rw [← Equiv.sum_comp σ (fun k => T.oppLen k ^ n), Fin.sum_univ_three]
theorem Tri.lawCos (T : Tri) (v : Fin 3) :
    T.oppLen v ^ 2 = T.oppLen (v + 1) ^ 2 + T.oppLen (v + 2) ^ 2
      - 2 * T.oppLen (v + 1) * T.oppLen (v + 2) * Real.cos (T.angleAt v) := by
  have hlaw :=
    EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
      (T.pts (v + 1)) (T.pts v) (T.pts (v + 2))
  rw [T.oppLen_succ, T.oppLen_succ2]
  show dist (T.pts (v + 1)) (T.pts (v + 2)) ^ 2 = _ - _ * Real.cos
    (EuclideanGeometry.angle (T.pts (v + 1)) (T.pts v) (T.pts (v + 2)))
  linear_combination hlaw
theorem Tri.lawCos_perm (T : Tri) (σ : Equiv.Perm (Fin 3)) :
    T.oppLen (σ 2) ^ 2 = T.oppLen (σ 0) ^ 2 + T.oppLen (σ 1) ^ 2
      - 2 * T.oppLen (σ 0) * T.oppLen (σ 1) * Real.cos (T.angleAt (σ 2)) := by
  have hl := T.lawCos (σ 2)
  have r1 := T.sum_rot 1 (σ 2)
  have p1 := T.sum_perm 1 σ
  have r2 := T.sum_rot 2 (σ 2)
  have p2 := T.sum_perm 2 σ
  simp only [pow_one] at r1 p1
  set x := T.oppLen (σ 2 + 1)
  set y := T.oppLen (σ 2 + 2)
  set A := T.oppLen (σ 0)
  set B := T.oppLen (σ 1)
  set C := T.oppLen (σ 2)
  set co := Real.cos (T.angleAt (σ 2))
  have hs1 : x + y = A + B := by linarith
  have hs2 : x ^ 2 + y ^ 2 = A ^ 2 + B ^ 2 := by linarith
  linear_combination hl + (1 + co) * hs2 - co * (x + y + A + B) * hs1
theorem Tri.four_detTri_sq_sym (T : Tri) :
    4 * Erdos634.AreaDet.detTri T ^ 2
      = (∑ k, T.oppLen k ^ 2) ^ 2 - 2 * ∑ k, T.oppLen k ^ 4 := by
  rw [T.four_detTri_sq, Fin.sum_univ_three, Fin.sum_univ_three]
  ring
end Erdos634.Geometry
end

section

section
namespace TriangleTiling.ThreeAlpha
open Erdos634.Geometry
variable {N : ℕ} (D : CongruentDissection N)
end TriangleTiling.ThreeAlpha
end

section
namespace TriangleTiling.ThreeAlpha
open Erdos634.Geometry EuclideanGeometry
end TriangleTiling.ThreeAlpha
end

section
namespace TriangleTiling.ThreeAlpha
open Erdos634.Geometry EuclideanGeometry Set
end TriangleTiling.ThreeAlpha
end

section
namespace Erdos634.SssCongruent
open Erdos634.Geometry RealInnerProductSpace
noncomputable def ev (T : Tri) : Fin 2 → Plane := ![T.pts 1 - T.pts 0, T.pts 2 - T.pts 0]
theorem ev_indep (T : Tri) : LinearIndependent ℝ (ev T) := by
  rw [ev, LinearIndependent.pair_iff]
  intro s t hst
  have haff := affineIndependent_iff.mp T.indep Finset.univ ![-s - t, s, t]
  have hw : ∑ i, (![-s - t, s, t] : Fin 3 → ℝ) i = 0 := by
    simp [Fin.sum_univ_three]; ring
  have hp : ∑ i, (![-s - t, s, t] : Fin 3 → ℝ) i • T.pts i = 0 := by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
    have h : s • (T.pts 1 - T.pts 0) + t • (T.pts 2 - T.pts 0) = 0 := hst
    rw [smul_sub, smul_sub] at h
    rw [sub_smul, neg_smul]
    linear_combination (norm := module) h
  have hz := haff hw hp
  have h1 := hz 1 (Finset.mem_univ _)
  have h2 := hz 2 (Finset.mem_univ _)
  simp only [Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons] at h1 h2
  exact ⟨h1, h2⟩
noncomputable def evBasis (T : Tri) : Module.Basis (Fin 2) ℝ Plane :=
  basisOfLinearIndependentOfCardEqFinrank (ev_indep T) (by simp)
@[simp] theorem evBasis_apply (T : Tri) (i : Fin 2) : evBasis T i = ev T i := by
  simp [evBasis, coe_basisOfLinearIndependentOfCardEqFinrank]
theorem inner_ev_eq {T U : Tri} (hd : ∀ i j, dist (T.pts i) (T.pts j) = dist (U.pts i) (U.pts j))
    (i j : Fin 2) : ⟪ev T i, ev T j⟫ = ⟪ev U i, ev U j⟫ := by
  have hnorm : ∀ (V : Tri) (a b : Fin 3), ‖V.pts a - V.pts b‖ = dist (V.pts a) (V.pts b) :=
    fun V a b => (dist_eq_norm _ _).symm
  have key : ∀ (V : Tri) (a b : Fin 2),
      ⟪ev V a, ev V b⟫
        = (dist (V.pts a.succ) (V.pts 0) ^ 2 + dist (V.pts b.succ) (V.pts 0) ^ 2
            - dist (V.pts a.succ) (V.pts b.succ) ^ 2) / 2 := by
    intro V a b
    have hsub : ev V a - ev V b = V.pts a.succ - V.pts b.succ := by
      fin_cases a <;> fin_cases b <;> simp [ev] <;> abel
    have hpol : ⟪ev V a, ev V b⟫ = (‖ev V a‖ ^ 2 + ‖ev V b‖ ^ 2 - ‖ev V a - ev V b‖ ^ 2) / 2 := by
      rw [@norm_sub_sq_real]; ring
    rw [hpol, hsub]
    have hea : ev V a = V.pts a.succ - V.pts 0 := by fin_cases a <;> simp [ev]
    have heb : ev V b = V.pts b.succ - V.pts 0 := by fin_cases b <;> simp [ev]
    rw [hea, heb, hnorm, hnorm, hnorm]
  rw [key T, key U, hd, hd, hd]
noncomputable def evMap (T U : Tri) : Plane →ₗ[ℝ] Plane := (evBasis T).constr ℝ (ev U)
theorem evMap_basis (T U : Tri) (i : Fin 2) : evMap T U (ev T i) = ev U i := by
  rw [evMap, ← evBasis_apply T i, Module.Basis.constr_basis]
theorem expand (T : Tri) (x : Plane) :
    x = (evBasis T).repr x 0 • ev T 0 + (evBasis T).repr x 1 • ev T 1 := by
  conv_lhs => rw [← (evBasis T).sum_repr x]
  rw [Fin.sum_univ_two, evBasis_apply, evBasis_apply]
theorem evMap_expand (T U : Tri) (x : Plane) :
    evMap T U x = (evBasis T).repr x 0 • ev U 0 + (evBasis T).repr x 1 • ev U 1 := by
  conv_lhs => rw [expand T x]
  rw [map_add, map_smul, map_smul, evMap_basis, evMap_basis]
theorem evMap_inner {T U : Tri} (hd : ∀ i j, dist (T.pts i) (T.pts j) = dist (U.pts i) (U.pts j))
    (x y : Plane) : ⟪evMap T U x, evMap T U y⟫ = ⟪x, y⟫ := by
  conv_lhs => rw [evMap_expand, evMap_expand]
  conv_rhs => rw [expand T x, expand T y]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    ← inner_ev_eq hd]
noncomputable def evEquiv (T U : Tri) : Plane ≃ₗ[ℝ] Plane :=
  (evBasis T).equiv (evBasis U) (Equiv.refl (Fin 2))
theorem evEquiv_eq (T U : Tri) (x : Plane) : evEquiv T U x = evMap T U x := by
  have hb : ∀ i, (evEquiv T U).toLinearMap (evBasis T i) = evMap T U (evBasis T i) := by
    intro i
    show evEquiv T U (evBasis T i) = evMap T U (evBasis T i)
    rw [evEquiv, Module.Basis.equiv_apply]
    simp only [Equiv.refl_apply, evBasis_apply, evMap_basis]
  exact congrFun (congrArg DFunLike.coe ((evBasis T).ext hb)) x
noncomputable def evIso {T U : Tri}
    (hd : ∀ i j, dist (T.pts i) (T.pts j) = dist (U.pts i) (U.pts j)) : Plane ≃ₗᵢ[ℝ] Plane :=
  (evEquiv T U).isometryOfInner (by
    intro x y
    rw [evEquiv_eq, evEquiv_eq]
    exact evMap_inner hd x y)
@[simp] theorem evIso_apply {T U : Tri}
    (hd : ∀ i j, dist (T.pts i) (T.pts j) = dist (U.pts i) (U.pts j)) (x : Plane) :
    evIso hd x = evMap T U x := by
  rw [evIso, LinearEquiv.coe_isometryOfInner, evEquiv_eq]
noncomputable def sssIso {T U : Tri}
    (hd : ∀ i j, dist (T.pts i) (T.pts j) = dist (U.pts i) (U.pts j)) : Plane ≃ᵢ Plane :=
  ((IsometryEquiv.addRight (-T.pts 0)).trans (evIso hd).toIsometryEquiv).trans
    (IsometryEquiv.addRight (U.pts 0))
theorem sssIso_apply {T U : Tri}
    (hd : ∀ i j, dist (T.pts i) (T.pts j) = dist (U.pts i) (U.pts j)) (x : Plane) :
    sssIso hd x = evMap T U (x + -T.pts 0) + U.pts 0 := by
  show evIso hd (x + -T.pts 0) + U.pts 0 = _
  rw [evIso_apply]
theorem congruent_of_dist {T U : Tri}
    (hd : ∀ i j, dist (T.pts i) (T.pts j) = dist (U.pts i) (U.pts j)) : T.Congruent U := by
  refine ⟨sssIso hd, Equiv.refl _, ?_⟩
  have htri : ∀ y : Fin 3, y = 0 ∨ y = 1 ∨ y = 2 := by decide
  intro k
  show sssIso hd (T.pts k) = U.pts k
  rcases htri k with rfl | rfl | rfl
  · rw [sssIso_apply]
    have h0 : T.pts 0 + -T.pts 0 = (0 : Plane) := by abel
    rw [h0, map_zero, zero_add]
  · rw [sssIso_apply]
    have h1 : T.pts 1 + -T.pts 0 = ev T 0 := by simp [ev]; abel
    rw [h1, evMap_basis]
    show U.pts 1 - U.pts 0 + U.pts 0 = U.pts 1
    abel
  · rw [sssIso_apply]
    have h2 : T.pts 2 + -T.pts 0 = ev T 1 := by simp [ev]; abel
    rw [h2, evMap_basis]
    show U.pts 2 - U.pts 0 + U.pts 0 = U.pts 2
    abel
end Erdos634.SssCongruent
end

/-! ## Bridge: cut data (Mathlib triangles) to a Bonfioli congruent dissection -/

namespace OMA.E634S

open Erdos634.Geometry

abbrev Tr := Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))

/-- The Bonfioli triangle with the same vertices as a Mathlib triangle. -/
def ofS (s : Tr) : Tri := ⟨s.points, s.independent⟩

theorem carrier_ofS (s : Tr) : (ofS s).carrier = s.closedInterior := by
  simp [Tri.carrier, ofS]

/-- The vertices of a triangle in the plane, as an affine basis. -/
noncomputable def basisOf (s : Tr) : AffineBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨s.points, s.independent,
    s.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)⟩

theorem basisOf_coe (s : Tr) : ⇑(basisOf s) = s.points := rfl

theorem interior_carrier_subset (s : Tr) : interior (ofS s).carrier ⊆ s.interior := by
  intro x hx
  have hx' : x ∈ interior (convexHull ℝ (Set.range (basisOf s))) := by
    rw [basisOf_coe]; exact hx
  rw [AffineBasis.interior_convexHull] at hx'
  have hpos : ∀ i, 0 < (basisOf s).coord i x := hx'
  have hsum : ∑ i, (basisOf s).coord i x = 1 := (basisOf s).sum_coord_apply_eq_one x
  have hx_eq : Finset.univ.affineCombination ℝ s.points (fun i => (basisOf s).coord i x) = x := by
    have := (basisOf s).affineCombination_coord_eq_self x
    rwa [basisOf_coe] at this
  rw [← hx_eq, Affine.Simplex.affineCombination_mem_interior_iff hsum]
  intro i
  refine ⟨hpos i, ?_⟩
  have h0 := hpos 0
  have h1 := hpos 1
  have h2 := hpos 2
  rw [Fin.sum_univ_three] at hsum
  fin_cases i <;> simp <;> linarith

theorem congruent_of_cong {s t : Tr} (h : Congruent s.points t.points) : (ofS s).Congruent (ofS t) := by
  apply Erdos634.SssCongruent.congruent_of_dist
  intro i j
  have := h i j
  simp only [edist_dist] at this
  exact (ENNReal.ofReal_eq_ofReal_iff dist_nonneg dist_nonneg).mp this

/-- The congruent dissection built from cut data, with model the tile t. -/
noncomputable def mk {p : ℕ} (T : Tr) (Ts : Fin p → Tr)
    (hc : ∀ i j, Congruent (Ts i).points (Ts j).points)
    (hd : Pairwise (fun i j => Disjoint (Ts i).interior (Ts j).interior))
    (hu : ⋃ i, (Ts i).closedInterior = T.closedInterior) (t : Fin p) : CongruentDissection p :=
  { target := ofS T
    tile := fun i => ofS (Ts i)
    covers := by simp only [carrier_ofS]; exact hu
    interiors_disjoint := fun i j hij =>
      (hd hij).mono (interior_carrier_subset _) (interior_carrier_subset _)
    model := ofS (Ts t)
    tiles_congruent := fun i => congruent_of_cong (hc i t) }

end OMA.E634S

namespace OMA.E634H

theorem vec_comp {f : Fin 3 → ℝ} {σ : Equiv.Perm (Fin 3)} {x y z : ℝ} (h : f ∘ σ = ![x, y, z]) :
    f (σ 0) = x ∧ f (σ 1) = y ∧ f (σ 2) = z :=
  ⟨by simpa using congrFun h 0, by simpa using congrFun h 1, by simpa using congrFun h 2⟩

end OMA.E634H

namespace OMA.Leaf5Proof
open scoped Classical
open Erdos634.Geometry

def parSign (j : ℤ) : ℤ := if j % 2 = 0 then 1 else -1

theorem parSign_add_even (j k : ℤ) : parSign (j + 2 * k) = parSign j := by
  unfold parSign; split_ifs <;> omega

theorem parSign_add_odd (j k : ℤ) : parSign (j + (2 * k + 1)) = - parSign j := by
  unfold parSign; split_ifs <;> omega

theorem parSign_sub_even (j k : ℤ) : parSign (j - 2 * k) = parSign j := by
  have : j - 2 * k = j + 2 * (-k) := by ring
  rw [this, parSign_add_even]

theorem parSign_sub_odd (j k : ℤ) : parSign (j - (2 * k + 1)) = - parSign j := by
  have : j - (2 * k + 1) = j + (2 * (-k - 1) + 1) := by ring
  rw [this, parSign_add_odd]

theorem parSign_zero : parSign 0 = 1 := rfl

theorem rank3_uniq {α : ℝ} (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) {j1 k1 j2 k2 : ℤ}
    (h : rankMap 3 α (j1, k1) = rankMap 3 α (j2, k2)) :
    k1 = k2 ∧ parSign j1 = parSign j2 := by
  have h0 : rankMap 3 α (j1 - j2, k1 - k2) = 0 := by
    have hsub : (j1 - j2, k1 - k2) = (j1, k1) - (j2, k2) := rfl
    rw [hsub, map_sub, sub_eq_zero]
    exact h
  rw [rankMap_apply, Real.Angle.coe_eq_zero_iff] at h0
  obtain ⟨m, hm⟩ := h0
  rw [zsmul_eq_mul] at hm
  have hk : k1 = k2 := by
    by_contra hne
    have hne' : (k1 : ℝ) - (k2 : ℝ) ≠ 0 := by
      have : ((k1 - k2 : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr hne)
      simpa using this
    apply hα
    refine ⟨((6 * m - (j1 - j2) : ℤ) : ℚ) / ((3 * (k1 - k2) : ℤ) : ℚ), ?_⟩
    push_cast
    rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero (by norm_num) hne')]
    push_cast at hm
    linarith
  subst hk
  have hjR : ((j1 - j2 : ℤ) : ℝ) * (Real.pi / 3) = (m : ℝ) * (2 * Real.pi) := by
    simpa using hm.symm
  have hj6 : (((j1 - j2 : ℤ) : ℝ) - 6 * (m : ℝ)) * Real.pi = 0 := by linarith
  have hj6' : ((j1 - j2 : ℤ) : ℝ) = ((6 * m : ℤ) : ℝ) := by
    have h1 := (mul_eq_zero.mp hj6).resolve_right Real.pi_ne_zero
    rw [Int.cast_mul, Int.cast_ofNat]; linarith
  have hjZ : j1 - j2 = 6 * m := Int.cast_inj.mp hj6'
  have hj1 : j1 = j2 + 2 * (3 * m) := by omega
  exact ⟨rfl, by rw [hj1, parSign_add_even]⟩

noncomputable def harriesPhi (α : ℝ) (anc : Real.Angle) (m : ℤ) (d : Dir) : ℝ :=
  if h : ∃ j : ℤ, d.angle = anc + rankMap 3 α (j, m) then (parSign h.choose : ℝ) else 0

theorem harriesPhi_eval {α : ℝ} (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (anc : Real.Angle) (m : ℤ) (d : Dir) {j k : ℤ}
    (hd : d.angle = anc + rankMap 3 α (j, k)) :
    harriesPhi α anc m d = if m = k then (parSign j : ℝ) else 0 := by
  unfold harriesPhi
  by_cases hmk : m = k
  · subst hmk
    have hex : ∃ j' : ℤ, d.angle = anc + rankMap 3 α (j', m) := ⟨j, hd⟩
    rw [dif_pos hex, if_pos rfl]
    have heq : rankMap 3 α (hex.choose, m) = rankMap 3 α (j, m) :=
      add_left_cancel (hex.choose_spec.symm.trans hd)
    rw [(rank3_uniq hα heq).2]
  · rw [if_neg hmk, dif_neg]
    rintro ⟨j', hj'⟩
    have heq : rankMap 3 α (j', m) = rankMap 3 α (j, k) :=
      add_left_cancel (hj'.symm.trans hd)
    exact hmk (rank3_uniq hα heq).1

theorem harriesPhi_odd {α : ℝ} (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (anc : Real.Angle) (m : ℤ) (d : Dir) :
    harriesPhi α anc m (Dir.neg d) = - harriesPhi α anc m d := by
  have hpi : ((Real.pi : ℝ) : Real.Angle) = rankMap 3 α (3, 0) := by
    rw [rankMap_apply]; congr 1; push_cast; ring
  unfold harriesPhi
  by_cases h : ∃ j : ℤ, d.angle = anc + rankMap 3 α (j, m)
  · obtain ⟨j, hj⟩ := h
    have h2 : (Dir.neg d).angle = anc + rankMap 3 α (j + 3, m) := by
      rw [Dir.angle_neg, hj, hpi, add_assoc, ← map_add]
      have hp : ((j, m) : ℤ × ℤ) + (3, 0) = (j + 3, m) := by ext <;> simp
      rw [hp]
    have hex : ∃ j' : ℤ, d.angle = anc + rankMap 3 α (j', m) := ⟨j, hj⟩
    have hneg : ∃ j' : ℤ, (Dir.neg d).angle = anc + rankMap 3 α (j', m) := ⟨j + 3, h2⟩
    rw [dif_pos hex, dif_pos hneg]
    have h1 := (rank3_uniq hα (add_left_cancel (hex.choose_spec.symm.trans hj))).2
    have h3 := (rank3_uniq hα (add_left_cancel (hneg.choose_spec.symm.trans h2))).2
    rw [h1, h3]
    have hodd : parSign (j + 3) = - parSign j := by
      have : j + 3 = j + (2 * 1 + 1) := by ring
      rw [this, parSign_add_odd]
    rw [hodd, Int.cast_neg]
  · rw [dif_neg h, neg_zero, dif_neg]
    rintro ⟨j', hj'⟩
    apply h
    refine ⟨j' - 3, ?_⟩
    have h1 : d.angle = (Dir.neg d).angle - ((Real.pi : ℝ) : Real.Angle) := by
      rw [Dir.angle_neg, add_sub_cancel_right]
    rw [h1, hj', hpi, add_sub_assoc, ← map_sub]
    have hp : ((j', m) : ℤ × ℤ) - (3, 0) = (j' - 3, m) := by ext <;> simp
    rw [hp]

def InGrid (α : ℝ) (anc : Real.Angle) (θ : Real.Angle) : Prop :=
  ∃ j k : ℤ, θ = anc + rankMap 3 α (j, k)

theorem inGrid_add_rank {α : ℝ} {anc θ : Real.Angle} (h : InGrid α anc θ) (j k : ℤ) :
    InGrid α anc (θ + rankMap 3 α (j, k)) := by
  obtain ⟨j0, k0, rfl⟩ := h
  exact ⟨j0 + j, k0 + k, by rw [add_assoc, ← map_add]; rfl⟩

theorem inGrid_sub_rank {α : ℝ} {anc θ : Real.Angle} (h : InGrid α anc θ) (j k : ℤ) :
    InGrid α anc (θ - rankMap 3 α (j, k)) := by
  obtain ⟨j0, k0, rfl⟩ := h
  exact ⟨j0 - j, k0 - k, by rw [add_sub_assoc, ← map_sub]; rfl⟩

theorem inGrid_neg {α : ℝ} {anc : Real.Angle} {d : Dir} (h : InGrid α anc d.angle) :
    InGrid α anc (Dir.neg d).angle := by
  rw [Dir.angle_neg]
  have hpi : ((Real.pi : ℝ) : Real.Angle) = rankMap 3 α (3, 0) := by
    rw [rankMap_apply]; congr 1; push_cast; ring
  rw [hpi]
  exact inGrid_add_rank h 3 0

theorem pi_sub_mem_rank3 {α x : ℝ} (hx : x = α ∨ x = Real.pi / 3 - α ∨ x = 2 * Real.pi / 3) :
    ∃ j k : ℤ, ((Real.pi - x : ℝ) : Real.Angle) = rankMap 3 α (j, k) := by
  rcases hx with rfl | rfl | rfl
  · refine ⟨3, -1, ?_⟩; rw [rankMap_apply]; congr 1; push_cast; ring
  · refine ⟨2, 1, ?_⟩; rw [rankMap_apply]; congr 1; push_cast; ring
  · refine ⟨1, 0, ?_⟩; rw [rankMap_apply]; congr 1; push_cast; ring

theorem tri_inGrid_all {T : Tri} {α : ℝ} {anc : Real.Angle}
    (hang : ∀ k : Fin 3, T.angleAt k = α ∨ T.angleAt k = Real.pi / 3 - α ∨ T.angleAt k = 2 * Real.pi / 3)
    {k0 : Fin 3} (hk0 : InGrid α anc (T.leftUnit k0).angle) :
    ∀ k : Fin 3, InGrid α anc (T.leftUnit k).angle := by
  have hstep : ∀ k : Fin 3, InGrid α anc (T.leftUnit k).angle →
      InGrid α anc (T.leftUnit (k + 1)).angle := by
    intro k hk
    obtain ⟨j, l, hjl⟩ := pi_sub_mem_rank3 (hang (k + 1))
    rcases T.det_pos_or_neg with hpos | hneg
    · rw [T.leftUnit_turn_of_pos hpos k, hjl]
      exact inGrid_add_rank hk j l
    · have h1 := T.leftUnit_turn_of_neg hneg k
      have h2 : (T.leftUnit (k + 1)).angle = (T.leftUnit k).angle - ((Real.pi - T.angleAt (k + 1) : ℝ) : Real.Angle) := by
        rw [h1, add_sub_cancel_right]
      rw [h2, hjl]
      exact inGrid_sub_rank hk j l
  have hk1 := hstep k0 hk0
  have hk2 := hstep (k0 + 1) hk1
  intro k
  have hor : k = k0 ∨ k = k0 + 1 ∨ k = k0 + 1 + 1 := by
    fin_cases k0 <;> fin_cases k <;> simp
  rcases hor with rfl | rfl | rfl <;> assumption

theorem all_tiles_inGrid {N : ℕ} (D : CongruentDissection N) {α : ℝ}
    (hmod : ∀ k : Fin 3, D.model.angleAt k = α ∨ D.model.angleAt k = Real.pi / 3 - α ∨
      D.model.angleAt k = 2 * Real.pi / 3) :
    ∀ (i : Fin N) (k : Fin 3), InGrid α (D.target.leftUnit 0).angle ((D.tile i).leftUnit k).angle := by
  have htile_ang : ∀ (i : Fin N) (k : Fin 3),
      (D.tile i).angleAt k = α ∨ (D.tile i).angleAt k = Real.pi / 3 - α ∨
      (D.tile i).angleAt k = 2 * Real.pi / 3 := by
    intro i k
    obtain ⟨σ, hσ⟩ := (D.tiles_congruent i).exists_perm
    rw [(hσ k).1]
    exact hmod (σ k)
  -- Find a tile edge on side 0 of D.target
  have hne : (D.toDissection.sideEdges 0).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hsum := D.toDissection.side_len_sum 0
    rw [hemp, Finset.sum_empty] at hsum
    have hpos : 0 < dist (D.target.pts 0) (D.target.pts (0 + 1)) := by
      have : D.target.oppLen 2 = dist (D.target.pts 0) (D.target.pts (0 + 1)) := by
        unfold Tri.oppLen; rfl
      rw [← this]; exact D.target.oppLen_pos 2
    linarith
  obtain ⟨e, he⟩ := hne
  have heDir : D.toDissection.eDir e = D.target.leftUnit 0 :=
    D.toDissection.eDir_of_side (Finset.mem_filter.mp he).2
  have hbase : ∀ k : Fin 3, InGrid α (D.target.leftUnit 0).angle ((D.tile e.1).leftUnit k).angle := by
    apply tri_inGrid_all (htile_ang e.1) (k0 := e.2)
    change InGrid α (D.target.leftUnit 0).angle (D.toDissection.eDir e).angle
    rw [heDir]
    exact ⟨0, 0, by simp [rankMap_apply]⟩
  intro i
  have hconn := D.toDissection.adjConnected e.1 i
  induction hconn with
  | refl => exact hbase
  | tail _ hadj ih =>
    obtain ⟨k, l, hkl⟩ := hadj.leftUnit_neg
    apply tri_inGrid_all (htile_ang _) (k0 := l)
    rw [hkl]
    exact inGrid_neg (ih k)

theorem target_flux_harries {T : Tri} {α : ℝ} (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (hEq : ∀ k : Fin 3, T.angleAt k = Real.pi / 3) (m : ℤ) :
    T.flux (harriesPhi α (T.leftUnit 0).angle m) = if m = 0 then 3 * T.oppLen 0 else 0 := by
  set anc := (T.leftUnit 0).angle
  have h01 : T.oppLen 1 = T.oppLen 0 := by
    have hls := T.lawSin 0 1
    rw [hEq 0, hEq 1] at hls
    have hsin : 0 < Real.sin (Real.pi / 3) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    exact mul_left_cancel₀ hsin.ne' hls
  have h02 : T.oppLen 2 = T.oppLen 0 := by
    have hls := T.lawSin 0 2
    rw [hEq 0, hEq 2] at hls
    have hsin : 0 < Real.sin (Real.pi / 3) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    exact mul_left_cancel₀ hsin.ne' hls
  have hpi23 : ((Real.pi - Real.pi / 3 : ℝ) : Real.Angle) = rankMap 3 α (2, 0) := by
    rw [rankMap_apply]; congr 1; push_cast; ring
  have ha0 : (T.leftUnit 0).angle = anc + rankMap 3 α (0, 0) := by simp [anc, rankMap_apply]
  have ha12 : (∃ j1 j2 : ℤ, parSign j1 = 1 ∧ parSign j2 = 1 ∧
      (T.leftUnit 1).angle = anc + rankMap 3 α (j1, 0) ∧
      (T.leftUnit 2).angle = anc + rankMap 3 α (j2, 0)) := by
    rcases T.det_pos_or_neg with hpos | hneg
    · have t1 := T.leftUnit_turn_of_pos hpos 0
      have t2 := T.leftUnit_turn_of_pos hpos 1
      simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl, hEq, hpi23] at t1 t2
      refine ⟨2, 4, by decide, by decide, t1, ?_⟩
      rw [t2, t1, add_assoc, ← map_add]; rfl
    · have t0 := T.leftUnit_turn_of_neg hneg 0
      have t1 := T.leftUnit_turn_of_neg hneg 1
      simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl, hEq, hpi23] at t0 t1
      have e1 : (T.leftUnit 1).angle = anc + rankMap 3 α (-2, 0) := by
        have : (T.leftUnit 1).angle = (T.leftUnit 0).angle - rankMap 3 α (2, 0) := by rw [t0, add_sub_cancel_right]
        rw [this, sub_eq_add_neg, ← map_neg]; rfl
      have e2 : (T.leftUnit 2).angle = anc + rankMap 3 α (-4, 0) := by
        have : (T.leftUnit 2).angle = (T.leftUnit 1).angle - rankMap 3 α (2, 0) := by rw [t1, add_sub_cancel_right]
        rw [this, e1, add_sub_assoc, ← map_sub]; rfl
      exact ⟨-2, -4, by decide, by decide, e1, e2⟩
  obtain ⟨j1, j2, hp1, hp2, ha1, ha2⟩ := ha12
  unfold Tri.flux
  rw [Fin.sum_univ_three]
  simp only [smul_eq_mul, show (0 : Fin 3) + 1 = 1 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl]
  change T.oppLen 2 * harriesPhi α anc m (T.leftUnit 0) +
    T.oppLen 0 * harriesPhi α anc m (T.leftUnit 1) +
    T.oppLen 1 * harriesPhi α anc m (T.leftUnit 2) = _
  rw [h01, h02, harriesPhi_eval hα anc m _ ha0, harriesPhi_eval hα anc m _ ha1,
    harriesPhi_eval hα anc m _ ha2, parSign_zero, hp1, hp2]
  split_ifs <;> push_cast <;> ring

theorem tile_flux_harries {T : Tri} {α a b c : ℝ} (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    {anc : Real.Angle} (hg : ∀ k : Fin 3, InGrid α anc (T.leftUnit k).angle)
    (τ : Equiv.Perm (Fin 3))
    (hA0 : T.angleAt (τ 0) = α) (hA1 : T.angleAt (τ 1) = Real.pi / 3 - α)
    (hA2 : T.angleAt (τ 2) = 2 * Real.pi / 3)
    (hL0 : T.oppLen (τ 0) = a) (hL1 : T.oppLen (τ 1) = b) (hL2 : T.oppLen (τ 2) = c) :
    ∃ (ε k η : ℤ), (ε = 1 ∨ ε = -1) ∧ (η = 1 ∨ η = -1) ∧
      ∀ m : ℤ, T.flux (harriesPhi α anc m) =
        (ε : ℝ) * ((if m = k then a - b else 0) + (if m = k + η then c else 0)) := by
  have hperm_aux : ∀ u v w : Fin 3, u ≠ v → u ≠ w → v ≠ w →
      (v = u + 1 ∧ w = u + 2) ∨ (v = u + 2 ∧ w = u + 1) := by decide
  have hflux_aux : ∀ (u : Fin 3) (m : ℤ), T.flux (harriesPhi α anc m) =
      T.oppLen u * harriesPhi α anc m (T.leftUnit (u + 1)) +
      T.oppLen (u + 1) * harriesPhi α anc m (T.leftUnit (u + 2)) +
      T.oppLen (u + 2) * harriesPhi α anc m (T.leftUnit u) := by
    intro u m
    unfold Tri.flux Tri.oppLen
    rw [Fin.sum_univ_three]
    fin_cases u <;> simp [smul_eq_mul] <;> ring
  have hu21_aux : ∀ u : Fin 3, u + 2 + 1 = u := by decide
  have hu11_aux : ∀ u : Fin 3, u + 1 + 1 = u + 2 := by decide
  set u := τ 0
  have hperm : (τ 1 = u + 1 ∧ τ 2 = u + 2) ∨ (τ 1 = u + 2 ∧ τ 2 = u + 1) :=
    hperm_aux u (τ 1) (τ 2)
      (fun e => by have := τ.injective e; exact absurd this (by decide))
      (fun e => by have := τ.injective e; exact absurd this (by decide))
      (fun e => by have := τ.injective e; exact absurd this (by decide))
  have hflux_u : ∀ m : ℤ, T.flux (harriesPhi α anc m) =
      T.oppLen u * harriesPhi α anc m (T.leftUnit (u + 1)) +
      T.oppLen (u + 1) * harriesPhi α anc m (T.leftUnit (u + 2)) +
      T.oppLen (u + 2) * harriesPhi α anc m (T.leftUnit u) := hflux_aux u
  obtain ⟨j0, k0, hj0⟩ := hg (u + 1)
  have hεpm : parSign j0 = 1 ∨ parSign j0 = -1 := by unfold parSign; split_ifs <;> simp
  have hpiA : ((Real.pi - α : ℝ) : Real.Angle) = rankMap 3 α (3, -1) := by
    rw [rankMap_apply]; congr 1; push_cast; ring
  have hpiB : ((Real.pi - (Real.pi / 3 - α) : ℝ) : Real.Angle) = rankMap 3 α (2, 1) := by
    rw [rankMap_apply]; congr 1; push_cast; ring
  have hpiC : ((Real.pi - 2 * Real.pi / 3 : ℝ) : Real.Angle) = rankMap 3 α (1, 0) := by
    rw [rankMap_apply]; congr 1; push_cast; ring
  have hstep_pos : ∀ (hpos : 0 < T.det) (x : Fin 3),
      (T.leftUnit (x + 1)).angle = (T.leftUnit x).angle + ((Real.pi - T.angleAt (x + 1) : ℝ) : Real.Angle) :=
    fun hpos x => T.leftUnit_turn_of_pos hpos x
  have hstep_neg : ∀ (hneg : T.det < 0) (x : Fin 3),
      (T.leftUnit (x + 1)).angle = (T.leftUnit x).angle - ((Real.pi - T.angleAt (x + 1) : ℝ) : Real.Angle) :=
    fun hneg x => by rw [T.leftUnit_turn_of_neg hneg x, add_sub_cancel_right]
  have hu21 : u + 2 + 1 = u := hu21_aux u
  have hu11 : u + 1 + 1 = u + 2 := hu11_aux u
  rcases hperm with ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩
  · -- τ 1 = u + 1 (b at u+2), τ 2 = u + 2 (c at u)
    have hAu : T.angleAt u = α := hA0
    have hAu1 : T.angleAt (u + 1) = Real.pi / 3 - α := ht1 ▸ hA1
    have hAu2 : T.angleAt (u + 2) = 2 * Real.pi / 3 := ht2 ▸ hA2
    have hLu : T.oppLen u = a := hL0
    have hLu1 : T.oppLen (u + 1) = b := ht1 ▸ hL1
    have hLu2 : T.oppLen (u + 2) = c := ht2 ▸ hL2
    rcases T.det_pos_or_neg with hpos | hneg
    · have e2 : (T.leftUnit (u + 2)).angle = anc + rankMap 3 α (j0 + 1, k0) := by
        have := hstep_pos hpos (u + 1)
        rw [hu11, hAu2, hpiC, hj0, add_assoc, ← map_add] at this
        simpa using this
      have e0 : (T.leftUnit u).angle = anc + rankMap 3 α (j0 + 4, k0 + (-1)) := by
        have := hstep_pos hpos (u + 2)
        rw [hu21, hAu, hpiA, e2, add_assoc, ← map_add] at this
        have hpair : ((j0 + 1, k0) : ℤ × ℤ) + (3, -1) = (j0 + 4, k0 + -1) := by ext <;> simp <;> ring
        rwa [hpair] at this
      refine ⟨parSign j0, k0, -1, hεpm, Or.inr rfl, fun m => ?_⟩
      rw [hflux_u m, hLu, hLu1, hLu2, harriesPhi_eval hα anc m _ hj0,
        harriesPhi_eval hα anc m _ e2, harriesPhi_eval hα anc m _ e0]
      have hp1 : parSign (j0 + 1) = - parSign j0 := by
        have : j0 + 1 = j0 + (2 * 0 + 1) := by ring
        rw [this, parSign_add_odd]
      have hp4 : parSign (j0 + 4) = parSign j0 := by
        have : j0 + 4 = j0 + 2 * 2 := by ring
        rw [this, parSign_add_even]
      rw [hp1, hp4]; split_ifs <;> push_cast <;> ring
    · have e2 : (T.leftUnit (u + 2)).angle = anc + rankMap 3 α (j0 - 1, k0) := by
        have := hstep_neg hneg (u + 1)
        rw [hu11, hAu2, hpiC, hj0, add_sub_assoc, ← map_sub] at this
        simpa using this
      have e0 : (T.leftUnit u).angle = anc + rankMap 3 α (j0 - 4, k0 + 1) := by
        have := hstep_neg hneg (u + 2)
        rw [hu21, hAu, hpiA, e2, add_sub_assoc, ← map_sub] at this
        have hpair : ((j0 - 1, k0) : ℤ × ℤ) - (3, -1) = (j0 - 4, k0 + 1) := by ext <;> simp <;> ring
        rwa [hpair] at this
      refine ⟨parSign j0, k0, 1, hεpm, Or.inl rfl, fun m => ?_⟩
      rw [hflux_u m, hLu, hLu1, hLu2, harriesPhi_eval hα anc m _ hj0,
        harriesPhi_eval hα anc m _ e2, harriesPhi_eval hα anc m _ e0]
      have hp1 : parSign (j0 - 1) = - parSign j0 := by
        have : j0 - 1 = j0 - (2 * 0 + 1) := by ring
        rw [this, parSign_sub_odd]
      have hp4 : parSign (j0 - 4) = parSign j0 := by
        have : j0 - 4 = j0 - 2 * 2 := by ring
        rw [this, parSign_sub_even]
      rw [hp1, hp4]; split_ifs <;> push_cast <;> ring
  · -- τ 1 = u + 2 (b at u), τ 2 = u + 1 (c at u+2)
    have hAu : T.angleAt u = α := hA0
    have hAu1 : T.angleAt (u + 1) = 2 * Real.pi / 3 := ht2 ▸ hA2
    have hAu2 : T.angleAt (u + 2) = Real.pi / 3 - α := ht1 ▸ hA1
    have hLu : T.oppLen u = a := hL0
    have hLu1 : T.oppLen (u + 1) = c := ht2 ▸ hL2
    have hLu2 : T.oppLen (u + 2) = b := ht1 ▸ hL1
    rcases T.det_pos_or_neg with hpos | hneg
    · have e2 : (T.leftUnit (u + 2)).angle = anc + rankMap 3 α (j0 + 2, k0 + 1) := by
        have := hstep_pos hpos (u + 1)
        rw [hu11, hAu2, hpiB, hj0, add_assoc, ← map_add] at this
        simpa using this
      have e0 : (T.leftUnit u).angle = anc + rankMap 3 α (j0 + 5, k0) := by
        have := hstep_pos hpos (u + 2)
        rw [hu21, hAu, hpiA, e2, add_assoc, ← map_add] at this
        have hpair : ((j0 + 2, k0 + 1) : ℤ × ℤ) + (3, -1) = (j0 + 5, k0) := by ext <;> simp <;> ring
        rwa [hpair] at this
      refine ⟨parSign j0, k0, 1, hεpm, Or.inl rfl, fun m => ?_⟩
      rw [hflux_u m, hLu, hLu1, hLu2, harriesPhi_eval hα anc m _ hj0,
        harriesPhi_eval hα anc m _ e2, harriesPhi_eval hα anc m _ e0]
      have hp2 : parSign (j0 + 2) = parSign j0 := by
        have : j0 + 2 = j0 + 2 * 1 := by ring
        rw [this, parSign_add_even]
      have hp5 : parSign (j0 + 5) = - parSign j0 := by
        have : j0 + 5 = j0 + (2 * 2 + 1) := by ring
        rw [this, parSign_add_odd]
      rw [hp2, hp5]; split_ifs <;> push_cast <;> ring
    · have e2 : (T.leftUnit (u + 2)).angle = anc + rankMap 3 α (j0 - 2, k0 + (-1)) := by
        have := hstep_neg hneg (u + 1)
        rw [hu11, hAu2, hpiB, hj0, add_sub_assoc, ← map_sub] at this
        have hpair : ((j0, k0) : ℤ × ℤ) - (2, 1) = (j0 - 2, k0 + -1) := by ext <;> simp <;> ring
        rwa [hpair] at this
      have e0 : (T.leftUnit u).angle = anc + rankMap 3 α (j0 - 5, k0) := by
        have := hstep_neg hneg (u + 2)
        rw [hu21, hAu, hpiA, e2, add_sub_assoc, ← map_sub] at this
        have hpair : ((j0 - 2, k0 + -1) : ℤ × ℤ) - (3, -1) = (j0 - 5, k0) := by ext <;> simp <;> ring
        rwa [hpair] at this
      refine ⟨parSign j0, k0, -1, hεpm, Or.inr rfl, fun m => ?_⟩
      rw [hflux_u m, hLu, hLu1, hLu2, harriesPhi_eval hα anc m _ hj0,
        harriesPhi_eval hα anc m _ e2, harriesPhi_eval hα anc m _ e0]
      have hp2 : parSign (j0 - 2) = parSign j0 := by
        have : j0 - 2 = j0 - 2 * 1 := by ring
        rw [this, parSign_sub_even]
      have hp5 : parSign (j0 - 5) = - parSign j0 := by
        have : j0 - 5 = j0 - (2 * 2 + 1) := by ring
        rw [this, parSign_sub_odd]
      rw [hp2, hp5]; split_ifs <;> push_cast <;> ring

theorem coprime_triple_120 {A B C : ℕ} (hAB0 : 0 < A) (hB0 : 0 < B)
    (hC2 : C ^ 2 = A ^ 2 + A * B + B ^ 2) (hgcd : Nat.gcd (Nat.gcd A B) C = 1) :
    Nat.Coprime C (3 * A * B) ∧ Nat.Coprime (Int.natAbs ((A : ℤ) - B)) (3 * A * B) := by
  have hAB : Nat.Coprime A B := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd hne
    have hqA : q ∣ A := dvd_trans hqd (Nat.gcd_dvd_left A B)
    have hqB : q ∣ B := dvd_trans hqd (Nat.gcd_dvd_right A B)
    have hqC2 : q ∣ C ^ 2 := by
      rw [hC2]
      exact dvd_add (dvd_add (dvd_pow hqA (by norm_num)) (dvd_mul_of_dvd_left hqA B))
        (dvd_pow hqB (by norm_num))
    have hqC : q ∣ C := hqp.dvd_of_dvd_pow hqC2
    have hq1 : q ∣ 1 := hgcd ▸ Nat.dvd_gcd hqd hqC
    exact hqp.not_dvd_one hq1
  have h3C : ¬ (3 ∣ C) := by
    intro h3
    have hd2 : ((A : ℤ) - B) ^ 2 + 3 * (A : ℤ) * B = (C : ℤ) ^ 2 := by
      have hZ : (C : ℤ) ^ 2 = (A : ℤ) ^ 2 + (A : ℤ) * B + (B : ℤ) ^ 2 := by exact_mod_cast hC2
      linarith
    have h3Z : (3 : ℤ) ∣ (C : ℤ) := Int.ofNat_dvd.mpr h3
    have h9C : (9 : ℤ) ∣ (C : ℤ) ^ 2 := by
      obtain ⟨t, ht⟩ := h3Z; exact ⟨t ^ 2, by rw [ht]; ring⟩
    have h3d2 : (3 : ℤ) ∣ ((A : ℤ) - B) ^ 2 := by
      have h3C2 : (3 : ℤ) ∣ (C : ℤ) ^ 2 := dvd_trans (by decide : (3 : ℤ) ∣ 9) h9C
      have : ((A : ℤ) - B) ^ 2 = (C : ℤ) ^ 2 - 3 * (A : ℤ) * B := by linarith
      rw [this]; exact dvd_sub h3C2 ⟨(A : ℤ) * B, by ring⟩
    have h3d : (3 : ℤ) ∣ ((A : ℤ) - B) := by
      have h3p : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
      exact h3p.dvd_of_dvd_pow h3d2
    have h9d2 : (9 : ℤ) ∣ ((A : ℤ) - B) ^ 2 := by
      obtain ⟨t, ht⟩ := h3d; exact ⟨t ^ 2, by rw [ht]; ring⟩
    have h9AB : (9 : ℤ) ∣ 3 * (A : ℤ) * B := by
      have : 3 * (A : ℤ) * B = (C : ℤ) ^ 2 - ((A : ℤ) - B) ^ 2 := by linarith
      rw [this]; exact dvd_sub h9C h9d2
    have h3AB : 3 ∣ A * B := by
      obtain ⟨t, ht⟩ := h9AB
      have : (A : ℤ) * B = 3 * t := by linarith
      exact Int.ofNat_dvd.mp ⟨t, by exact_mod_cast this⟩
    rcases (by decide : Nat.Prime 3).dvd_mul.mp h3AB with h3A | h3B
    · have h3AZ : (3 : ℤ) ∣ A := Int.ofNat_dvd.mpr h3A
      have h3BZ : (3 : ℤ) ∣ B := by
        have : (B : ℤ) = A - ((A : ℤ) - B) := by ring
        rw [this]; exact dvd_sub h3AZ h3d
      have h3B : 3 ∣ B := Int.ofNat_dvd.mp h3BZ
      have : 3 ∣ Nat.gcd A B := Nat.dvd_gcd h3A h3B
      rw [Nat.coprime_iff_gcd_eq_one.mp hAB] at this
      omega
    · have h3BZ : (3 : ℤ) ∣ B := Int.ofNat_dvd.mpr h3B
      have h3AZ : (3 : ℤ) ∣ A := by
        have : (A : ℤ) = B + ((A : ℤ) - B) := by ring
        rw [this]; exact dvd_add h3BZ h3d
      have h3A : 3 ∣ A := Int.ofNat_dvd.mp h3AZ
      have : 3 ∣ Nat.gcd A B := Nat.dvd_gcd h3A h3B
      rw [Nat.coprime_iff_gcd_eq_one.mp hAB] at this
      omega
  have hcopC : Nat.Coprime C (3 * A * B) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd hne
    have hqC : q ∣ C := dvd_trans hqd (Nat.gcd_dvd_left _ _)
    have hq3AB : q ∣ 3 * A * B := dvd_trans hqd (Nat.gcd_dvd_right _ _)
    rcases hqp.dvd_mul.mp hq3AB with hq3A | hqB
    · rcases hqp.dvd_mul.mp hq3A with hq3 | hqA
      · have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hqp (by decide)).mp hq3
        exact h3C (hqeq ▸ hqC)
      · have hqB2 : q ∣ B ^ 2 := by
          have : (B : ℤ) ^ 2 = (C : ℤ) ^ 2 - (A : ℤ) ^ 2 - (A : ℤ) * B := by
            have hZ : (C : ℤ) ^ 2 = (A : ℤ) ^ 2 + (A : ℤ) * B + (B : ℤ) ^ 2 := by exact_mod_cast hC2
            linarith
          have hqZ : (q : ℤ) ∣ (B : ℤ) ^ 2 := by
            rw [this]
            exact dvd_sub (dvd_sub (dvd_pow (Int.ofNat_dvd.mpr hqC) (by norm_num))
              (dvd_pow (Int.ofNat_dvd.mpr hqA) (by norm_num)))
              (dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr hqA) _)
          exact Int.ofNat_dvd.mp (by exact_mod_cast hqZ)
        have hqB : q ∣ B := hqp.dvd_of_dvd_pow hqB2
        have : q ∣ Nat.gcd A B := Nat.dvd_gcd hqA hqB
        rw [Nat.coprime_iff_gcd_eq_one.mp hAB] at this
        exact hqp.not_dvd_one this
    · have hqA2 : q ∣ A ^ 2 := by
        have : (A : ℤ) ^ 2 = (C : ℤ) ^ 2 - (B : ℤ) ^ 2 - (A : ℤ) * B := by
          have hZ : (C : ℤ) ^ 2 = (A : ℤ) ^ 2 + (A : ℤ) * B + (B : ℤ) ^ 2 := by exact_mod_cast hC2
          linarith
        have hqZ : (q : ℤ) ∣ (A : ℤ) ^ 2 := by
          rw [this]
          exact dvd_sub (dvd_sub (dvd_pow (Int.ofNat_dvd.mpr hqC) (by norm_num))
            (dvd_pow (Int.ofNat_dvd.mpr hqB) (by norm_num)))
            (dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hqB) _)
        exact Int.ofNat_dvd.mp (by exact_mod_cast hqZ)
      have hqA : q ∣ A := hqp.dvd_of_dvd_pow hqA2
      have : q ∣ Nat.gcd A B := Nat.dvd_gcd hqA hqB
      rw [Nat.coprime_iff_gcd_eq_one.mp hAB] at this
      exact hqp.not_dvd_one this
  have hcopD : Nat.Coprime (Int.natAbs ((A : ℤ) - B)) (3 * A * B) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd hne
    have hqD : q ∣ Int.natAbs ((A : ℤ) - B) := dvd_trans hqd (Nat.gcd_dvd_left _ _)
    have hqDZ : (q : ℤ) ∣ (A : ℤ) - B := Int.ofNat_dvd_left.mpr hqD
    have hq3AB : q ∣ 3 * A * B := dvd_trans hqd (Nat.gcd_dvd_right _ _)
    rcases hqp.dvd_mul.mp hq3AB with hq3A | hqB
    · rcases hqp.dvd_mul.mp hq3A with hq3 | hqA
      · have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hqp (by decide)).mp hq3
        subst hqeq
        have h3C2 : 3 ∣ C ^ 2 := by
          have : (C : ℤ) ^ 2 = ((A : ℤ) - B) ^ 2 + 3 * (A : ℤ) * B := by
            have hZ : (C : ℤ) ^ 2 = (A : ℤ) ^ 2 + (A : ℤ) * B + (B : ℤ) ^ 2 := by exact_mod_cast hC2
            linarith
          have h3Z : (3 : ℤ) ∣ (C : ℤ) ^ 2 := by
            rw [this]; exact dvd_add (dvd_pow hqDZ (by norm_num)) ⟨(A : ℤ) * B, by ring⟩
          exact Int.ofNat_dvd.mp (by exact_mod_cast h3Z)
        exact h3C ((by decide : Nat.Prime 3).dvd_of_dvd_pow h3C2)
      · have hqBZ : (q : ℤ) ∣ B := by
          have : (B : ℤ) = A - ((A : ℤ) - B) := by ring
          rw [this]; exact dvd_sub (Int.ofNat_dvd.mpr hqA) hqDZ
        have hqB : q ∣ B := Int.ofNat_dvd.mp hqBZ
        have : q ∣ Nat.gcd A B := Nat.dvd_gcd hqA hqB
        rw [Nat.coprime_iff_gcd_eq_one.mp hAB] at this
        exact hqp.not_dvd_one this
    · have hqAZ : (q : ℤ) ∣ A := by
        have : (A : ℤ) = B + ((A : ℤ) - B) := by ring
        rw [this]; exact dvd_add (Int.ofNat_dvd.mpr hqB) hqDZ
      have hqA : q ∣ A := Int.ofNat_dvd.mp hqAZ
      have : q ∣ Nat.gcd A B := Nat.dvd_gcd hqA hqB
      rw [Nat.coprime_iff_gcd_eq_one.mp hAB] at this
      exact hqp.not_dvd_one this
  exact ⟨hcopC, hcopD⟩

theorem harries_mod_3AB {p A' B' C' : ℕ} (hA0 : 0 < A') (hB0 : 0 < B')
    (hC2 : C' ^ 2 = A' ^ 2 + A' * B' + B' ^ 2) (hgcd : Nat.gcd (Nat.gcd A' B') C' = 1)
    (X0 : ℤ) (ε k η : Fin p → ℤ) (hη : ∀ i, η i = 1 ∨ η i = -1)
    (hid : ∀ m : ℤ, (if m = 0 then (3 * X0 : ℤ) else 0) =
      ∑ i : Fin p, ε i * ((if m = k i then ((A' : ℤ) - B') else 0) +
        (if m = k i + η i then (C' : ℤ) else 0))) :
    ((A' * B' : ℕ) : ℤ) ∣ X0 := by
  classical
  have hMpos : 0 < 3 * A' * B' := by positivity
  haveI : NeZero (3 * A' * B') := ⟨hMpos.ne'⟩
  obtain ⟨hcopC, hcopD⟩ := coprime_triple_120 hA0 hB0 hC2 hgcd
  let cU : (ZMod (3 * A' * B'))ˣ := ZMod.unitOfCoprime C' hcopC
  let dAbsU : (ZMod (3 * A' * B'))ˣ := ZMod.unitOfCoprime (Int.natAbs ((A' : ℤ) - B')) hcopD
  let dU : (ZMod (3 * A' * B'))ˣ := if B' ≤ A' then dAbsU else -dAbsU
  have hcU : ((cU : ZMod (3 * A' * B'))) = (C' : ZMod (3 * A' * B')) := ZMod.coe_unitOfCoprime _ _
  have hdU : ((dU : ZMod (3 * A' * B'))) = ((A' : ℤ) - B' : ZMod (3 * A' * B')) := by
    dsimp only [dU]
    split_ifs with hle
    · rw [ZMod.coe_unitOfCoprime]
      have h1 : (Int.natAbs ((A' : ℤ) - B') : ℤ) = (A' : ℤ) - B' := Int.natAbs_of_nonneg (by omega)
      have := congrArg (Int.cast (R := ZMod (3 * A' * B'))) h1
      simpa using this
    · rw [Units.val_neg, ZMod.coe_unitOfCoprime]
      have h1 : -(Int.natAbs ((A' : ℤ) - B') : ℤ) = (A' : ℤ) - B' := by
        have hnn : 0 ≤ (B' : ℤ) - A' := by omega
        have h2 : Int.natAbs ((A' : ℤ) - B') = Int.natAbs ((B' : ℤ) - A') := by
          rw [← Int.natAbs_neg]; congr 1; ring
        rw [h2, Int.natAbs_of_nonneg hnn]; ring
      have := congrArg (Int.cast (R := ZMod (3 * A' * B'))) h1
      simpa using this
  let u : (ZMod (3 * A' * B'))ˣ := -dU * cU⁻¹
  have hrel1 : ((A' : ℤ) - B' : ZMod (3 * A' * B')) + (C' : ZMod (3 * A' * B')) * (u : ZMod (3 * A' * B')) = 0 := by
    rw [← hdU, ← hcU]
    simp only [u, Units.val_mul, Units.val_neg]
    have hmul : (cU : ZMod (3 * A' * B')) * (↑cU⁻¹ : ZMod (3 * A' * B')) = 1 := Units.mul_inv cU
    linear_combination -(dU : ZMod (3 * A' * B')) * hmul
  have hrel2 : ((A' : ℤ) - B' : ZMod (3 * A' * B')) + (C' : ZMod (3 * A' * B')) * (↑u⁻¹ : ZMod (3 * A' * B')) = 0 := by
    rw [← hdU, ← hcU]
    have huinv : u⁻¹ = -(cU * dU⁻¹) := by
      simp only [u, mul_inv_rev, inv_inv, inv_neg, mul_neg]
    rw [huinv]
    simp only [Units.val_neg, Units.val_mul]
    have hd2c2 : ((dU : ZMod (3 * A' * B'))) ^ 2 - ((cU : ZMod (3 * A' * B'))) ^ 2 = 0 := by
      rw [hdU, hcU]
      have hZ : (((A' : ℤ) - B') ^ 2 - (C' : ℤ) ^ 2 : ℤ) = -((3 * A' * B' : ℕ) : ℤ) := by
        have hC2Z : (C' : ℤ) ^ 2 = (A' : ℤ) ^ 2 + (A' : ℤ) * B' + (B' : ℤ) ^ 2 := by exact_mod_cast hC2
        push_cast; linarith
      have hcast := congrArg (Int.cast (R := ZMod (3 * A' * B'))) hZ
      simp only [Int.cast_sub, Int.cast_pow, Int.cast_neg, Int.cast_natCast, ZMod.natCast_self, neg_zero] at hcast
      simpa using hcast
    have hdmul : (dU : ZMod (3 * A' * B')) * (↑dU⁻¹ : ZMod (3 * A' * B')) = 1 := Units.mul_inv dU
    linear_combination (↑dU⁻¹ : ZMod (3 * A' * B')) * hd2c2 - (dU : ZMod (3 * A' * B')) * hdmul
  have hrelη : ∀ i : Fin p,
      ((A' : ℤ) - B' : ZMod (3 * A' * B')) + (C' : ZMod (3 * A' * B')) * ((u ^ (η i) : (ZMod (3 * A' * B'))ˣ) : ZMod (3 * A' * B')) = 0 := by
    intro i
    rcases hη i with h1 | h1 <;> rw [h1]
    · simpa using hrel1
    · simpa using hrel2
  let M : Finset ℤ := insert 0 ((Finset.univ.image k) ∪ (Finset.univ.image (fun i => k i + η i)))
  have h0M : (0 : ℤ) ∈ M := Finset.mem_insert_self _ _
  have hkM : ∀ i : Fin p, k i ∈ M := fun i =>
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hkηM : ∀ i : Fin p, k i + η i ∈ M := fun i =>
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hLHS : ∑ m ∈ M, ((if m = 0 then (3 * X0 : ℤ) else 0) : ZMod (3 * A' * B')) *
      ((u ^ m : (ZMod (3 * A' * B'))ˣ) : ZMod (3 * A' * B')) = ((3 * X0 : ℤ) : ZMod (3 * A' * B')) := by
    have : ∀ m ∈ M, ((if m = 0 then (3 * X0 : ℤ) else 0) : ZMod (3 * A' * B')) *
        ((u ^ m : (ZMod (3 * A' * B'))ˣ) : ZMod (3 * A' * B')) =
        if m = 0 then ((3 * X0 : ℤ) : ZMod (3 * A' * B')) else 0 := by
      intro m _
      split_ifs with hm
      · subst hm; simp
      · simp
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' M 0, if_pos h0M]
  have hRHS : ∑ m ∈ M, ((if m = 0 then (3 * X0 : ℤ) else 0) : ZMod (3 * A' * B')) *
      ((u ^ m : (ZMod (3 * A' * B'))ˣ) : ZMod (3 * A' * B')) = 0 := by
    have hcast : ∀ m ∈ M, ((if m = 0 then (3 * X0 : ℤ) else 0) : ZMod (3 * A' * B')) *
        ((u ^ m : (ZMod (3 * A' * B'))ˣ) : ZMod (3 * A' * B')) =
        ∑ i : Fin p, (ε i : ZMod (3 * A' * B')) *
          (((if m = k i then ((A' : ℤ) - B' : ZMod (3 * A' * B')) else 0) +
            (if m = k i + η i then (C' : ZMod (3 * A' * B')) else 0)) *
            ((u ^ m : (ZMod (3 * A' * B'))ˣ) : ZMod (3 * A' * B'))) := by
      intro m _
      have := congrArg (Int.cast (R := ZMod (3 * A' * B'))) (hid m)
      simp only [Int.cast_sum, Int.cast_mul, Int.cast_add, Int.cast_ite, Int.cast_zero,
        Int.cast_sub, Int.cast_natCast] at this ⊢
      rw [this, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [Finset.sum_congr rfl hcast, Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [← Finset.mul_sum, add_mul, Finset.sum_add_distrib]
    have hs1 : ∑ m ∈ M, (if m = k i then ((A' : ℤ) - B' : ZMod (3 * A' * B')) else 0) *
        ((u ^ m : (ZMod (3 * A' * B'))ˣ) : ZMod (3 * A' * B')) =
        ((A' : ℤ) - B' : ZMod (3 * A' * B')) * ((u ^ (k i) : (ZMod (3 * A' * B'))ˣ) : ZMod (3 * A' * B')) := by
      have hite : ∀ m ∈ M, (if m = k i then ((A' : ℤ) - B' : ZMod (3 * A' * B')) else 0) *
          ((u ^ m : (ZMod (3 * A' * B'))ˣ) : ZMod (3 * A' * B')) =
          if m = k i then ((A' : ℤ) - B' : ZMod (3 * A' * B')) *
            ((u ^ (k i) : (ZMod (3 * A' * B'))ˣ) : ZMod (3 * A' * B')) else 0 := by
        intro m _; split_ifs with hm <;> [subst hm; skip] <;> simp
      rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq' M (k i), if_pos (hkM i)]
    have hs2 : ∑ m ∈ M, (if m = k i + η i then (C' : ZMod (3 * A' * B')) else 0) *
        ((u ^ m : (ZMod (3 * A' * B'))ˣ) : ZMod (3 * A' * B')) =
        (C' : ZMod (3 * A' * B')) * ((u ^ (k i) : (ZMod (3 * A' * B'))ˣ) : ZMod (3 * A' * B')) *
          ((u ^ (η i) : (ZMod (3 * A' * B'))ˣ) : ZMod (3 * A' * B')) := by
      have hite : ∀ m ∈ M, (if m = k i + η i then (C' : ZMod (3 * A' * B')) else 0) *
          ((u ^ m : (ZMod (3 * A' * B'))ˣ) : ZMod (3 * A' * B')) =
          if m = k i + η i then (C' : ZMod (3 * A' * B')) *
            ((u ^ (k i + η i) : (ZMod (3 * A' * B'))ˣ) : ZMod (3 * A' * B')) else 0 := by
        intro m _; split_ifs with hm <;> [subst hm; skip] <;> simp
      rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq' M (k i + η i), if_pos (hkηM i),
        zpow_add, Units.val_mul]
      ring
    rw [hs1, hs2]
    have hfac : ((A' : ℤ) - B' : ZMod (3 * A' * B')) * ((u ^ (k i) : (ZMod (3 * A' * B'))ˣ) : ZMod (3 * A' * B')) +
        (C' : ZMod (3 * A' * B')) * ((u ^ (k i) : (ZMod (3 * A' * B'))ˣ) : ZMod (3 * A' * B')) *
          ((u ^ (η i) : (ZMod (3 * A' * B'))ˣ) : ZMod (3 * A' * B')) =
        ((u ^ (k i) : (ZMod (3 * A' * B'))ˣ) : ZMod (3 * A' * B')) *
          (((A' : ℤ) - B' : ZMod (3 * A' * B')) +
            (C' : ZMod (3 * A' * B')) * ((u ^ (η i) : (ZMod (3 * A' * B'))ˣ) : ZMod (3 * A' * B'))) := by ring
    rw [hfac, hrelη i, mul_zero, mul_zero]
  have h0Z : ((3 * X0 : ℤ) : ZMod (3 * A' * B')) = 0 := hLHS.symm.trans hRHS
  have hdvd3 : ((3 * A' * B' : ℕ) : ℤ) ∣ 3 * X0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0Z
  obtain ⟨q, hq⟩ := hdvd3
  refine ⟨q, ?_⟩
  push_cast at hq ⊢
  linarith

end OMA.Leaf5Proof

theorem OMA.solution : OMA.R_erdos_634_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro _ p hp _ T Ts hc hd hu t A B L hA hB hL hEq α β a b c hα hBL A' B' C' μ hμ ha hb hc' hgcd hpA
  obtain rfl : A = _ := funext hA
  obtain rfl : B = _ := funext hB
  obtain rfl : L = _ := funext hL
  let D := OMA.E634S.mk T Ts hc hd hu t
  obtain ⟨σ, hBσ, hLσ⟩ := hBL
  obtain ⟨h0, h1, h2⟩ := OMA.E634H.vec_comp hBσ
  obtain ⟨l0, l1, l2⟩ := OMA.E634H.vec_comp hLσ
  have hβ : β = Real.pi / 3 - α := by
    have hs := D.model.angleAt_sum
    have hsum : D.model.angleAt (σ 0) + D.model.angleAt (σ 1) + D.model.angleAt (σ 2) = Real.pi := by
      have e := Equiv.sum_comp σ (fun k => D.model.angleAt k)
      simp only [Fin.sum_univ_three] at e
      rw [e]; exact hs
    change D.model.angleAt (σ 0) = α at h0
    change D.model.angleAt (σ 1) = β at h1
    change D.model.angleAt (σ 2) = 2 * Real.pi / 3 at h2
    linarith
  have hmod_ang : ∀ k : Fin 3, D.model.angleAt k = α ∨ D.model.angleAt k = Real.pi / 3 - α ∨
      D.model.angleAt k = 2 * Real.pi / 3 := by
    intro k
    have h3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
    have hk : k = σ 0 ∨ k = σ 1 ∨ k = σ 2 := by
      rcases h3 (σ.symm k) with e | e | e
      · left; exact (Equiv.symm_apply_eq σ).mp e
      · right; left; exact (Equiv.symm_apply_eq σ).mp e
      · right; right; exact (Equiv.symm_apply_eq σ).mp e
    rcases hk with rfl | rfl | rfl
    · left; exact h0
    · right; left; rw [← hβ]; exact h1
    · right; right; exact h2
  have ha_pos : 0 < a := l0 ▸ D.model.oppLen_pos (σ 0)
  have hb_pos : 0 < b := l1 ▸ D.model.oppLen_pos (σ 1)
  have hc_pos : 0 < c := l2 ▸ D.model.oppLen_pos (σ 2)
  have hA0 : 0 < A' := by
    by_contra h0'; push_neg at h0'
    have : A' = 0 := by omega
    rw [this, Nat.cast_zero, mul_zero] at ha; linarith
  have hB0 : 0 < B' := by
    by_contra h0'; push_neg at h0'
    have : B' = 0 := by omega
    rw [this, Nat.cast_zero, mul_zero] at hb; linarith
  -- Law of cosines on model: C'^2 = A'^2 + A'*B' + B'^2
  have hc2R : c ^ 2 = a ^ 2 + a * b + b ^ 2 := by
    have hlc := D.model.lawCos_perm σ
    change D.model.angleAt (σ 2) = 2 * Real.pi / 3 at h2
    change D.model.oppLen (σ 0) = a at l0
    change D.model.oppLen (σ 1) = b at l1
    change D.model.oppLen (σ 2) = c at l2
    rw [l0, l1, l2, h2] at hlc
    have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
      rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    rw [hcos] at hlc
    linarith
  have hC2 : C' ^ 2 = A' ^ 2 + A' * B' + B' ^ 2 := by
    rw [ha, hb, hc'] at hc2R
    have hμ2 : μ ^ 2 ≠ 0 := by positivity
    have hR : ((C' : ℝ) ^ 2) = ((A' : ℝ) ^ 2 + (A' : ℝ) * (B' : ℝ) + (B' : ℝ) ^ 2) := by
      apply mul_left_cancel₀ hμ2; linear_combination hc2R
    exact_mod_cast hR
  -- Area equation: X^2 = p * a * b
  set X := D.target.oppLen 0
  have hXpos : 0 < X := D.target.oppLen_pos 0
  have hEqT : ∀ k : Fin 3, D.target.angleAt k = Real.pi / 3 := hEq
  have hX1 : D.target.oppLen 1 = X := by
    have hls := D.target.lawSin 0 1
    rw [hEqT 0, hEqT 1] at hls
    have hsin : 0 < Real.sin (Real.pi / 3) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    exact mul_left_cancel₀ hsin.ne' hls
  have hX2 : D.target.oppLen 2 = X := by
    have hls := D.target.lawSin 0 2
    rw [hEqT 0, hEqT 2] at hls
    have hsin : 0 < Real.sin (Real.pi / 3) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    exact mul_left_cancel₀ hsin.ne' hls
  have hX2eq : X ^ 2 = (p : ℝ) * a * b := by
    have hdet := D.abs_detTri_target
    have h4T := D.target.four_detTri_sq
    rw [hX1, hX2] at h4T
    have h4M := D.model.four_detTri_sq_sym
    rw [D.model.sum_perm 2 σ, D.model.sum_perm 4 σ] at h4M
    change D.model.oppLen (σ 0) = a at l0
    change D.model.oppLen (σ 1) = b at l1
    change D.model.oppLen (σ 2) = c at l2
    rw [l0, l1, l2] at h4M
    have h4M' : 4 * Erdos634.AreaDet.detTri D.model ^ 2 = 3 * a ^ 2 * b ^ 2 := by
      rw [h4M, show c ^ 4 = (c ^ 2) ^ 2 by ring, hc2R]; ring
    have h4T' : 4 * Erdos634.AreaDet.detTri D.target ^ 2 = 3 * X ^ 4 := by
      have hX0 : D.target.oppLen 0 = X := rfl
      rw [hX0] at h4T; linarith
    have hsq : Erdos634.AreaDet.detTri D.target ^ 2 = (p : ℝ) ^ 2 * Erdos634.AreaDet.detTri D.model ^ 2 := by
      have := congrArg (fun x : ℝ => x ^ 2) hdet
      simpa [sq_abs, mul_pow] using this
    have hX4 : (X ^ 2) ^ 2 = ((p : ℝ) * a * b) ^ 2 := by
      have h3eq : 3 * (X ^ 2) ^ 2 = 3 * ((p : ℝ) * a * b) ^ 2 := by
        linear_combination -h4T' + 4 * hsq + (p : ℝ) ^ 2 * h4M'
      linarith
    have hpab : 0 ≤ (p : ℝ) * a * b := by positivity
    exact (sq_eq_sq₀ (by positivity) hpab).mp hX4
  -- Apply Harries flux for every m : ℤ
  have hallG := OMA.Leaf5Proof.all_tiles_inGrid D hmod_ang
  have htile_data : ∀ i : Fin p, ∃ (ε k η : ℤ), (ε = 1 ∨ ε = -1) ∧ (η = 1 ∨ η = -1) ∧
      ∀ m : ℤ, (D.tile i).flux (OMA.Leaf5Proof.harriesPhi α (D.target.leftUnit 0).angle m) =
        (ε : ℝ) * ((if m = k then a - b else 0) + (if m = k + η then c else 0)) := by
    intro i
    obtain ⟨ρ, hρ⟩ := (D.tiles_congruent i).exists_perm
    refine OMA.Leaf5Proof.tile_flux_harries hα (hallG i) (ρ.symm * σ) ?_ ?_ ?_ ?_ ?_ ?_
    · rw [Equiv.Perm.mul_apply, (hρ _).1, Equiv.apply_symm_apply]; exact h0
    · rw [Equiv.Perm.mul_apply, (hρ _).1, Equiv.apply_symm_apply, ← hβ]; exact h1
    · rw [Equiv.Perm.mul_apply, (hρ _).1, Equiv.apply_symm_apply]; exact h2
    · rw [Equiv.Perm.mul_apply, (hρ _).2, Equiv.apply_symm_apply]; exact l0
    · rw [Equiv.Perm.mul_apply, (hρ _).2, Equiv.apply_symm_apply]; exact l1
    · rw [Equiv.Perm.mul_apply, (hρ _).2, Equiv.apply_symm_apply]; exact l2
  choose ε k η hε hη hflux_tile using htile_data
  have hflux_all : ∀ m : ℤ,
      (if m = 0 then 3 * X else 0) =
      μ * ((∑ i : Fin p, ε i * ((if m = k i then ((A' : ℤ) - B') else 0) +
        (if m = k i + η i then (C' : ℤ) else 0)) : ℤ) : ℝ) := by
    intro m
    have hcan := D.flux_cancel (OMA.Leaf5Proof.harriesPhi α (D.target.leftUnit 0).angle m)
      (OMA.Leaf5Proof.harriesPhi_odd hα _ m)
    rw [OMA.Leaf5Proof.target_flux_harries hα hEqT m] at hcan
    rw [← hcan]
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_add, Int.cast_ite, Int.cast_zero,
      Int.cast_sub, Int.cast_natCast, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hflux_tile i m, ha, hb, hc']
    split_ifs <;> ring
  -- At m = 0, 3 * X / μ is an integer S0 with S0^2 = 9 * p * A' * B', so 3 ∣ S0
  set S0 : ℤ := ∑ i : Fin p, ε i * ((if (0 : ℤ) = k i then ((A' : ℤ) - B') else 0) +
    (if (0 : ℤ) = k i + η i then (C' : ℤ) else 0))
  have hS0 : 3 * X = μ * (S0 : ℝ) := by simpa [S0] using hflux_all 0
  have hS0sq : S0 ^ 2 = 9 * (p : ℤ) * A' * B' := by
    have hR : ((S0 : ℝ) ^ 2) = 9 * (p : ℝ) * A' * B' := by
      apply mul_left_cancel₀ (show μ ^ 2 ≠ 0 by positivity)
      have h1 : (3 * X) ^ 2 = 9 * (p : ℝ) * a * b := by linear_combination 9 * hX2eq
      rw [hS0, ha, hb] at h1
      linear_combination h1
    exact_mod_cast hR
  have h3S0 : (3 : ℤ) ∣ S0 := by
    have h3p : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    exact h3p.dvd_of_dvd_pow (n := 2) ⟨3 * (p : ℤ) * A' * B', by linarith⟩
  obtain ⟨X0, hX0⟩ := h3S0
  have hX0sq : X0 ^ 2 = (p : ℤ) * A' * B' := by
    rw [hX0] at hS0sq; linarith
  have hid : ∀ m : ℤ, (if m = 0 then (3 * X0 : ℤ) else 0) =
      ∑ i : Fin p, ε i * ((if m = k i then ((A' : ℤ) - B') else 0) +
        (if m = k i + η i then (C' : ℤ) else 0)) := by
    intro m
    have hm := hflux_all m
    have hR : ((if m = 0 then (3 * X0 : ℤ) else 0 : ℤ) : ℝ) =
        ((∑ i : Fin p, ε i * ((if m = k i then ((A' : ℤ) - B') else 0) +
          (if m = k i + η i then (C' : ℤ) else 0)) : ℤ) : ℝ) := by
      apply mul_left_cancel₀ hμ.ne'
      rw [← hm]
      split_ifs with hm0
      · subst hm0; rw [hS0, hX0]
      · simp
    exact Int.cast_inj.mp hR
  -- Apply Harries mod 3*A'*B': A'*B' ∣ X0!
  have hdvd := OMA.Leaf5Proof.harries_mod_3AB hA0 hB0 hC2 hgcd X0 ε k η hη hid
  obtain ⟨q, hq⟩ := hdvd
  have hABdvd : A' * B' ∣ p := by
    have h1 : (A' : ℤ) * B' * ((A' : ℤ) * B' * q ^ 2) = (A' : ℤ) * B' * (p : ℤ) := by
      rw [hq] at hX0sq; push_cast at hX0sq; linarith
    have hABpos : ((A' : ℤ) * B') ≠ 0 := by positivity
    have h2 : (A' : ℤ) * B' * q ^ 2 = (p : ℤ) := mul_left_cancel₀ hABpos h1
    have hnat : A' * B' * q.natAbs ^ 2 = p := by
      have : ((A' * B' * q.natAbs ^ 2 : ℕ) : ℤ) = (p : ℤ) := by
        push_cast; rw [sq_abs]; exact h2
      exact_mod_cast this
    exact ⟨q.natAbs ^ 2, hnat.symm⟩
  -- Since p ∣ A' and A' * B' ∣ p and p is prime: A' = p, B' = 1!
  have hAp : A' = p := by
    have hAdvd : A' ∣ p := dvd_trans (dvd_mul_right A' B') hABdvd
    exact Nat.dvd_antisymm hAdvd hpA
  have hB1 : B' = 1 := by
    rw [hAp] at hABdvd
    obtain ⟨r, hr⟩ := hABdvd
    have : B' * r = 1 := by nlinarith [hp.pos]
    exact Nat.eq_one_of_mul_eq_one_right this
  -- Then C'^2 = p^2 + p + 1, strictly between p^2 and (p + 1)^2!
  rw [hAp, hB1] at hC2
  have hlo : p ^ 2 < C' ^ 2 := by nlinarith [hp.pos]
  have hhi : C' ^ 2 < (p + 1) ^ 2 := by nlinarith [hp.pos]
  have hlt1 : p < C' := by nlinarith
  have hlt2 : C' < p + 1 := by nlinarith
  omega
