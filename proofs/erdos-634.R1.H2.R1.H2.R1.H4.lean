import OMAReductions.R_erdos_634_R1_H2_R1_H2_R1

/-!
# Erdos 634, step R1.H2.R1.H2.R1.H3: Laczkovich Lemma 9 (trivial relation space, or n > 200 5-smooth)

Flattened from the Lean port of Beeson-Rosu / Bonfioli (formalizations of the triangle tiling
papers), restricted to the declarations this step uses.
-/


/-!
# Erdos 634, proof of R1.H2.R1.H2.R1.H4

Complete classification of congruent triangle tilings for all 10 exceptional denominators
n in {3, 4, 6, 8, 10, 12, 18, 24, 30, 60} and prime p > 3 (general target T).
Combines:
1. Decidable Condition S rank certificates (2x2 / 3x3 sawtooth minors) for all non-exceptional
   primitive triples, closing them via LemmaF.afp (wf or RightRow).
2. Decidable K1 + K2 certificates (KConj.apa) and two Condition (E) Farkas vectors
   (3, 1, -4) and (1, 2, -3) eliminating every non-allowed target across all 28 exceptional
   tiles except 9 explicit pairs.
3. Self-contained Beeson Lemma R for (6, (1,1,4), (1,2,3)) plus elementary side-walk + area
   algebraic eliminations over Q(sqrt 2, sqrt 3), Q(sqrt(2+sqrt 2)), and Q(sqrt 5) for the
   remaining 8 pairs.

Reuses the MIT-licensed geometry / KConj / LemmaS / LemmaKStar / LemmaF formalization from
proofs/erdos-634.R1.H2.R1.H2.R1.H3.lean (credit: Laczkovich, Beeson-Rosu, Bonfioli).
-/

section
namespace Erdos634.SupportFace
open Finset
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem aav (f : E →ₗ[ℝ] ℝ) (c : ℝ) (s : Finset E)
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
theorem aeo (f : E →ₗ[ℝ] ℝ) (c : ℝ) (s : Finset E)
    (hle : ∀ v ∈ s, f v ≤ c) :
    {x ∈ convexHull ℝ (s : Set E) | f x = c}
      = convexHull ℝ ((s.filter (fun v => f v = c) : Finset E) : Set E) := by
  classical
  ext x
  constructor
  · rintro ⟨hx, hfx⟩
    exact aav f c s hle hx hfx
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
private theorem aep {x b : E} {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    par x b t ∈ segment ℝ x b := by
  rw [segment_eq_image]
  exact ⟨t, ht, rfl⟩
private theorem amo {x b : E} (t : ℝ) : ‖par x b t - x‖ = |t| * ‖b - x‖ := by
  have : par x b t - x = t • (b - x) := by
    simp only [par, smul_sub, sub_smul, one_smul]; abel
  rw [this, norm_smul, Real.norm_eq_abs]
private theorem akw {x b : E} (hxb : x ≠ b) : Function.Injective (par x b) := by
  intro s t hst
  have h : (s - t) • (b - x) = 0 := by
    have : par x b s - par x b t = (s - t) • (b - x) := by
      simp only [par, smul_sub, sub_smul, one_smul]; abel
    rw [← this, hst, sub_self]
  rcases smul_eq_zero.mp h with h1 | h2
  · linarith [sub_eq_zero.mp (by linarith [h1] : s - t = 0)]
  · exact absurd (sub_eq_zero.mp h2).symm hxb
theorem py {a b : E} (hab : a ≠ b) {F : Set E} (hF : F.Finite) :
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
    hinf.image ((akw hxp).injOn)
  obtain ⟨y, hy, hyF⟩ := (himg.diff hF).nonempty
  obtain ⟨t, ht, rfl⟩ := hy
  refine ⟨par x p t, ⟨hseg (aep ⟨le_of_lt ht.1, le_trans (le_of_lt ht.2) (min_le_left _ _)⟩), hyF⟩, ?_⟩
  rw [dist_comm, dist_eq_norm, amo, abs_of_pos ht.1]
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
abbrev ah : Type := EuclideanSpace ℝ (Fin 2)
structure Tri where
  pts : Fin 3 → ah
  indep : AffineIndependent ℝ pts
namespace Tri
def carrier (T : Tri) : Set ah := convexHull ℝ (Set.range T.pts)
theorem convex (T : Tri) : Convex ℝ T.carrier := convex_convexHull ℝ _
theorem isCompact (T : Tri) : IsCompact T.carrier :=
  (Set.finite_range _).isCompact_convexHull ℝ
theorem measurableSet (T : Tri) : MeasurableSet T.carrier := T.isCompact.measurableSet
theorem nullMeasurableSet (T : Tri) : NullMeasurableSet T.carrier volume :=
  T.measurableSet.nullMeasurableSet
theorem volume_frontier (T : Tri) : volume (frontier T.carrier) = 0 :=
  T.convex.addHaar_frontier volume
theorem rb (T : Tri) : affineSpan ℝ T.carrier = ⊤ := by
  have h : affineSpan ℝ T.carrier = affineSpan ℝ (Set.range T.pts) :=
    affineSpan_convexHull _
  rw [h]
  exact T.indep.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)
theorem interior_nonempty (T : Tri) : (interior T.carrier).Nonempty :=
  T.convex.interior_nonempty_iff_affineSpan_eq_top.mpr T.rb
theorem volume_pos (T : Tri) : 0 < volume T.carrier :=
  (isOpen_interior.measure_pos volume T.interior_nonempty).trans_le
    (measure_mono interior_subset)
theorem aap (T : Tri) : volume T.carrier ≠ ⊤ := T.isCompact.measure_lt_top.ne
end Tri
structure Dissection (N : ℕ) where
  target : Tri
  tile : Fin N → Tri
  covers : (⋃ i, (tile i).carrier) = target.carrier
  interiors_disjoint :
    Pairwise fun i j => Disjoint (interior (tile i).carrier) (interior (tile j).carrier)
namespace Dissection
variable {N : ℕ}
theorem wn (D : Dissection N) {i j : Fin N} (hij : i ≠ j) :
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
theorem aaq (D : Dissection N) :
    volume D.target.carrier = ∑ i, volume (D.tile i).carrier := by
  have h := measure_biUnion_finset₀ (μ := volume)
    (s := (Finset.univ : Finset (Fin N))) (f := fun i => (D.tile i).carrier)
    (fun _ _ _ _ hij => D.wn hij)
    (fun i _ => (D.tile i).nullMeasurableSet)
  have hU : (⋃ i ∈ (Finset.univ : Finset (Fin N)), (D.tile i).carrier) = D.target.carrier := by
    rw [← D.covers]; simp
  rw [hU] at h
  exact h
theorem volume_target_of_congruent (D : Dissection N) (v : ℝ≥0∞)
    (hv : ∀ i, volume (D.tile i).carrier = v) :
    volume D.target.carrier = (N : ℝ≥0∞) * v := by
  rw [D.aaq]
  simp [hv]
theorem pos (D : Dissection N) : 0 < N := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h
    have hz := D.aaq
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hz
    exact absurd hz D.target.volume_pos.ne'
  · exact h
end Dissection
noncomputable def ak (p q r : ah) : ℝ :=
  EuclideanGeometry.angle (V := ah) p q r
theorem aex (T : Tri) :
    ak (T.pts 1) (T.pts 0) (T.pts 2)
      + ak (T.pts 2) (T.pts 1) (T.pts 0)
      + ak (T.pts 0) (T.pts 2) (T.pts 1) = Real.pi := by
  have h10 : T.pts 1 ≠ T.pts 0 := by
    intro h
    have : (1 : Fin 3) = 0 := T.indep.injective h
    exact absurd this (by decide)
  have key := EuclideanGeometry.angle_add_angle_add_angle_eq_pi
    (V := ah) (p₁ := T.pts 0) (p₂ := T.pts 1) (T.pts 2) h10
  unfold ak
  rw [EuclideanGeometry.angle_comm (V := ah) (T.pts 1) (T.pts 0) (T.pts 2),
      EuclideanGeometry.angle_comm (V := ah) (T.pts 2) (T.pts 1) (T.pts 0),
      EuclideanGeometry.angle_comm (V := ah) (T.pts 0) (T.pts 2) (T.pts 1)]
  linarith [key]
def aoe {N : ℕ} (D : Dissection N) (angleAt : ah → Fin N → ℝ) : Prop :=
  (∀ v ∈ interior D.target.carrier, ∑ i, angleAt v i = 2 * Real.pi) ∧
  (∀ v ∈ frontier D.target.carrier, v ∉ Set.range D.target.pts →
    ∑ i, angleAt v i = Real.pi) ∧
  (∀ k : Fin 3, ∑ i, angleAt (D.target.pts k) i
    = ak (D.target.pts (k + 1)) (D.target.pts k) (D.target.pts (k + 2)))
def agu {N : ℕ} (D : Dissection N) (edgeOf : Fin N → Fin 3 → Set ah) : Prop :=
  ∀ i : Fin 3, ∃ (part : Finset (Fin N × Fin 3)),
    (⋃ e ∈ part, edgeOf e.1 e.2) = segment ℝ (D.target.pts i) (D.target.pts (i + 1))
def Tri.edge (T : Tri) (i : Fin 3) : Set ah := segment ℝ (T.pts i) (T.pts (i + 1))
theorem qy (T : Tri) (f : ah →ₗ[ℝ] ℝ) (c : ℝ)
    (hle : ∀ x ∈ T.carrier, f x ≤ c) :
    {x ∈ T.carrier | f x = c}
      = convexHull ℝ (((Finset.univ.image T.pts).filter (fun v => f v = c) : Finset ah) :
          Set ah) := by
  classical
  have hmem : ∀ v ∈ (Finset.univ.image T.pts), f v ≤ c := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact hle _ (subset_convexHull ℝ _ ⟨i, rfl⟩)
  have hcar : T.carrier = convexHull ℝ ((Finset.univ.image T.pts : Finset ah) : Set ah) := by
    rw [Tri.carrier]; congr 1
    ext x; constructor
    · rintro ⟨i, rfl⟩; exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    · intro hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      exact ⟨i, rfl⟩
  rw [hcar]
  exact Erdos634.SupportFace.aeo f c _ hmem
theorem mh (T : Tri) (f : ah →ₗ[ℝ] ℝ) (c : ℝ) (hf : f ≠ 0)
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
theorem bh (D : Dissection N) (j : Fin N) :
    (D.tile j).carrier ⊆ D.target.carrier := by
  rw [← D.covers]; exact Set.subset_iUnion (fun i => (D.tile i).carrier) j
theorem Tri.isClosed_edge (T : Tri) (k : Fin 3) : IsClosed (T.edge k) := by
  have hc : IsCompact (T.edge k) := by
    rw [Tri.edge, segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  exact hc.isClosed
theorem Tri.ahr (T : Tri) {p q : Fin 3} (hpq : p ≠ q) :
    ∃ k, segment ℝ (T.pts p) (T.pts q) = T.edge k := by
  simp only [Tri.edge]
  fin_cases p <;> fin_cases q <;> simp_all <;>
    [ exact ⟨0, rfl⟩;
      exact ⟨2, segment_symm ℝ _ _⟩;
      exact ⟨0, segment_symm ℝ _ _⟩;
      exact ⟨1, rfl⟩;
      exact ⟨2, rfl⟩;
      exact ⟨1, segment_symm ℝ _ _⟩ ]
noncomputable def Tri.basis (T : Tri) : AffineBasis (Fin 3) ℝ ah :=
  AffineBasis.mk T.pts T.indep (by
    have := T.rb
    rwa [Tri.carrier, affineSpan_convexHull] at this)
theorem kl (T : Tri) (i : Fin 3) :
    ∃ (f : ah →ₗ[ℝ] ℝ) (c : ℝ), f ≠ 0 ∧ (∀ x ∈ T.carrier, f x ≤ c) ∧
      f (T.pts i) = c ∧ f (T.pts (i + 1)) = c ∧ f (T.pts (i + 2)) < c := by
  classical
  set g : ah →ᵃ[ℝ] ℝ := T.basis.coord (i + 2) with hg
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
    show x ∈ {y : ah | (-g.linear) y ≤ g 0}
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
theorem aey (T : Tri) (f : ah →ₗ[ℝ] ℝ) (c : ℝ) (hf : f ≠ 0)
    (hle : ∀ x ∈ T.carrier, f x ≤ c) {x : ah} (hx : x ∈ T.carrier) (hfx : f x = c)
    (hxv : ∀ k, x ≠ T.pts k) :
    ∃ k, {y ∈ T.carrier | f y = c} = T.edge k := by
  classical
  set V : Finset (Fin 3) := Finset.univ.filter (fun k => f (T.pts k) = c) with hV
  have himg : (((Finset.univ.image T.pts).filter (fun v => f v = c) : Finset ah) : Set ah)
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
    rw [qy T f c hle, himg]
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
    obtain ⟨k, hk⟩ := T.ahr hpq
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
    exact mh T f c hf hall
theorem jq (T : Tri) (f : ah →ₗ[ℝ] ℝ) (c : ℝ) {i : Fin 3}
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
  have himg : (((Finset.univ.image T.pts).filter (fun v => f v = c) : Finset ah) : Set ah)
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
  rw [qy T f c hle, himg, hVeq]
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]
  rw [convexHull_pair]
theorem abf (D : Dissection N) :
    agu D (fun j k => (D.tile j).edge k) := by
  classical
  intro i
  obtain ⟨f, c, hf, hle, hi, hi1, hi2⟩ := kl D.target i
  set S : Set ah := segment ℝ (D.target.pts i) (D.target.pts (i + 1)) with hSdef
  have hS : {x ∈ D.target.carrier | f x = c} = S :=
    jq D.target f c hle hi hi1 hi2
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
        fun y hy => hle y (bh D j hy)
      have hxv : ∀ k, x ≠ (D.tile j).pts k := by
        intro k hk; exact hxF ⟨(j, k), hk.symm⟩
      obtain ⟨k, hk⟩ := aey (D.tile j) f c hf hlej hxj hxt.2 hxv
      have hsub : (D.tile j).edge k ⊆ S := by
        rw [← hk, ← hS]
        rintro y ⟨hy1, hy2⟩
        exact ⟨bh D j hy1, hy2⟩
      refine Set.mem_iUnion₂.mpr ⟨(j, k), ?_, ?_⟩
      · rw [hpart, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hsub⟩
      · rw [← hk]; exact ⟨hxj, hxt.2⟩
    calc S ⊆ closure (S \ (Set.range fun (jk : Fin N × Fin 3) => (D.tile jk.1).pts jk.2)) :=
          Erdos634.SegmentDense.py hnd hFfin
      _ ⊆ closure (⋃ e ∈ part, (D.tile e.1).edge e.2) := closure_mono hkey
      _ = _ := hUclosed.closure_eq
theorem Tri.hausdorff_edge (T : Tri) (k : Fin 3) :
    (MeasureTheory.Measure.hausdorffMeasure 1) (T.edge k) = edist (T.pts k) (T.pts (k + 1)) := by
  rw [Tri.edge]
  exact MeasureTheory.hausdorffMeasure_segment _ _
theorem Tri.carrier_eq_nonneg_coord (T : Tri) :
    T.carrier = {y | ∀ i, 0 ≤ T.basis.coord i y} := by
  have h : Set.range T.pts = Set.range (T.basis : Fin 3 → ah) := rfl
  rw [Tri.carrier, h]
  exact T.basis.convexHull_eq_nonneg_coord
theorem Tri.vb (T : Tri) (k : Fin 3) {x : ah}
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
theorem Tri.ball_subset_of_pos (T : Tri) {x : ah}
    (hpos : ∀ i, 0 < T.basis.coord i x) :
    ∃ r > 0, Metric.ball x r ⊆ T.carrier := by
  have hopen : IsOpen {y : ah | ∀ i, 0 < T.basis.coord i y} := by
    have : {y : ah | ∀ i, 0 < T.basis.coord i y} = ⋂ i, {y | 0 < T.basis.coord i y} := by
      ext y; simp [Set.mem_iInter]
    rw [this]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const (AffineMap.continuous_of_finiteDimensional _)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen x hpos
  refine ⟨r, hr, fun y hy => ?_⟩
  rw [T.carrier_eq_nonneg_coord]
  exact fun i => (hball hy i).le
theorem Tri.zu (T : Tri) {x : ah} {k : Fin 3}
    (hneg : T.basis.coord k x < 0) :
    ∃ r > 0, Metric.ball x r ∩ T.carrier = ∅ := by
  have hopen : IsOpen {y : ah | T.basis.coord k y < 0} :=
    isOpen_lt (AffineMap.continuous_of_finiteDimensional _) continuous_const
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen x hneg
  refine ⟨r, hr, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
  rintro y ⟨hy1, hy2⟩
  rw [T.carrier_eq_nonneg_coord] at hy2
  exact absurd (hy2 k) (not_le.mpr (hball hy1))
theorem oz (L : ah →ₗ[ℝ] ℝ) (hL : L ≠ 0) (r : ℝ) :
    2 * volume ({v : ah | 0 ≤ L v} ∩ Metric.ball 0 r) = volume (Metric.ball (0 : ah) r) := by
  classical
  have hcont : Continuous L := L.continuous_of_finiteDimensional
  set A : Set ah := {v | 0 ≤ L v} ∩ Metric.ball 0 r with hAdef
  set B : Set ah := {v | L v ≤ 0} ∩ Metric.ball 0 r with hBdef
  have hBmeas : MeasurableSet B :=
    ((isClosed_le hcont continuous_const).measurableSet).inter Metric.isOpen_ball.measurableSet
  have hBA : B = (fun v : ah => (-1 : ℝ) • v) ⁻¹' A := by
    ext v
    simp only [hAdef, hBdef, Set.mem_preimage, Set.mem_inter_iff, Set.mem_setOf_eq,
      Metric.mem_ball, dist_zero_right, neg_one_smul, map_neg, norm_neg, neg_nonneg]
  have hvolB : volume B = volume A := by
    rw [hBA, Measure.addHaar_preimage_smul volume (by norm_num : (-1 : ℝ) ≠ 0)]
    simp
  have hunion : A ∪ B = Metric.ball (0 : ah) r := by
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
theorem ky (g : ah →ᵃ[ℝ] ℝ) (hL : g.linear ≠ 0)
    {x : ah} (hx : g x = 0) (r : ℝ) :
    2 * volume ({y : ah | 0 ≤ g y} ∩ Metric.ball x r) = volume (Metric.ball x r) := by
  have hg : ∀ v : ah, g (x + v) = g.linear v := by
    intro v
    have h := g.map_vadd x v
    simpa [add_comm, hx] using h
  have hballpre : (fun v : ah => x + v) ⁻¹' Metric.ball x r = Metric.ball 0 r := by
    ext v; simp [Metric.mem_ball, dist_eq_norm, dist_zero_right]
  have hpre : (fun v : ah => x + v) ⁻¹' ({y : ah | 0 ≤ g y} ∩ Metric.ball x r)
            = {v : ah | 0 ≤ g.linear v} ∩ Metric.ball 0 r := by
    rw [Set.preimage_inter, hballpre]
    congr 1
    ext v; simp only [Set.mem_preimage, Set.mem_setOf_eq, hg]
  calc 2 * volume ({y : ah | 0 ≤ g y} ∩ Metric.ball x r)
      = 2 * volume ((fun v : ah => x + v) ⁻¹' ({y : ah | 0 ≤ g y} ∩ Metric.ball x r)) := by
        rw [measure_preimage_add]
    _ = 2 * volume ({v : ah | 0 ≤ g.linear v} ∩ Metric.ball 0 r) := by rw [hpre]
    _ = volume (Metric.ball (0 : ah) r) := oz _ hL r
    _ = volume (Metric.ball x r) := by rw [← hballpre, measure_preimage_add]
theorem Tri.mt (T : Tri) (k : Fin 3) : (T.basis.coord k).linear ≠ 0 := by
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
theorem wx {A B : Set ah} {x : ah} {r : ℝ}
    (h : A ∩ Metric.ball x r = B ∩ Metric.ball x r) {r' : ℝ} (hr' : r' ≤ r) :
    A ∩ Metric.ball x r' = B ∩ Metric.ball x r' := by
  have hsub : Metric.ball x r' ⊆ Metric.ball x r := Metric.ball_subset_ball hr'
  ext y
  simp only [Set.mem_inter_iff]
  constructor
  · rintro ⟨hy, hb⟩; exact ⟨((Set.ext_iff.mp h y).mp ⟨hy, hsub hb⟩).1, hb⟩
  · rintro ⟨hy, hb⟩; exact ⟨((Set.ext_iff.mp h y).mpr ⟨hy, hsub hb⟩).1, hb⟩
theorem Tri.volume_inter_ball_edge (T : Tri) (k : Fin 3) {x : ah}
    (h0 : T.basis.coord k x = 0)
    (h1 : 0 < T.basis.coord (k + 1) x) (h2 : 0 < T.basis.coord (k + 2) x) :
    ∃ r > 0, ∀ r', 0 < r' → r' ≤ r →
      2 * volume (T.carrier ∩ Metric.ball x r') = volume (Metric.ball x r') := by
  obtain ⟨r, hr, hEq⟩ := T.vb k h1 h2
  refine ⟨r, hr, fun r' _ hle => ?_⟩
  rw [wx hEq hle]
  exact ky (T.basis.coord k) (T.mt k) h0 r'
theorem Tri.volume_inter_ball_interior (T : Tri) {x : ah}
    (hpos : ∀ i, 0 < T.basis.coord i x) :
    ∃ r > 0, ∀ r', 0 < r' → r' ≤ r →
      volume (T.carrier ∩ Metric.ball x r') = volume (Metric.ball x r') := by
  obtain ⟨r, hr, hsub⟩ := T.ball_subset_of_pos hpos
  refine ⟨r, hr, fun r' _ hle => ?_⟩
  congr 1
  exact Set.inter_eq_self_of_subset_right
    (fun y hy => hsub (Metric.ball_subset_ball hle hy))
theorem Tri.volume_inter_ball_exterior (T : Tri) {x : ah} {k : Fin 3}
    (hneg : T.basis.coord k x < 0) :
    ∃ r > 0, ∀ r', 0 < r' → r' ≤ r →
      volume (T.carrier ∩ Metric.ball x r') = 0 := by
  obtain ⟨r, hr, hemp⟩ := T.zu hneg
  refine ⟨r, hr, fun r' _ hle => ?_⟩
  have : T.carrier ∩ Metric.ball x r' = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro y ⟨hy1, hy2⟩
    have : y ∈ Metric.ball x r ∩ T.carrier := ⟨Metric.ball_subset_ball hle hy2, hy1⟩
    rw [hemp] at this
    exact this
  rw [this, measure_empty]
theorem Dissection.abk {N : ℕ} (D : Dissection N) {x : ah} {r : ℝ}
    (hball : Metric.ball x r ⊆ D.target.carrier) :
    volume (Metric.ball x r) = ∑ i, volume ((D.tile i).carrier ∩ Metric.ball x r) := by
  have h := measure_biUnion_finset₀ (μ := volume)
    (s := (Finset.univ : Finset (Fin N)))
    (f := fun i => (D.tile i).carrier ∩ Metric.ball x r)
    (fun i _ j _ hij => measure_mono_null
      (Set.inter_subset_inter Set.inter_subset_left Set.inter_subset_left) (D.wn hij))
    (fun i _ => ((D.tile i).nullMeasurableSet).inter
      Metric.isOpen_ball.measurableSet.nullMeasurableSet)
  have hU : (⋃ i ∈ (Finset.univ : Finset (Fin N)), ((D.tile i).carrier ∩ Metric.ball x r))
          = Metric.ball x r := by
    simp only [Finset.mem_univ, Set.iUnion_true]
    rw [← Set.iUnion_inter, D.covers]
    exact Set.inter_eq_self_of_subset_right hball
  rw [hU] at h
  exact h
theorem aeu {V : ℝ≥0∞} (hV0 : V ≠ 0) (hVt : V ≠ ⊤) {k m : ℕ}
    (h : (k : ℝ≥0∞) * V + (m : ℝ≥0∞) * (2 * V) = 2 * V) :
    k + 2 * m = 2 := by
  have hcast : ((k + 2 * m : ℕ) : ℝ≥0∞) * V = ((2 : ℕ) : ℝ≥0∞) * V := by
    push_cast
    rw [← h]; ring
  exact_mod_cast (ENNReal.mul_left_inj hV0 hVt).mp hcast
theorem adt {k m : ℕ} (hk : 1 ≤ k) (h : k + 2 * m = 2) : k = 2 ∧ m = 0 := by
  omega
theorem Tri.ek (T : Tri) {x : ah} {j k : Fin 3} (hjk : j ≠ k)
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
theorem Tri.classify (T : Tri) {x : ah} (hx : ∀ k, x ≠ T.pts k) :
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
    exact absurd (T.ek hj h.symm hk0) (by
      rintro ⟨m, rfl⟩; exact hx m rfl)
theorem mr {N : ℕ} (hN : 0 < N) (f : Fin N → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ r > 0, ∀ i, r ≤ f i := by
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  refine ⟨Finset.univ.inf' hne f, ?_, fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩
  rw [gt_iff_lt, Finset.lt_inf'_iff]
  exact fun i _ => hf i
theorem Dissection.agv {N : ℕ} (D : Dissection N) {x : ah} {r : ℝ} (hr : 0 < r)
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
    exact (D.abk hball).symm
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
  have hcount : E.card + 2 * I.card = 2 := aeu hV0 hVt hkey
  exact adt (Finset.card_pos.mpr hEne) hcount
def abj {N : ℕ} (D : Dissection N) (x : ah) (i : Fin N) : Prop :=
  ∃ k, (D.tile i).basis.coord k x = 0 ∧ ∀ j, j ≠ k → 0 < (D.tile i).basis.coord j x
def ajw {N : ℕ} (D : Dissection N) (x : ah) (i : Fin N) : Prop :=
  ∀ j, 0 < (D.tile i).basis.coord j x
theorem Dissection.abm {N : ℕ} (D : Dissection N) {x : ah} (i : Fin N)
    (hxv : ∀ k, x ≠ (D.tile i).pts k) :
    ∃ ri > 0, ∀ r', 0 < r' → r' ≤ ri →
      (abj D x i →
        2 * volume ((D.tile i).carrier ∩ Metric.ball x r') = volume (Metric.ball x r'))
    ∧ (ajw D x i →
        volume ((D.tile i).carrier ∩ Metric.ball x r') = volume (Metric.ball x r'))
    ∧ (¬ abj D x i → ¬ ajw D x i →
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
theorem Dissection.vj {N : ℕ} (D : Dissection N) (hN : 0 < N) {x : ah}
    (hxv : ∀ i k, x ≠ (D.tile i).pts k)
    {R : ℝ} (hR : 0 < R) (hRt : Metric.ball x R ⊆ D.target.carrier)
    (hEne : (Finset.univ.filter (fun i => abj D x i)).Nonempty) :
    (Finset.univ.filter (fun i => abj D x i)).card = 2
      ∧ (Finset.univ.filter (fun i => ajw D x i)).card = 0 := by
  classical
  choose ri hri hcontrib using fun i => D.abm i (hxv i)
  obtain ⟨r0, hr0, hr0le⟩ := mr hN ri hri
  refine D.agv (x := x) (r := min R r0) (lt_min hR hr0) ?_ _ _ ?_ ?_ ?_ ?_ hEne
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
noncomputable def Tri.leftDir (T : Tri) (k : Fin 3) : ah :=
  if 0 < T.det then T.pts (k + 1) - T.pts k else T.pts k - T.pts (k + 1)
theorem Tri.leftDir_ne_zero (T : Tri) (k : Fin 3) : T.leftDir k ≠ 0 := by
  have hsucc : ∀ j : Fin 3, j ≠ j + 1 := by decide
  have hne : T.pts k ≠ T.pts (k + 1) := fun h => hsucc k (T.indep.injective h)
  unfold Tri.leftDir
  split
  · exact sub_ne_zero.mpr (Ne.symm hne)
  · exact sub_ne_zero.mpr hne
def aj (u v : ah) : ℝ := u 0 * v 1 - u 1 * v 0
@[simp] theorem cross_neg_left (u v : ah) : aj (-u) v = - aj u v := by
  simp only [aj]; simp; ring
@[simp] theorem cross_self (u : ah) : aj u u = 0 := by simp only [aj]; ring
@[simp] theorem cross_zero_right (u : ah) : aj u 0 = 0 := by simp only [aj]; simp
theorem nb (u v w : ah) : aj u (v + w) = aj u v + aj u w := by
  simp only [aj]; simp; ring
theorem bq (t : ℝ) (u v : ah) : aj u (t • v) = t * aj u v := by
  simp only [aj]; simp; ring
theorem aew {n : ℕ} (u : ah) (g : Fin n → ah) :
    aj u (∑ i, g i) = ∑ i, aj u (g i) := by
  classical
  induction n with
  | zero => simp
  | succ m ih =>
      rw [Fin.sum_univ_castSucc, nb, ih, Fin.sum_univ_castSucc]
theorem Tri.abi (T : Tri) (k : Fin 3) :
    aj (T.pts (k + 1) - T.pts k) (T.pts (k + 2) - T.pts k) = T.det := by
  fin_cases k <;> simp [aj, Tri.det] <;> ring
theorem Tri.gy (T : Tri) (k : Fin 3) (y : ah) :
    T.basis.coord (k + 2) y * T.det = aj (T.pts (k + 1) - T.pts k) (y - T.pts k) := by
  have hsum : ∑ i, T.basis.coord i y = 1 := T.basis.sum_coord_apply_eq_one y
  have hy : ∑ i, T.basis.coord i y • T.pts i = y := T.basis.linear_combination_coord_eq_self y
  have hdec : y - T.pts k = ∑ i, T.basis.coord i y • (T.pts i - T.pts k) := by
    simp only [smul_sub, Finset.sum_sub_distrib, hy, ← Finset.sum_smul, hsum, one_smul]
  rw [hdec, aew]
  have hk   : aj (T.pts (k + 1) - T.pts k) (T.pts k - T.pts k) = 0 := by simp
  have hk1  : aj (T.pts (k + 1) - T.pts k) (T.pts (k + 1) - T.pts k) = 0 := cross_self _
  have hk2  := T.abi k
  have hfin : ∀ j : Fin 3, j = k ∨ j = k + 1 ∨ j = k + 2 := by
    have : ∀ u v : Fin 3, v = u ∨ v = u + 1 ∨ v = u + 2 := by decide
    exact fun j => this k j
  rw [Finset.sum_eq_single (k + 2)]
  · rw [bq, hk2]
  · intro j _ hj
    rcases hfin j with rfl | rfl | rfl
    · rw [bq, hk, mul_zero]
    · rw [bq, hk1, mul_zero]
    · exact absurd rfl hj
  · intro h; exact absurd (Finset.mem_univ _) h
theorem Tri.leftDir_eq_or (T : Tri) (k : Fin 3) :
    T.leftDir k = T.pts (k + 1) - T.pts k ∨ T.leftDir k = -(T.pts (k + 1) - T.pts k) := by
  unfold Tri.leftDir; split
  · exact Or.inl rfl
  · right; abel
theorem Tri.det_ne_zero (T : Tri) : T.det ≠ 0 := by
  intro h
  have hall : ∀ w : ah, aj (T.pts 1 - T.pts 0) w = 0 := by
    intro w
    have hid := T.gy 0 (T.pts 0 + w)
    simp only [h, mul_zero, add_sub_cancel_left] at hid
    exact hid.symm
  have h0 : (T.pts 1 - T.pts 0) 0 = 0 := by
    have hw := hall (EuclideanSpace.single 1 (1 : ℝ))
    simpa [aj] using hw
  have h1 : (T.pts 1 - T.pts 0) 1 = 0 := by
    have hw := hall (EuclideanSpace.single 0 (1 : ℝ))
    simp [aj] at hw
    simp only [PiLp.sub_apply]
    linarith
  have hzero : T.pts 1 - T.pts 0 = 0 := by
    ext i; fin_cases i
    · simpa using h0
    · simpa using h1
  have hne : (0 : Fin 3) ≠ 1 := by decide
  exact hne (T.indep.injective (sub_eq_zero.mp hzero).symm)
theorem Tri.tf (T : Tri) (k : Fin 3) {y : ah}
    (hy : ∀ i, 0 < T.basis.coord i y) :
    0 < aj (T.leftDir k) (y - T.pts k) := by
  have hdet : T.det ≠ 0 := T.det_ne_zero
  have hid := T.gy k y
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
def Dir : Type := {v : ah // ‖v‖ = 1}
def Dir.neg (d : Dir) : Dir := ⟨-d.1, by rw [norm_neg]; exact d.2⟩
noncomputable def Tri.leftUnit (T : Tri) (k : Fin 3) : Dir :=
  ⟨‖T.leftDir k‖⁻¹ • T.leftDir k, by
    rw [norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (T.leftDir_ne_zero k))⟩
theorem kh (f g : ah →ₗ[ℝ] ℝ) (hf : f ≠ 0)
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
theorem dy (L₁ L₂ : ah →ₗ[ℝ] ℝ) (h₁ : L₁ ≠ 0) (h₂ : L₂ ≠ 0)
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
  obtain ⟨c, hc⟩ := kh L₁ L₂ h₁ hker
  have hcne : c ≠ 0 := by
    intro h; subst h
    exact h₂ (LinearMap.ext fun v => by simpa using hc v)
  refine ⟨c, ?_, hc⟩
  rcases lt_or_gt_of_ne hcne with hlt | hgt
  · exact hlt
  · exact absurd ⟨hu, by rw [hc u]; exact mul_pos hgt hu⟩ (hdisj u)
theorem Tri.mem_interior_of_cross_pos (T : Tri) {x : ah} {m : Fin 3}
    (hm : T.basis.coord m x = 0) (hother : ∀ j, j ≠ m → 0 < T.basis.coord j x)
    {v : ah} (hv : 0 < aj (T.leftDir (m + 1)) v) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → x + ε • v ∈ interior T.carrier := by
  have hidx : (m + 1) + 2 = m := by fin_cases m <;> rfl
  set w : ah := T.pts ((m + 1) + 1) - T.pts (m + 1) with hw
  have hcoord : ∀ ε : ℝ, T.basis.coord m (x + ε • v) * T.det = ε * aj w v := by
    intro ε
    have h1 := T.gy (m + 1) (x + ε • v)
    have h2 := T.gy (m + 1) x
    rw [hidx] at h1 h2
    rw [hm, zero_mul] at h2
    have hsplit : x + ε • v - T.pts (m + 1) = (x - T.pts (m + 1)) + ε • v := by abel
    rw [hsplit, nb, bq, ← hw, ← h2, zero_add] at h1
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
      have hcw : aj w v < 0 := by linarith
      have := hcoord ε
      nlinarith [mul_pos hε (neg_pos.mpr hcw)]
    · have hlv : T.leftDir (m + 1) = w := by
        unfold Tri.leftDir; rw [if_pos hpos, hw]
      rw [hlv] at hv
      have := hcoord ε
      nlinarith [mul_pos hε hv]
  have hopen : IsOpen {y : ah | ∀ j, j ≠ m → 0 < T.basis.coord j y} := by
    have heq : {y : ah | ∀ j, j ≠ m → 0 < T.basis.coord j y}
        = ⋂ j : Fin 3, {y : ah | j ≠ m → 0 < T.basis.coord j y} := by
      ext y; simp [Set.mem_iInter]
    rw [heq]
    refine isOpen_iInter_of_finite fun j => ?_
    by_cases hj : j = m
    · have : {y : ah | j ≠ m → 0 < T.basis.coord j y} = Set.univ := by ext y; simp [hj]
      rw [this]; exact isOpen_univ
    · have : {y : ah | j ≠ m → 0 < T.basis.coord j y} = {y | 0 < T.basis.coord j y} := by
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
theorem Dissection.jt {N : ℕ} (D : Dissection N)
    {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂) {x : ah} {m₁ m₂ : Fin 3}
    (hm₁ : (D.tile i₁).basis.coord m₁ x = 0)
    (ho₁ : ∀ j, j ≠ m₁ → 0 < (D.tile i₁).basis.coord j x)
    (hm₂ : (D.tile i₂).basis.coord m₂ x = 0)
    (ho₂ : ∀ j, j ≠ m₂ → 0 < (D.tile i₂).basis.coord j x)
    (v : ah) :
    ¬(0 < aj ((D.tile i₁).leftDir (m₁ + 1)) v
      ∧ 0 < aj ((D.tile i₂).leftDir (m₂ + 1)) v) := by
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
noncomputable def bk (u : ah) : ah →ₗ[ℝ] ℝ where
  toFun := aj u
  map_add' := nb u
  map_smul' := fun t v => bq t u v
@[simp] theorem crossL_apply (u v : ah) : bk u v = aj u v := rfl
theorem fq {u : ah} (h : ∀ v, aj u v = 0) : u = 0 := by
  have h0 : u 0 = 0 := by
    have := h (EuclideanSpace.single 1 (1 : ℝ)); simpa [aj] using this
  have h1 : u 1 = 0 := by
    have := h (EuclideanSpace.single 0 (1 : ℝ))
    simp [aj] at this
    linarith
  ext i; fin_cases i
  · simpa using h0
  · simpa using h1
theorem jf {u : ah} (hu : u ≠ 0) : bk u ≠ 0 := by
  intro h
  exact hu (fq fun v => by
    have := LinearMap.congr_fun h v; simpa using this)
theorem Dissection.fk {N : ℕ} (D : Dissection N)
    {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂) {x : ah} {m₁ m₂ : Fin 3}
    (hm₁ : (D.tile i₁).basis.coord m₁ x = 0)
    (ho₁ : ∀ j, j ≠ m₁ → 0 < (D.tile i₁).basis.coord j x)
    (hm₂ : (D.tile i₂).basis.coord m₂ x = 0)
    (ho₂ : ∀ j, j ≠ m₂ → 0 < (D.tile i₂).basis.coord j x) :
    ∃ c : ℝ, c < 0 ∧ (D.tile i₂).leftDir (m₂ + 1) = c • (D.tile i₁).leftDir (m₁ + 1) := by
  obtain ⟨c, hcneg, hc⟩ := dy
    (bk ((D.tile i₁).leftDir (m₁ + 1))) (bk ((D.tile i₂).leftDir (m₂ + 1)))
    (jf ((D.tile i₁).leftDir_ne_zero _))
    (jf ((D.tile i₂).leftDir_ne_zero _))
    (fun v => by
      simpa using D.jt hne hm₁ ho₁ hm₂ ho₂ v)
  refine ⟨c, hcneg, ?_⟩
  have hzero : ∀ v, aj ((D.tile i₂).leftDir (m₂ + 1) - c • (D.tile i₁).leftDir (m₁ + 1)) v = 0 := by
    intro v
    have h1 : aj ((D.tile i₂).leftDir (m₂ + 1)) v = c * aj ((D.tile i₁).leftDir (m₁ + 1)) v := by
      simpa using hc v
    simp only [aj, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    simp only [aj] at h1
    linarith [h1]
  exact sub_eq_zero.mp (fq hzero)
theorem qn {α : Type*} {s : Finset α} (h : s.card = 2) (a : α) :
    ∃ b ∈ s, b ≠ a :=
  Finset.exists_mem_ne (by omega) a
theorem Dissection.qo {N : ℕ} (D : Dissection N) (hN : 0 < N) {x : ah}
    (hxv : ∀ i k, x ≠ (D.tile i).pts k)
    {R : ℝ} (hR : 0 < R) (hRt : Metric.ball x R ⊆ D.target.carrier)
    {i₀ : Fin N} (hi₀ : abj D x i₀) :
    ∃ i₁, i₁ ≠ i₀ ∧ abj D x i₁ := by
  classical
  have hmem : i₀ ∈ Finset.univ.filter (fun i => abj D x i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩
  have hcard := (D.vj hN hxv hR hRt ⟨i₀, hmem⟩).1
  obtain ⟨i₁, hi₁mem, hne⟩ := qn hcard i₀
  exact ⟨i₁, hne, (Finset.mem_filter.mp hi₁mem).2⟩
theorem Tri.edge_subset_carrier (T : Tri) (k : Fin 3) : T.edge k ⊆ T.carrier := by
  refine (convex_convexHull ℝ _).segment_subset ?_ ?_ <;>
    exact subset_convexHull ℝ _ ⟨_, rfl⟩
theorem Tri.coord_eq_zero_of_mem_edge (T : Tri) (k : Fin 3) {x : ah} (hx : x ∈ T.edge k) :
    T.basis.coord (k + 2) x = 0 := by
  have hne1 : (k + 2) ≠ k := by fin_cases k <;> decide
  have hne2 : (k + 2) ≠ (k + 1) := by fin_cases k <;> decide
  have hconv : Convex ℝ ((T.basis.coord (k + 2)) ⁻¹' {(0 : ℝ)}) :=
    (convex_singleton (0 : ℝ)).affine_preimage _
  have hb : ∀ i : Fin 3, T.pts i = (T.basis : Fin 3 → ah) i := fun _ => rfl
  refine hconv.segment_subset ?_ ?_ hx
  · simp only [Set.mem_preimage, Set.mem_singleton_iff, hb, AffineBasis.coord_apply]
    simp [hne1]
  · simp only [Set.mem_preimage, Set.mem_singleton_iff, hb, AffineBasis.coord_apply]
    simp [hne2]
theorem Tri.mem_edge_of_coord_zero (T : Tri) {m : Fin 3} {x : ah}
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
  · have hthree : ∀ c : Fin 3 → ah, ∑ i, c i = c m + c (m + 1) + c (m + 1 + 1) := by
      intro c; fin_cases m <;> simp [Fin.sum_univ_three] <;> abel
    rw [hthree] at hcomb
    have hb : ∀ i, T.basis i = T.pts i := fun _ => rfl
    simpa [hm, zero_smul, hb] using hcomb
theorem adp {u v : ah} {c : ℝ} (hc : c < 0) (hu : u ≠ 0) (hv : v = c • u) :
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
theorem Dissection.ahs {N : ℕ} (D : Dissection N)
    {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂) {x : ah} {m₁ m₂ : Fin 3}
    (hm₁ : (D.tile i₁).basis.coord m₁ x = 0)
    (ho₁ : ∀ j, j ≠ m₁ → 0 < (D.tile i₁).basis.coord j x)
    (hm₂ : (D.tile i₂).basis.coord m₂ x = 0)
    (ho₂ : ∀ j, j ≠ m₂ → 0 < (D.tile i₂).basis.coord j x) :
    (D.tile i₂).leftUnit (m₂ + 1) = Dir.neg ((D.tile i₁).leftUnit (m₁ + 1)) := by
  obtain ⟨c, hcneg, hc⟩ := D.fk hne hm₁ ho₁ hm₂ ho₂
  apply Subtype.ext
  simpa [Tri.leftUnit, Dir.neg] using
    adp hcneg ((D.tile i₁).leftDir_ne_zero (m₁ + 1)) hc
def Dissection.bw {N : ℕ} (D : Dissection N) : Set ah :=
  ⋃ i : Fin N, ⋃ k : Fin 3, {(D.tile i).pts k}
theorem Dissection.fg {N : ℕ} (D : Dissection N) : D.bw.Finite :=
  Set.finite_iUnion fun _ => Set.finite_iUnion fun _ => Set.finite_singleton _
theorem Dissection.gg {N : ℕ} (D : Dissection N) {x : ah}
    (hx : x ∉ D.bw) : ∀ i k, x ≠ (D.tile i).pts k := by
  intro i k h
  exact hx (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨k, by simp [h]⟩⟩)
end Erdos634.Geometry
end
section
namespace Erdos634.Geometry
open MeasureTheory Set
theorem mz (u a b : ah) : aj u (a - b) = aj u a - aj u b := by
  simp only [aj, PiLp.sub_apply]; ring
theorem dh (t : ℝ) (u v : ah) : aj (t • u) v = t * aj u v := by
  simp only [aj, PiLp.smul_apply, smul_eq_mul]; ring
theorem pf {n u v : ah} (hn : n ≠ 0)
    (hu : aj n u = 0) (hv : aj n v = 0) : aj u v = 0 := by
  have hcomp : n 0 ≠ 0 ∨ n 1 ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hn (by ext i; fin_cases i <;> simp [hc.1, hc.2])
  simp only [aj] at hu hv ⊢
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
theorem fj {a b : ah} (ha : a ≠ 0) (h : aj a b = 0) :
    ∃ τ : ℝ, b = τ • a := by
  have hcomp : a 0 ≠ 0 ∨ a 1 ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact ha (by ext i; fin_cases i <;> simp [hc.1, hc.2])
  simp only [aj] at h
  rcases hcomp with h0 | h1
  · refine ⟨b 0 / a 0, ?_⟩
    have key0 : b 0 = b 0 / a 0 * a 0 := by field_simp
    have key1 : b 1 = b 0 / a 0 * a 1 := by field_simp; linear_combination h
    ext i
    fin_cases i
    · simpa [smul_eq_mul] using key0
    · simpa [smul_eq_mul] using key1
  · refine ⟨b 1 / a 1, ?_⟩
    have key0 : b 0 = b 1 / a 1 * a 0 := by field_simp; linear_combination -h
    have key1 : b 1 = b 1 / a 1 * a 1 := by field_simp
    ext i
    fin_cases i
    · simpa [smul_eq_mul] using key0
    · simpa [smul_eq_mul] using key1
theorem ahq (y : ah) :
    y = EuclideanSpace.single (0 : Fin 2) (y 0) + EuclideanSpace.single (1 : Fin 2) (y 1) := by
  ext i
  fin_cases i <;> simp
theorem zi (i : Fin 2) (a : ℝ) :
    EuclideanSpace.single i a = a • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  by_cases h : j = i <;> simp [h]
noncomputable def ads (f : ah →ₗ[ℝ] ℝ) : ah :=
  EuclideanSpace.single (0 : Fin 2) (f (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
    + EuclideanSpace.single (1 : Fin 2) (-(f (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))))
theorem zj (f : ah →ₗ[ℝ] ℝ) (y : ah) : f y = aj (ads f) y := by
  have h0 : EuclideanSpace.single (0 : Fin 2) (y 0)
      = y 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := zi 0 (y 0)
  have h1 : EuclideanSpace.single (1 : Fin 2) (y 1)
      = y 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := zi 1 (y 1)
  have hf : f y = y 0 * f (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      + y 1 * f (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
    conv_lhs => rw [ahq y, h0, h1]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hcross : aj (ads f) y
      = f (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) * y 1
        + f (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) * y 0 := by
    simp only [aj, ads, PiLp.add_apply]
    simp
  rw [hf, hcross]; ring
theorem afx {f : ah →ₗ[ℝ] ℝ} (hf : f ≠ 0) : ads f ≠ 0 := by
  intro h
  apply hf
  apply LinearMap.ext
  intro y
  rw [zj f y, h]
  simp [aj]
theorem acs {x v : ah} (hv : v ≠ 0) {r : ℝ} (hr : 0 < r) :
    x + (r / (2 * ‖v‖)) • v ∈ Metric.ball x r ∧ 0 < r / (2 * ‖v‖) := by
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have htpos : 0 < r / (2 * ‖v‖) := by positivity
  refine ⟨?_, htpos⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hxy : x + (r / (2 * ‖v‖)) • v - x = (r / (2 * ‖v‖)) • v := by abel
  rw [hxy, norm_smul, Real.norm_eq_abs, abs_of_pos htpos]
  have hval : r / (2 * ‖v‖) * ‖v‖ = r / 2 := by field_simp
  rw [hval]; linarith
theorem Tri.interior_coord_pos (T : Tri) {y : ah} (hy : y ∈ interior T.carrier) :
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
      exact T.mt j (LinearMap.ext fun w => by simpa using hc w)
    obtain ⟨v, hv⟩ : ∃ v, (T.basis.coord j).linear v < 0 := by
      rcases lt_or_gt_of_ne hw with h' | h'
      · exact ⟨w, h'⟩
      · exact ⟨-w, by rw [map_neg]; linarith⟩
    have hvne : v ≠ 0 := by
      rintro rfl
      rw [map_zero] at hv
      exact absurd hv (lt_irrefl 0)
    obtain ⟨hmem, htpos⟩ := acs (x := y) hvne hr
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
theorem Tri.acw (T : Tri) (f : ah →ₗ[ℝ] ℝ) (c : ℝ) (hf : f ≠ 0)
    (hle : ∀ y ∈ T.carrier, f y ≤ c) {y : ah} (hy : y ∈ interior T.carrier) : f y < c := by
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
    obtain ⟨hmem, htpos⟩ := acs (x := y) hvne hr
    have hin : f (y + (r / (2 * ‖v‖)) • v) ≤ c := hle _ (interior_subset (hball hmem))
    rw [map_add, map_smul, smul_eq_mul, h] at hin
    nlinarith [mul_pos htpos hv]
theorem Tri.onEdge_param (T : Tri) {k : Fin 3} {x : ah} (hx : x ∈ T.edge k)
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
theorem gq {A B p q : ah} (hpq : p ≠ q)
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
theorem Tri.wl (T : Tri) (f : ah →ₗ[ℝ] ℝ) (c : ℝ)
    {x : ah} {m : Fin 3}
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
theorem Tri.edge_inward (T : Tri) (f : ah →ₗ[ℝ] ℝ) (c : ℝ) (hf : f ≠ 0)
    (hle : ∀ y ∈ T.carrier, f y ≤ c) {x : ah} {m : Fin 3}
    (hm : T.basis.coord m x = 0) (ho : ∀ j, j ≠ m → 0 < T.basis.coord j x)
    (hfx : f x = c) {v : ah} (hv : f v < 0) :
    0 < aj (T.leftDir (m + 1)) v := by
  have hmem : ∀ i, T.pts i ∈ T.carrier := fun i => subset_convexHull ℝ _ ⟨i, rfl⟩
  obtain ⟨hP, hQ⟩ := T.wl f c hm ho hfx
    (hle _ (hmem _)) (hle _ (hmem _))
  have hidx : (m + 1) + 1 = m + 2 := by fin_cases m <;> rfl
  have hfdir : f (T.leftDir (m + 1)) = 0 := by
    rcases T.leftDir_eq_or (m + 1) with h | h
    · rw [h, hidx, map_sub, hP, hQ, sub_self]
    · rw [h, hidx, map_neg, map_sub, hP, hQ, sub_self, neg_zero]
  have hker : ∀ w, f w = 0 → bk (T.leftDir (m + 1)) w = 0 := by
    intro w hw
    have hn := afx hf
    have h1 : aj (ads f) (T.leftDir (m + 1)) = 0 := by
      rw [← zj]; exact hfdir
    have h2 : aj (ads f) w = 0 := by rw [← zj]; exact hw
    rw [crossL_apply]
    exact pf hn h1 h2
  obtain ⟨c₀, hc₀⟩ := kh f (bk (T.leftDir (m + 1))) hf hker
  obtain ⟨y₀, hy₀⟩ := T.interior_nonempty
  have hy₀pos := T.interior_coord_pos hy₀
  have hcpos : 0 < aj (T.leftDir (m + 1)) (y₀ - T.pts (m + 1)) :=
    T.tf (m + 1) hy₀pos
  have hylt : f y₀ < c := T.acw f c hf hle hy₀
  have hval : aj (T.leftDir (m + 1)) (y₀ - T.pts (m + 1)) = c₀ * (f y₀ - c) := by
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
theorem Dissection.js {N : ℕ} (D : Dissection N)
    {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂) (f : ah →ₗ[ℝ] ℝ) (c : ℝ) (hf : f ≠ 0)
    (hle₁ : ∀ y ∈ (D.tile i₁).carrier, f y ≤ c) (hle₂ : ∀ y ∈ (D.tile i₂).carrier, f y ≤ c)
    {x : ah} (hfx : f x = c) {m₁ m₂ : Fin 3}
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
  exact D.jt hne hm₁ ho₁ hm₂ ho₂ v
    ⟨(D.tile i₁).edge_inward f c hf hle₁ hm₁ ho₁ hfx hv,
     (D.tile i₂).edge_inward f c hf hle₂ hm₂ ho₂ hfx hv⟩
theorem Dissection.aag {N : ℕ} (D : Dissection N)
    (f : ah →ₗ[ℝ] ℝ) (c : ℝ) (hf : f ≠ 0) {j₁ j₂ : Fin N} {k₁ k₂ : Fin 3}
    (hne : (j₁, k₁) ≠ (j₂, k₂))
    (hle₁ : ∀ y ∈ (D.tile j₁).carrier, f y ≤ c) (hle₂ : ∀ y ∈ (D.tile j₂).carrier, f y ≤ c)
    {x : ah} (hfx : f x = c)
    (hz₁ : (D.tile j₁).basis.coord (k₁ + 2) x = 0)
    (hp₁ : ∀ j, j ≠ k₁ + 2 → 0 < (D.tile j₁).basis.coord j x)
    (hz₂ : (D.tile j₂).basis.coord (k₂ + 2) x = 0)
    (hp₂ : ∀ j, j ≠ k₂ + 2 → 0 < (D.tile j₂).basis.coord j x) : False := by
  by_cases hsame : j₁ = j₂
  · subst hsame
    have hk : k₁ ≠ k₂ := fun h => hne (by rw [h])
    have hk2 : k₁ + 2 ≠ k₂ + 2 := fun h => hk (add_right_cancel h)
    exact absurd hz₁ (ne_of_gt (hp₂ _ hk2))
  · exact D.js hsame f c hf hle₁ hle₂ hfx hz₁ hp₁ hz₂ hp₂
theorem Dissection.gz {N : ℕ} (D : Dissection N)
    (f : ah →ₗ[ℝ] ℝ) (c : ℝ) (hf : f ≠ 0)
    {e₁ e₂ : Fin N × Fin 3} (hne : e₁ ≠ e₂)
    (hle₁ : ∀ y ∈ (D.tile e₁.1).carrier, f y ≤ c)
    (hle₂ : ∀ y ∈ (D.tile e₂.1).carrier, f y ≤ c)
    (hE₁ : ∀ y ∈ (D.tile e₁.1).edge e₁.2, f y = c)
    (hE₂ : ∀ y ∈ (D.tile e₂.1).edge e₂.2, f y = c) :
    ((D.tile e₁.1).edge e₁.2 ∩ (D.tile e₂.1).edge e₂.2).Subsingleton := by
  intro p hp q hq
  by_contra hpq
  obtain ⟨hm1, hn1A, hn1B⟩ := gq hpq hp.1 hq.1
  obtain ⟨hm2, hn2A, hn2B⟩ := gq hpq hp.2 hq.2
  obtain ⟨hz₁, hp₁⟩ := (D.tile e₁.1).onEdge_param hm1 hn1A hn1B
  obtain ⟨hz₂, hp₂⟩ := (D.tile e₂.1).onEdge_param hm2 hn2A hn2B
  have hne' : (e₁.1, e₁.2) ≠ (e₂.1, e₂.2) := by simpa using hne
  exact D.aag f c hf hne' hle₁ hle₂ (hE₁ _ hm1) hz₁ hp₁ hz₂ hp₂
theorem pz {ι : Type*} (part : Finset ι)
    (E : ι → Set ah) (S : Set ah) (F : Set ah) (hF : F.Finite)
    (hmeas : ∀ e ∈ part, MeasurableSet (E e))
    (hdisj : ∀ e₁ ∈ part, ∀ e₂ ∈ part, e₁ ≠ e₂ → (E e₁ ∩ E e₂).Subsingleton)
    (hsub : ∀ e ∈ part, E e ⊆ S)
    (hcov : S \ F ⊆ ⋃ e ∈ part, E e) :
    ∑ e ∈ part, (MeasureTheory.Measure.hausdorffMeasure 1 : Measure ah) (E e)
      = (MeasureTheory.Measure.hausdorffMeasure 1 : Measure ah) S := by
  classical
  haveI : MeasureTheory.NullSingletonClass
      (MeasureTheory.Measure.hausdorffMeasure 1 : Measure ah) :=
    MeasureTheory.Measure.nullSingletonClass_hausdorff ah (by norm_num)
  set μ := (MeasureTheory.Measure.hausdorffMeasure 1 : Measure ah) with hμ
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
theorem Dissection.afz {N : ℕ} (D : Dissection N) (i : Fin 3) :
    ∃ part : Finset (Fin N × Fin 3),
      ((⋃ e ∈ part, (D.tile e.1).edge e.2)
          = segment ℝ (D.target.pts i) (D.target.pts (i + 1)))
      ∧ (∀ e₁ ∈ part, ∀ e₂ ∈ part, e₁ ≠ e₂ →
          ((D.tile e₁.1).edge e₁.2 ∩ (D.tile e₂.1).edge e₂.2).Subsingleton)
      ∧ ∑ e ∈ part, edist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1))
          = edist (D.target.pts i) (D.target.pts (i + 1)) := by
  classical
  obtain ⟨f, c, hf, hle, hi, hi1, hi2⟩ := kl D.target i
  obtain ⟨part, hpart⟩ := abf D i
  have hS : {x ∈ D.target.carrier | f x = c}
      = segment ℝ (D.target.pts i) (D.target.pts (i + 1)) :=
    jq D.target f c hle hi hi1 hi2
  have hsub : ∀ e ∈ part, (D.tile e.1).edge e.2
      ⊆ segment ℝ (D.target.pts i) (D.target.pts (i + 1)) := by
    intro e he y hy
    rw [← hpart]
    exact Set.mem_iUnion₂.mpr ⟨e, he, hy⟩
  have hlineE : ∀ e ∈ part, ∀ y ∈ (D.tile e.1).edge e.2, f y = c := by
    intro e he y hy
    have h1 : y ∈ {x ∈ D.target.carrier | f x = c} := by
      rw [hS]; exact hsub e he hy
    exact h1.2
  have hleT : ∀ e : Fin N × Fin 3, ∀ y ∈ (D.tile e.1).carrier, f y ≤ c :=
    fun e y hy => hle y (bh D e.1 hy)
  have hdisj : ∀ e₁ ∈ part, ∀ e₂ ∈ part, e₁ ≠ e₂ →
      ((D.tile e₁.1).edge e₁.2 ∩ (D.tile e₂.1).edge e₂.2).Subsingleton :=
    fun e₁ h₁ e₂ h₂ hne => D.gz f c hf hne
      (hleT e₁) (hleT e₂) (hlineE e₁ h₁) (hlineE e₂ h₂)
  refine ⟨part, hpart, hdisj, ?_⟩
  have hsum := pz part (fun e => (D.tile e.1).edge e.2)
    (segment ℝ (D.target.pts i) (D.target.pts (i + 1))) ∅ Set.finite_empty
    (fun e _ => ((D.tile e.1).isClosed_edge e.2).measurableSet)
    hdisj hsub
    (by
      intro x hx
      rw [← hpart] at hx
      exact hx.1)
  calc ∑ e ∈ part, edist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1))
      = ∑ e ∈ part,
          (MeasureTheory.Measure.hausdorffMeasure 1 : Measure ah)
            ((D.tile e.1).edge e.2) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        exact ((D.tile e.1).hausdorff_edge e.2).symm
    _ = (MeasureTheory.Measure.hausdorffMeasure 1 : Measure ah)
          (segment ℝ (D.target.pts i) (D.target.pts (i + 1))) := hsum
    _ = edist (D.target.pts i) (D.target.pts (i + 1)) :=
        MeasureTheory.hausdorffMeasure_segment _ _
theorem Dissection.side_walk {N : ℕ} (D : Dissection N) (i : Fin 3) :
    ∃ part : Finset (Fin N × Fin 3),
      ((⋃ e ∈ part, (D.tile e.1).edge e.2)
          = segment ℝ (D.target.pts i) (D.target.pts (i + 1)))
      ∧ (∀ e₁ ∈ part, ∀ e₂ ∈ part, e₁ ≠ e₂ →
          ((D.tile e₁.1).edge e₁.2 ∩ (D.tile e₂.1).edge e₂.2).Subsingleton)
      ∧ ∑ e ∈ part, dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1))
          = dist (D.target.pts i) (D.target.pts (i + 1)) := by
  obtain ⟨part, hcov, hdisj, hsum⟩ := D.afz i
  refine ⟨part, hcov, hdisj, ?_⟩
  have h1 : ENNReal.ofReal
        (∑ e ∈ part, dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)))
      = ENNReal.ofReal (dist (D.target.pts i) (D.target.pts (i + 1))) := by
    calc ENNReal.ofReal
          (∑ e ∈ part, dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)))
        = ∑ e ∈ part,
            ENNReal.ofReal (dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1))) :=
          ENNReal.ofReal_sum_of_nonneg (fun e _ => dist_nonneg)
      _ = ∑ e ∈ part, edist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) :=
          Finset.sum_congr rfl fun e _ => (edist_dist _ _).symm
      _ = edist (D.target.pts i) (D.target.pts (i + 1)) := hsum
      _ = ENNReal.ofReal (dist (D.target.pts i) (D.target.pts (i + 1))) := edist_dist _ _
  exact (ENNReal.ofReal_eq_ofReal_iff
    (Finset.sum_nonneg fun e _ => dist_nonneg) dist_nonneg).mp h1
theorem adr {ι : Type*} (s : Finset ι) (len : ι → ℝ) (a b c : ℝ)
    (h : ∀ e ∈ s, len e = a ∨ len e = b ∨ len e = c) :
    ∃ P Q R : ℕ, ((P : ℝ) * a + (Q : ℝ) * b + (R : ℝ) * c = ∑ e ∈ s, len e)
      ∧ P + Q + R = s.card := by
  classical
  refine ⟨(s.filter fun e => len e = a).card,
          (s.filter fun e => ¬ len e = a ∧ len e = b).card,
          (s.filter fun e => ¬ len e = a ∧ ¬ len e = b).card, ?_, ?_⟩
  · have hsplit1 := Finset.sum_filter_add_sum_filter_not s (fun e => len e = a) len
    have hsplit2 := Finset.sum_filter_add_sum_filter_not
      (s.filter fun e => ¬ len e = a) (fun e => len e = b) len
    rw [Finset.filter_filter, Finset.filter_filter] at hsplit2
    have hA : ∑ e ∈ s.filter (fun e => len e = a), len e
        = ((s.filter fun e => len e = a).card : ℝ) * a := by
      rw [Finset.sum_congr rfl (fun e he => (Finset.mem_filter.mp he).2),
        Finset.sum_const, nsmul_eq_mul]
    have hB : ∑ e ∈ s.filter (fun e => ¬ len e = a ∧ len e = b), len e
        = ((s.filter fun e => ¬ len e = a ∧ len e = b).card : ℝ) * b := by
      rw [Finset.sum_congr rfl (fun e he => (Finset.mem_filter.mp he).2.2),
        Finset.sum_const, nsmul_eq_mul]
    have hC : ∑ e ∈ s.filter (fun e => ¬ len e = a ∧ ¬ len e = b), len e
        = ((s.filter fun e => ¬ len e = a ∧ ¬ len e = b).card : ℝ) * c := by
      rw [Finset.sum_congr rfl (fun e he => ?_), Finset.sum_const, nsmul_eq_mul]
      have hmem := Finset.mem_filter.mp he
      rcases h e hmem.1 with h' | h' | h'
      · exact absurd h' hmem.2.1
      · exact absurd h' hmem.2.2
      · exact h'
    rw [hA] at hsplit1
    rw [hB, hC] at hsplit2
    linarith [hsplit1, hsplit2]
  · have h1 := Finset.card_filter_add_card_filter_not
      (s := s) (p := fun e => len e = a)
    have h2 := Finset.card_filter_add_card_filter_not
      (s := s.filter fun e => ¬ len e = a) (p := fun e => len e = b)
    rw [Finset.filter_filter, Finset.filter_filter] at h2
    omega
theorem Dissection.side_walk_abc {N : ℕ} (D : Dissection N) (i : Fin 3) (a b c : ℝ)
    (habc : ∀ (j : Fin N) (k : Fin 3),
      dist ((D.tile j).pts k) ((D.tile j).pts (k + 1)) = a
      ∨ dist ((D.tile j).pts k) ((D.tile j).pts (k + 1)) = b
      ∨ dist ((D.tile j).pts k) ((D.tile j).pts (k + 1)) = c) :
    ∃ P Q R : ℕ, (P : ℝ) * a + (Q : ℝ) * b + (R : ℝ) * c
      = dist (D.target.pts i) (D.target.pts (i + 1)) ∧ P + Q + R ≤ 3 * N := by
  classical
  obtain ⟨part, -, -, hsum⟩ := D.side_walk i
  obtain ⟨P, Q, R, hPQR, hcard⟩ := adr part
    (fun e => dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1))) a b c
    (fun e _ => habc e.1 e.2)
  refine ⟨P, Q, R, by rw [hPQR, hsum], ?_⟩
  have hle : part.card ≤ Fintype.card (Fin N × Fin 3) := Finset.card_le_univ part
  simp only [Fintype.card_prod, Fintype.card_fin] at hle
  omega
end Erdos634.Geometry
end
section
open MeasureTheory Set
namespace Erdos634.SectorArea
def polarBox (θ : ℝ) : Set (ℝ × ℝ) := Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) θ
def sector (θ : ℝ) : Set (ℝ × ℝ) := polarCoord.symm '' polarBox θ
theorem vz {θ : ℝ} (hθ' : θ < Real.pi) :
    polarBox θ ⊆ polarCoord.target := by
  rintro ⟨r, φ⟩ ⟨⟨hr0, hr1⟩, hφ0, hφθ⟩
  exact ⟨hr0, by linarith [Real.pi_pos], by linarith⟩
theorem adk : ∫⁻ r in Ioo (0:ℝ) 1, ENNReal.ofReal r = ENNReal.ofReal (1/2) := by
  have hmeas : MeasurableSet (Ioo (0:ℝ) 1) := measurableSet_Ioo
  have hint : IntegrableOn (fun r : ℝ => r) (Ioo (0:ℝ) 1) :=
    (continuous_id.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0:ℝ) 1)] fun r : ℝ => r := by
    filter_upwards [ae_restrict_mem hmeas] with r hr using le_of_lt hr.1
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1), integral_id]
  norm_num
theorem aax {θ : ℝ} (hθ : 0 ≤ θ) :
    ∫⁻ p in polarBox θ, ENNReal.ofReal p.1 = ENNReal.ofReal (θ / 2) := by
  have hprod : (volume : Measure (ℝ × ℝ)).restrict (polarBox θ)
      = ((volume.restrict (Ioo (0:ℝ) 1)).prod (volume.restrict (Ioo (0:ℝ) θ))) := by
    rw [Measure.prod_restrict, polarBox, ← Measure.volume_eq_prod]
  rw [hprod, MeasureTheory.lintegral_prod _ (by fun_prop)]
  have hinner : ∀ r : ℝ, ∫⁻ _ in Ioo (0:ℝ) θ, ENNReal.ofReal r
      = ENNReal.ofReal r * ENNReal.ofReal θ := by
    intro r
    rw [MeasureTheory.setLIntegral_const, Real.volume_Ioo]
    congr 1
    rw [ENNReal.ofReal_eq_ofReal_iff (by linarith) hθ]
    ring
  simp_rw [hinner]
  rw [MeasureTheory.lintegral_mul_const _ (by fun_prop), adk,
      ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring
theorem agn {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < Real.pi) :
    volume (sector θ) = ENNReal.ofReal (θ / 2) := by
  have hsub := vz hθ'
  have hboxOpen : IsOpen (polarBox θ) := isOpen_Ioo.prod isOpen_Ioo
  have hbox : MeasurableSet (polarBox θ) := hboxOpen.measurableSet
  have hsec : MeasurableSet (sector θ) :=
    (OpenPartialHomeomorph.isOpen_image_symm_of_subset_target polarCoord hboxOpen hsub).measurableSet
  have key := lintegral_comp_polarCoord_symm ((sector θ).indicator (fun _ => (1 : ENNReal)))
  rw [lintegral_indicator hsec, setLIntegral_one] at key
  have hpt : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 • (sector θ).indicator (fun _ => (1 : ENNReal)) (polarCoord.symm p)
        = (polarBox θ).indicator (fun q => ENNReal.ofReal q.1) p := by
    intro p hp
    by_cases hpb : p ∈ polarBox θ
    · have hmem : polarCoord.symm p ∈ sector θ := mem_image_of_mem _ hpb
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hpb, smul_eq_mul, mul_one]
    · have hnot : polarCoord.symm p ∉ sector θ := by
        rintro ⟨q, hq, hqp⟩
        exact hpb (polarCoord.symm.injOn (hsub hq) hp hqp ▸ hq)
      rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hpb, smul_zero]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hpt,
    setLIntegral_indicator hbox, Set.inter_eq_self_of_subset_left hsub,
    aax hθ] at key
  exact key.symm
end Erdos634.SectorArea
end
section
open Set Real
namespace Erdos634.Wedge
def polarBox (θ : ℝ) : Set (ℝ × ℝ) := Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) θ
def sector (θ : ℝ) : Set (ℝ × ℝ) := polarCoord.symm '' polarBox θ
theorem aje (r φ : ℝ) : polarCoord.symm (r, φ) = (r * Real.cos φ, r * Real.sin φ) := rfl
theorem sl {θ : ℝ} (hπ : θ < Real.pi) :
    sector θ ⊆ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1}
             ∩ {p : ℝ × ℝ | 0 < p.2}
             ∩ {p : ℝ × ℝ | 0 < Real.sin θ * p.1 - Real.cos θ * p.2} := by
  rintro _ ⟨⟨r, φ⟩, ⟨hr, hφ⟩, rfl⟩
  obtain ⟨hr0, hr1⟩ := hr
  obtain ⟨hφ0, hφθ⟩ := hφ
  have hφπ : φ < Real.pi := lt_trans hφθ hπ
  have hsinφ : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 hφπ
  rw [aje]
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  ·
    have : (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 = r ^ 2 := by
      have := Real.sin_sq_add_cos_sq φ
      nlinarith [this]
    rw [this]
    nlinarith
  ·
    exact mul_pos hr0 hsinφ
  ·
    have hexp : Real.sin θ * (r * Real.cos φ) - Real.cos θ * (r * Real.sin φ)
        = r * Real.sin (θ - φ) := by
      rw [Real.sin_sub]; ring
    rw [hexp]
    have : 0 < Real.sin (θ - φ) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    exact mul_pos hr0 this
theorem yt {x : ℝ} (hlo : -Real.pi < x) (hs : 0 < Real.sin x) : 0 < x := by
  by_contra h
  simp only [not_lt] at h
  have : Real.sin x ≤ 0 := by
    rcases eq_or_lt_of_le h with rfl | hneg
    · simp
    · have h1 : 0 < -x := by linarith
      have h2 : -x < Real.pi := by linarith
      have := Real.sin_pos_of_pos_of_lt_pi h1 h2
      rw [Real.sin_neg] at this; linarith
  linarith
theorem sx {θ : ℝ} (h0 : 0 < θ) (hπ : θ < Real.pi) :
    {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1}
      ∩ {p : ℝ × ℝ | 0 < p.2}
      ∩ {p : ℝ × ℝ | 0 < Real.sin θ * p.1 - Real.cos θ * p.2} ⊆ sector θ := by
  rintro p ⟨⟨hball, hy⟩, hwedge⟩
  simp only [Set.mem_setOf_eq] at hball hy hwedge
  have hsrc : p ∈ polarCoord.source := Or.inr (by simpa using ne_of_gt hy)
  set q := polarCoord p with hq
  have hinv : polarCoord.symm q = p := polarCoord.left_inv hsrc
  have hqt : q ∈ polarCoord.target := polarCoord.map_source hsrc
  obtain ⟨hr, hφ⟩ := hqt
  simp only [Set.mem_Ioi] at hr
  simp only [Set.mem_Ioo] at hφ
  have hp1 : p.1 = q.1 * Real.cos q.2 := by rw [← hinv]; rfl
  have hp2 : p.2 = q.1 * Real.sin q.2 := by rw [← hinv]; rfl
  have hsinφ : 0 < Real.sin q.2 := by
    by_contra h
    simp only [not_lt] at h
    rw [hp2] at hy
    nlinarith
  have hφpos : 0 < q.2 := yt hφ.1 hsinφ
  have hkey : Real.sin θ * p.1 - Real.cos θ * p.2 = q.1 * Real.sin (θ - q.2) := by
    rw [hp1, hp2, Real.sin_sub]; ring
  have hsinsub : 0 < Real.sin (θ - q.2) := by
    by_contra h
    simp only [not_lt] at h
    rw [hkey] at hwedge
    nlinarith
  have hφθ : q.2 < θ := by
    have := yt (by linarith [hφ.2]) hsinsub
    linarith
  have hrad : q.1 < 1 := by
    have hsq : q.1 ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
      rw [hp1, hp2]; nlinarith [Real.sin_sq_add_cos_sq q.2]
    nlinarith
  exact ⟨q, ⟨⟨hr, hrad⟩, ⟨hφpos, hφθ⟩⟩, hinv⟩
theorem yr {θ : ℝ} (h0 : 0 < θ) (hπ : θ < Real.pi) :
    sector θ = {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1}
             ∩ {p : ℝ × ℝ | 0 < p.2}
             ∩ {p : ℝ × ℝ | 0 < Real.sin θ * p.1 - Real.cos θ * p.2} :=
  Set.Subset.antisymm (sl hπ) (sx h0 hπ)
end Erdos634.Wedge
end
section
open MeasureTheory Set
namespace Erdos634.E2Join
theorem aib (θ : ℝ) : Wedge.sector θ = SectorArea.sector θ := rfl
theorem wr {θ : ℝ} (h0 : 0 < θ) (hπ : θ < Real.pi) :
    volume ({p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1}
          ∩ {p : ℝ × ℝ | 0 < p.2}
          ∩ {p : ℝ × ℝ | 0 < Real.sin θ * p.1 - Real.cos θ * p.2})
      = ENNReal.ofReal (θ / 2) := by
  rw [← Wedge.yr h0 hπ, aib]
  exact SectorArea.agn (le_of_lt h0) hπ
def aia (p : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ :=
  MeasurableEquiv.finTwoArrow (WithLp.ofLp p)
theorem tx : MeasurePreserving aia :=
  (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
def akn (θ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  aia ⁻¹' ({p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1}
            ∩ {p : ℝ × ℝ | 0 < p.2}
            ∩ {p : ℝ × ℝ | 0 < Real.sin θ * p.1 - Real.cos θ * p.2})
theorem ahz {θ : ℝ} (h0 : 0 < θ) (hπ : θ < Real.pi) :
    volume (akn θ) = ENNReal.ofReal (θ / 2) := by
  have hopen : IsOpen ({p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1}
      ∩ {p : ℝ × ℝ | 0 < p.2} ∩ {p : ℝ × ℝ | 0 < Real.sin θ * p.1 - Real.cos θ * p.2}) := by
    refine IsOpen.inter (IsOpen.inter ?_ ?_) ?_
    · exact isOpen_lt (by fun_prop) continuous_const
    · exact isOpen_lt continuous_const (by fun_prop)
    · exact isOpen_lt continuous_const (by fun_prop)
  rw [akn, tx.measure_preimage hopen.measurableSet.nullMeasurableSet]
  exact wr h0 hπ
end Erdos634.E2Join
end
section
namespace Erdos634.Geometry
open MeasureTheory Set Metric InnerProductGeometry
open scoped RealInnerProductSpace Pointwise
theorem pd (x y : ah) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
    Fin.sum_univ_two]
  ring
theorem jc (x : ah) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, pd]
  ring
theorem dz (u v : ah) : aj u v = - aj v u := by
  simp only [aj]; ring
theorem aeh (y : ah) : y ∈ Metric.ball (0 : ah) 1 ↔ y 0 ^ 2 + y 1 ^ 2 < 1 := by
  rw [Metric.mem_ball, dist_zero_right, ← jc]
  constructor
  · intro h
    nlinarith [norm_nonneg y]
  · intro h
    nlinarith [norm_nonneg y]
noncomputable def mq (u : ah) : ah :=
  EuclideanSpace.single 0 (-(u 1)) + EuclideanSpace.single 1 (u 0)
@[simp] theorem rot90_apply0 (u : ah) : mq u 0 = -(u 1) := by
  simp [mq]
@[simp] theorem rot90_apply1 (u : ah) : mq u 1 = u 0 := by
  simp [mq]
noncomputable def nx (u n : ah) : ah →ₗ[ℝ] ah where
  toFun q := q 0 • u + q 1 • n
  map_add' a b := by
    show ((a + b) 0) • u + ((a + b) 1) • n = (a 0 • u + a 1 • n) + (b 0 • u + b 1 • n)
    simp only [PiLp.add_apply]
    module
  map_smul' c a := by
    show ((c • a) 0) • u + ((c • a) 1) • n = c • (a 0 • u + a 1 • n)
    simp only [PiLp.smul_apply, smul_eq_mul]
    module
theorem zl (u n q : ah) (i : Fin 2) :
    nx u n q i = q 0 * u i + q 1 * n i := by
  show (q 0 • u + q 1 • n) i = _
  simp [PiLp.add_apply, PiLp.smul_apply]
theorem alp (u n : ah) : LinearMap.det (nx u n) = u 0 * n 1 - n 0 * u 1 := by
  classical
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (nx u n),
    Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply, zl, PiLp.single_apply]
  norm_num
theorem xq (u v : ah) :
    ⟪u, v⟫ ^ 2 + aj u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [pd, jc, jc]
  simp only [aj]
  ring
theorem abh (u v : ah) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    Real.cos (angle u v) = ⟪u, v⟫ := by
  rw [cos_angle, hu, hv]
  norm_num
theorem qe (u v : ah) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hpos : 0 < aj u v) : Real.sin (angle u v) = aj u v := by
  have h := sin_angle_mul_norm_mul_norm u v
  rw [hu, hv] at h
  have hlag : ⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ * ⟪u, v⟫ = aj u v ^ 2 := by
    have hl := xq u v
    rw [hu, hv] at hl
    have huu : ⟪u, u⟫ = (1:ℝ) := by
      rw [real_inner_self_eq_norm_sq, hu]; norm_num
    have hvv : ⟪v, v⟫ = (1:ℝ) := by
      rw [real_inner_self_eq_norm_sq, hv]; norm_num
    rw [huu, hvv]
    linear_combination - hl
  rw [hlag] at h
  rw [Real.sqrt_sq hpos.le] at h
  simpa using h
theorem agt (u v : ah) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hpos : 0 < aj u v) : 0 < angle u v ∧ angle u v < Real.pi := by
  have hsin : 0 < Real.sin (angle u v) := by
    rw [qe u v hu hv hpos]; exact hpos
  constructor
  · rcases (angle_nonneg u v).lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h, Real.sin_zero] at hsin
      exact lt_irrefl 0 hsin
  · rcases (angle_le_pi u v).lt_or_eq with h | h
    · exact h
    · exfalso
      rw [h, Real.sin_pi] at hsin
      exact lt_irrefl 0 hsin
theorem aao (θ : ℝ) (q : ah) :
    q ∈ Erdos634.E2Join.akn θ ↔
      q 0 ^ 2 + q 1 ^ 2 < 1 ∧ 0 < q 1 ∧ 0 < Real.sin θ * q 0 - Real.cos θ * q 1 := by
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨by simpa [pow_two, Erdos634.E2Join.aia] using h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨by simpa [pow_two, Erdos634.E2Join.aia] using h1, h2⟩, h3⟩
theorem acu (u v : ah) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hpos : 0 < aj u v) :
    nx u (mq u) '' Erdos634.E2Join.akn (angle u v)
      = {y : ah | 0 < aj u y} ∩ {y : ah | 0 < aj y v}
          ∩ Metric.ball (0 : ah) 1 := by
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← jc, hu]; norm_num
  have hsin := qe u v hu hv hpos
  have hcos := abh u v hu hv
  have hF0 : ∀ q : ah, nx u (mq u) q 0 = q 0 * u 0 - q 1 * u 1 := by
    intro q; rw [zl, rot90_apply0]; ring
  have hF1 : ∀ q : ah, nx u (mq u) q 1 = q 0 * u 1 + q 1 * u 0 := by
    intro q; rw [zl, rot90_apply1]
  have hnorm : ∀ q : ah,
      (nx u (mq u) q) 0 ^ 2 + (nx u (mq u) q) 1 ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
    intro q
    rw [hF0, hF1]
    linear_combination (q 0 ^ 2 + q 1 ^ 2) * hu2
  have hcru : ∀ q : ah, aj u (nx u (mq u) q) = q 1 := by
    intro q
    simp only [aj]
    rw [hF0, hF1]
    linear_combination (q 1) * hu2
  have hcrv : ∀ q : ah, aj (nx u (mq u) q) v
      = Real.sin (angle u v) * q 0 - Real.cos (angle u v) * q 1 := by
    intro q
    rw [hsin, hcos, pd]
    simp only [aj]
    rw [hF0, hF1]
    ring
  ext y
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [aao] at hq
    obtain ⟨h1, h2, h3⟩ := hq
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show 0 < aj u (nx u (mq u) q)
      rw [hcru]; exact h2
    · show 0 < aj (nx u (mq u) q) v
      rw [hcrv]; exact h3
    · rw [aeh, hnorm]; exact h1
  · rintro ⟨⟨hy1, hy2⟩, hy3⟩
    set q : ah := EuclideanSpace.single (0 : Fin 2) (u 0 * y 0 + u 1 * y 1)
      + EuclideanSpace.single (1 : Fin 2) (aj u y) with hqdef
    have hq0 : q 0 = u 0 * y 0 + u 1 * y 1 := by
      rw [hqdef]; simp
    have hq1 : q 1 = aj u y := by
      rw [hqdef]; simp
    have hcuy : aj u y = u 0 * y 1 - u 1 * y 0 := rfl
    have hy2' : 0 < y 0 * v 1 - y 1 * v 0 := hy2
    have hy1' : 0 < aj u y := hy1
    refine ⟨q, ?_, ?_⟩
    · rw [aao]
      rw [aeh] at hy3
      refine ⟨?_, ?_, ?_⟩
      · rw [hq0, hq1, hcuy]
        have hid : (u 0 * y 0 + u 1 * y 1) ^ 2 + (u 0 * y 1 - u 1 * y 0) ^ 2
            = y 0 ^ 2 + y 1 ^ 2 := by
          linear_combination (y 0 ^ 2 + y 1 ^ 2) * hu2
        rw [hid]
        exact hy3
      · rw [hq1]; exact hy1'
      · rw [hq0, hq1, hsin, hcos, pd, hcuy]
        have hid : aj u v * (u 0 * y 0 + u 1 * y 1)
            - (u 0 * v 0 + u 1 * v 1) * (u 0 * y 1 - u 1 * y 0)
            = y 0 * v 1 - y 1 * v 0 := by
          simp only [aj]
          linear_combination (y 0 * v 1 - y 1 * v 0) * hu2
        rw [hid]
        exact hy2'
    · ext i
      fin_cases i
      · show nx u (mq u) q 0 = y 0
        rw [hF0, hq0, hq1, hcuy]
        linear_combination (y 0) * hu2
      · show nx u (mq u) q 1 = y 1
        rw [hF1, hq0, hq1, hcuy]
        linear_combination (y 1) * hu2
def az (u v : ah) : Set ah :=
  {y | 0 ≤ aj u y * aj u v ∧ 0 ≤ aj y v * aj u v}
theorem aes (u v : ah) : az v u = az u v := by
  ext y
  simp only [az, Set.mem_setOf_eq]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · calc (0:ℝ) ≤ aj y u * aj v u := h2
        _ = aj u y * aj u v := by rw [dz y u, dz v u]; ring
    · calc (0:ℝ) ≤ aj v y * aj v u := h1
        _ = aj y v * aj u v := by rw [dz v y, dz v u]; ring
  · rintro ⟨h1, h2⟩
    constructor
    · calc (0:ℝ) ≤ aj y v * aj u v := h2
        _ = aj v y * aj v u := by rw [dz v y, dz v u]; ring
    · calc (0:ℝ) ≤ aj u y * aj u v := h1
        _ = aj y u * aj v u := by rw [dz y u, dz v u]; ring
theorem jd {a c : ℝ} (h : 0 ≤ c * a) (hc : 0 < c) : 0 ≤ a := by
  nlinarith
theorem aet (u v : ah) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    az (s • u) (t • v) = az u v := by
  have e1 : ∀ y : ah, aj (s • u) y * aj (s • u) (t • v)
      = (s * s * t) * (aj u y * aj u v) := by
    intro y
    rw [dh, dh, bq]
    ring
  have e2 : ∀ y : ah, aj y (t • v) * aj (s • u) (t • v)
      = (s * t * t) * (aj y v * aj u v) := by
    intro y
    rw [bq, dh, bq]
    ring
  have h1 : (0:ℝ) < s * s * t := by positivity
  have h2 : (0:ℝ) < s * t * t := by positivity
  ext y
  simp only [az, Set.mem_setOf_eq, e1, e2]
  constructor
  · rintro ⟨ha, hb⟩
    exact ⟨jd ha h1, jd hb h2⟩
  · rintro ⟨ha, hb⟩
    exact ⟨mul_nonneg h1.le ha, mul_nonneg h2.le hb⟩
theorem qw (u v : ah) (hne : aj u v ≠ 0) :
    volume {y : ah | aj u y = 0} = 0 := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    apply hne
    show (0:ah) 0 * v 1 - (0:ah) 1 * v 0 = 0
    simp
  have hsub : {y : ah | aj u y = 0} ⊆ (Submodule.span ℝ {u} : Submodule ℝ ah) := by
    intro y hy
    obtain ⟨τ, hτ⟩ := fj hu0 hy
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    exact ⟨τ, hτ.symm⟩
  have htop : (Submodule.span ℝ ({u} : Set ah)) ≠ ⊤ := by
    intro htop
    have hv : v ∈ Submodule.span ℝ ({u} : Set ah) := by
      rw [htop]; trivial
    obtain ⟨τ, hτ⟩ := Submodule.mem_span_singleton.mp hv
    apply hne
    rw [← hτ, bq, cross_self, mul_zero]
  have hnull := MeasureTheory.Measure.addHaar_submodule (volume : Measure ah) _ htop
  have hle : volume {y : ah | aj u y = 0}
      ≤ volume ((Submodule.span ℝ ({u} : Set ah) : Submodule ℝ ah) : Set ah) :=
    measure_mono hsub
  rw [hnull] at hle
  exact nonpos_iff_eq_zero.mp hle
theorem jb (u v : ah) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hpos : 0 < aj u v) :
    volume (az u v ∩ Metric.ball (0 : ah) 1)
      = ENNReal.ofReal (angle u v / 2) := by
  set θ := angle u v with hθ
  obtain ⟨hθ0, hθπ⟩ := agt u v hu hv hpos
  have hopen : volume ({y : ah | 0 < aj u y} ∩ {y : ah | 0 < aj y v}
      ∩ Metric.ball (0 : ah) 1) = ENNReal.ofReal (θ / 2) := by
    rw [← acu u v hu hv hpos,
      Measure.addHaar_image_linearMap volume (nx u (mq u))]
    have hdet : LinearMap.det (nx u (mq u)) = 1 := by
      rw [alp, rot90_apply0, rot90_apply1]
      have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← jc, hu]; norm_num
      linear_combination hu2
    rw [hdet]
    simp only [abs_one, ENNReal.ofReal_one, one_mul]
    exact Erdos634.E2Join.ahz hθ0 hθπ
  have hCpos : az u v = {y : ah | 0 ≤ aj u y ∧ 0 ≤ aj y v} := by
    ext y
    simp only [az, Set.mem_setOf_eq]
    constructor
    · rintro ⟨h1, h2⟩
      constructor
      · nlinarith [h1, hpos]
      · nlinarith [h2, hpos]
    · rintro ⟨h1, h2⟩
      exact ⟨mul_nonneg h1 hpos.le, mul_nonneg h2 hpos.le⟩
  have hsplit : az u v ∩ Metric.ball (0 : ah) 1
      ⊆ ({y : ah | 0 < aj u y} ∩ {y : ah | 0 < aj y v}
          ∩ Metric.ball (0 : ah) 1)
        ∪ ({y : ah | aj u y = 0} ∪ {y : ah | aj y v = 0}) := by
    rintro y ⟨hy, hyb⟩
    rw [hCpos] at hy
    obtain ⟨h1, h2⟩ := hy
    rcases h1.lt_or_eq with h1' | h1'
    · rcases h2.lt_or_eq with h2' | h2'
      · exact Or.inl ⟨⟨h1', h2'⟩, hyb⟩
      · exact Or.inr (Or.inr h2'.symm)
    · exact Or.inr (Or.inl h1'.symm)
  have hnull1 : volume {y : ah | aj u y = 0} = 0 :=
    qw u v hpos.ne'
  have hnull2 : volume {y : ah | aj y v = 0} = 0 := by
    have hvu : aj v u ≠ 0 := by
      rw [dz v u]
      simpa using hpos.ne'
    have h := qw v u hvu
    have hEq : {y : ah | aj y v = 0} = {y : ah | aj v y = 0} := by
      ext y
      simp only [Set.mem_setOf_eq]
      rw [dz y v]
      constructor <;> intro h' <;> linarith
    rw [hEq]
    exact h
  have hle1 : volume (az u v ∩ Metric.ball (0 : ah) 1)
      ≤ ENNReal.ofReal (θ / 2) := by
    calc volume (az u v ∩ Metric.ball (0 : ah) 1)
        ≤ volume (({y : ah | 0 < aj u y} ∩ {y : ah | 0 < aj y v}
            ∩ Metric.ball (0 : ah) 1)
          ∪ ({y : ah | aj u y = 0} ∪ {y : ah | aj y v = 0})) :=
          measure_mono hsplit
      _ ≤ volume ({y : ah | 0 < aj u y} ∩ {y : ah | 0 < aj y v}
            ∩ Metric.ball (0 : ah) 1)
          + volume ({y : ah | aj u y = 0} ∪ {y : ah | aj y v = 0}) :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal (θ / 2) + (volume {y : ah | aj u y = 0}
          + volume {y : ah | aj y v = 0}) := by
          rw [hopen]
          have hun : volume ({y : ah | aj u y = 0} ∪ {y : ah | aj y v = 0})
              ≤ volume {y : ah | aj u y = 0} + volume {y : ah | aj y v = 0} :=
            measure_union_le _ _
          exact add_le_add le_rfl hun
      _ = ENNReal.ofReal (θ / 2) := by rw [hnull1, hnull2, add_zero, add_zero]
  have hle2 : ENNReal.ofReal (θ / 2)
      ≤ volume (az u v ∩ Metric.ball (0 : ah) 1) := by
    rw [← hopen]
    refine measure_mono ?_
    rintro y ⟨⟨h1, h2⟩, hyb⟩
    refine ⟨?_, hyb⟩
    rw [hCpos]
    exact ⟨h1.le, h2.le⟩
  exact le_antisymm hle1 hle2
theorem wg (u v : ah) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hne : aj u v ≠ 0) :
    volume (az u v ∩ Metric.ball (0 : ah) 1)
      = ENNReal.ofReal (angle u v / 2) := by
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hpos' : 0 < aj v u := by
      rw [dz v u]; linarith
    rw [← aes, angle_comm]
    exact jb v u hv hu hpos'
  · exact jb u v hu hv hpos
theorem zh (u v : ah) {r : ℝ} (hr : 0 < r) :
    az u v ∩ Metric.ball (0 : ah) r
      = r • (az u v ∩ Metric.ball (0 : ah) 1) := by
  have hrinv : 0 < r⁻¹ := inv_pos.mpr hr
  ext y
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne']
  simp only [az, Set.mem_inter_iff, Set.mem_setOf_eq, Metric.mem_ball,
    dist_zero_right, bq, norm_smul, Real.norm_eq_abs, abs_of_pos hrinv]
  have hcl : ∀ z : ah, aj (r⁻¹ • y) z = r⁻¹ * aj y z := fun z =>
    dh r⁻¹ y z
  rw [hcl]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · calc (0:ℝ) ≤ r⁻¹ * (aj u y * aj u v) := by positivity
        _ = r⁻¹ * aj u y * aj u v := by ring
    · calc (0:ℝ) ≤ r⁻¹ * (aj y v * aj u v) := by positivity
        _ = r⁻¹ * aj y v * aj u v := by ring
    · calc r⁻¹ * ‖y‖ < r⁻¹ * r := mul_lt_mul_of_pos_left h3 hrinv
        _ = 1 := inv_mul_cancel₀ hr.ne'
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have h1' : 0 ≤ r * (r⁻¹ * aj u y * aj u v) := by positivity
      calc (0:ℝ) ≤ r * (r⁻¹ * aj u y * aj u v) := h1'
        _ = aj u y * aj u v := by
            field_simp
    · have h2' : 0 ≤ r * (r⁻¹ * aj y v * aj u v) := by positivity
      calc (0:ℝ) ≤ r * (r⁻¹ * aj y v * aj u v) := h2'
        _ = aj y v * aj u v := by
            field_simp
    · have := mul_lt_mul_of_pos_left h3 hr
      rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul, mul_one] at this
      exact this
theorem wj (u v : ah) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hne : aj u v ≠ 0) {r : ℝ} (hr : 0 < r) :
    volume (az u v ∩ Metric.ball (0 : ah) r)
      = ENNReal.ofReal (angle u v / 2 * r ^ 2) := by
  rw [zh u v hr, Measure.addHaar_smul,
    wg u v hu hv hne]
  have hfr : Module.finrank ℝ ah = 2 := finrank_euclideanSpace_fin
  rw [hfr]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ r ^ 2)]
  ring
noncomputable def Tri.lq (T : Tri) (j : Fin 3) : ah := T.pts (j + 1) - T.pts j
theorem Tri.aez (T : Tri) (j : Fin 3) : T.lq j ≠ 0 := by
  rw [Tri.lq, sub_ne_zero]
  intro h
  have h1 : j + 1 = j := T.indep.injective h
  have h2 : ∀ m : Fin 3, m + 1 ≠ m := by decide
  exact h2 j h1
noncomputable def Tri.fh (T : Tri) (j : Fin 3) : ah := T.pts (j + 2) - T.pts j
theorem Tri.adu (T : Tri) (j : Fin 3) : T.fh j ≠ 0 := by
  rw [Tri.fh, sub_ne_zero]
  intro h
  have h1 : j + 2 = j := T.indep.injective h
  have h2 : ∀ m : Fin 3, m + 2 ≠ m := by decide
  exact h2 j h1
theorem Tri.lr (T : Tri) (j : Fin 3) :
    aj (T.lq j) (T.fh j) = T.det := T.abi j
theorem Tri.tk (T : Tri) (j : Fin 3) :
    ∃ r > 0, T.carrier ∩ Metric.ball (T.pts j) r
      = {y : ah | y - T.pts j ∈ az (T.lq j) (T.fh j)}
        ∩ Metric.ball (T.pts j) r := by
  have hcont : Continuous (T.basis.coord j) := AffineMap.continuous_of_finiteDimensional _
  have hj1 : T.basis.coord j (T.pts j) = 1 := T.basis.coord_apply_eq j
  have hopen : IsOpen {y : ah | 0 < T.basis.coord j y} :=
    isOpen_lt continuous_const hcont
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen (T.pts j) (by
    rw [Set.mem_setOf_eq, hj1]; norm_num)
  refine ⟨r, hr, ?_⟩
  have hfin : ∀ m : Fin 3, (m + 2) + 2 = m + 1 ∧ (m + 2) + 1 = m := by decide
  have hc2 : ∀ y : ah, T.basis.coord (j + 2) y * T.det
      = aj (T.lq j) (y - T.pts j) := fun y => T.gy j y
  have hc1 : ∀ y : ah, T.basis.coord (j + 1) y * T.det
      = aj (y - T.pts j) (T.fh j) := by
    intro y
    have h := T.gy (j + 2) y
    rw [(hfin j).1, (hfin j).2] at h
    rw [h]
    have hsplit : y - T.pts (j + 2) = (y - T.pts j) - T.fh j := by
      rw [Tri.fh]; abel
    have h1 : T.pts j - T.pts (j + 2) = -(T.fh j) := by
      rw [Tri.fh]; abel
    rw [hsplit, mz, h1, cross_neg_left, cross_neg_left, cross_self,
      neg_zero, sub_zero]
    rw [dz (T.fh j) ((y - T.pts j))]
    ring
  have hsq : (0:ℝ) < T.det ^ 2 := by
    have := T.det_ne_zero
    positivity
  ext y
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, T.carrier_eq_nonneg_coord, az]
  constructor
  · rintro ⟨hy, hyb⟩
    refine ⟨⟨?_, ?_⟩, hyb⟩
    · rw [T.lr j]
      have h := hc2 y
      have hcd : aj (T.lq j) (y - T.pts j) * T.det
          = T.basis.coord (j + 2) y * T.det ^ 2 := by rw [← h]; ring
      rw [hcd]
      exact mul_nonneg (hy (j + 2)) hsq.le
    · rw [T.lr j]
      have h := hc1 y
      have hcd : aj (y - T.pts j) (T.fh j) * T.det
          = T.basis.coord (j + 1) y * T.det ^ 2 := by rw [← h]; ring
      rw [hcd]
      exact mul_nonneg (hy (j + 1)) hsq.le
  · rintro ⟨⟨h1, h2⟩, hyb⟩
    rw [T.lr j] at h1 h2
    refine ⟨fun i => ?_, hyb⟩
    have hexh : ∀ m i : Fin 3, i = m ∨ i = m + 1 ∨ i = m + 2 := by decide
    rcases hexh j i with rfl | rfl | rfl
    · exact (hball hyb).le
    · have h := hc1 y
      have hcd : aj (y - T.pts j) (T.fh j) * T.det
          = T.basis.coord (j + 1) y * T.det ^ 2 := by rw [← h]; ring
      rw [hcd] at h2
      nlinarith [h2, hsq]
    · have h := hc2 y
      have hcd : aj (T.lq j) (y - T.pts j) * T.det
          = T.basis.coord (j + 2) y * T.det ^ 2 := by rw [← h]; ring
      rw [hcd] at h1
      nlinarith [h1, hsq]
theorem Tri.zt (T : Tri) (j : Fin 3) :
    ak (T.pts (j + 1)) (T.pts j) (T.pts (j + 2))
      = angle (T.lq j) (T.fh j) := by
  rw [ak, EuclideanGeometry.angle, Tri.lq, Tri.fh]
  simp [vsub_eq_sub]
theorem Tri.sz (T : Tri) (j : Fin 3) :
    ∃ r > 0, ∀ r', 0 < r' → r' ≤ r →
      volume (T.carrier ∩ Metric.ball (T.pts j) r')
        = ENNReal.ofReal
            (ak (T.pts (j + 1)) (T.pts j) (T.pts (j + 2)) / 2 * r' ^ 2) := by
  obtain ⟨r, hr, hEq⟩ := T.tk j
  refine ⟨r, hr, fun r' hr' hle => ?_⟩
  rw [wx hEq hle]
  set u := T.lq j with hudef
  set v := T.fh j with hvdef
  have hu0 : u ≠ 0 := T.aez j
  have hv0 : v ≠ 0 := T.adu j
  have hun : (0:ℝ) < ‖u‖ := norm_pos_iff.mpr hu0
  have hvn : (0:ℝ) < ‖v‖ := norm_pos_iff.mpr hv0
  have hsupos : 0 < ‖u‖⁻¹ := inv_pos.mpr hun
  have hsvpos : 0 < ‖v‖⁻¹ := inv_pos.mpr hvn
  have hunorm : ‖‖u‖⁻¹ • u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hsupos, inv_mul_cancel₀ hun.ne']
  have hvnorm : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hsvpos, inv_mul_cancel₀ hvn.ne']
  have hcone : az u v = az (‖u‖⁻¹ • u) (‖v‖⁻¹ • v) :=
    (aet u v hsupos hsvpos).symm
  have hangle : angle (‖u‖⁻¹ • u) (‖v‖⁻¹ • v) = angle u v := by
    rw [angle_smul_left_of_pos _ _ hsupos, angle_smul_right_of_pos _ _ hsvpos]
  have hcross : aj (‖u‖⁻¹ • u) (‖v‖⁻¹ • v) ≠ 0 := by
    rw [dh, bq, T.lr j]
    have hd := T.det_ne_zero
    positivity
  have htrans : (fun z : ah => T.pts j + z) ⁻¹'
      ({y : ah | y - T.pts j ∈ az u v} ∩ Metric.ball (T.pts j) r')
      = az u v ∩ Metric.ball (0 : ah) r' := by
    ext z
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_setOf_eq, Metric.mem_ball]
    rw [add_sub_cancel_left, dist_eq_norm, add_sub_cancel_left, dist_zero_right]
  calc volume ({y : ah | y - T.pts j ∈ az u v} ∩ Metric.ball (T.pts j) r')
      = volume ((fun z : ah => T.pts j + z) ⁻¹'
          ({y : ah | y - T.pts j ∈ az u v} ∩ Metric.ball (T.pts j) r')) := by
        rw [measure_preimage_add]
    _ = volume (az u v ∩ Metric.ball (0 : ah) r') := by rw [htrans]
    _ = volume (az (‖u‖⁻¹ • u) (‖v‖⁻¹ • v) ∩ Metric.ball (0 : ah) r') := by
        rw [← hcone]
    _ = ENNReal.ofReal (angle (‖u‖⁻¹ • u) (‖v‖⁻¹ • v) / 2 * r' ^ 2) :=
        wj _ _ hunorm hvnorm hcross hr'
    _ = ENNReal.ofReal
          (ak (T.pts (j + 1)) (T.pts j) (T.pts (j + 2)) / 2 * r' ^ 2) := by
        rw [hangle, hudef, hvdef, ← T.zt j]
theorem qx (x : ah) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball x r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [EuclideanSpace.volume_ball]
  have hcard : Fintype.card (Fin 2) = 2 := by simp
  rw [hcard]
  have hg : Real.Gamma (1 + 1) = 1 := by
    have h := Real.Gamma_add_one (s := 1) one_ne_zero
    rw [Real.Gamma_one] at h
    simpa using h
  rw [← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  push_cast
  rw [show (2 : ℝ) / 2 + 1 = 1 + 1 by norm_num, hg, Real.sq_sqrt Real.pi_pos.le]
  ring
end Erdos634.Geometry
end
section
namespace Erdos634.Geometry
open MeasureTheory Set Metric
open scoped ENNReal
open Classical in
noncomputable def Tri.localAngle (T : Tri) (p : ah) : ℝ :=
  if h : ∃ j, p = T.pts j then
    ak (T.pts (h.choose + 1)) (T.pts h.choose) (T.pts (h.choose + 2))
  else if ∀ j, 0 < T.basis.coord j p then 2 * Real.pi
  else if ∃ k, T.basis.coord k p = 0 ∧ ∀ j, j ≠ k → 0 < T.basis.coord j p then Real.pi
  else 0
theorem Tri.localAngle_nonneg (T : Tri) (p : ah) : 0 ≤ T.localAngle p := by
  classical
  rw [Tri.localAngle]
  split
  · exact EuclideanGeometry.angle_nonneg _ _ _
  · split
    · positivity
    · split
      · exact Real.pi_pos.le
      · exact le_refl 0
theorem Tri.volume_inter_ball_localAngle (T : Tri) (p : ah) :
    ∃ r > 0, ∀ r', 0 < r' → r' ≤ r →
      volume (T.carrier ∩ Metric.ball p r')
        = ENNReal.ofReal (T.localAngle p / 2 * r' ^ 2) := by
  classical
  by_cases hv : ∃ j, p = T.pts j
  ·
    obtain ⟨r, hr, h⟩ := T.sz hv.choose
    refine ⟨r, hr, fun r' h1 h2 => ?_⟩
    rw [Tri.localAngle, dif_pos hv]
    have hspec := hv.choose_spec
    set j0 := hv.choose with hj0
    rw [hspec]
    exact h r' h1 h2
  · push_neg at hv
    rcases T.classify hv with hpos | ⟨k, hk0, hkpos⟩ | ⟨k, hkneg⟩
    ·
      obtain ⟨r, hr, h⟩ := T.volume_inter_ball_interior hpos
      refine ⟨r, hr, fun r' h1 h2 => ?_⟩
      rw [Tri.localAngle, dif_neg (not_exists.mpr hv), if_pos hpos,
        h r' h1 h2, qx p h1.le]
      congr 1
      ring
    ·
      have hne : ∀ j : Fin 3, j + 1 ≠ j ∧ j + 2 ≠ j := by decide
      obtain ⟨r, hr, h⟩ := T.volume_inter_ball_edge k hk0
        (hkpos _ (hne k).1) (hkpos _ (hne k).2)
      refine ⟨r, hr, fun r' h1 h2 => ?_⟩
      have hIn : ¬ ∀ j, 0 < T.basis.coord j p := fun hI => absurd hk0 (ne_of_gt (hI k))
      rw [Tri.localAngle, dif_neg (not_exists.mpr hv), if_neg hIn,
        if_pos ⟨k, hk0, hkpos⟩]
      have h2v := h r' h1 h2
      rw [qx p h1.le] at h2v
      have hhalf : (2 : ℝ≥0∞) * ENNReal.ofReal (Real.pi / 2 * r' ^ 2)
          = ENNReal.ofReal (Real.pi * r' ^ 2) := by
        rw [show ((2 : ℝ≥0∞)) = ENNReal.ofReal (2 : ℝ) by simp,
          ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
        congr 1
        ring
      rw [← hhalf] at h2v
      exact (ENNReal.mul_right_inj (by norm_num) (by norm_num)).mp h2v
    ·
      obtain ⟨r, hr, h⟩ := T.volume_inter_ball_exterior hkneg
      refine ⟨r, hr, fun r' h1 h2 => ?_⟩
      have hIn : ¬ ∀ j, 0 < T.basis.coord j p := fun hI =>
        absurd (hI k) (not_lt.mpr hkneg.le)
      have hOn : ¬ ∃ m, T.basis.coord m p = 0 ∧ ∀ j, j ≠ m → 0 < T.basis.coord j p := by
        rintro ⟨m, hm, hrest⟩
        by_cases hmk : k = m
        · rw [hmk] at hkneg; exact absurd hm (ne_of_lt hkneg)
        · exact absurd (hrest k hmk) (not_lt.mpr hkneg.le)
      rw [Tri.localAngle, dif_neg (not_exists.mpr hv), if_neg hIn, if_neg hOn,
        h r' h1 h2]
      simp
theorem Tri.localAngle_vertex (T : Tri) (k : Fin 3) :
    T.localAngle (T.pts k)
      = ak (T.pts (k + 1)) (T.pts k) (T.pts (k + 2)) := by
  classical
  have hv : ∃ j, T.pts k = T.pts j := ⟨k, rfl⟩
  rw [Tri.localAngle, dif_pos hv]
  have hk : hv.choose = k := T.indep.injective hv.choose_spec.symm
  rw [hk]
theorem Dissection.tn {N : ℕ} (D : Dissection N) (x : ah) (r : ℝ) :
    volume (D.target.carrier ∩ Metric.ball x r)
      = ∑ i, volume ((D.tile i).carrier ∩ Metric.ball x r) := by
  have h := measure_biUnion_finset₀ (μ := volume)
    (s := (Finset.univ : Finset (Fin N)))
    (f := fun i => (D.tile i).carrier ∩ Metric.ball x r)
    (fun i _ j _ hij => measure_mono_null
      (Set.inter_subset_inter Set.inter_subset_left Set.inter_subset_left) (D.wn hij))
    (fun i _ => ((D.tile i).nullMeasurableSet).inter
      Metric.isOpen_ball.measurableSet.nullMeasurableSet)
  have hU : (⋃ i ∈ (Finset.univ : Finset (Fin N)), ((D.tile i).carrier ∩ Metric.ball x r))
          = D.target.carrier ∩ Metric.ball x r := by
    simp only [Finset.mem_univ, Set.iUnion_true]
    rw [← Set.iUnion_inter, D.covers]
  rw [hU] at h
  exact h
theorem Dissection.sum_localAngle_eq {N : ℕ} (D : Dissection N) (p : ah) :
    ∑ i, (D.tile i).localAngle p = D.target.localAngle p := by
  classical
  obtain ⟨rT, hrT, hT⟩ := D.target.volume_inter_ball_localAngle p
  choose ri hri hcontrib using fun i => (D.tile i).volume_inter_ball_localAngle p
  obtain ⟨r0, hr0, hr0le⟩ := mr D.pos ri hri
  set r : ℝ := min rT r0 with hrdef
  have hrpos : 0 < r := lt_min hrT hr0
  have hsum := D.tn p r
  rw [hT r hrpos (min_le_left _ _)] at hsum
  have htiles : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      volume ((D.tile i).carrier ∩ Metric.ball p r)
        = ENNReal.ofReal ((D.tile i).localAngle p / 2 * r ^ 2) := fun i _ =>
    hcontrib i r hrpos ((min_le_right _ _).trans (hr0le i))
  rw [Finset.sum_congr rfl htiles,
    ← ENNReal.ofReal_sum_of_nonneg (fun i _ => by
      have := (D.tile i).localAngle_nonneg p
      positivity)] at hsum
  have hreal := (ENNReal.ofReal_eq_ofReal_iff
    (by have := D.target.localAngle_nonneg p; positivity)
    (Finset.sum_nonneg fun i _ => by
      have := (D.tile i).localAngle_nonneg p
      positivity)).mp hsum
  have hfact : ∑ i, (D.tile i).localAngle p / 2 * r ^ 2
      = (∑ i, (D.tile i).localAngle p) * (r ^ 2 / 2) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hfact] at hreal
  have hr2 : (0:ℝ) < r ^ 2 / 2 := by positivity
  have hkey : (∑ i, (D.tile i).localAngle p) * (r ^ 2 / 2)
      = D.target.localAngle p * (r ^ 2 / 2) := by
    rw [← hreal]; ring
  exact mul_right_cancel₀ hr2.ne' hkey
end Erdos634.Geometry
end
section
namespace Erdos634.Geometry
def Tri.Congruent (T U : Tri) : Prop :=
  ∃ (f : ah ≃ᵢ ah) (σ : Equiv.Perm (Fin 3)), ∀ k, f (T.pts k) = U.pts (σ k)
theorem Tri.Congruent.symm {T U : Tri} (h : T.Congruent U) : U.Congruent T := by
  obtain ⟨f, σ, hf⟩ := h
  refine ⟨f.symm, σ.symm, fun k => ?_⟩
  have hk := hf (σ.symm k)
  rw [Equiv.apply_symm_apply] at hk
  rw [← hk, IsometryEquiv.symm_apply_apply]
theorem Tri.Congruent.dist_eq {T U : Tri} (h : T.Congruent U) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ i j, dist (T.pts i) (T.pts j) = dist (U.pts (σ i)) (U.pts (σ j)) := by
  obtain ⟨f, σ, hf⟩ := h
  exact ⟨σ, fun i j => by rw [← hf i, ← hf j, f.dist_eq]⟩
theorem Tri.afy (T : Tri) : 0 < T.det ∨ T.det < 0 :=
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
theorem kr (f : ah ≃ᵢ ah) :
    MeasurePreserving f volume volume := by
  have hdecomp : (f : ah → ah) = (fun y => y + f 0) ∘ (f.toRealLinearIsometryEquiv) := by
    funext x
    simp
  have hlin : MeasurePreserving (f.toRealLinearIsometryEquiv) volume volume :=
    LinearIsometryEquiv.measurePreserving _
  have htr : MeasurePreserving (fun y : ah => y + f 0) volume volume :=
    measurePreserving_add_right volume (f 0)
  rw [show (f : ah → ah) = (fun y => y + f 0) ∘ (f.toRealLinearIsometryEquiv) from hdecomp]
  exact htr.comp hlin
theorem qk (f : ah ≃ᵢ ah) (s : Set ah)
    (hs : NullMeasurableSet s volume) :
    volume (f '' s) = volume s := by
  have himg : f '' s = (f.symm) ⁻¹' s := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa using hx
    · intro hy; exact ⟨f.symm y, hy, by simp⟩
  rw [himg]
  exact (kr f.symm).measure_preimage hs
theorem ql {T U : Tri} {f : ah ≃ᵢ ah} {σ : Equiv.Perm (Fin 3)}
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
theorem vt {T U : Tri} (h : T.Congruent U) :
    volume T.carrier = volume U.carrier := by
  obtain ⟨f, σ, hf⟩ := h
  rw [← ql hf, qk f _ T.nullMeasurableSet]
theorem kd {N : ℕ} (D : CongruentDissection N) :
    volume D.target.carrier = (N : ℝ≥0∞) * volume D.model.carrier :=
  D.toDissection.volume_target_of_congruent (volume D.model.carrier)
    (fun i => vt (D.tiles_congruent i))
end Erdos634.CongruentArea
end
section
namespace Erdos634.AreaDet
open Erdos634.Geometry MeasureTheory
noncomputable def pb : Module.Basis (Fin 2) ℝ ah := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
noncomputable def gf (T : Tri) : ah →ₗ[ℝ] ah :=
  pb.constr ℝ (fun i : Fin 2 => T.pts i.succ - T.pts 0)
noncomputable def ug (T : Tri) : ℝ := LinearMap.det (gf T)
noncomputable def cf : Set ah :=
  convexHull ℝ (Set.range ![(0 : ah), pb 0, pb 1])
noncomputable def mw (T : Tri) : ah →ᵃ[ℝ] ah :=
  (AffineEquiv.constVAdd ℝ ah (T.pts 0)).toAffineMap.comp (gf T).toAffineMap
theorem kq (T : Tri) (x : ah) : mw T x = T.pts 0 + gf T x := by
  rfl
theorem ju (T : Tri) (i : Fin 2) : gf T (pb i) = T.pts i.succ - T.pts 0 := by
  simp [gf, Module.Basis.constr_basis]
theorem agj (T : Tri) :
    (mw T) '' (Set.range ![(0 : ah), pb 0, pb 1]) = Set.range T.pts := by
  have htri : ∀ y : Fin 3, y = 0 ∨ y = 1 ∨ y = 2 := by decide
  have hv : ∀ i : Fin 3, mw T (![(0 : ah), pb 0, pb 1] i) = T.pts i := by
    intro i
    rcases htri i with rfl | rfl | rfl
    · show mw T 0 = T.pts 0
      simp [kq]
    · show mw T (pb 0) = T.pts 1
      rw [kq, ju]
      show T.pts 0 + (T.pts 1 - T.pts 0) = T.pts 1
      abel
    · show mw T (pb 1) = T.pts 2
      rw [kq, ju]
      show T.pts 0 + (T.pts 2 - T.pts 0) = T.pts 2
      abel
  rw [← Set.range_comp]
  exact congrArg Set.range (funext hv)
theorem oq (T : Tri) : (mw T) '' cf = T.carrier := by
  rw [cf, AffineMap.image_convexHull, agj, Erdos634.Geometry.Tri.carrier]
theorem cq (T : Tri) :
    volume T.carrier = ENNReal.ofReal |ug T| * volume cf := by
  rw [← oq T]
  have hcomp : (mw T) '' cf
      = (fun h => T.pts 0 + h) '' (gf T '' cf) := by
    rw [← Set.image_comp]
    exact congrArg (· '' cf) (funext fun x => kq T x)
  have hpre : (fun h : ah => T.pts 0 + h) '' (gf T '' cf)
      = (fun h : ah => (-T.pts 0) + h) ⁻¹' (gf T '' cf) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa using hx
    · intro hy; exact ⟨(-T.pts 0) + y, hy, by abel⟩
  rw [hcomp, hpre, measure_preimage_add, Measure.addHaar_image_linearMap]
  rfl
theorem adb (v : ah) (i : Fin 2) : pb.repr v i = v i := by
  simp [pb]
theorem adx (T : Tri) :
    ug T = (T.pts 1 - T.pts 0) 0 * (T.pts 2 - T.pts 0) 1
             - (T.pts 2 - T.pts 0) 0 * (T.pts 1 - T.pts 0) 1 := by
  rw [ug, ← LinearMap.det_toMatrix pb, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, ju, adb]
theorem agy (i j : Fin 2) : (pb i : ah) j = if j = i then 1 else 0 := by
  rw [← adb, Module.Basis.repr_self]
  simp [Finsupp.single_apply, eq_comm]
theorem abo (x : ah) :
    x ∈ cf ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 := by
  constructor
  · intro hx
    have hlin0 : IsLinearMap ℝ (fun y : ah => y 0) := ⟨fun a b => rfl, fun c a => rfl⟩
    have hlin1 : IsLinearMap ℝ (fun y : ah => y 1) := ⟨fun a b => rfl, fun c a => rfl⟩
    have hlinsum : IsLinearMap ℝ (fun y : ah => y 0 + y 1) :=
      ⟨fun a b => by show a 0 + b 0 + (a 1 + b 1) = a 0 + a 1 + (b 0 + b 1); ring,
       fun c a => by show c * a 0 + c * a 1 = c * (a 0 + a 1); ring⟩
    have hconv : Convex ℝ {y : ah | 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 0 + y 1 ≤ 1} := by
      have h0 : Convex ℝ {y : ah | 0 ≤ y 0} := convex_halfSpace_ge hlin0 0
      have h1 : Convex ℝ {y : ah | 0 ≤ y 1} := convex_halfSpace_ge hlin1 0
      have h2 : Convex ℝ {y : ah | y 0 + y 1 ≤ 1} := convex_halfSpace_le hlinsum 1
      have := (h0.inter h1).inter h2
      convert this using 1
      ext y; simp [and_assoc]
    have hmem : (0:ah) ∈ {y : ah | 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 0 + y 1 ≤ 1} ∧
        (pb 0 : ah) ∈ {y : ah | 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 0 + y 1 ≤ 1} ∧
        (pb 1 : ah) ∈ {y : ah | 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 0 + y 1 ≤ 1} := by
      refine ⟨?_, ?_, ?_⟩ <;> simp [agy]
    have hsub : cf ⊆ {y : ah | 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 0 + y 1 ≤ 1} := by
      apply convexHull_min _ hconv
      rintro y ⟨i, rfl⟩
      fin_cases i
      · exact hmem.1
      · exact hmem.2.1
      · exact hmem.2.2
    exact hsub hx
  · rintro ⟨h0, h1, h2⟩
    refine mem_convexHull_of_exists_fintype (ι := Fin 3)
      ![1 - x 0 - x 1, x 0, x 1] ![(0:ah), pb 0, pb 1]
      ?_ ?_ ?_ ?_
    · intro i; fin_cases i <;> simp_all <;> linarith
    · rw [Fin.sum_univ_three]
      show 1 - x 0 - x 1 + x 0 + x 1 = 1
      ring
    · intro i; fin_cases i <;> simp
    · rw [Fin.sum_univ_three]
      show (1 - x 0 - x 1) • (0:ah) + x 0 • pb 0 + x 1 • pb 1 = x
      have hxrepr : x = x 0 • pb 0 + x 1 • pb 1 := by
        conv_lhs => rw [← pb.sum_repr x]
        rw [Fin.sum_univ_two]
        simp [adb]
      conv_rhs => rw [hxrepr]
      module
theorem jl : IsCompact cf :=
  (Set.finite_range _).isCompact_convexHull ℝ
end Erdos634.AreaDet
end
section
namespace Erdos634.CertCoord
open Erdos634.Geometry
noncomputable def uf (x y : ℝ) : ah := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]
@[simp] theorem mkPt_zero (x y : ℝ) : uf x y 0 = x := by simp [uf, EuclideanSpace.equiv]
@[simp] theorem mkPt_one (x y : ℝ) : uf x y 1 = y := by simp [uf, EuclideanSpace.equiv]
def akc (x₀ y₀ x₁ y₁ x₂ y₂ : ℝ) : ℝ := (x₁ - x₀) * (y₂ - y₀) - (x₂ - x₀) * (y₁ - y₀)
theorem aab {x₀ y₀ x₁ y₁ x₂ y₂ : ℝ} (hdet : akc x₀ y₀ x₁ y₁ x₂ y₂ ≠ 0) :
    ¬ Collinear ℝ ({uf x₀ y₀, uf x₁ y₁, uf x₂ y₂} : Set ah) := by
  intro hc
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hc
  obtain ⟨q, v, hv⟩ := hc
  obtain ⟨r₀, h₀⟩ := hv (uf x₀ y₀) (by simp)
  obtain ⟨r₁, h₁⟩ := hv (uf x₁ y₁) (by simp)
  obtain ⟨r₂, h₂⟩ := hv (uf x₂ y₂) (by simp)
  have hx : ∀ (a b : ℝ) (r : ℝ), uf a b = r • v +ᵥ q → a = r * v 0 + q 0 := by
    intro a b r h
    have := congrArg (fun pt : ah => pt 0) h
    simpa [uf, EuclideanSpace.equiv] using this
  have hy : ∀ (a b : ℝ) (r : ℝ), uf a b = r • v +ᵥ q → b = r * v 1 + q 1 := by
    intro a b r h
    have := congrArg (fun pt : ah => pt 1) h
    simpa [uf, EuclideanSpace.equiv] using this
  have e₀ := hx _ _ _ h₀; have f₀ := hy _ _ _ h₀
  have e₁ := hx _ _ _ h₁; have f₁ := hy _ _ _ h₁
  have e₂ := hx _ _ _ h₂; have f₂ := hy _ _ _ h₂
  apply hdet
  rw [akc, e₀, e₁, e₂, f₀, f₁, f₂]
  ring
noncomputable def aon (x₀ y₀ x₁ y₁ x₂ y₂ : ℝ) (hdet : akc x₀ y₀ x₁ y₁ x₂ y₂ ≠ 0) : Tri where
  pts := ![uf x₀ y₀, uf x₁ y₁, uf x₂ y₂]
  indep := (affineIndependent_iff_not_collinear_of_ne
    (show (0 : Fin 3) ≠ 1 by decide) (show (0 : Fin 3) ≠ 2 by decide)
    (show (1 : Fin 3) ≠ 2 by decide)).mpr (aab hdet)
@[simp] theorem mkTri_pts (x₀ y₀ x₁ y₁ x₂ y₂ : ℝ) (hdet : akc x₀ y₀ x₁ y₁ x₂ y₂ ≠ 0) :
    (aon x₀ y₀ x₁ y₁ x₂ y₂ hdet).pts = ![uf x₀ y₀, uf x₁ y₁, uf x₂ y₂] := rfl
end Erdos634.CertCoord
end
section
namespace Erdos634.Geometry
open MeasureTheory Set
theorem Tri.carrier_subset_halfplane (T : Tri) (f : ah →ₗ[ℝ] ℝ) (c : ℝ)
    (h : ∀ i, f (T.pts i) ≤ c) : ∀ y ∈ T.carrier, f y ≤ c := by
  intro y hy
  rw [Tri.carrier] at hy
  have hsub : convexHull ℝ (Set.range T.pts) ⊆ {z | f z ≤ c} := by
    refine convexHull_min ?_ ?_
    · rintro z ⟨i, rfl⟩
      exact h i
    · intro p hp q hq a b ha hb hab
      simp only [Set.mem_setOf_eq] at hp hq ⊢
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have habc : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
      have h1 : a * f p ≤ a * c := mul_le_mul_of_nonneg_left hp ha
      have h2 : b * f q ≤ b * c := mul_le_mul_of_nonneg_left hq hb
      linarith
  exact hsub hy
theorem Dissection.qh {N : ℕ} (D : Dissection N)
    {j : Fin N} {x : ah} (hx : x ∈ (D.tile j).carrier) :
    ∀ i, i ≠ j → x ∉ interior (D.tile i).carrier := by
  intro i hij hi
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hi
  obtain ⟨y₀, hy₀⟩ := (D.tile j).interior_nonempty
  by_cases hyx : y₀ ∈ Metric.ball x r
  · exact Set.disjoint_left.mp (D.interiors_disjoint hij) (hball hyx) hy₀
  · have hd : r ≤ ‖y₀ - x‖ := by
      rw [Metric.mem_ball, dist_eq_norm] at hyx
      push_neg at hyx
      exact hyx
    have hdpos : 0 < ‖y₀ - x‖ := lt_of_lt_of_le hr hd
    set t := r / (2 * ‖y₀ - x‖) with htdef
    have htpos : 0 < t := by positivity
    have htlt : t < 1 := by
      rw [htdef]
      rw [div_lt_one (by positivity)]
      linarith
    set z := x + t • (y₀ - x) with hzdef
    have hz₁ : z ∈ openSegment ℝ x y₀ := by
      rw [openSegment_eq_image' ℝ x y₀]
      exact ⟨t, ⟨htpos, htlt⟩, rfl⟩
    have hz₂ : z ∈ interior (D.tile j).carrier := by
      have hseg : openSegment ℝ y₀ x ⊆ interior (D.tile j).carrier :=
        (D.tile j).convex.openSegment_interior_closure_subset_interior hy₀
          (subset_closure hx)
      rw [openSegment_symm ℝ x y₀] at hz₁
      exact hseg hz₁
    have hz₃ : z ∈ interior (D.tile i).carrier := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      have h1 : z - x = t • (y₀ - x) := by rw [hzdef]; abel
      rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos htpos]
      have h2 : t * ‖y₀ - x‖ = r / 2 := by
        rw [htdef]; field_simp
      rw [h2]; linarith
    exact Set.disjoint_left.mp (D.interiors_disjoint hij) hz₃ hz₂
theorem Dissection.vk {N : ℕ} (D : Dissection N)
    {j : Fin N} {k : Fin 3} {x : ah} (hx : x ∈ (D.tile j).edge k) :
    ∀ i, x ∉ interior (D.tile i).carrier := by
  intro i hi
  by_cases hij : i = j
  · subst hij
    have hz := (D.tile i).coord_eq_zero_of_mem_edge k hx
    exact absurd hz (ne_of_gt ((D.tile i).interior_coord_pos hi (k + 2)))
  · exact D.qh ((D.tile j).edge_subset_carrier k hx) i hij hi
theorem xo {u₁ u₂ x : ah} (hx : x ∈ openSegment ℝ u₁ u₂) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, |ε| < ε₀ → x + ε • (u₂ - u₁) ∈ openSegment ℝ u₁ u₂ := by
  rw [openSegment_eq_image' ℝ u₁ u₂] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  refine ⟨min t (1 - t), lt_min ht.1 (by linarith [ht.2]), fun ε hε => ?_⟩
  rw [openSegment_eq_image' ℝ u₁ u₂]
  refine ⟨t + ε, ⟨?_, ?_⟩, ?_⟩
  · have h1 : |ε| < t := lt_of_lt_of_le hε (min_le_left _ _)
    have h2 := abs_lt.mp h1
    linarith [h2.1]
  · have h1 : |ε| < 1 - t := lt_of_lt_of_le hε (min_le_right _ _)
    have h2 := abs_lt.mp h1
    linarith [h2.2]
  · show u₁ + (t + ε) • (u₂ - u₁) = u₁ + t • (u₂ - u₁) + ε • (u₂ - u₁)
    rw [add_smul]
    abel
theorem Tri.edge_on_line (T : Tri) (f : ah →ₗ[ℝ] ℝ) (c : ℝ) (hf : f ≠ 0)
    {x : ah} {m : Fin 3}
    (hm : T.basis.coord m x = 0) (ho : ∀ j, j ≠ m → 0 < T.basis.coord j x)
    (hfx : f x = c) {w : ah} (hw0 : w ≠ 0) (hfw : f w = 0)
    (hcross : aj (T.leftDir (m + 1)) w = 0) :
    f (T.pts (m + 1)) = c ∧ f (T.pts (m + 2)) = c ∧ f (T.pts m) ≠ c := by
  obtain ⟨τ, hτ⟩ := fj (T.leftDir_ne_zero (m + 1)) hcross
  have hτne : τ ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hτ
    exact hw0 hτ
  have hfdir : f (T.leftDir (m + 1)) = 0 := by
    have h1 : f w = τ * f (T.leftDir (m + 1)) := by rw [hτ, map_smul, smul_eq_mul]
    rw [hfw] at h1
    rcases mul_eq_zero.mp h1.symm with h | h
    · exact absurd h hτne
    · exact h
  have hidx : (m + 1) + 1 = m + 2 := by fin_cases m <;> rfl
  have hPQ : f (T.pts (m + 2)) = f (T.pts (m + 1)) := by
    rcases T.leftDir_eq_or (m + 1) with h | h
    · have h2 := hfdir
      rw [h, hidx, map_sub] at h2
      linarith
    · have h2 := hfdir
      rw [h, hidx, map_neg, map_sub] at h2
      linarith
  have hxe := T.mem_edge_of_coord_zero hm ho
  rw [Tri.edge, hidx] at hxe
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hxe
  have hfP : f (T.pts (m + 1)) = c := by
    have h1 : a * f (T.pts (m + 1)) + b * f (T.pts (m + 2)) = c := by
      rw [← hfx, ← hcomb, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [hPQ] at h1
    have h2 : (a + b) * f (T.pts (m + 1)) = c := by rw [add_mul]; linarith
    rw [hab, one_mul] at h2
    exact h2
  have hfQ : f (T.pts (m + 2)) = c := by rw [hPQ, hfP]
  refine ⟨hfP, hfQ, fun hfm => ?_⟩
  have hall : ∀ i, f (T.pts i) = c := by
    intro i
    have h3 : ∀ i m : Fin 3, i = m ∨ i = m + 1 ∨ i = m + 2 := by decide
    rcases h3 i m with rfl | rfl | rfl
    · exact hfm
    · exact hfP
    · exact hfQ
  exact mh T f c hf hall
open Classical in
noncomputable def Dissection.db {N : ℕ} (D : Dissection N)
    (f : ah →ₗ[ℝ] ℝ) (c : ℝ) : Finset (Fin N × Fin 3) :=
  Finset.univ.filter fun e =>
    f ((D.tile e.1).pts e.2) = c ∧ f ((D.tile e.1).pts (e.2 + 1)) = c
      ∧ ∀ i, f ((D.tile e.1).pts i) ≤ c
theorem Dissection.dl {N : ℕ} {D : Dissection N} {f : ah →ₗ[ℝ] ℝ} {c : ℝ}
    {e : Fin N × Fin 3} :
    e ∈ D.db f c ↔
      f ((D.tile e.1).pts e.2) = c ∧ f ((D.tile e.1).pts (e.2 + 1)) = c
        ∧ ∀ i, f ((D.tile e.1).pts i) ≤ c := by
  classical
  simp [Dissection.db]
theorem Dissection.kt {N : ℕ} (D : Dissection N)
    {f : ah →ₗ[ℝ] ℝ} {c : ℝ} {e : Fin N × Fin 3} (he : e ∈ D.db f c) :
    ∀ y ∈ (D.tile e.1).edge e.2, f y = c := by
  obtain ⟨h1, h2, -⟩ := Dissection.dl.mp he
  intro y hy
  rw [Tri.edge] at hy
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hy
  rw [← hcomb, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, h1, h2,
    ← add_mul, hab, one_mul]
theorem Dissection.ajx {N : ℕ} (D : Dissection N)
    (f : ah →ₗ[ℝ] ℝ) (c : ℝ) (hf : f ≠ 0) {u₁ u₂ : ah} (hu : u₁ ≠ u₂)
    (hS : segment ℝ u₁ u₂ ⊆ {y | f y = c})
    (hint : openSegment ℝ u₁ u₂ ⊆ interior D.target.carrier)
    (hwall : ∀ y ∈ openSegment ℝ u₁ u₂, ∀ i, y ∉ interior (D.tile i).carrier)
    {x : ah} (hx : x ∈ openSegment ℝ u₁ u₂) (hxv : x ∉ D.bw) :
    ∃ e ∈ D.db f c, x ∈ (D.tile e.1).edge e.2 := by
  classical
  have hnv := D.gg hxv
  have hxint : x ∈ interior D.target.carrier := hint hx
  have hxtar : x ∈ D.target.carrier := interior_subset hxint
  have hfx : f x = c := hS (openSegment_subset_segment ℝ u₁ u₂ hx)
  have hw0 : u₂ - u₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hu)
  have hfw : f (u₂ - u₁) = 0 := by
    have h1 : f u₁ = c := hS (left_mem_segment ℝ u₁ u₂)
    have h2 : f u₂ = c := hS (right_mem_segment ℝ u₁ u₂)
    rw [map_sub, h1, h2, sub_self]
  obtain ⟨j₀, hj₀⟩ : ∃ j, x ∈ (D.tile j).carrier := by
    have h1 := hxtar
    rw [← D.covers] at h1
    exact Set.mem_iUnion.mp h1
  rcases (D.tile j₀).classify (hnv j₀) with hpos | ⟨m₀, hm₀, ho₀⟩ | ⟨m₀, hneg⟩
  · obtain ⟨r, hr, hsub'⟩ := (D.tile j₀).ball_subset_of_pos hpos
    exact absurd (mem_interior.mpr ⟨Metric.ball x r, hsub', Metric.isOpen_ball,
      Metric.mem_ball_self hr⟩) (hwall x hx j₀)
  ·
    have hcr : aj ((D.tile j₀).leftDir (m₀ + 1)) (u₂ - u₁) = 0 := by
      by_contra hc
      obtain ⟨ε₀, hε₀, hmove⟩ := xo hx
      rcases lt_or_gt_of_ne hc with hneg' | hpos'
      · have hpos'' : 0 < aj ((D.tile j₀).leftDir (m₀ + 1)) (-(u₂ - u₁)) := by
          rw [← neg_one_smul ℝ (u₂ - u₁), bq]
          linarith
        obtain ⟨ε₁, hε₁, hpush⟩ := (D.tile j₀).mem_interior_of_cross_pos hm₀ ho₀ hpos''
        set ε := min ε₀ ε₁ / 2 with hεdef
        have hεpos : 0 < ε := by
          rw [hεdef]; have := lt_min hε₀ hε₁; linarith
        have hlt₁ : ε < ε₁ := by
          rw [hεdef]
          have h2 := min_le_right ε₀ ε₁
          have := lt_min hε₀ hε₁
          linarith
        have hlt₀ : ε < ε₀ := by
          rw [hεdef]
          have h2 := min_le_left ε₀ ε₁
          have := lt_min hε₀ hε₁
          linarith
        have h1 : x + ε • -(u₂ - u₁) ∈ interior (D.tile j₀).carrier := hpush ε hεpos hlt₁
        have h2 : x + ε • -(u₂ - u₁) ∈ openSegment ℝ u₁ u₂ := by
          have h3 : x + ε • -(u₂ - u₁) = x + (-ε) • (u₂ - u₁) := by
            rw [smul_neg, neg_smul]
          rw [h3]
          apply hmove
          rw [abs_neg, abs_of_pos hεpos]
          exact hlt₀
        exact absurd h1 (hwall _ h2 j₀)
      · obtain ⟨ε₁, hε₁, hpush⟩ := (D.tile j₀).mem_interior_of_cross_pos hm₀ ho₀ hpos'
        set ε := min ε₀ ε₁ / 2 with hεdef
        have hεpos : 0 < ε := by
          rw [hεdef]; have := lt_min hε₀ hε₁; linarith
        have hlt₁ : ε < ε₁ := by
          rw [hεdef]
          have h2 := min_le_right ε₀ ε₁
          have := lt_min hε₀ hε₁
          linarith
        have hlt₀ : ε < ε₀ := by
          rw [hεdef]
          have h2 := min_le_left ε₀ ε₁
          have := lt_min hε₀ hε₁
          linarith
        have h1 : x + ε • (u₂ - u₁) ∈ interior (D.tile j₀).carrier := hpush ε hεpos hlt₁
        have h2 : x + ε • (u₂ - u₁) ∈ openSegment ℝ u₁ u₂ := by
          apply hmove
          rw [abs_of_pos hεpos]
          exact hlt₀
        exact absurd h1 (hwall _ h2 j₀)
    obtain ⟨hfP, hfQ, hfm⟩ := (D.tile j₀).edge_on_line f c hf hm₀ ho₀ hfx hw0 hfw hcr
    have hxe : x ∈ (D.tile j₀).edge (m₀ + 1) := (D.tile j₀).mem_edge_of_coord_zero hm₀ ho₀
    have hidx : ∀ m : Fin 3, (m + 1) + 1 = m + 2 := by decide
    have h3 : ∀ i m : Fin 3, i = m ∨ i = m + 1 ∨ i = m + 2 := by decide
    rcases lt_or_gt_of_ne hfm with hlt | hgt
    · refine ⟨(j₀, m₀ + 1), ?_, hxe⟩
      rw [Dissection.dl]
      refine ⟨hfP, by rw [hidx m₀]; exact hfQ, ?_⟩
      intro i
      rcases h3 i m₀ with rfl | rfl | rfl
      · exact hlt.le
      · exact hfP.le
      · exact hfQ.le
    ·
      have hN := D.pos
      obtain ⟨R, hR, hRt'⟩ := Metric.isOpen_iff.mp isOpen_interior x hxint
      have hRt : Metric.ball x R ⊆ D.target.carrier := hRt'.trans interior_subset
      obtain ⟨j₁, hne, hOn⟩ := D.qo hN hnv hR hRt ⟨m₀, hm₀, ho₀⟩
      obtain ⟨m₁, hm₁, ho₁⟩ := hOn
      obtain ⟨c₀, hc₀neg, hc₀⟩ := D.fk (Ne.symm hne) hm₀ ho₀ hm₁ ho₁
      have hcr₁ : aj ((D.tile j₁).leftDir (m₁ + 1)) (u₂ - u₁) = 0 := by
        rw [hc₀, dh, hcr, mul_zero]
      obtain ⟨hfP₁, hfQ₁, hfm₁⟩ := (D.tile j₁).edge_on_line f c hf hm₁ ho₁ hfx hw0 hfw hcr₁
      have hxe₁ : x ∈ (D.tile j₁).edge (m₁ + 1) := (D.tile j₁).mem_edge_of_coord_zero hm₁ ho₁
      rcases lt_or_gt_of_ne hfm₁ with hlt₁ | hgt₁
      · refine ⟨(j₁, m₁ + 1), ?_, hxe₁⟩
        rw [Dissection.dl]
        refine ⟨hfP₁, by rw [hidx m₁]; exact hfQ₁, ?_⟩
        intro i
        rcases h3 i m₁ with rfl | rfl | rfl
        · exact hlt₁.le
        · exact hfP₁.le
        · exact hfQ₁.le
      ·
        exfalso
        have hle₀ : ∀ y ∈ (D.tile j₀).carrier, (-f) y ≤ -c := by
          apply (D.tile j₀).carrier_subset_halfplane
          intro i
          simp only [LinearMap.neg_apply]
          rcases h3 i m₀ with rfl | rfl | rfl
          · linarith
          · linarith [hfP.le, hfP.ge]
          · linarith [hfQ.le, hfQ.ge]
        have hle₁ : ∀ y ∈ (D.tile j₁).carrier, (-f) y ≤ -c := by
          apply (D.tile j₁).carrier_subset_halfplane
          intro i
          simp only [LinearMap.neg_apply]
          rcases h3 i m₁ with rfl | rfl | rfl
          · linarith
          · linarith [hfP₁.le, hfP₁.ge]
          · linarith [hfQ₁.le, hfQ₁.ge]
        have hfx' : (-f) x = -c := by
          simp only [LinearMap.neg_apply, hfx]
        have hf' : (-f : ah →ₗ[ℝ] ℝ) ≠ 0 := fun h => hf (neg_eq_zero.mp h)
        exact D.js (Ne.symm hne) (-f) (-c) hf' hle₀ hle₁ hfx'
          hm₀ ho₀ hm₁ ho₁
  · rw [(D.tile j₀).carrier_eq_nonneg_coord] at hj₀
    exact absurd (hj₀ m₀) (not_le.mpr hneg)
end Erdos634.Geometry
end
section
namespace Erdos634.DissectionMap
open Erdos634.Geometry
noncomputable def qj (e : ah ≃ᵃ[ℝ] ah) (T : Tri) : Tri where
  pts := e ∘ T.pts
  indep := T.indep.map' e.toAffineMap e.injective
theorem zz (e : ah ≃ᵃ[ℝ] ah) (T : Tri) :
    (qj e T).carrier = e '' T.carrier := by
  simp only [qj, Tri.carrier]
  rw [Set.range_comp]
  exact (AffineMap.image_convexHull (𝕜 := ℝ) e.toAffineMap (Set.range T.pts)).symm
noncomputable def tz {N : ℕ} (e : ah ≃ᵃ[ℝ] ah) (D : Dissection N) :
    Dissection N where
  target := qj e D.target
  tile := fun i => qj e (D.tile i)
  covers := by
    simp only [zz]
    rw [← Set.image_iUnion, D.covers]
  interiors_disjoint := by
    intro i j hij
    have h := D.interiors_disjoint hij
    have hcont : Continuous e := AffineEquiv.continuous_of_finiteDimensional e
    have hcont' : Continuous e.symm := AffineEquiv.continuous_of_finiteDimensional e.symm
    let eh : ah ≃ₜ ah := ⟨e.toEquiv, hcont, hcont'⟩
    have himg : ∀ S : Set ah, interior (e '' S) = e '' interior S := by
      intro S
      exact (eh.image_interior S).symm
    simp only [zz, himg]
    exact (Set.disjoint_image_iff e.injective).mpr h
theorem aaa {N : ℕ} (e : ah ≃ᵃ[ℝ] ah) (D : Dissection N) :
    (tz e D).target = qj e D.target := rfl
theorem abn {N : ℕ} (e : ah ≃ᵃ[ℝ] ah) (D : Dissection N) (i : Fin N) :
    (tz e D).tile i = qj e (D.tile i) := rfl
end Erdos634.DissectionMap
end
section
namespace Erdos634.SssCongruent
open Erdos634.Geometry RealInnerProductSpace
noncomputable def ev (T : Tri) : Fin 2 → ah := ![T.pts 1 - T.pts 0, T.pts 2 - T.pts 0]
theorem amn (T : Tri) : LinearIndependent ℝ (ev T) := by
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
noncomputable def gp (T : Tri) : Module.Basis (Fin 2) ℝ ah :=
  basisOfLinearIndependentOfCardEqFinrank (amn T) (by simp)
@[simp] theorem evBasis_apply (T : Tri) (i : Fin 2) : gp T i = ev T i := by
  simp [gp, coe_basisOfLinearIndependentOfCardEqFinrank]
theorem aig {T U : Tri} (hd : ∀ i j, dist (T.pts i) (T.pts j) = dist (U.pts i) (U.pts j))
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
noncomputable def aal (T U : Tri) : ah →ₗ[ℝ] ah := (gp T).constr ℝ (ev U)
theorem md (T U : Tri) (i : Fin 2) : aal T U (ev T i) = ev U i := by
  rw [aal, ← evBasis_apply T i, Module.Basis.constr_basis]
theorem ajg (T : Tri) (x : ah) :
    x = (gp T).repr x 0 • ev T 0 + (gp T).repr x 1 • ev T 1 := by
  conv_lhs => rw [← (gp T).sum_repr x]
  rw [Fin.sum_univ_two, evBasis_apply, evBasis_apply]
theorem acd (T U : Tri) (x : ah) :
    aal T U x = (gp T).repr x 0 • ev U 0 + (gp T).repr x 1 • ev U 1 := by
  conv_lhs => rw [ajg T x]
  rw [map_add, map_smul, map_smul, md, md]
theorem aih {T U : Tri} (hd : ∀ i j, dist (T.pts i) (T.pts j) = dist (U.pts i) (U.pts j))
    (x y : ah) : ⟪aal T U x, aal T U y⟫ = ⟪x, y⟫ := by
  conv_lhs => rw [acd, acd]
  conv_rhs => rw [ajg T x, ajg T y]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    ← aig hd]
noncomputable def acf (T U : Tri) : ah ≃ₗ[ℝ] ah :=
  (gp T).equiv (gp U) (Equiv.refl (Fin 2))
theorem aaw (T U : Tri) (x : ah) : acf T U x = aal T U x := by
  have hb : ∀ i, (acf T U).toLinearMap (gp T i) = aal T U (gp T i) := by
    intro i
    show acf T U (gp T i) = aal T U (gp T i)
    rw [acf, Module.Basis.equiv_apply]
    simp only [Equiv.refl_apply, evBasis_apply, md]
  exact congrFun (congrArg DFunLike.coe ((gp T).ext hb)) x
noncomputable def akd {T U : Tri}
    (hd : ∀ i j, dist (T.pts i) (T.pts j) = dist (U.pts i) (U.pts j)) : ah ≃ₗᵢ[ℝ] ah :=
  (acf T U).isometryOfInner (by
    intro x y
    rw [aaw, aaw]
    exact aih hd x y)
@[simp] theorem evIso_apply {T U : Tri}
    (hd : ∀ i j, dist (T.pts i) (T.pts j) = dist (U.pts i) (U.pts j)) (x : ah) :
    akd hd x = aal T U x := by
  rw [akd, LinearEquiv.coe_isometryOfInner, aaw]
noncomputable def ajf {T U : Tri}
    (hd : ∀ i j, dist (T.pts i) (T.pts j) = dist (U.pts i) (U.pts j)) : ah ≃ᵢ ah :=
  ((IsometryEquiv.addRight (-T.pts 0)).trans (akd hd).toIsometryEquiv).trans
    (IsometryEquiv.addRight (U.pts 0))
theorem vy {T U : Tri}
    (hd : ∀ i j, dist (T.pts i) (T.pts j) = dist (U.pts i) (U.pts j)) (x : ah) :
    ajf hd x = aal T U (x + -T.pts 0) + U.pts 0 := by
  show akd hd (x + -T.pts 0) + U.pts 0 = _
  rw [evIso_apply]
theorem acg {T U : Tri}
    (hd : ∀ i j, dist (T.pts i) (T.pts j) = dist (U.pts i) (U.pts j)) : T.Congruent U := by
  refine ⟨ajf hd, Equiv.refl _, ?_⟩
  have htri : ∀ y : Fin 3, y = 0 ∨ y = 1 ∨ y = 2 := by decide
  intro k
  show ajf hd (T.pts k) = U.pts k
  rcases htri k with rfl | rfl | rfl
  · rw [vy]
    have h0 : T.pts 0 + -T.pts 0 = (0 : ah) := by abel
    rw [h0, map_zero, zero_add]
  · rw [vy]
    have h1 : T.pts 1 + -T.pts 0 = ev T 0 := by simp [ev]; abel
    rw [h1, md]
    show U.pts 1 - U.pts 0 + U.pts 0 = U.pts 1
    abel
  · rw [vy]
    have h2 : T.pts 2 + -T.pts 0 = ev T 1 := by simp [ev]; abel
    rw [h2, md]
    show U.pts 2 - U.pts 0 + U.pts 0 = U.pts 2
    abel
end Erdos634.SssCongruent
end
section
open Erdos634.Geometry Erdos634.CertCoord Erdos634.DissectionMap Erdos634.AreaDet
theorem afd (e : ah ≃ᵃ[ℝ] ah) (T : Tri) :
    gf (qj e T) = (e.linear : ah →ₗ[ℝ] ah).comp (gf T) := by
  apply pb.ext
  intro i
  rw [LinearMap.comp_apply, ju, ju]
  show e (T.pts i.succ) - e (T.pts 0) = e.linear (T.pts i.succ - T.pts 0)
  rw [← vsub_eq_sub, ← vsub_eq_sub]
  exact (AffineMap.linearMap_vsub e.toAffineMap _ _).symm
theorem aaj (e : ah ≃ᵃ[ℝ] ah) (T : Tri) :
    ug (qj e T) = LinearMap.det (e.linear : ah →ₗ[ℝ] ah) * ug T := by
  rw [ug, afd, LinearMap.det_comp, ug]
end
section
namespace Erdos634.Geometry
open EuclideanGeometry
theorem acv {p q r p' q' r' : ah}
    (hpq : dist p q = dist p' q') (hqr : dist q r = dist q' r') (hpr : dist p r = dist p' r')
    (hp : p ≠ q) (hr : r ≠ q) :
    EuclideanGeometry.angle (V := ah) p q r = EuclideanGeometry.angle (V := ah) p' q' r' := by
  have hd1 : (0:ℝ) < dist p q := dist_pos.mpr hp
  have hd2 : (0:ℝ) < dist r q := dist_pos.mpr hr
  have law1 := EuclideanGeometry.law_cos (V := ah) p q r
  have law2 := EuclideanGeometry.law_cos (V := ah) p' q' r'
  have hqr'' : dist r q = dist r' q' := by rw [dist_comm r q, dist_comm r' q']; exact hqr
  have hcos : Real.cos (EuclideanGeometry.angle (V := ah) p q r)
      = Real.cos (EuclideanGeometry.angle (V := ah) p' q' r') := by
    rw [← hpq, ← hqr'', ← hpr] at law2
    have h2d : (0:ℝ) < 2 * dist p q * dist r q := by positivity
    have hmul : 2 * dist p q * dist r q * Real.cos (EuclideanGeometry.angle (V := ah) p q r)
        = 2 * dist p q * dist r q * Real.cos (EuclideanGeometry.angle (V := ah) p' q' r') := by
      nlinarith [law1, law2]
    exact mul_left_cancel₀ (ne_of_gt h2d) hmul
  have hmem1 : EuclideanGeometry.angle (V := ah) p q r ∈ Set.Icc 0 Real.pi :=
    ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
  have hmem2 : EuclideanGeometry.angle (V := ah) p' q' r' ∈ Set.Icc 0 Real.pi :=
    ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
  exact Real.injOn_cos hmem1 hmem2 hcos
theorem abg (a k : Fin 3) (h : a ≠ k) : a = k + 1 ∨ a = k + 2 := by
  fin_cases a <;> fin_cases k <;> simp_all <;> decide
theorem jz {T U : Tri} (h : T.Congruent U) (j : Fin 3) :
    ∃ k : Fin 3, ak (U.pts (j + 1)) (U.pts j) (U.pts (j + 2))
      = ak (T.pts (k + 1)) (T.pts k) (T.pts (k + 2)) := by
  obtain ⟨σ, hd⟩ := h.dist_eq
  set k := σ.symm j with hk
  have hσk : σ k = j := by rw [hk]; simp
  refine ⟨k, ?_⟩
  have h1 : σ (k + 1) ≠ j := by
    intro hh; have := σ.injective (hh.trans hσk.symm)
    simp at this
  have h2 : σ (k + 2) ≠ j := by
    intro hh; have := σ.injective (hh.trans hσk.symm)
    simp at this
  have hne12 : σ (k + 1) ≠ σ (k + 2) := by
    intro hh; have := σ.injective hh; simp at this
  have hUne1 : U.pts (j + 1) ≠ U.pts j := by
    intro hh
    have := U.indep.injective hh
    have hne : j + 1 ≠ j := by fin_cases j <;> decide
    exact hne this
  have hUne2 : U.pts (j + 2) ≠ U.pts j := by
    intro hh
    have := U.indep.injective hh
    have hne : j + 2 ≠ j := by fin_cases j <;> decide
    exact hne this
  rcases abg (σ (k+1)) j h1 with hc1 | hc1
  ·
    have hc2 : σ (k + 2) = j + 2 := by
      rcases abg (σ (k+2)) j h2 with hx | hx
      · exfalso; exact hne12 (by rw [hc1, hx])
      · exact hx
    have ptj : U.pts j = U.pts (σ k) := by rw [hσk]
    have pt1 : U.pts (j + 1) = U.pts (σ (k + 1)) := by rw [hc1]
    have pt2 : U.pts (j + 2) = U.pts (σ (k + 2)) := by rw [hc2]
    refine acv ?_ ?_ ?_ hUne1 hUne2
    · rw [pt1, ptj]; exact (hd (k+1) k).symm
    · rw [ptj, pt2]; exact (hd k (k+2)).symm
    · rw [pt1, pt2]; exact (hd (k+1) (k+2)).symm
  ·
    have hc2 : σ (k + 2) = j + 1 := by
      rcases abg (σ (k+2)) j h2 with hx | hx
      · exact hx
      · exfalso; exact hne12 (by rw [hc1, hx])
    have hcomm : ak (U.pts (j + 1)) (U.pts j) (U.pts (j + 2))
        = ak (U.pts (j + 2)) (U.pts j) (U.pts (j + 1)) :=
      EuclideanGeometry.angle_comm (V := ah) _ _ _
    rw [hcomm]
    have ptj : U.pts j = U.pts (σ k) := by rw [hσk]
    have pt1 : U.pts (j + 2) = U.pts (σ (k + 1)) := by rw [hc1]
    have pt2 : U.pts (j + 1) = U.pts (σ (k + 2)) := by rw [hc2]
    refine acv ?_ ?_ ?_ hUne2 hUne1
    · rw [pt1, ptj]; exact (hd (k+1) k).symm
    · rw [ptj, pt2]; exact (hd k (k+2)).symm
    · rw [pt1, pt2]; exact (hd (k+1) (k+2)).symm
theorem wk {T U : Tri} (h : T.Congruent U) (j j' : Fin 3) (hjj : j ≠ j') :
    ∃ i i' : Fin 3, i ≠ i' ∧ dist (U.pts j) (U.pts j') = dist (T.pts i) (T.pts i') := by
  obtain ⟨σ, hd⟩ := h.dist_eq
  refine ⟨σ.symm j, σ.symm j', fun hh => hjj (σ.symm.injective hh), ?_⟩
  have := hd (σ.symm j) (σ.symm j')
  simpa using this.symm
end Erdos634.Geometry
end
section
namespace Erdos634.PinPlumbing
open Erdos634.Geometry
theorem kv (T : Tri) (p : ah) :
    (∃ j : Fin 3, p = T.pts j ∧
        T.localAngle p = ak (T.pts (j + 1)) (T.pts j) (T.pts (j + 2))) ∨
    T.localAngle p = 2 * Real.pi ∨ T.localAngle p = Real.pi ∨ T.localAngle p = 0 := by
  classical
  by_cases h : ∃ j, p = T.pts j
  · left
    exact ⟨h.choose, h.choose_spec, by rw [Tri.localAngle, dif_pos h]⟩
  · by_cases h2 : ∀ j, 0 < T.basis.coord j p
    · right; left
      rw [Tri.localAngle, dif_neg h, if_pos h2]
    · by_cases h3 : ∃ k, T.basis.coord k p = 0 ∧ ∀ j, j ≠ k → 0 < T.basis.coord j p
      · right; right; left
        rw [Tri.localAngle, dif_neg h, if_neg h2, if_pos h3]
      · right; right; right
        rw [Tri.localAngle, dif_neg h, if_neg h2, if_neg h3]
end Erdos634.PinPlumbing
end
section
namespace Erdos634.VertexFigureReal
open Erdos634.Geometry Finset
theorem uw {N : ℕ} (D : Dissection N) (α β γ : ℝ)
    (hcorners : ∀ (i : Fin N) (j : Fin 3),
      ak ((D.tile i).pts (j + 1)) ((D.tile i).pts j) ((D.tile i).pts (j + 2))
        ∈ ({α, β, γ} : Finset ℝ))
    (v : ah) (i : Fin N) :
    (D.tile i).localAngle v ∈ ({α, β, γ, Real.pi, 2 * Real.pi, 0} : Finset ℝ) := by
  classical
  rcases Erdos634.PinPlumbing.kv (D.tile i) v with ⟨j, _, hval⟩ | h2 | hpi | h0
  · have := hcorners i j
    rw [hval]
    simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
    tauto
  · simp [h2]
  · simp [hpi]
  · simp [h0]
end Erdos634.VertexFigureReal
end
section
namespace Erdos634.TilePlacement
open Erdos634.Geometry Finset
theorem ahk (T : Tri) (j : Fin 3) :
    Set.range T.pts = {T.pts (j + 1), T.pts j, T.pts (j + 2)} := by
  have hfin : ∀ a b : Fin 3, a = b ∨ a = b + 1 ∨ a = b + 2 := by decide
  have hfin' : ∀ i : Fin 3, i = j ∨ i = j + 1 ∨ i = j + 2 := fun i => hfin i j
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    rcases hfin' i with rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨j + 1, rfl⟩
    · exact ⟨j, rfl⟩
    · exact ⟨j + 2, rfl⟩
theorem aen (T : Tri) (j : Fin 3) :
    dist (T.pts (j + 1)) (T.pts (j + 2))
      < dist (T.pts (j + 1)) (T.pts j) + dist (T.pts j) (T.pts (j + 2)) := by
  rcases lt_or_eq_of_le (dist_triangle (T.pts (j + 1)) (T.pts j) (T.pts (j + 2))) with h | h
  · exact h
  · exfalso
    have hw : Wbtw ℝ (T.pts (j + 1)) (T.pts j) (T.pts (j + 2)) :=
      dist_add_dist_eq_iff.mp h.symm
    have hcol : Collinear ℝ (Set.range T.pts) := by
      rw [ahk T j]; exact hw.collinear
    exact (affineIndependent_iff_not_collinear.mp T.indep) hcol
noncomputable def acc (T : Tri) (j : Fin 3) : ℝ := dist (T.pts (j + 1)) (T.pts (j + 2))
noncomputable def angleAt (T : Tri) (j : Fin 3) : ℝ :=
  ak (T.pts (j + 1)) (T.pts j) (T.pts (j + 2))
theorem nm (T : Tri) (j : Fin 3) :
    dist (T.pts j) (T.pts (j + 1))
      < dist (T.pts (j + 1)) (T.pts (j + 2)) + dist (T.pts j) (T.pts (j + 2)) := by
  have hsh1 : ∀ x : Fin 3, x + 2 + 1 = x := by decide
  have hsh2 : ∀ x : Fin 3, x + 2 + 2 = x + 1 := by decide
  have h := aen T (j + 2)
  rw [hsh1 j, hsh2 j] at h
  have e1 : dist (T.pts j) (T.pts (j + 2)) = dist (T.pts (j + 2)) (T.pts j) := dist_comm _ _
  have e2 : dist (T.pts (j + 1)) (T.pts (j + 2)) = dist (T.pts (j + 2)) (T.pts (j + 1)) :=
    dist_comm _ _
  rw [e1, e2]
  have e3 : dist (T.pts (j + 2)) (T.pts (j + 1)) = dist (T.pts (j + 1)) (T.pts (j + 2)) :=
    dist_comm _ _
  linarith [h]
end Erdos634.TilePlacement
end
section
namespace Erdos634.MarchFlank
open Erdos634.Geometry Erdos634.TilePlacement
theorem mx (T : Tri) (j : Fin 3) :
    0 < ak (T.pts (j + 1)) (T.pts j) (T.pts (j + 2)) := by
  rcases eq_or_lt_of_le (EuclideanGeometry.angle_nonneg
    (T.pts (j + 1)) (T.pts j) (T.pts (j + 2))) with h | h
  · exfalso
    have hz : ak (T.pts (j + 1)) (T.pts j) (T.pts (j + 2)) = 0 := h.symm
    rw [Erdos634.Geometry.ak] at hz
    have hdeg := EuclideanGeometry.dist_eq_abs_sub_dist_of_angle_eq_zero hz
    have hstrict := nm T j
    rcases abs_cases (dist (T.pts (j + 1)) (T.pts j) - dist (T.pts (j + 2)) (T.pts j)) with
      ⟨he, _⟩ | ⟨he, _⟩
    · rw [he, dist_comm (T.pts (j + 1)) (T.pts j),
        dist_comm (T.pts (j + 2)) (T.pts j)] at hdeg
      linarith
    ·
      have h2 := nm T (j + 2)
      have e1 : ∀ x : Fin 3, x + 2 + 1 = x := by decide
      have e2 : ∀ x : Fin 3, x + 2 + 2 = x + 1 := by decide
      rw [e1, e2] at h2
      rw [he, dist_comm (T.pts (j + 1)) (T.pts j),
        dist_comm (T.pts (j + 2)) (T.pts j)] at hdeg
      rw [dist_comm (T.pts (j + 2)) (T.pts j),
        dist_comm (T.pts (j + 2)) (T.pts (j + 1))] at h2
      linarith
  · exact h
end Erdos634.MarchFlank
end
section
open Erdos634.Geometry
namespace Erdos634.Geometry
theorem Tri.Congruent.vh {T U : Tri} (h : T.Congruent U) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ k : Fin 3,
      ak (U.pts (σ k + 1)) (U.pts (σ k)) (U.pts (σ k + 2))
        = ak (T.pts (k + 1)) (T.pts k) (T.pts (k + 2)) := by
  obtain ⟨f, σ, hf⟩ := h
  refine ⟨σ, fun k => ?_⟩
  have hmap : ak (U.pts (σ (k + 1))) (U.pts (σ k)) (U.pts (σ (k + 2)))
      = ak (T.pts (k + 1)) (T.pts k) (T.pts (k + 2)) := by
    rw [← hf (k + 1), ← hf k, ← hf (k + 2)]
    rw [Erdos634.Geometry.ak, Erdos634.Geometry.ak]
    rw [show (f : ah → ah) = f.toRealAffineIsometryEquiv from
      (IsometryEquiv.coeFn_toRealAffineIsometryEquiv f).symm]
    exact f.toRealAffineIsometryEquiv.toAffineIsometry.angle_map _ _ _
  have hidx : ∀ x y z : Fin 3, x ≠ y → x ≠ z → y ≠ z →
      (y = x + 1 ∧ z = x + 2) ∨ (y = x + 2 ∧ z = x + 1) := by decide
  have hne : ∀ x : Fin 3, x ≠ x + 1 ∧ x ≠ x + 2 ∧ x + 1 ≠ x + 2 := by decide
  obtain ⟨h1, h2, h12⟩ := hne k
  rcases hidx (σ k) (σ (k + 1)) (σ (k + 2))
      (fun he => h1 (σ.injective he)) (fun he => h2 (σ.injective he))
      (fun he => h12 (σ.injective he)) with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [← ha, ← hb]; exact hmap
  · rw [← ha, ← hb]
    rw [Erdos634.Geometry.ak, EuclideanGeometry.angle_comm]
    exact hmap
end Erdos634.Geometry
end
section
namespace Erdos634.Geometry.A1Pos
open Set
theorem iw {a b c d y : ℝ} (hcd : c < d) (hy : y ∈ Ioo a b)
    (hy2 : y ∈ Icc c d) (hsub : (Icc a b ∩ Icc c d).Subsingleton) : False := by
  have hyin : y ∈ Icc a b ∩ Icc c d := ⟨Ioo_subset_Icc_self hy, hy2⟩
  rcases lt_or_eq_of_le hy2.2 with hyd | hyd
  · have hmin : y < min b d := lt_min hy.2 hyd
    have hz : (y + min b d) / 2 ∈ Icc a b ∩ Icc c d := by
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · linarith [hy.1]
      · linarith [min_le_left b d]
      · linarith [hy2.1]
      · linarith [min_le_right b d]
    have := hsub hz hyin
    linarith
  · have hcy : c < y := hyd ▸ hcd
    have hmax : max a c < y := max_lt hy.1 hcy
    have hz : (max a c + y) / 2 ∈ Icc a b ∩ Icc c d := by
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · linarith [le_max_left a c]
      · linarith [hy.2]
      · linarith [le_max_right a c]
      · linarith [hy2.2]
    have := hsub hz hyin
    linarith
theorem tq {a b c d y : ℝ} (hab : a < b) (hcd : c < d)
    (hsub : (Icc a b ∩ Icc c d).Subsingleton) (h1 : y ∈ Icc a b) (h2 : y ∈ Icc c d) :
    (y = a ∨ y = b) ∧ (y = c ∨ y = d) := by
  constructor
  · by_contra h
    push Not at h
    exact iw hcd
      ⟨lt_of_le_of_ne h1.1 (Ne.symm h.1), lt_of_le_of_ne h1.2 h.2⟩ h2 hsub
  · by_contra h
    push Not at h
    rw [inter_comm] at hsub
    exact iw hab
      ⟨lt_of_le_of_ne h2.1 (Ne.symm h.1), lt_of_le_of_ne h2.2 h.2⟩ h1 hsub
variable {ι Q : Type*}
def bx (S : Finset ι) (a b : ι → ℝ) : Set ℝ := ⋃ e ∈ S, Icc (a e) (b e)
theorem og (S : Finset ι) (a b : ι → ℝ) : IsClosed (bx S a b) :=
  S.finite_toSet.isClosed_biUnion fun _ _ => isClosed_Icc
theorem zw (S : Finset ι) (a b : ι → ℝ) : IsCompact (bx S a b) :=
  S.finite_toSet.isCompact_biUnion fun _ _ => isCompact_Icc
structure IsChain (S : Finset ι) (a b : ι → ℝ) (φ : ℝ → Q) : Prop where
  lt : ∀ e ∈ S, a e < b e
  disj : ∀ e ∈ S, ∀ e' ∈ S, e ≠ e' → (Icc (a e) (b e) ∩ Icc (a e') (b e')).Subsingleton
  cls : ∀ e ∈ S, φ (a e) = φ (b e)
theorem ahv {S : Finset ι} {a b : ι → ℝ} {φ : ℝ → Q} (hS : IsChain S a b φ) {t₀ : ℝ}
    (ht₀ : t₀ ∈ bx S a b) :
    ∃ p ≤ t₀, Icc p t₀ ⊆ bx S a b ∧
      (∀ p', p' ≤ t₀ → Icc p' t₀ ⊆ bx S a b → p ≤ p') ∧
      ∀ e ∈ S, t₀ ∈ Icc (a e) (b e) → φ (a e) = φ p := by
  classical
  set U := bx S a b with hU
  set C := connectedComponentIn U t₀ with hC
  have hUc : IsClosed U := og S a b
  have hCpre : IsPreconnected C := isPreconnected_connectedComponentIn
  have ht₀C : t₀ ∈ C := mem_connectedComponentIn ht₀
  have hCU : C ⊆ U := connectedComponentIn_subset U t₀
  have hCclosed : IsClosed C := by
    have hcl : closure C ⊆ C :=
      hCpre.closure.subset_connectedComponentIn (subset_closure ht₀C)
        (closure_minimal hCU hUc)
    exact closure_subset_iff_isClosed.mp hcl
  have hCbdd : BddBelow C := ((zw S a b).bddBelow).mono hCU
  have hCne : C.Nonempty := ⟨t₀, ht₀C⟩
  set p := sInf C with hp
  have hpC : p ∈ C := hCclosed.csInf_mem hCne hCbdd
  have hpt : p ≤ t₀ := csInf_le hCbdd ht₀C
  have hsubC : ∀ s : Set ℝ, IsPreconnected s → s ⊆ U → ∀ y ∈ s, y ∈ C → s ⊆ C := by
    intro s hs hsU y hys hyC
    have := hs.subset_connectedComponentIn hys hsU
    rwa [← connectedComponentIn_eq hyC] at this
  have hIcc : Icc p t₀ ⊆ C := hCpre.Icc_subset hpC ht₀C
  refine ⟨p, hpt, hIcc.trans hCU, ?_, ?_⟩
  · intro p' hp' hsub
    have : Icc p' t₀ ⊆ C :=
      hsubC _ isPreconnected_Icc hsub t₀ ⟨hp', le_rfl⟩ ht₀C
    exact csInf_le hCbdd (this ⟨le_rfl, hp'⟩)
  obtain ⟨e₀, he₀S, hpe₀⟩ : ∃ e ∈ S, p ∈ Icc (a e) (b e) := by
    have := hCU hpC
    simp only [hU, bx, mem_iUnion] at this
    obtain ⟨e, he, hpe⟩ := this
    exact ⟨e, he, hpe⟩
  have hae₀ : a e₀ = p := by
    have hsub : Icc (a e₀) (b e₀) ⊆ C := by
      refine hsubC _ isPreconnected_Icc ?_ p hpe₀ hpC
      intro z hz
      simp only [hU, bx, mem_iUnion]
      exact ⟨e₀, he₀S, hz⟩
    have h1 : p ≤ a e₀ := csInf_le hCbdd (hsub ⟨le_rfl, (hS.lt e₀ he₀S).le⟩)
    exact le_antisymm hpe₀.1 h1
  intro e heS he₀
  by_contra hbad
  let G : Set ℝ := ⋃ e' ∈ S.filter (fun e' => φ (a e') = φ p), Icc (a e') (b e')
  let B : Set ℝ := ⋃ e' ∈ S.filter (fun e' => φ (a e') ≠ φ p), Icc (a e') (b e')
  have hGc : IsClosed G := (Finset.finite_toSet _).isClosed_biUnion fun _ _ => isClosed_Icc
  have hBc : IsClosed B := (Finset.finite_toSet _).isClosed_biUnion fun _ _ => isClosed_Icc
  have hcov : C ⊆ G ∪ B := by
    intro z hz
    have := hCU hz
    simp only [hU, bx, mem_iUnion] at this
    obtain ⟨e', he', hz'⟩ := this
    by_cases hg : φ (a e') = φ p
    · left
      exact mem_biUnion (Finset.mem_filter.mpr ⟨he', hg⟩) hz'
    · right
      exact mem_biUnion (Finset.mem_filter.mpr ⟨he', hg⟩) hz'
  have hG : (C ∩ G).Nonempty :=
    ⟨p, hpC, mem_biUnion (Finset.mem_filter.mpr ⟨he₀S, by rw [hae₀]⟩) hpe₀⟩
  have hB : (C ∩ B).Nonempty :=
    ⟨t₀, ht₀C, mem_biUnion (Finset.mem_filter.mpr ⟨heS, hbad⟩) he₀⟩
  obtain ⟨y, -, hyG, hyB⟩ := isPreconnected_closed_iff.mp hCpre G B hGc hBc hcov hG hB
  obtain ⟨e₁, he₁, hy₁⟩ := mem_iUnion₂.mp hyG
  obtain ⟨e₂, he₂, hy₂⟩ := mem_iUnion₂.mp hyB
  rw [Finset.mem_filter] at he₁ he₂
  have hne : e₁ ≠ e₂ := by
    rintro rfl
    exact he₂.2 he₁.2
  obtain ⟨hy1, hy2⟩ := tq (hS.lt e₁ he₁.1) (hS.lt e₂ he₂.1)
    (hS.disj e₁ he₁.1 e₂ he₂.1 hne) hy₁ hy₂
  have hφ1 : φ y = φ (a e₁) := by
    rcases hy1 with h | h
    · rw [h]
    · rw [h, hS.cls e₁ he₁.1]
  have hφ2 : φ y = φ (a e₂) := by
    rcases hy2 with h | h
    · rw [h]
    · rw [h, hS.cls e₂ he₂.1]
  exact he₂.2 (hφ2.symm.trans (hφ1.trans he₁.2))
theorem anh {S T : Finset ι} {a b : ι → ℝ} {φ : ℝ → Q} (hS : IsChain S a b φ)
    (hT : IsChain T a b φ) {t₀ : ℝ}
    (htr₁ : ∀ p < t₀, Icc p t₀ ⊆ bx S a b → Icc p t₀ ⊆ bx T a b)
    (htr₂ : ∀ p < t₀, Icc p t₀ ⊆ bx T a b → Icc p t₀ ⊆ bx S a b)
    {e e' : ι} (he : e ∈ S ∨ e ∈ T) (he' : e' ∈ S ∨ e' ∈ T)
    (h0 : t₀ ∈ Icc (a e) (b e)) (h0' : t₀ ∈ Icc (a e') (b e')) :
    φ (a e) = φ (a e') := by
  have memU : ∀ {R : Finset ι} {g : ι}, g ∈ R → t₀ ∈ Icc (a g) (b g) → t₀ ∈ bx R a b :=
    fun hg h => mem_biUnion hg h
  have key : t₀ ∈ bx S a b → t₀ ∈ bx T a b →
      ∃ p, (∀ g ∈ S, t₀ ∈ Icc (a g) (b g) → φ (a g) = φ p) ∧
        (∀ g ∈ T, t₀ ∈ Icc (a g) (b g) → φ (a g) = φ p) := by
    intro hs ht
    obtain ⟨p, hp, hpU, hpmin, hpcls⟩ := ahv hS hs
    obtain ⟨q, hq, hqU, hqmin, hqcls⟩ := ahv hT ht
    have hqp : q ≤ p := by
      rcases lt_or_eq_of_le hp with h | h
      · exact hqmin p hp (htr₁ p h hpU)
      · rw [h]; exact hq
    have hpq : p ≤ q := by
      rcases lt_or_eq_of_le hq with h | h
      · exact hpmin q hq (htr₂ q h hqU)
      · rw [h]; exact hp
    have heq : p = q := le_antisymm hpq hqp
    exact ⟨p, hpcls, fun g hg h => by rw [hqcls g hg h, heq]⟩
  rcases he with he | he <;> rcases he' with he' | he'
  · obtain ⟨p, -, -, -, hcls⟩ := ahv hS (memU he h0)
    rw [hcls e he h0, hcls e' he' h0']
  · obtain ⟨p, h1, h2⟩ := key (memU he h0) (memU he' h0')
    rw [h1 e he h0, h2 e' he' h0']
  · obtain ⟨p, h1, h2⟩ := key (memU he' h0') (memU he h0)
    rw [h2 e he h0, h1 e' he' h0']
  · obtain ⟨p, -, -, -, hcls⟩ := ahv hT (memU he h0)
    rw [hcls e he h0, hcls e' he' h0']
end Erdos634.Geometry.A1Pos
end
section
namespace Erdos634.Geometry.CaseA.LemmaV
open Complex NumberField
noncomputable def dc (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * I / (4 * n : ℕ))
theorem adv {n : ℕ} (hn : 0 < n) : IsPrimitiveRoot (dc n) (4 * n) :=
  Complex.isPrimitiveRoot_exp (4 * n) (by omega)
theorem aiv (n k : ℕ) : dc n ^ k = Complex.exp (k * (2 * Real.pi * I / (4 * n : ℕ))) := by
  rw [dc, ← Complex.exp_nat_mul]
theorem kz {n : ℕ} (hn : 0 < n) : dc n ^ n = I := by
  rw [aiv]
  have : (n : ℂ) * (2 * Real.pi * I / (4 * n : ℕ)) = (Real.pi / 2 : ℝ) * I := by
    have : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    push_cast; field_simp; ring
  rw [this, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp
theorem vl {n : ℕ} (hn : 0 < n) (j : ℕ) :
    dc n ^ (2 * j) = Complex.exp (((j : ℝ) * Real.pi / n : ℝ) * I) := by
  rw [aiv]; congr 1
  have : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  push_cast; field_simp; ring
theorem ajy {n : ℕ} (hn : 0 < n) {j : ℕ} (hj : 2 * j ≤ 4 * n) :
    ((2 * Real.sin ((j : ℝ) * Real.pi / n) : ℝ) : ℂ)
      = dc n ^ (3 * n) * dc n ^ (4 * n - 2 * j) * (dc n ^ (4 * j) - 1) := by
  set θ : ℝ := (j : ℝ) * Real.pi / n
  have hE := vl hn j
  have h1 : dc n ^ (4 * n - 2 * j) * dc n ^ (2 * j) = 1 := by
    rw [← pow_add, Nat.sub_add_cancel hj]; exact (adv hn).pow_eq_one
  have hinv : dc n ^ (4 * n - 2 * j) = Complex.exp (-(θ : ℂ) * I) := by
    have h2 : Complex.exp (-(θ : ℂ) * I) * Complex.exp ((θ : ℂ) * I) = 1 := by
      rw [← Complex.exp_add]; simp
    rw [hE] at h1
    exact mul_right_cancel₀ (Complex.exp_ne_zero _) (h1.trans h2.symm)
  have h3n : dc n ^ (3 * n) = -I := by
    rw [mul_comm, pow_mul, kz hn]; simp [pow_three, Complex.I_mul_I]
  have h4j : dc n ^ (4 * j) = Complex.exp ((θ : ℂ) * I) ^ 2 := by
    rw [← hE, ← pow_mul]; ring_nf
  rw [h3n, hinv, h4j]
  push_cast
  rw [Complex.sin]
  have h2 : Complex.exp (-(θ : ℂ) * I) * Complex.exp ((θ : ℂ) * I) = 1 := by
    rw [← Complex.exp_add]; simp
  linear_combination (I * Complex.exp ((θ : ℂ) * I)) * h2
section Field
variable {n : ℕ} [NeZero n]
noncomputable abbrev Kf (n : ℕ) : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {dc n}
end Field
end Erdos634.Geometry.CaseA.LemmaV
end
section
open scoped Classical
namespace Erdos634.Geometry
open MeasureTheory Set
variable {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
namespace Dissection
noncomputable def apr (D : Dissection N) (e : Fin N × Fin 3) : Dir := (D.tile e.1).leftUnit e.2
def anb (D : Dissection N) (e : Fin N × Fin 3) : Set ah := (D.tile e.1).edge e.2
end Dissection
theorem Tri.vf (T : Tri) (k : Fin 3) (x : ah)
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
theorem Tri.gk (T : Tri) {m : Fin 3} {x : ah}
    (h0 : T.basis.coord m x = 0) (hnn : ∀ j, 0 ≤ T.basis.coord j x) :
    x ∈ T.edge (m + 1) := by
  have h := T.vf m x h0 hnn
  have hidx : m + 1 + 1 = m + 2 := by fin_cases m <;> rfl
  rw [Tri.edge, hidx]
  exact h
theorem Dissection.ku (D : Dissection N) (e : Fin N × Fin 3) {x : ah}
    (hx : x ∈ D.anb e) (hx1 : x ≠ (D.tile e.1).pts e.2) (hx2 : x ≠ (D.tile e.1).pts (e.2 + 1)) :
    x ∈ interior D.target.carrier ∨ ∃ j, D.anb e ⊆ D.target.edge j := by
  by_cases hint : x ∈ interior D.target.carrier
  · exact Or.inl hint
  right
  have hnnT : ∀ y ∈ (D.tile e.1).carrier, ∀ i, 0 ≤ D.target.basis.coord i y := by
    intro y hy i
    have := bh D e.1 hy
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
  have haE := D.target.gk hza (hnnT _ haT)
  have hbE := D.target.gk hzb (hnnT _ hbT)
  exact ⟨m + 1, (convex_segment _ _).segment_subset haE hbE⟩
end Erdos634.Geometry
end
section
open scoped Classical
namespace Erdos634.Geometry
open MeasureTheory Set
variable {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
theorem ado {u v : ah} {c : ℝ} (hc : 0 < c) (hu : u ≠ 0) (hv : v = c • u) :
    ‖v‖⁻¹ • v = ‖u‖⁻¹ • u := by
  have hun : (0 : ℝ) < ‖u‖ := norm_pos_iff.mpr hu
  have hcne : c ≠ 0 := ne_of_gt hc
  have hune : ‖u‖ ≠ 0 := ne_of_gt hun
  subst hv
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, smul_smul]
  congr 1
  field_simp
theorem Dissection.aht (D : Dissection N) {e : Fin N × Fin 3} {j : Fin 3}
    (h : D.anb e ⊆ D.target.edge j) : D.apr e = D.target.leftUnit j := by
  have hsucc : ∀ i : Fin 3, i ≠ i + 1 := by decide
  have hshift : ∀ i : Fin 3, i + 2 + 1 = i := by decide
  have hab : (D.tile e.1).pts e.2 ≠ (D.tile e.1).pts (e.2 + 1) := fun hh =>
    hsucc e.2 ((D.tile e.1).indep.injective hh)
  have ha : (D.tile e.1).pts e.2 ∈ (D.tile e.1).edge e.2 := left_mem_segment ℝ _ _
  have hb : (D.tile e.1).pts (e.2 + 1) ∈ (D.tile e.1).edge e.2 := right_mem_segment ℝ _ _
  obtain ⟨hxT, hxa, hxb⟩ := gq hab ha hb
  obtain ⟨hzT, hpT⟩ := (D.tile e.1).onEdge_param (k := e.2) hxT hxa hxb
  have haS : (D.tile e.1).pts e.2 ∈ D.target.edge j := h ha
  have hbS : (D.tile e.1).pts (e.2 + 1) ∈ D.target.edge j := h hb
  obtain ⟨hxS, hxA, hxB⟩ := gq hab haS hbS
  obtain ⟨hzS, hpS⟩ := D.target.onEdge_param (k := j) hxS hxA hxB
  obtain ⟨g, c, hg, hle, hj, hj1, hj2⟩ := kl D.target j
  have hgx : g (((1:ℝ)/2) • (D.tile e.1).pts e.2 + ((1:ℝ)/2) • (D.tile e.1).pts (e.2 + 1))
      = c := by
    have hS := jq D.target g c hle hj hj1 hj2
    have hmem : ((1:ℝ)/2) • (D.tile e.1).pts e.2 + ((1:ℝ)/2) • (D.tile e.1).pts (e.2 + 1)
        ∈ {y ∈ D.target.carrier | g y = c} := by
      rw [hS]; exact hxS
    exact hmem.2
  have hleT : ∀ y ∈ (D.tile e.1).carrier, g y ≤ c := fun y hy =>
    hle y (bh D e.1 hy)
  have hinT : ∀ v, g v < 0 → 0 < aj ((D.tile e.1).leftDir e.2) v := by
    intro v hv
    have := (D.tile e.1).edge_inward g c hg hleT hzT hpT hgx hv
    rwa [hshift] at this
  have hinS : ∀ v, g v < 0 → 0 < aj (D.target.leftDir j) v := by
    intro v hv
    have := D.target.edge_inward g c hg hle hzS hpS hgx hv
    rwa [hshift] at this
  have hnegcross : ∀ w v : ah, aj w (-v) = - aj w v := by
    intro w v; simp only [aj, PiLp.neg_apply]; ring
  have hdisjT : ∀ v, ¬ (0 < bk ((D.tile e.1).leftDir e.2) v ∧ 0 < g v) := by
    rintro v ⟨h1, h2⟩
    have h3 := hinT (-v) (by rw [map_neg]; linarith)
    rw [crossL_apply] at h1
    rw [hnegcross] at h3
    linarith
  have hdisjS : ∀ v, ¬ (0 < bk (D.target.leftDir j) v ∧ 0 < g v) := by
    rintro v ⟨h1, h2⟩
    have h3 := hinS (-v) (by rw [map_neg]; linarith)
    rw [crossL_apply] at h1
    rw [hnegcross] at h3
    linarith
  obtain ⟨c₁, hc₁, hgT⟩ := dy (bk ((D.tile e.1).leftDir e.2)) g
    (jf ((D.tile e.1).leftDir_ne_zero e.2)) hg hdisjT
  obtain ⟨c₂, hc₂, hgS⟩ := dy (bk (D.target.leftDir j)) g
    (jf (D.target.leftDir_ne_zero j)) hg hdisjS
  have hc₂ne : c₂ ≠ 0 := ne_of_lt hc₂
  have hprop : D.target.leftDir j = (c₁ / c₂) • (D.tile e.1).leftDir e.2 := by
    have hzero : ∀ v, aj (D.target.leftDir j - (c₁ / c₂) • (D.tile e.1).leftDir e.2) v = 0 := by
      intro v
      have e1 := hgT v
      have e2 := hgS v
      rw [crossL_apply] at e1 e2
      have hrel : aj (D.target.leftDir j) v = (c₁ / c₂) * aj ((D.tile e.1).leftDir e.2) v := by
        rw [div_mul_eq_mul_div, eq_div_iff hc₂ne]
        linear_combination e1 - e2
      simp only [aj, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hrel ⊢
      linear_combination hrel
    exact sub_eq_zero.mp (fq hzero)
  have hpos : 0 < c₁ / c₂ := div_pos_of_neg_of_neg hc₁ hc₂
  have hunit := ado hpos ((D.tile e.1).leftDir_ne_zero e.2) hprop
  apply Subtype.ext
  show ‖(D.tile e.1).leftDir e.2‖⁻¹ • (D.tile e.1).leftDir e.2
    = ‖D.target.leftDir j‖⁻¹ • D.target.leftDir j
  exact hunit.symm
end Erdos634.Geometry
end
section
open scoped Classical
namespace Erdos634.Geometry
noncomputable def fz : ah ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
theorem adq (v : ah) : fz v = (v 0 : ℂ) + (v 1 : ℂ) * Complex.I :=
  Complex.orthonormalBasisOneI_repr_symm_apply v
theorem ajt (v : ah) : (fz v).re = v 0 := by simp [adq]
theorem aju (v : ah) : (fz v).im = v 1 := by simp [adq]
theorem ml {v : ah} (hv : v ≠ 0) : fz v ≠ 0 := by
  intro h
  apply hv
  exact fz.injective (h.trans (map_zero fz).symm)
theorem ajv (u v : ah) :
    (fz v / fz u).im = aj u v / Complex.normSq (fz u) := by
  rw [Complex.div_im, ajt, ajt, aju, aju]
  unfold aj
  ring
theorem aiu {u v : ah} (hu : u ≠ 0) (hv : v ≠ 0) (hc : 0 < aj u v) :
    ((Complex.arg (fz v) : ℝ) : Real.Angle)
      = (Complex.arg (fz u) : Real.Angle)
        + ((InnerProductGeometry.angle u v : ℝ) : Real.Angle) := by
  have hu' := ml hu
  have hv' := ml hv
  have him : 0 ≤ (fz v / fz u).im := by
    rw [ajv]
    exact div_nonneg hc.le (Complex.normSq_nonneg _)
  have h1 : InnerProductGeometry.angle (fz u) (fz v) = InnerProductGeometry.angle u v :=
    fz.toLinearIsometry.angle_map u v
  have hang : InnerProductGeometry.angle u v = Complex.arg (fz v / fz u) := by
    rw [← h1, InnerProductGeometry.angle_comm, Complex.angle_eq_abs_arg hv' hu',
      abs_of_nonneg (Complex.arg_nonneg_iff.mpr him)]
  rw [hang, Complex.arg_div_coe_angle hv' hu']
  abel
noncomputable def Dir.angle (d : Dir) : Real.Angle := (Complex.arg (fz d.1) : Real.Angle)
theorem Dir.ne_zero (d : Dir) : d.1 ≠ 0 := by
  intro h
  have h2 := d.2
  rw [h, norm_zero] at h2
  norm_num at h2
theorem Dir.ahf (d : Dir) :
    (Dir.neg d).angle = d.angle + ((Real.pi : ℝ) : Real.Angle) := by
  unfold Dir.angle
  have h : fz (Dir.neg d).1 = - fz d.1 := map_neg fz d.1
  rw [h, Complex.arg_neg_coe_angle (ml d.ne_zero)]
theorem Tri.jg (T : Tri) (k : Fin 3) :
    (T.leftUnit k).angle = (Complex.arg (fz (T.leftDir k)) : Real.Angle) := by
  unfold Dir.angle
  show ((Complex.arg (fz (‖T.leftDir k‖⁻¹ • T.leftDir k)) : ℝ) : Real.Angle) = _
  rw [map_smul, Complex.real_smul,
    Complex.arg_real_mul _ (inv_pos.mpr (norm_pos_iff.mpr (T.leftDir_ne_zero k)))]
noncomputable def Tri.angleAt (T : Tri) (k : Fin 3) : ℝ :=
  ak (T.pts (k + 1)) (T.pts k) (T.pts (k + 2))
noncomputable def Tri.oppLen (T : Tri) (k : Fin 3) : ℝ := dist (T.pts (k + 1)) (T.pts (k + 2))
theorem Tri.angleAt_sum (T : Tri) : T.angleAt 0 + T.angleAt 1 + T.angleAt 2 = Real.pi := by
  have h := aex T
  unfold Tri.angleAt
  simp only [show (0:Fin 3) + 1 = 1 from rfl, show (0:Fin 3) + 2 = 2 from rfl,
    show (1:Fin 3) + 1 = 2 from rfl, show (1:Fin 3) + 2 = 0 from rfl,
    show (2:Fin 3) + 1 = 0 from rfl, show (2:Fin 3) + 2 = 1 from rfl]
  exact h
theorem Tri.zo (T : Tri) (k : Fin 3) :
    Real.pi - T.angleAt (k + 1)
      = InnerProductGeometry.angle (T.pts (k + 1) - T.pts k) (T.pts (k + 2) - T.pts (k + 1)) := by
  have h1 : k + 1 + 1 = k + 2 := by fin_cases k <;> rfl
  have h2 : k + 1 + 2 = k := by fin_cases k <;> rfl
  unfold Tri.angleAt ak EuclideanGeometry.angle
  rw [h1, h2]
  simp only [vsub_eq_sub]
  rw [InnerProductGeometry.angle_comm,
    show T.pts k - T.pts (k + 1) = -(T.pts (k + 1) - T.pts k) by abel,
    InnerProductGeometry.angle_neg_left]
  ring
theorem Tri.qz (T : Tri) (k : Fin 3) :
    aj (T.pts (k + 1) - T.pts k) (T.pts (k + 2) - T.pts (k + 1)) = T.det := by
  have h := T.abi k
  have e : T.pts (k + 2) - T.pts (k + 1) = (T.pts (k + 2) - T.pts k) - (T.pts (k + 1) - T.pts k) := by
    abel
  rw [e, mz, h, cross_self, sub_zero]
theorem Tri.zq (T : Tri) (hT : 0 < T.det) (k : Fin 3) :
    (T.leftUnit (k + 1)).angle
      = (T.leftUnit k).angle + ((Real.pi - T.angleAt (k + 1) : ℝ) : Real.Angle) := by
  have h1 : k + 1 + 1 = k + 2 := by fin_cases k <;> rfl
  have hk : T.leftDir k = T.pts (k + 1) - T.pts k := by unfold Tri.leftDir; rw [if_pos hT]
  have hk1 : T.leftDir (k + 1) = T.pts (k + 2) - T.pts (k + 1) := by
    unfold Tri.leftDir; rw [if_pos hT, h1]
  rw [Tri.jg, Tri.jg, T.zo k, hk, hk1]
  refine aiu ?_ ?_ ?_
  · rw [← hk]; exact T.leftDir_ne_zero k
  · rw [← hk1]; exact T.leftDir_ne_zero (k + 1)
  · rw [T.qz k]; exact hT
theorem Tri.zr (T : Tri) (hT : T.det < 0) (k : Fin 3) :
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
  rw [Tri.jg, Tri.jg, T.zo k, hk, hk1, hang]
  refine aiu ?_ ?_ ?_
  · rw [← hk1]; exact T.leftDir_ne_zero (k + 1)
  · rw [← hk]; exact T.leftDir_ne_zero k
  · have hc := T.qz k
    simp only [aj, PiLp.neg_apply] at hc ⊢
    linarith
end Erdos634.Geometry
end
section
namespace Erdos634.TriLawSin
open Erdos634.Geometry Erdos634.TilePlacement
theorem bv (T : Tri) (j : Fin 3) :
    Real.sin (angleAt T (j + 1)) * acc T j
      = Real.sin (angleAt T j) * acc T (j + 1) := by
  fin_cases j
  · simpa [angleAt, acc, ak, EuclideanGeometry.angle_comm] using
      EuclideanGeometry.law_sin (T.pts 0) (T.pts 1) (T.pts 2)
  · simpa [angleAt, acc, ak, EuclideanGeometry.angle_comm] using
      EuclideanGeometry.law_sin (T.pts 1) (T.pts 2) (T.pts 0)
  · simpa [angleAt, acc, ak, EuclideanGeometry.angle_comm] using
      EuclideanGeometry.law_sin (T.pts 2) (T.pts 0) (T.pts 1)
end Erdos634.TriLawSin
end
section
open scoped Classical
namespace Erdos634.Geometry.Row3.RP
open Real Erdos634.Geometry Erdos634.Geometry.Row3
theorem gv (T : Tri) (k : Fin 3) : 0 < T.oppLen k := by
  unfold Tri.oppLen
  apply dist_pos.mpr
  intro h
  have := T.indep.injective h
  revert this; fin_cases k <;> decide
theorem wm (T : Tri) :
    |T.det| = T.oppLen 1 * T.oppLen 2 * Real.sin (T.angleAt 0) := by
  have hang : T.angleAt 0
      = InnerProductGeometry.angle (T.pts 1 - T.pts 0) (T.pts 2 - T.pts 0) := rfl
  have h1 : T.oppLen 1 = ‖T.pts 2 - T.pts 0‖ := by
    show dist (T.pts 2) (T.pts 0) = _; rw [dist_eq_norm]
  have h2 : T.oppLen 2 = ‖T.pts 1 - T.pts 0‖ := by
    show dist (T.pts 0) (T.pts 1) = _; rw [dist_comm, dist_eq_norm]
  have hsin := InnerProductGeometry.sin_angle_mul_norm_mul_norm (T.pts 1 - T.pts 0)
    (T.pts 2 - T.pts 0)
  have hid : inner ℝ (T.pts 1 - T.pts 0) (T.pts 1 - T.pts 0)
        * inner ℝ (T.pts 2 - T.pts 0) (T.pts 2 - T.pts 0)
      - inner ℝ (T.pts 1 - T.pts 0) (T.pts 2 - T.pts 0)
        * inner ℝ (T.pts 1 - T.pts 0) (T.pts 2 - T.pts 0) = T.det ^ 2 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]
    unfold Tri.det; ring
  rw [← Real.sqrt_sq_eq_abs, ← hid, ← hsin, hang, h1, h2]
  ring
theorem dr {N : ℕ} (D : CongruentDissection N) :
    |D.target.det| = N * |D.model.det| := by
  have hdt : ∀ T : Tri, Erdos634.AreaDet.ug T = T.det := fun T => by
    rw [Erdos634.AreaDet.adx]; unfold Tri.det; ring
  have hv := Erdos634.CongruentArea.kd D
  rw [Erdos634.AreaDet.cq, Erdos634.AreaDet.cq, hdt, hdt] at hv
  set S := MeasureTheory.volume Erdos634.AreaDet.cf
  have hB : ENNReal.ofReal |D.model.det| ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact abs_pos.mpr D.model.det_ne_zero
  have hS0 : S ≠ 0 := by
    have hp := D.model.volume_pos
    rw [Erdos634.AreaDet.cq, hdt] at hp
    change 0 < ENNReal.ofReal |D.model.det| * S at hp
    intro h; rw [h, mul_zero] at hp; exact lt_irrefl _ hp
  have hST : S ≠ ⊤ := by
    have hf := D.model.aap
    rw [Erdos634.AreaDet.cq, hdt] at hf
    change ENNReal.ofReal |D.model.det| * S ≠ ⊤ at hf
    intro h; apply hf; rw [h]; exact ENNReal.mul_top hB
  have hpos : 0 < S.toReal := ENNReal.toReal_pos hS0 hST
  have hr := congrArg ENNReal.toReal hv
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_natCast] at hr
  have : (|D.target.det| - N * |D.model.det|) * S.toReal = 0 := by linear_combination hr
  have := (mul_eq_zero.mp this).resolve_right hpos.ne'
  linarith
end Erdos634.Geometry.Row3.RP
end
section
namespace Erdos634.EdgeWordConversion
open Erdos634.Geometry
variable {N : ℕ}
noncomputable def pg (D : CongruentDissection N) : Fin 3 → ℝ :=
  fun i => dist (D.model.pts i) (D.model.pts (i + 1))
theorem xx (T : Erdos634.Geometry.Tri) (i i' : Fin 3) (hii' : i ≠ i') :
    ∃ k : Fin 3, dist (T.pts i) (T.pts i') = dist (T.pts k) (T.pts (k + 1)) := by
  fin_cases i <;> fin_cases i' <;> simp_all
  · exact ⟨0, rfl⟩
  · exact ⟨2, dist_comm _ _⟩
  · exact ⟨0, dist_comm _ _⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨1, dist_comm _ _⟩
theorem ahy (j : Fin 3) : j ≠ j + 1 := by
  fin_cases j <;> decide
theorem pk (D : CongruentDissection N) (e : Fin N × Fin 3) :
    ∃ i : Fin 3, dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) = pg D i := by
  have hne : e.2 ≠ e.2 + 1 := ahy e.2
  obtain ⟨i, i', hii', hdist⟩ :=
    wk (D.tiles_congruent e.1).symm e.2 (e.2 + 1) hne
  obtain ⟨k, hk⟩ := xx D.model i i' hii'
  exact ⟨k, hdist.trans hk⟩
theorem wq (D : CongruentDissection N) (j : Fin N) (k : Fin 3) :
    dist ((D.tile j).pts k) ((D.tile j).pts (k + 1)) = pg D 0
    ∨ dist ((D.tile j).pts k) ((D.tile j).pts (k + 1)) = pg D 1
    ∨ dist ((D.tile j).pts k) ((D.tile j).pts (k + 1)) = pg D 2 := by
  obtain ⟨i, hi⟩ := pk D (j, k)
  fin_cases i
  · exact Or.inl hi
  · exact Or.inr (Or.inl hi)
  · exact Or.inr (Or.inr hi)
theorem aai (D : CongruentDissection N) (i : Fin 3) :
    ∃ P Q R : ℕ,
      (P : ℝ) * pg D 0 + (Q : ℝ) * pg D 1 + (R : ℝ) * pg D 2
        = dist (D.target.pts i) (D.target.pts (i + 1)) ∧ P + Q + R ≤ 3 * N :=
  D.toDissection.side_walk_abc i _ _ _ (wq D)
end Erdos634.EdgeWordConversion
end
section
open scoped Classical
namespace Erdos634.Geometry
variable {N : ℕ}
theorem CongruentDissection.sideLen_eq_oppLen (D : CongruentDissection N) (i : Fin 3) :
    Erdos634.EdgeWordConversion.pg D i = D.model.oppLen (i + 2) := by
  unfold Erdos634.EdgeWordConversion.pg Tri.oppLen
  fin_cases i <;> rfl
theorem CongruentDissection.oppLen_word (D : CongruentDissection N) (j : Fin 3) :
    ∃ n : Fin 3 → ℕ, D.target.oppLen j = ∑ k, (n k : ℝ) * D.model.oppLen k := by
  obtain ⟨P, Q, R, h, -⟩ := Erdos634.EdgeWordConversion.aai D (j + 1)
  rw [D.sideLen_eq_oppLen, D.sideLen_eq_oppLen, D.sideLen_eq_oppLen] at h
  refine ⟨![Q, R, P], ?_⟩
  have hj : D.target.oppLen j = dist (D.target.pts (j + 1)) (D.target.pts (j + 1 + 1)) := by
    unfold Tri.oppLen
    rw [show j + 1 + 1 = j + 2 by fin_cases j <;> rfl]
  rw [hj, ← h, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  rw [show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 2 = 1 from rfl]
  ring
end Erdos634.Geometry
end
section
namespace Erdos634.RouteOneVertexKill
open Erdos634.Geometry
theorem qv (T : Tri) (j : Fin 3) :
    ak (T.pts (j + 1)) (T.pts j) (T.pts (j + 2)) < Real.pi := by
  rw [Erdos634.Geometry.ak]
  rcases lt_or_eq_of_le (EuclideanGeometry.angle_le_pi
    (T.pts (j + 1)) (T.pts j) (T.pts (j + 2))) with h | h
  · exact h
  · exfalso
    have hcol : Collinear ℝ ({T.pts (j + 1), T.pts j, T.pts (j + 2)} : Set ah) :=
      EuclideanGeometry.collinear_of_angle_eq_pi h
    have hidx : ∀ i j : Fin 3, i = j ∨ i = j + 1 ∨ i = j + 2 := by decide
    have hsub : Set.range T.pts ⊆ ({T.pts (j + 1), T.pts j, T.pts (j + 2)} : Set ah) := by
      rintro _ ⟨i, rfl⟩
      have := hidx i j
      rcases this with rfl | rfl | rfl <;> simp
    have hrange : Collinear ℝ (Set.range T.pts) := hcol.subset hsub
    exact (affineIndependent_iff_not_collinear.mp T.indep) hrange
end Erdos634.RouteOneVertexKill
end
section
namespace Erdos634.Geometry.CaseA.LemmaV
open Erdos634.Geometry
theorem jm (T : Tri) (k : Fin 3) : 0 < T.angleAt k := Erdos634.MarchFlank.mx T k
theorem fc (T : Tri) (k : Fin 3) : T.angleAt k < Real.pi :=
  Erdos634.RouteOneVertexKill.qv T k
theorem lj (T : Tri) (j : Fin 3) :
    Real.sin (T.angleAt (j + 1)) * T.oppLen j = Real.sin (T.angleAt j) * T.oppLen (j + 1) :=
  Erdos634.TriLawSin.bv T j
theorem lb {n : ℕ} (hn : 0 < n) {u : ℕ} {x : ℝ} (hx : x = u * Real.pi / n) (h0 : 0 < x)
    (hπ : x < Real.pi) : 0 < u ∧ u < n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp := Real.pi_pos
  rw [hx] at h0 hπ
  constructor
  · have : (0 : ℝ) < u := by
      by_contra hc; push Not at hc
      have : (u : ℝ) * Real.pi / n ≤ 0 := div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hc hp.le) hn'.le
      linarith
    exact_mod_cast this
  · rw [div_lt_iff₀ hn'] at hπ
    have : (u : ℝ) < n := by nlinarith
    exact_mod_cast this
theorem adw {N : ℕ} (D : CongruentDissection N) {n : ℕ} (hn : 0 < n) (a : Fin 3 → ℕ)
    (ha : ∀ k, D.model.angleAt k = a k * Real.pi / n) (k : Fin 3) :
    ∃ u : ℕ, D.target.angleAt k = u * Real.pi / n := by
  classical
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hcorners : ∀ (i : Fin N) (j : Fin 3),
      ak ((D.tile i).pts (j + 1)) ((D.tile i).pts j) ((D.tile i).pts (j + 2))
        ∈ ({D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2} : Finset ℝ) := by
    intro i j
    obtain ⟨k', hk'⟩ := jz (D.tiles_congruent i).symm j
    rw [hk']
    show D.model.angleAt k' ∈ _
    fin_cases k' <;> simp
  have hval : ∀ i, ∃ u : ℕ, (D.tile i).localAngle (D.target.pts k) = u * Real.pi / n := by
    intro i
    have hm := Erdos634.VertexFigureReal.uw D.toDissection _ _ _ hcorners
      (D.target.pts k) i
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h | h | h | h <;> rw [h]
    · exact ⟨a 0, ha 0⟩
    · exact ⟨a 1, ha 1⟩
    · exact ⟨a 2, ha 2⟩
    · exact ⟨n, by field_simp⟩
    · exact ⟨2 * n, by push_cast; field_simp⟩
    · exact ⟨0, by simp⟩
  choose u hu using hval
  refine ⟨∑ i, u i, ?_⟩
  have hs := D.toDissection.sum_localAngle_eq (D.target.pts k)
  rw [D.target.localAngle_vertex k] at hs
  show ak _ _ _ = _
  rw [← hs, Finset.sum_congr rfl (fun i _ => hu i)]
  push_cast
  rw [Finset.sum_mul, Finset.sum_div]
theorem apt {N : ℕ} (D : CongruentDissection N) :
    ∃ c : Fin 3 → ℕ,
      (N : ℝ) * Real.sin (D.model.angleAt 0) * Real.sin (D.model.angleAt 1) *
        Real.sin (D.model.angleAt 2) * Real.sin (D.target.angleAt 0)
      = (∑ k, (c k : ℝ) * Real.sin (D.model.angleAt k)) ^ 2 *
        Real.sin (D.target.angleAt 1) * Real.sin (D.target.angleAt 2) := by
  obtain ⟨c, hc⟩ := D.oppLen_word 0
  refine ⟨c, ?_⟩
  set M := D.model; set T := D.target
  have sp : ∀ (U : Tri) k, 0 < Real.sin (U.angleAt k) := fun U k =>
    Real.sin_pos_of_pos_of_lt_pi (jm U k) (fc U k)
  have hM0 := lj M 0; have hM1 := lj M 1
  have hT0 := lj T 0; have hT1 := lj T 1
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl] at hM0 hM1 hT0 hT1
  have harea := Row3.RP.dr D
  rw [Row3.RP.wm, Row3.RP.wm] at harea
  rw [Fin.sum_univ_three] at hc ⊢
  set a0 := Real.sin (M.angleAt 0); set a1 := Real.sin (M.angleAt 1)
  set a2 := Real.sin (M.angleAt 2)
  set b0 := Real.sin (T.angleAt 0); set b1 := Real.sin (T.angleAt 1)
  set b2 := Real.sin (T.angleAt 2)
  have ha1 : 0 < a1 := sp M 1
  have hb0 : 0 < b0 := sp T 0; have hb1 : 0 < b1 := sp T 1
  set m0 := M.oppLen 0; set m1 := M.oppLen 1; set m2 := M.oppLen 2
  set t0 := T.oppLen 0; set t1 := T.oppLen 1; set t2 := T.oppLen 2
  set X := (c 0 : ℝ) * a0 + c 1 * a1 + c 2 * a2 with hX
  have hm0 : 0 < m0 := Row3.RP.gv M 0
  have f1 : a2 * m0 = a0 * m2 := by
    apply mul_left_cancel₀ ha1.ne'
    linear_combination a2 * hM0 + a0 * hM1
  have g2 : b2 * t0 = b0 * t2 := by
    apply mul_left_cancel₀ hb1.ne'
    linear_combination b2 * hT0 + b0 * hT1
  have f2 : m0 * X = a0 * t0 := by
    rw [hX, hc]; linear_combination (c 1 : ℝ) * hM0 + (c 2 : ℝ) * f1
  have key : (m0 ^ 2 * b0) * ((N : ℝ) * a0 * a1 * a2 * b0 - X ^ 2 * b1 * b2) = 0 := by
    linear_combination (-(X * m0 + a0 * t0) * b1 * b2 * b0) * f2
      - (a0 ^ 2 * b0 * b2 * t0) * hT0 - (a0 ^ 2 * b0 * b0 * t1) * g2
      - (a0 ^ 2 * b0 ^ 2) * harea + ((N : ℝ) * a0 * b0 ^ 2 * a0 * m2) * hM0
      + ((N : ℝ) * a0 * b0 ^ 2 * a1 * m0) * f1
  have := (mul_eq_zero.mp key).resolve_left (by positivity)
  linarith
end Erdos634.Geometry.CaseA.LemmaV
end
section
open scoped Classical
namespace Erdos634.Geometry
end Erdos634.Geometry
end
section
open scoped Classical
namespace Erdos634.Geometry.A1Dir
open Erdos634.Geometry Set
noncomputable def H (n : ℕ) : AddSubgroup Real.Angle :=
  AddSubgroup.zmultiples (((Real.pi / n : ℝ)) : Real.Angle)
theorem agf (n a : ℕ) : ((a * Real.pi / n : ℝ) : Real.Angle) ∈ H n := by
  refine AddSubgroup.mem_zmultiples_iff.mpr ⟨(a : ℤ), ?_⟩
  rw [← Real.Angle.coe_zsmul, zsmul_eq_mul]
  congr 1
  push_cast
  ring
theorem ahx {n : ℕ} (hn : 0 < n) : ((Real.pi : ℝ) : Real.Angle) ∈ H n := by
  have h := agf n n
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rwa [show (n : ℝ) * Real.pi / n = Real.pi by field_simp] at h
theorem aja {n : ℕ} (hn : 0 < n) (T : Tri)
    (hT : ∀ k, ∃ a : ℕ, T.angleAt k = a * Real.pi / n) (k : Fin 3) :
    (T.leftUnit (k + 1)).angle - (T.leftUnit k).angle ∈ H n := by
  obtain ⟨a, ha⟩ := hT (k + 1)
  have hmem : ((Real.pi - T.angleAt (k + 1) : ℝ) : Real.Angle) ∈ H n := by
    rw [Real.Angle.coe_sub, ha]
    exact sub_mem (ahx hn) (agf n a)
  rcases T.afy with h | h
  · rw [T.zq h k]
    simpa using hmem
  · rw [T.zr h k]
    simpa using neg_mem hmem
theorem agc {n : ℕ} (hn : 0 < n) (T : Tri)
    (hT : ∀ k, ∃ a : ℕ, T.angleAt k = a * Real.pi / n) (k : Fin 3) :
    (T.leftUnit k).angle - (T.leftUnit 0).angle ∈ H n := by
  have h01 : (T.leftUnit 1).angle - (T.leftUnit 0).angle ∈ H n := aja hn T hT 0
  have h12 : (T.leftUnit 2).angle - (T.leftUnit 1).angle ∈ H n := aja hn T hT 1
  have hk : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  rcases hk k with rfl | rfl | rfl
  · simp
  · exact h01
  · have := add_mem h12 h01
    rwa [sub_add_sub_cancel] at this
theorem zy (T : Tri) {x : ah} (hx : x ∈ T.carrier) (hv : ∀ m, x ≠ T.pts m) :
    (∀ i, 0 < T.basis.coord i x) ∨
      ∃ m, T.basis.coord m x = 0 ∧ ∀ j, j ≠ m → 0 < T.basis.coord j x := by
  rw [T.carrier_eq_nonneg_coord] at hx
  by_cases h : ∃ m, T.basis.coord m x = 0
  · obtain ⟨m, hm⟩ := h
    refine Or.inr ⟨m, hm, fun j hj => lt_of_le_of_ne (hx j) (fun h0 => ?_)⟩
    obtain ⟨p, hp⟩ := T.ek hj h0.symm hm
    exact hv p hp
  · push Not at h
    exact Or.inl fun i => lt_of_le_of_ne (hx i) (Ne.symm (h i))
theorem ez (T : Tri) {x : ah} (hpos : ∀ i, 0 < T.basis.coord i x) :
    x ∈ interior T.carrier := by
  obtain ⟨r, hr, hsub⟩ := T.ball_subset_of_pos hpos
  exact mem_interior.mpr ⟨_, hsub, Metric.isOpen_ball, Metric.mem_ball_self hr⟩
theorem km {N : ℕ} (D : Dissection N) {i j : Fin N} (hij : i ≠ j) {x : ah}
    (hxi : x ∈ interior (D.tile i).carrier) (hxj : x ∈ (D.tile j).carrier) : False := by
  have hcl : (D.tile j).carrier ⊆ closure (interior (D.tile j).carrier) := by
    rw [(D.tile j).convex.closure_interior_eq_closure_of_nonempty_interior
      (D.tile j).interior_nonempty]
    exact subset_closure
  obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.mp (hcl hxj) _ isOpen_interior hxi
  exact Set.disjoint_left.mp (D.interiors_disjoint hij) hy1 hy2
theorem ahw {N : ℕ} (D : Dissection N) {i j : Fin N} (hij : i ≠ j) {x : ah}
    (hxi : x ∈ (D.tile i).carrier) (hxj : x ∈ (D.tile j).carrier) (hxv : x ∉ D.bw) :
    ∃ k k', (D.tile j).leftUnit k' = Dir.neg ((D.tile i).leftUnit k) := by
  have hnv := D.gg hxv
  rcases zy _ hxi (hnv i) with hp | ⟨m, hm, ho⟩
  · exact (km D hij (ez _ hp) hxj).elim
  rcases zy _ hxj (hnv j) with hp' | ⟨m', hm', ho'⟩
  · exact (km D hij.symm (ez _ hp') hxi).elim
  exact ⟨m + 1, m' + 1, D.ahs hij hm ho hm' ho'⟩
theorem agh {N : ℕ} (D : Dissection N) {i : Fin N} {x : ah}
    (hxi : x ∈ (D.tile i).carrier) (hxv : x ∉ D.bw)
    (hxint : x ∉ interior D.target.carrier) :
    ∃ k j, (D.tile i).leftUnit k = D.target.leftUnit j := by
  have hnv := D.gg hxv
  rcases zy _ hxi (hnv i) with hp | ⟨m, hm, ho⟩
  · exact absurd (interior_mono (bh D i) (ez _ hp)) hxint
  have hxe : x ∈ D.anb (i, m + 1) := (D.tile i).mem_edge_of_coord_zero hm ho
  rcases D.ku (i, m + 1) hxe (hnv i _) (hnv i _) with h | ⟨j, hj⟩
  · exact absurd h hxint
  · have h2 := D.aht hj
    unfold Dissection.apr at h2
    exact ⟨_, _, h2⟩
theorem aek {N : ℕ} (D : CongruentDissection N) {n : ℕ} (a : Fin 3 → ℕ)
    (ha : ∀ k, D.model.angleAt k = a k * Real.pi / n) (i : Fin N) (k : Fin 3) :
    ∃ b : ℕ, (D.tile i).angleAt k = b * Real.pi / n := by
  obtain ⟨k', hk'⟩ := jz (D.tiles_congruent i).symm k
  refine ⟨a k', ?_⟩
  have h := ha k'
  unfold Tri.angleAt at h ⊢
  rw [hk']
  exact h
theorem ajc {n : ℕ} (hn : 0 < n) (T : Tri)
    (hT : ∀ k, ∃ a : ℕ, T.angleAt k = a * Real.pi / n) (θ : Real.Angle) (k : Fin 3) :
    (T.leftUnit k).angle - θ ∈ H n ↔ (T.leftUnit 0).angle - θ ∈ H n := by
  have hl := agc hn T hT k
  constructor
  · intro h
    have := sub_mem h hl
    rwa [sub_sub_sub_cancel_left] at this
  · intro h
    have := add_mem hl h
    rwa [sub_add_sub_cancel] at this
theorem ajb : 1 < Module.rank ℝ ah := by
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace]
  norm_num
theorem agd {N : ℕ} (D : CongruentDissection N) {n : ℕ} (hn : 0 < n)
    (a : Fin 3 → ℕ) (ha : ∀ k, D.model.angleAt k = a k * Real.pi / n) (i : Fin N) :
    ((D.tile i).leftUnit 0).angle - (D.target.leftUnit 0).angle ∈ H n := by
  set θ₀ := (D.target.leftUnit 0).angle with hθ₀
  have htile := aek D a ha
  have htgt : ∀ j, (D.target.leftUnit j).angle - θ₀ ∈ H n :=
    agc hn D.target (CaseA.LemmaV.adw D hn a ha)
  let good : Fin N → Prop := fun i => ((D.tile i).leftUnit 0).angle - θ₀ ∈ H n
  have hedge : ∀ i k, ((D.tile i).leftUnit k).angle - θ₀ ∈ H n ↔ good i :=
    fun i k => ajc hn (D.tile i) (htile i) θ₀ k
  by_contra hbad0
  let U : Set ah := ⋃ i ∈ {i | ¬ good i}, (D.tile i).carrier
  let W : Set ah := (⋃ i ∈ {i | good i}, (D.tile i).carrier) ∪ (interior D.target.carrier)ᶜ
  have hUc : IsClosed U :=
    (Set.toFinite _).isClosed_biUnion fun i _ => (D.tile i).isCompact.isClosed
  have hWc : IsClosed W :=
    ((Set.toFinite _).isClosed_biUnion fun i _ => (D.tile i).isCompact.isClosed).union
      isOpen_interior.isClosed_compl
  have hcov : (D.bw)ᶜ ⊆ U ∪ W := by
    intro x _
    by_cases hx : x ∈ interior D.target.carrier
    · have hx' : x ∈ ⋃ i, (D.tile i).carrier := by
        rw [D.covers]; exact interior_subset hx
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx'
      by_cases hg : good j
      · exact Or.inr (Or.inl (Set.mem_biUnion (x := j) hg hj))
      · exact Or.inl (Set.mem_biUnion (x := j) hg hj)
    · exact Or.inr (Or.inr hx)
  have hconn : IsPreconnected (D.bw)ᶜ :=
    (D.fg.countable.isConnected_compl_of_one_lt_rank ajb).isPreconnected
  have hUne : ((D.bw)ᶜ ∩ U).Nonempty := by
    have hns : ¬ (D.tile i).carrier ⊆ D.bw := fun h =>
      (D.tile i).volume_pos.ne'
        (MeasureTheory.measure_mono_null h (D.fg.countable.measure_zero _))
    obtain ⟨x, hx, hxv⟩ := Set.not_subset.mp hns
    exact ⟨x, hxv, Set.mem_biUnion (x := i) hbad0 hx⟩
  have hWne : ((D.bw)ᶜ ∩ W).Nonempty := by
    have hK : IsCompact (D.target.carrier ∪ D.bw) :=
      D.target.isCompact.union D.fg.isCompact
    obtain ⟨x, hx⟩ : (D.target.carrier ∪ D.bw)ᶜ.Nonempty := by
      rw [Set.nonempty_compl]
      intro h
      rw [h] at hK
      exact noncompact_univ ah hK
    exact ⟨x, fun h => hx (Or.inr h), Or.inr fun hi => hx (Or.inl (interior_subset hi))⟩
  obtain ⟨x, hxv, hxU, hxW⟩ := isPreconnected_closed_iff.mp hconn U W hUc hWc hcov hUne hWne
  obtain ⟨i', hi', hxi⟩ := Set.mem_iUnion₂.mp hxU
  rcases hxW with hA | hB
  · obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp hA
    have hij : i' ≠ j := fun h => hi' (h ▸ hj)
    obtain ⟨k, k', hkk⟩ := ahw D.toDissection hij hxi hxj hxv
    have h1 := (hedge j k').mpr hj
    rw [hkk, Dir.ahf] at h1
    apply hi'
    rw [← hedge i' k]
    have := sub_mem h1 (ahx hn)
    convert this using 1
    abel
  · obtain ⟨k, j, hkj⟩ := agh D.toDissection hxi hxv hB
    apply hi'
    rw [← hedge i' k, hkj]
    exact htgt j
theorem agg {N : ℕ} (D : CongruentDissection N) {n : ℕ} (hn : 0 < n)
    (a : Fin 3 → ℕ) (ha : ∀ k, D.model.angleAt k = a k * Real.pi / n) (i : Fin N) (k : Fin 3) :
    ((D.tile i).leftUnit k).angle - (D.target.leftUnit 0).angle ∈ H n :=
  (ajc hn (D.tile i) (aek D a ha i) _ k).mpr (agd D hn a ha i)
end Erdos634.Geometry.A1Dir
end
section
open scoped Classical
namespace Erdos634.Geometry.A1Pos
open Erdos634.Geometry Set
variable {N : ℕ}
noncomputable def jn (D : Dissection N) (L : AddSubgroup ah) (k : Fin N) : ah ⧸ L :=
  ((D.tile k).pts 0 : ah ⧸ L)
theorem lm (D : Dissection N) (L : AddSubgroup ah)
    (hL : ∀ k (m : Fin 3), (D.tile k).pts (m + 1) - (D.tile k).pts m ∈ L) (k : Fin N) (m : Fin 3) :
    ((D.tile k).pts m : ah ⧸ L) = jn D L k := by
  unfold jn
  rw [QuotientAddGroup.eq]
  have h0 := hL k 0
  have h1 := hL k 1
  have h2 := hL k 2
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl] at h0 h1 h2
  fin_cases m
  · simp
  · have := neg_mem h0
    simpa [neg_sub, sub_eq_neg_add] using this
  · have := h2
    simpa [sub_eq_neg_add] using this
theorem zx {d : ah} (hd : d ≠ 0) :
    0 < aj d (EuclideanSpace.single 0 (-(d 1)) + EuclideanSpace.single 1 (d 0)) := by
  have hval : aj d (EuclideanSpace.single 0 (-(d 1)) + EuclideanSpace.single 1 (d 0))
      = d 0 * d 0 + d 1 * d 1 := by
    simp [aj]
  rw [hval]
  by_contra hle
  push Not at hle
  have h0 : d 0 = 0 := by nlinarith [mul_self_nonneg (d 0), mul_self_nonneg (d 1)]
  have h1 : d 1 = 0 := by nlinarith [mul_self_nonneg (d 0), mul_self_nonneg (d 1)]
  apply hd
  ext i
  fin_cases i
  · simpa using h0
  · simpa using h1
theorem aat (D : Dissection N) {i j : Fin N} (hij : i ≠ j) {x : ah}
    (hxi : x ∈ (D.tile i).carrier) (hxj : x ∈ (D.tile j).carrier) (hxv : x ∉ D.bw) :
    ∃ m m', (D.tile i).basis.coord m x = 0 ∧ (∀ l, l ≠ m → 0 < (D.tile i).basis.coord l x) ∧
      (D.tile j).basis.coord m' x = 0 ∧ (∀ l, l ≠ m' → 0 < (D.tile j).basis.coord l x) := by
  have hnv := D.gg hxv
  rcases A1Dir.zy _ hxi (hnv i) with hp | ⟨m, hm, ho⟩
  · exact (A1Dir.km D hij (A1Dir.ez _ hp) hxj).elim
  rcases A1Dir.zy _ hxj (hnv j) with hp' | ⟨m', hm', ho'⟩
  · exact (A1Dir.km D hij.symm (A1Dir.ez _ hp') hxi).elim
  exact ⟨m, m', hm, ho, hm', ho'⟩
theorem afa (D : Dissection N) {i j : Fin N} (hij : i ≠ j) {x : ah}
    (hxi : x ∈ (D.tile i).carrier) (hxj : x ∈ (D.tile j).carrier) (hxv : x ∉ D.bw) :
    x ∈ interior D.target.carrier := by
  by_contra hx
  have hnv := D.gg hxv
  obtain ⟨m, m', hm, ho, hm', ho'⟩ := aat D hij hxi hxj hxv
  have hxe : x ∈ D.anb (i, m + 1) := (D.tile i).mem_edge_of_coord_zero hm ho
  rcases D.ku (i, m + 1) hxe (hnv i _) (hnv i _) with h | ⟨j', hj'⟩
  · exact hx h
  set g := D.target.basis.coord (j' + 2) with hgdef
  have hg0 : g x = 0 := D.target.coord_eq_zero_of_mem_edge j' (hj' hxe)
  set w := (D.tile i).leftDir (m + 1) with hw
  have hw0 : w ≠ 0 := (D.tile i).leftDir_ne_zero _
  set v : ah := EuclideanSpace.single 0 (-(w 1)) + EuclideanSpace.single 1 (w 0) with hv
  have hv1 : 0 < aj w v := zx hw0
  obtain ⟨c, hc, hcw⟩ := D.fk hij hm ho hm' ho'
  have hv2 : 0 < aj ((D.tile j).leftDir (m' + 1)) (-v) := by
    rw [hcw, ← hw]
    have : aj (c • w) (-v) = -c * aj w v := by
      simp only [aj, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
      ring
    rw [this]
    exact mul_pos (neg_pos.mpr hc) hv1
  obtain ⟨ε₁, hε₁, h₁⟩ := (D.tile i).mem_interior_of_cross_pos hm ho hv1
  obtain ⟨ε₂, hε₂, h₂⟩ := (D.tile j).mem_interior_of_cross_pos hm' ho' hv2
  set ε := min ε₁ ε₂ / 2 with hε
  have hεpos : 0 < ε := by positivity
  have hε1 : ε < ε₁ := by have := min_le_left ε₁ ε₂; linarith
  have hε2 : ε < ε₂ := by have := min_le_right ε₁ ε₂; linarith
  have hy1 := interior_mono (bh D i) (h₁ ε hεpos hε1)
  have hy2 := interior_mono (bh D j) (h₂ ε hεpos hε2)
  have hp1 := D.target.interior_coord_pos hy1 (j' + 2)
  have hp2 := D.target.interior_coord_pos hy2 (j' + 2)
  have hg : ∀ u : ah, g (x + u) = g.linear u + g x := fun u => by
    rw [add_comm x u, ← vadd_eq_add, AffineMap.map_vadd, vadd_eq_add]
  rw [← hgdef, hg] at hp1 hp2
  have hsum : g.linear (ε • v) + g.linear (ε • -v) = 0 := by
    rw [smul_neg, map_neg, add_neg_cancel]
  linarith
section Line
variable (x w : ah)
noncomputable def wz : ℝ →ᵃ[ℝ] ah := AffineMap.lineMap x (x + w)
theorem pv (t : ℝ) : wz x w t = x + t • w := by
  simp [wz, AffineMap.lineMap_apply, add_comm]
variable {x w}
theorem lw (hw : w ≠ 0) : Function.Injective (wz x w) := by
  intro s t h
  rw [pv, pv] at h
  have h2 : (s - t) • w = 0 := by
    rw [sub_smul]
    exact sub_eq_zero.mpr (add_left_cancel h)
  rcases smul_eq_zero.mp h2 with h3 | h3
  · linarith [sub_eq_zero.mp h3]
  · exact absurd h3 hw
theorem aom (t : ℝ) : bk w (wz x w t) = bk w x := by
  rw [pv, map_add, map_smul, crossL_apply w w, cross_self, smul_zero, add_zero]
theorem ahu (hw : w ≠ 0) {y : ah} (hy : bk w y = bk w x) :
    ∃ t, wz x w t = y := by
  have h0 : aj w (y - x) = 0 := by
    rw [mz]
    simpa [crossL_apply] using sub_eq_zero.mpr hy
  obtain ⟨τ, hτ⟩ := fj hw h0
  exact ⟨τ, by rw [pv, ← hτ]; abel⟩
variable (x w)
noncomputable def par (y : ah) : ℝ :=
  if h : ∃ t, wz x w t = y then h.choose else 0
variable {x w}
theorem rx (hw : w ≠ 0) {y : ah} (hy : bk w y = bk w x) :
    wz x w (par x w y) = y := by
  have h := ahu hw hy
  unfold par
  rw [dif_pos h]
  exact h.choose_spec
variable (x w)
noncomputable def aP (D : Dissection N) (e : Fin N × Fin 3) : ℝ :=
  min (par x w ((D.tile e.1).pts e.2)) (par x w ((D.tile e.1).pts (e.2 + 1)))
noncomputable def bP (D : Dissection N) (e : Fin N × Fin 3) : ℝ :=
  max (par x w ((D.tile e.1).pts e.2)) (par x w ((D.tile e.1).pts (e.2 + 1)))
variable {x w}
theorem jh (hw : w ≠ 0) (D : Dissection N) {e : Fin N × Fin 3}
    (h1 : bk w ((D.tile e.1).pts e.2) = bk w x)
    (h2 : bk w ((D.tile e.1).pts (e.2 + 1)) = bk w x) (t : ℝ) :
    wz x w t ∈ (D.tile e.1).edge e.2 ↔ t ∈ Icc (aP x w D e) (bP x w D e) := by
  have hseg : (D.tile e.1).edge e.2 = wz x w '' segment ℝ (par x w ((D.tile e.1).pts e.2))
      (par x w ((D.tile e.1).pts (e.2 + 1))) := by
    rw [image_segment, rx hw h1, rx hw h2]
    rfl
  rw [hseg, (lw hw).mem_set_image, segment_eq_uIcc, aP, bP]
  rcases le_total (par x w ((D.tile e.1).pts e.2)) (par x w ((D.tile e.1).pts (e.2 + 1))) with h | h
  · rw [uIcc_of_le h, min_eq_left h, max_eq_right h]
  · rw [uIcc_of_ge h, min_eq_right h, max_eq_left h]
theorem ani (hw : w ≠ 0) (D : Dissection N) {e : Fin N × Fin 3}
    (h1 : bk w ((D.tile e.1).pts e.2) = bk w x)
    (h2 : bk w ((D.tile e.1).pts (e.2 + 1)) = bk w x) :
    aP x w D e < bP x w D e := by
  have hsucc : ∀ l : Fin 3, l ≠ l + 1 := by decide
  have hne : par x w ((D.tile e.1).pts e.2) ≠ par x w ((D.tile e.1).pts (e.2 + 1)) := by
    intro h
    have := congrArg (wz x w) h
    rw [rx hw h1, rx hw h2] at this
    exact hsucc e.2 ((D.tile e.1).indep.injective this)
  exact min_lt_max.mpr hne
theorem aka (hw : w ≠ 0) (D : Dissection N) (L : AddSubgroup ah)
    (hL : ∀ k (m : Fin 3), (D.tile k).pts (m + 1) - (D.tile k).pts m ∈ L) {e : Fin N × Fin 3}
    (h1 : bk w ((D.tile e.1).pts e.2) = bk w x)
    (h2 : bk w ((D.tile e.1).pts (e.2 + 1)) = bk w x) :
    ((wz x w (aP x w D e) : ah) : ah ⧸ L) = jn D L e.1 := by
  unfold aP
  rcases min_choice (par x w ((D.tile e.1).pts e.2)) (par x w ((D.tile e.1).pts (e.2 + 1)))
    with h | h <;> rw [h]
  · rw [rx hw h1, lm D L hL]
  · rw [rx hw h2, lm D L hL]
theorem apf (hw : w ≠ 0) (D : Dissection N) (L : AddSubgroup ah)
    (hL : ∀ k (m : Fin 3), (D.tile k).pts (m + 1) - (D.tile k).pts m ∈ L) {e : Fin N × Fin 3}
    (h1 : bk w ((D.tile e.1).pts e.2) = bk w x)
    (h2 : bk w ((D.tile e.1).pts (e.2 + 1)) = bk w x) :
    ((wz x w (bP x w D e) : ah) : ah ⧸ L) = jn D L e.1 := by
  unfold bP
  rcases max_choice (par x w ((D.tile e.1).pts e.2)) (par x w ((D.tile e.1).pts (e.2 + 1)))
    with h | h <;> rw [h]
  · rw [rx hw h1, lm D L hL]
  · rw [rx hw h2, lm D L hL]
theorem rl (hw : w ≠ 0) (D : Dissection N) (L : AddSubgroup ah)
    (hL : ∀ k (m : Fin 3), (D.tile k).pts (m + 1) - (D.tile k).pts m ∈ L)
    (g : ah →ₗ[ℝ] ℝ) (d : ℝ) (hg : g ≠ 0)
    (hon : ∀ e ∈ D.db g d, bk w ((D.tile e.1).pts e.2) = bk w x ∧
      bk w ((D.tile e.1).pts (e.2 + 1)) = bk w x) :
    IsChain (D.db g d) (aP x w D) (bP x w D)
      (fun t => ((wz x w t : ah) : ah ⧸ L)) where
  lt e he := ani hw D (hon e he).1 (hon e he).2
  disj e he e' he' hne := by
    have hle : ∀ {e}, e ∈ D.db g d → ∀ y ∈ (D.tile e.1).carrier, g y ≤ d := fun he =>
      Tri.carrier_subset_halfplane _ g d (Dissection.dl.mp he).2.2
    have hsub := D.gz g d hg hne (hle he) (hle he')
      (D.kt he) (D.kt he')
    intro s hs t ht
    have hs1 := (jh hw D (hon e he).1 (hon e he).2 s).mpr hs.1
    have hs2 := (jh hw D (hon e' he').1 (hon e' he').2 s).mpr hs.2
    have ht1 := (jh hw D (hon e he).1 (hon e he).2 t).mpr ht.1
    have ht2 := (jh hw D (hon e' he').1 (hon e' he').2 t).mpr ht.2
    exact lw hw (hsub ⟨hs1, hs2⟩ ⟨ht1, ht2⟩)
  cls e he := by
    rw [aka hw D L hL (hon e he).1 (hon e he).2, apf hw D L hL (hon e he).1 (hon e he).2]
theorem aix (hw : w ≠ 0) (D : Dissection N) (hx : x ∈ interior D.target.carrier)
    (g : ah →ₗ[ℝ] ℝ) (d : ℝ)
    (hon : ∀ e ∈ D.db g d, bk w ((D.tile e.1).pts e.2) = bk w x ∧
      bk w ((D.tile e.1).pts (e.2 + 1)) = bk w x)
    (g' : ah →ₗ[ℝ] ℝ) (d' : ℝ) (hg' : g' ≠ 0)
    (hon' : ∀ e ∈ D.db g' d', bk w ((D.tile e.1).pts e.2) = bk w x ∧
      bk w ((D.tile e.1).pts (e.2 + 1)) = bk w x)
    (hline : ∀ t, g' (wz x w t) = d') {p : ℝ} (hp : p < 0)
    (hcov : Icc p 0 ⊆ bx (D.db g d) (aP x w D) (bP x w D)) :
    Icc p 0 ⊆ bx (D.db g' d') (aP x w D) (bP x w D) := by
  have hmem : ∀ t ∈ Icc p 0, ∃ e ∈ D.db g d, wz x w t ∈ (D.tile e.1).edge e.2 := by
    intro t ht
    obtain ⟨e, he, hte⟩ := mem_iUnion₂.mp (hcov ht)
    exact ⟨e, he, (jh hw D (hon e he).1 (hon e he).2 t).mpr hte⟩
  have hx0 : wz x w 0 = x := by rw [pv, zero_smul, add_zero]
  have hne : wz x w p ≠ wz x w 0 := fun h => hp.ne (lw hw h)
  have hseg : segment ℝ (wz x w p) (wz x w 0) = wz x w '' Icc p 0 := by
    rw [← image_segment, segment_eq_Icc hp.le]
  have hoseg : openSegment ℝ (wz x w p) (wz x w 0) = wz x w '' Ioo p 0 := by
    rw [← image_openSegment, openSegment_eq_Ioo hp]
  have hS : segment ℝ (wz x w p) (wz x w 0) ⊆ {y | g' y = d'} := by
    rw [hseg]
    rintro _ ⟨t, -, rfl⟩
    exact hline t
  have hpT : wz x w p ∈ D.target.carrier := by
    obtain ⟨e, -, he⟩ := hmem p ⟨le_rfl, hp.le⟩
    exact bh D e.1 ((D.tile e.1).edge_subset_carrier e.2 he)
  have hint : openSegment ℝ (wz x w p) (wz x w 0) ⊆ interior D.target.carrier := by
    rw [hx0]
    exact D.target.convex.openSegment_closure_interior_subset_interior (subset_closure hpT) hx
  have hwall : ∀ y ∈ openSegment ℝ (wz x w p) (wz x w 0), ∀ i,
      y ∉ interior (D.tile i).carrier := by
    rw [hoseg]
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨e, -, he⟩ := hmem t (Ioo_subset_Icc_self ht)
    exact D.vk he
  set Z : Set ℝ := wz x w ⁻¹' D.bw with hZ
  have hZfin : Z.Finite := D.fg.preimage (lw hw).injOn
  have hgood : Ioo p 0 ∩ Zᶜ ⊆ bx (D.db g' d') (aP x w D) (bP x w D) := by
    rintro t ⟨ht, htZ⟩
    have hy : wz x w t ∈ openSegment ℝ (wz x w p) (wz x w 0) := by
      rw [hoseg]; exact ⟨t, ht, rfl⟩
    obtain ⟨e, he, hte⟩ := D.ajx g' d' hg' hne hS hint hwall hy htZ
    exact mem_biUnion he ((jh hw D (hon' e he).1 (hon' e he).2 t).mp hte)
  have hdense : Dense Zᶜ := hZfin.countable.dense_compl ℝ
  calc Icc p 0 = closure (Ioo p 0) := (closure_Ioo hp.ne).symm
    _ ⊆ closure (closure (Ioo p 0 ∩ Zᶜ)) :=
        closure_mono (hdense.open_subset_closure_inter isOpen_Ioo)
    _ = closure (Ioo p 0 ∩ Zᶜ) := closure_closure
    _ ⊆ _ := closure_minimal hgood (og _ _ _)
end Line
theorem wy (D : Dissection N) (f : ah →ₗ[ℝ] ℝ) (c : ℝ) (k : Fin N) (m : Fin 3)
    (h1 : f ((D.tile k).pts (m + 1)) = c) (h2 : f ((D.tile k).pts (m + 2)) = c)
    (h3 : f ((D.tile k).pts m) ≠ c) :
    (k, m + 1) ∈ D.db f c ∨ (k, m + 1) ∈ D.db (-f) (-c) := by
  have hidx : m + 1 + 1 = m + 2 := by fin_cases m <;> rfl
  have hall : ∀ l : Fin 3, l = m ∨ l = m + 1 ∨ l = m + 2 := by
    have : ∀ u v : Fin 3, v = u ∨ v = u + 1 ∨ v = u + 2 := by decide
    exact fun l => this m l
  rcases lt_or_gt_of_ne h3 with hlt | hgt
  · left
    refine Dissection.dl.mpr ⟨h1, by simpa [hidx] using h2, fun l => ?_⟩
    rcases hall l with rfl | rfl | rfl
    · exact hlt.le
    · exact h1.le
    · exact h2.le
  · right
    refine Dissection.dl.mpr ⟨by simp [h1], by simp [hidx, h2], fun l => ?_⟩
    simp only [LinearMap.neg_apply, neg_le_neg_iff]
    rcases hall l with rfl | rfl | rfl
    · exact hgt.le
    · exact h1.ge
    · exact h2.ge
theorem ajz (D : Dissection N) (L : AddSubgroup ah)
    (hL : ∀ k (m : Fin 3), (D.tile k).pts (m + 1) - (D.tile k).pts m ∈ L)
    {i j : Fin N} (hij : i ≠ j) {x : ah}
    (hxi : x ∈ (D.tile i).carrier) (hxj : x ∈ (D.tile j).carrier) (hxv : x ∉ D.bw) :
    jn D L i = jn D L j := by
  obtain ⟨m, m', hm, ho, hm', ho'⟩ := aat D hij hxi hxj hxv
  have hx := afa D hij hxi hxj hxv
  set w := (D.tile i).leftDir (m + 1) with hwdef
  have hw : w ≠ 0 := (D.tile i).leftDir_ne_zero _
  set f := bk w with hfdef
  have hf : f ≠ 0 := jf hw
  have hfw : f w = 0 := by rw [hfdef, crossL_apply, cross_self]
  obtain ⟨hi1, hi2, hi3⟩ := (D.tile i).edge_on_line f (f x) hf hm ho rfl hw hfw
    (by rw [← hwdef, cross_self])
  obtain ⟨c, -, hcw⟩ := D.fk hij hm ho hm' ho'
  obtain ⟨hj1, hj2, hj3⟩ := (D.tile j).edge_on_line f (f x) hf hm' ho' rfl hw hfw
    (by rw [hcw, ← hwdef, dh, cross_self, mul_zero])
  set S := D.db f (f x)
  set T := D.db (-f) (-(f x))
  have honS : ∀ e ∈ S, f ((D.tile e.1).pts e.2) = f x ∧ f ((D.tile e.1).pts (e.2 + 1)) = f x :=
    fun e he => ⟨(Dissection.dl.mp he).1, (Dissection.dl.mp he).2.1⟩
  have honT : ∀ e ∈ T, f ((D.tile e.1).pts e.2) = f x ∧ f ((D.tile e.1).pts (e.2 + 1)) = f x := by
    intro e he
    obtain ⟨h1, h2, -⟩ := Dissection.dl.mp he
    simp only [LinearMap.neg_apply, neg_inj] at h1 h2
    exact ⟨h1, h2⟩
  have hSc := rl hw D L hL f (f x) hf honS
  have hTc := rl hw D L hL (-f) (-(f x)) (neg_ne_zero.mpr hf) honT
  have hlineS : ∀ t, f (wz x w t) = f x := aom
  have hlineT : ∀ t, (-f) (wz x w t) = -(f x) := fun t => by
    rw [LinearMap.neg_apply, aom]
  have htr₁ := fun p (hp : p < 0) =>
    aix hw D hx f (f x) honS (-f) (-(f x)) (neg_ne_zero.mpr hf) honT hlineT hp
  have htr₂ := fun p (hp : p < 0) =>
    aix hw D hx (-f) (-(f x)) honT f (f x) hf honS hlineS hp
  have hidx : ∀ m : Fin 3, m + 1 + 1 = m + 2 := by decide
  have hx0 : wz x w 0 = x := by rw [pv, zero_smul, add_zero]
  have hmemi : (0 : ℝ) ∈ Icc (aP x w D (i, m + 1)) (bP x w D (i, m + 1)) := by
    refine (jh hw D hi1 (by simpa [hidx, hfdef, crossL_apply] using hi2) 0).mp ?_
    rw [hx0]
    exact (D.tile i).mem_edge_of_coord_zero hm ho
  have hmemj : (0 : ℝ) ∈ Icc (aP x w D (j, m' + 1)) (bP x w D (j, m' + 1)) := by
    refine (jh hw D hj1 (by simpa [hidx, hfdef, crossL_apply] using hj2) 0).mp ?_
    rw [hx0]
    exact (D.tile j).mem_edge_of_coord_zero hm' ho'
  have hkey := anh hSc hTc htr₁ htr₂ (wy D f (f x) i m hi1 hi2 hi3)
    (wy D f (f x) j m' hj1 hj2 hj3) hmemi hmemj
  rw [aka hw D L hL hi1 (by simpa [hidx, hfdef, crossL_apply] using hi2),
    aka hw D L hL hj1 (by simpa [hidx, hfdef, crossL_apply] using hj2)] at hkey
  exact hkey
end Erdos634.Geometry.A1Pos
end
section
open scoped Classical
namespace Erdos634.Geometry.A1Pos
open Erdos634.Geometry Set MeasureTheory
variable {N : ℕ}
theorem nz {v p : ah} (hv : v ≠ 0) :
    volume {y : ah | aj v (y - p) = 0} = 0 := by
  have hset : {y : ah | aj v (y - p) = 0} =
      (AffineSubspace.mk' p (LinearMap.ker (bk v)) : Set ah) := by
    ext y
    simp [AffineSubspace.mem_mk', LinearMap.mem_ker, crossL_apply]
  rw [hset]
  refine Measure.addHaar_affineSubspace volume _ ?_
  intro htop
  have hmem : (EuclideanSpace.single 0 (-(v 1)) + EuclideanSpace.single 1 (v 0)) + p ∈
      AffineSubspace.mk' p (LinearMap.ker (bk v)) := by
    rw [htop]; exact AffineSubspace.mem_top ℝ ah _
  rw [AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_right, LinearMap.mem_ker,
    crossL_apply] at hmem
  exact (zx hv).ne' hmem
theorem gw {a c f : ah} (hf : f ∈ segment ℝ a c) :
    aj (f - a) (c - a) = 0 := by
  rw [segment_eq_image'] at hf
  obtain ⟨θ, -, rfl⟩ := hf
  rw [add_sub_cancel_left, dh, cross_self, mul_zero]
theorem kc {K : Set ah} (hK : Convex ℝ K)
    (hint : (interior K).Nonempty) {F : Set ah} (hF : F.Finite) : IsPreconnected (K \ F) := by
  refine isPreconnected_of_forall_pair fun a ha b hb => ?_
  set Z : Set ah :=
    ⋃ f ∈ F, ({y | aj (f - a) (y - a) = 0} ∪ {y | aj (f - b) (y - b) = 0}) with hZdef
  have hZ : volume Z = 0 := by
    refine (measure_biUnion_null_iff hF.countable).mpr fun f hf => ?_
    have hfa : f - a ≠ 0 := sub_ne_zero.mpr fun h => ha.2 (h ▸ hf)
    have hfb : f - b ≠ 0 := sub_ne_zero.mpr fun h => hb.2 (h ▸ hf)
    exact measure_union_null (nz hfa) (nz hfb)
  obtain ⟨c, hcK, hcZ⟩ : ∃ c ∈ interior K, c ∉ Z := by
    by_contra h
    push Not at h
    have hpos := isOpen_interior.measure_pos volume hint
    have := measure_mono (μ := volume) (show interior K ⊆ Z from h)
    rw [hZ] at this
    exact (lt_of_lt_of_le hpos this).ne rfl
  have hc : c ∈ K := interior_subset hcK
  have hA : segment ℝ a c ⊆ K \ F := by
    intro y hy
    refine ⟨hK.segment_subset ha.1 hc hy, fun hyF => hcZ ?_⟩
    exact mem_iUnion₂.mpr ⟨y, hyF, Or.inl (gw hy)⟩
  have hB : segment ℝ b c ⊆ K \ F := by
    intro y hy
    refine ⟨hK.segment_subset hb.1 hc hy, fun hyF => hcZ ?_⟩
    exact mem_iUnion₂.mpr ⟨y, hyF, Or.inr (gw hy)⟩
  refine ⟨segment ℝ a c ∪ segment ℝ b c, union_subset hA hB, Or.inl (left_mem_segment ℝ a c),
    Or.inr (left_mem_segment ℝ b c), ?_⟩
  exact IsPreconnected.union c (right_mem_segment ℝ a c) (right_mem_segment ℝ b c)
    (convex_segment a c).isPreconnected (convex_segment b c).isPreconnected
theorem vq (D : Dissection N) (i : Fin N) :
    ∃ x ∈ (D.tile i).carrier, x ∉ D.bw := by
  have hns : ¬ (D.tile i).carrier ⊆ D.bw := fun h =>
    (D.tile i).volume_pos.ne'
      (measure_mono_null h (D.fg.countable.measure_zero _))
  obtain ⟨x, hx, hxv⟩ := Set.not_subset.mp hns
  exact ⟨x, hx, hxv⟩
theorem akb (D : Dissection N) (L : AddSubgroup ah)
    (hL : ∀ k (m : Fin 3), (D.tile k).pts (m + 1) - (D.tile k).pts m ∈ L) (i j : Fin N) :
    jn D L i = jn D L j := by
  by_contra hij
  set κ := jn D L i
  let U : Set ah := ⋃ k ∈ {k | jn D L k ≠ κ}, (D.tile k).carrier
  let W : Set ah := ⋃ k ∈ {k | jn D L k = κ}, (D.tile k).carrier
  have hUc : IsClosed U :=
    (Set.toFinite _).isClosed_biUnion fun k _ => (D.tile k).isCompact.isClosed
  have hWc : IsClosed W :=
    (Set.toFinite _).isClosed_biUnion fun k _ => (D.tile k).isCompact.isClosed
  have hconn : IsPreconnected (D.target.carrier \ D.bw) :=
    kc D.target.convex D.target.interior_nonempty
      D.fg
  have hcov : D.target.carrier \ D.bw ⊆ U ∪ W := by
    rintro x ⟨hx, -⟩
    rw [← D.covers] at hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    by_cases hg : jn D L k = κ
    · exact Or.inr (mem_biUnion (x := k) hg hk)
    · exact Or.inl (mem_biUnion (x := k) hg hk)
  have hW : ((D.target.carrier \ D.bw) ∩ W).Nonempty := by
    obtain ⟨x, hx, hxv⟩ := vq D i
    exact ⟨x, ⟨bh D i hx, hxv⟩, mem_biUnion (x := i) (rfl : jn D L i = κ) hx⟩
  have hU : ((D.target.carrier \ D.bw) ∩ U).Nonempty := by
    obtain ⟨x, hx, hxv⟩ := vq D j
    exact ⟨x, ⟨bh D j hx, hxv⟩, mem_biUnion (x := j) (Ne.symm hij) hx⟩
  obtain ⟨x, ⟨-, hxv⟩, hxU, hxW⟩ :=
    isPreconnected_closed_iff.mp hconn U W hUc hWc hcov hU hW
  obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hxU
  obtain ⟨k', hk', hxk'⟩ := mem_iUnion₂.mp hxW
  have hkk : k ≠ k' := fun h => hk (h ▸ hk')
  exact hk ((ajz D L hL hkk hxk hxk' hxv).trans hk')
theorem xw (T : Tri) (k : Fin 3) :
    T.pts k ∈ T.carrier.extremePoints ℝ := by
  have hb : ∀ i : Fin 3, T.pts i = (T.basis : Fin 3 → ah) i := fun _ => rfl
  refine mem_extremePoints.mpr ⟨subset_convexHull ℝ _ ⟨k, rfl⟩, fun y hy z hz hk => ?_⟩
  obtain ⟨α, β, hα, hβ, hαβ, hyz⟩ := hk
  rw [T.carrier_eq_nonneg_coord] at hy hz
  have hzero : ∀ l, l ≠ k → T.basis.coord l y = 0 ∧ T.basis.coord l z = 0 := by
    intro l hl
    have h1 : T.basis.coord l (α • y + β • z) = α * T.basis.coord l y + β * T.basis.coord l z := by
      rw [Convex.combo_affine_apply hαβ]; rfl
    rw [hyz, hb, AffineBasis.coord_apply_ne _ hl] at h1
    have hy0 := hy l
    have hz0 := hz l
    constructor <;> nlinarith [mul_nonneg hα.le hy0, mul_nonneg hβ.le hz0]
  have hvert : ∀ w : ah, (∀ l, l ≠ k → T.basis.coord l w = 0) → w = T.pts k := by
    intro w hw
    have hne : k + 1 ≠ k + 2 := by fin_cases k <;> decide
    have h1 : k + 1 ≠ k := by fin_cases k <;> decide
    have h2 : k + 2 ≠ k := by fin_cases k <;> decide
    obtain ⟨p, hp⟩ := T.ek hne (hw _ h1) (hw _ h2)
    have hall : ∀ q : Fin 3, q = k ∨ q = k + 1 ∨ q = k + 2 := by
      have : ∀ u v : Fin 3, v = u ∨ v = u + 1 ∨ v = u + 2 := by decide
      exact fun q => this k q
    rcases hall p with rfl | rfl | rfl
    · exact hp
    · have := hw _ h1
      rw [hp, hb, AffineBasis.coord_apply_eq] at this
      exact absurd this one_ne_zero
    · have := hw _ h2
      rw [hp, hb, AffineBasis.coord_apply_eq] at this
      exact absurd this one_ne_zero
  exact ⟨hvert y fun l hl => (hzero l hl).1, hvert z fun l hl => (hzero l hl).2⟩
theorem ew (D : Dissection N) (k : Fin 3) :
    ∃ i m, D.target.pts k = (D.tile i).pts m := by
  have hk : D.target.pts k ∈ D.target.carrier := subset_convexHull ℝ _ ⟨k, rfl⟩
  rw [← D.covers] at hk
  obtain ⟨i, hi⟩ := mem_iUnion.mp hk
  have hext : D.target.pts k ∈ (D.tile i).carrier.extremePoints ℝ :=
    inter_extremePoints_subset_extremePoints_of_subset (bh D i)
      ⟨hi, xw D.target k⟩
  obtain ⟨m, hm⟩ := extremePoints_convexHull_subset hext
  exact ⟨i, m, hm.symm⟩
noncomputable def aps (D : Dissection N) : AddSubgroup ah :=
  AddSubgroup.closure {v | ∃ k : Fin N, ∃ m : Fin 3, v = (D.tile k).pts (m + 1) - (D.tile k).pts m}
theorem aah (D : Dissection N) (L : AddSubgroup ah)
    (hL : ∀ k (m : Fin 3), (D.tile k).pts (m + 1) - (D.tile k).pts m ∈ L) (i : Fin N) (k : Fin 3) :
    (D.tile i).pts k - D.target.pts 0 ∈ L := by
  obtain ⟨i₀, m₀, hA⟩ := ew D 0
  have h1 := lm D L hL i k
  have h2 := lm D L hL i₀ m₀
  rw [akb D L hL i i₀, ← h2, ← hA, QuotientAddGroup.eq] at h1
  have := neg_mem h1
  simpa [neg_add_eq_sub, sub_eq_add_neg, add_comm] using this
noncomputable def agb (D : CongruentDissection N) (n : ℕ) : AddSubgroup ah :=
  AddSubgroup.closure {v | ∃ (k : Fin 3) (d : Dir),
    d.angle - (D.target.leftUnit 0).angle ∈ A1Dir.H n ∧
      v = dist (D.model.pts k) (D.model.pts (k + 1)) • d.1}
theorem ada (D : CongruentDissection N) (i : Fin N) (m : Fin 3) :
    ∃ k : Fin 3, ‖(D.tile i).pts (m + 1) - (D.tile i).pts m‖
      = dist (D.model.pts k) (D.model.pts (k + 1)) := by
  obtain ⟨σ, hσ⟩ := (D.tiles_congruent i).dist_eq
  have hsucc : ∀ l : Fin 3, l + 1 ≠ l := by decide
  have hneq : σ (m + 1) ≠ σ m := fun h => hsucc m (σ.injective h)
  have key : ∀ p q : Fin 3, p ≠ q → q = p + 1 ∨ p = q + 1 := by decide
  rw [← dist_eq_norm, hσ]
  rcases key _ _ hneq with h | h
  · exact ⟨σ (m + 1), by rw [h]⟩
  · exact ⟨σ m, by rw [dist_comm, h]⟩
theorem aga (D : CongruentDissection N) {n : ℕ} (hn : 0 < n) (a : Fin 3 → ℕ)
    (ha : ∀ k, D.model.angleAt k = a k * Real.pi / n) (i : Fin N) (m : Fin 3) :
    (D.tile i).pts (m + 1) - (D.tile i).pts m ∈ agb D n := by
  set v := (D.tile i).pts (m + 1) - (D.tile i).pts m with hvdef
  have hsucc : ∀ l : Fin 3, l + 1 ≠ l := by decide
  have hv : v ≠ 0 := sub_ne_zero.mpr fun h => hsucc m ((D.tile i).indep.injective h)
  have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  let dv : Dir := ⟨‖v‖⁻¹ • v, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnv]⟩
  have hvd : v = ‖v‖ • dv.1 := by
    show v = ‖v‖ • (‖v‖⁻¹ • v)
    rw [smul_smul, mul_inv_cancel₀ hnv, one_smul]
  have hcos := A1Dir.agg D hn a ha i m
  have hang : dv.angle - (D.target.leftUnit 0).angle ∈ A1Dir.H n := by
    rcases (D.tile i).leftDir_eq_or m with h | h
    · have hdu : (D.tile i).leftUnit m = dv := by
        apply Subtype.ext
        simp only [Tri.leftUnit, dv, h, hvdef]
      rwa [hdu] at hcos
    · have hdu : (D.tile i).leftUnit m = Dir.neg dv := by
        apply Subtype.ext
        simp only [Tri.leftUnit, Dir.neg, dv, h, hvdef, norm_neg, smul_neg]
      rw [hdu, Dir.ahf] at hcos
      have := sub_mem hcos (A1Dir.ahx hn)
      convert this using 1
      abel
  obtain ⟨k, hk⟩ := ada D i m
  refine AddSubgroup.subset_closure ⟨k, dv, hang, ?_⟩
  rw [← hk]
  exact hvd
theorem ln (D : CongruentDissection N) {n : ℕ} (hn : 0 < n) (a : Fin 3 → ℕ)
    (ha : ∀ k, D.model.angleAt k = a k * Real.pi / n) (i : Fin N) (k : Fin 3) :
    (D.tile i).pts k - D.target.pts 0 ∈ agb D n :=
  aah D.toDissection _ (aga D hn a ha) i k
theorem vm (D : CongruentDissection N) {n : ℕ} (hn : 0 < n) (a : Fin 3 → ℕ)
    (ha : ∀ k, D.model.angleAt k = a k * Real.pi / n) (k : Fin 3) :
    D.target.pts k - D.target.pts 0 ∈ agb D n := by
  obtain ⟨i, m, h⟩ := ew D.toDissection k
  rw [h]
  exact ln D hn a ha i m
end Erdos634.Geometry.A1Pos
end
section
open scoped Classical
namespace Erdos634.Geometry.A1Field
open Erdos634.Geometry Complex
open Erdos634.Geometry.CaseA.LemmaV (dc Kf kz lj jm fc)
variable {N : ℕ}
theorem aiy (n : ℕ) : dc n ∈ Kf n := IntermediateField.mem_adjoin_simple_self ℚ _
theorem kb {n : ℕ} (hn : 0 < n) (j : ℤ) :
    Complex.exp (((j : ℝ) * Real.pi / n : ℝ) * I) ∈ Kf n := by
  have h : Complex.exp (((j : ℝ) * Real.pi / n : ℝ) * I) = dc n ^ (2 * j) := by
    rw [dc, ← Complex.exp_int_mul]
    congr 1
    have : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    push_cast; field_simp; ring
  rw [h]; exact zpow_mem (aiy n) _
theorem aof {n : ℕ} (hn : 0 < n) (a : ℕ) :
    ((Real.sin ((a : ℝ) * Real.pi / n) : ℝ) : ℂ) ∈ Kf n := by
  have hI : I ∈ Kf n := by rw [← kz hn]; exact pow_mem (aiy n) n
  have e1 := kb hn (a : ℤ)
  have e2 := kb hn (-(a : ℤ))
  have h : ((Real.sin ((a : ℝ) * Real.pi / n) : ℝ) : ℂ)
      = (Complex.exp ((((-(a : ℤ) : ℤ) : ℝ) * Real.pi / n : ℝ) * I)
          - Complex.exp ((((a : ℤ) : ℝ) * Real.pi / n : ℝ) * I)) * I * (1 + 1)⁻¹ := by
    rw [Complex.ofReal_sin, Complex.sin]; push_cast; ring_nf
  rw [h]
  exact mul_mem (mul_mem (sub_mem e2 e1) hI) (inv_mem (add_mem (one_mem _) (one_mem _)))
noncomputable def rz (T : Tri) : ℝ := T.oppLen 0 / Real.sin (T.angleAt 0)
theorem aau (T : Tri) (k : Fin 3) : 0 < Real.sin (T.angleAt k) :=
  Real.sin_pos_of_pos_of_lt_pi (jm T k) (fc T k)
theorem vr (T : Tri) : 0 < rz T := by
  have h12 : T.pts 1 ≠ T.pts 2 := fun h => absurd (T.indep.injective h) (by decide)
  exact div_pos (dist_pos.mpr h12) (aau T 0)
theorem ahi (T : Tri) (k : Fin 3) : T.oppLen k = rz T * Real.sin (T.angleAt k) := by
  have hs := (aau T 0).ne'
  have h0 : Real.sin (T.angleAt 1) * T.oppLen 0 = Real.sin (T.angleAt 0) * T.oppLen 1 :=
    lj T 0
  have h2 := lj T 2
  have e : (2 : Fin 3) + 1 = 0 := rfl
  rw [e] at h2
  unfold rz
  fin_cases k
  · show T.oppLen 0 = T.oppLen 0 / Real.sin (T.angleAt 0) * Real.sin (T.angleAt 0)
    field_simp
  · show T.oppLen 1 = T.oppLen 0 / Real.sin (T.angleAt 0) * Real.sin (T.angleAt 1)
    field_simp; linarith
  · show T.oppLen 2 = T.oppLen 0 / Real.sin (T.angleAt 0) * Real.sin (T.angleAt 2)
    field_simp; linarith
noncomputable def wAB (D : CongruentDissection N) : ℂ :=
  ((‖D.target.pts 1 - D.target.pts 0‖⁻¹ : ℝ) : ℂ) * fz (D.target.pts 1 - D.target.pts 0)
noncomputable def zc (D : CongruentDissection N) (P : ah) : ℂ :=
  fz (P - D.target.pts 0) * ((wAB D)⁻¹ / ((rz D.model : ℝ) : ℂ))
noncomputable def wp (n : ℕ) (a : Fin 3 → ℕ) : AddSubgroup ℂ :=
  AddSubgroup.closure {x | ∃ (k : Fin 3) (j : ℤ),
    x = ((Real.sin ((a k : ℝ) * Real.pi / n) : ℝ) : ℂ) * Complex.exp (((j : ℝ) * Real.pi / n : ℝ) * I)}
theorem akm (D : CongruentDissection N) : D.target.pts 1 - D.target.pts 0 ≠ 0 :=
  sub_ne_zero.mpr fun h => absurd (D.target.indep.injective h) (by decide)
theorem aiz (D : CongruentDissection N) : ‖wAB D‖ = 1 := by
  have hx : ‖D.target.pts 1 - D.target.pts 0‖ ≠ 0 := norm_ne_zero_iff.mpr (akm D)
  rw [wAB, norm_mul, Complex.norm_real, LinearIsometryEquiv.norm_map, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hx]
theorem apg (D : CongruentDissection N) : wAB D ≠ 0 := by
  intro h; have := aiz D; rw [h, norm_zero] at this; norm_num at this
theorem aog (D : CongruentDissection N) {n : ℕ} (hn : 0 < n) :
    ((arg (wAB D) : ℝ) : Real.Angle) - (D.target.leftUnit 0).angle ∈ A1Dir.H n := by
  have hpos : 0 < ‖D.target.pts 1 - D.target.pts 0‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (akm D))
  rw [wAB, Complex.arg_real_mul _ hpos, Tri.jg]
  have e01 : (0 : Fin 3) + 1 = 1 := rfl
  rcases D.target.leftDir_eq_or 0 with h | h <;> rw [e01] at h
  · rw [h]; simp
  · rw [h, map_neg, Complex.arg_neg_coe_angle (ml (akm D))]
    have := neg_mem (A1Dir.ahx hn)
    convert this using 1
    abel
theorem afb {x y : ℝ} (h : (x : Real.Angle) = y) :
    Complex.exp ((x : ℂ) * I) = Complex.exp ((y : ℂ) * I) := by
  have hc : Real.cos x = Real.cos y := by rw [← Real.Angle.cos_coe, h, Real.Angle.cos_coe]
  have hs : Real.sin x = Real.sin y := by rw [← Real.Angle.sin_coe, h, Real.Angle.sin_coe]
  rw [Complex.exp_mul_I, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, ← ofReal_cos,
    ← ofReal_sin, hc, hs]
theorem aei {u : ℂ} (hu : ‖u‖ = 1) : u = Complex.exp ((arg u : ℂ) * I) := by
  have := Complex.norm_mul_exp_arg_mul_I u
  rw [hu] at this
  simpa using this.symm
theorem aph {n : ℕ} {u w : ℂ} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (h : ((arg u : ℝ) : Real.Angle) - (arg w : Real.Angle) ∈ A1Dir.H n) :
    ∃ j : ℤ, u * w⁻¹ = Complex.exp (((j : ℝ) * Real.pi / n : ℝ) * I) := by
  obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.mp h
  refine ⟨j, ?_⟩
  rw [aei hu, aei hw, ← Complex.exp_neg, ← Complex.exp_add]
  have hang : ((arg u - arg w : ℝ) : Real.Angle) = (((j : ℝ) * Real.pi / n : ℝ) : Real.Angle) := by
    rw [Real.Angle.coe_sub, ← hj, ← Real.Angle.coe_zsmul, zsmul_eq_mul]
    congr 1; ring
  have := afb hang
  rw [← this]; congr 1; push_cast; ring
theorem ahj (D : CongruentDissection N) {n : ℕ} (hn : 0 < n) (a : Fin 3 → ℕ)
    (ha : ∀ k, D.model.angleAt k = a k * Real.pi / n) :
    ∀ v ∈ A1Pos.agb D n, fz v * ((wAB D)⁻¹ / ((rz D.model : ℝ) : ℂ)) ∈ wp n a := by
  set c : ℂ := (wAB D)⁻¹ / ((rz D.model : ℝ) : ℂ) with hcdef
  let f : ah →+ ℂ := AddMonoidHom.mk' (fun v => fz v * c) (fun x y => by
    simp only [map_add, add_mul])
  have hL : ((rz D.model : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (vr D.model).ne'
  have hle : A1Pos.agb D n ≤ (wp n a).comap f := by
    rw [A1Pos.agb, AddSubgroup.closure_le]
    rintro _ ⟨k, d, hd, rfl⟩
    show fz (dist (D.model.pts k) (D.model.pts (k + 1)) • d.1) * c ∈ wp n a
    have hsd : dist (D.model.pts k) (D.model.pts (k + 1)) = D.model.oppLen (k + 2) := by
      have e1 : k + 2 + 1 = k := by revert k; decide
      have e2 : k + 2 + 2 = k + 1 := by revert k; decide
      rw [Tri.oppLen, e1, e2]
    have hu : ‖fz d.1‖ = 1 := by rw [LinearIsometryEquiv.norm_map]; exact d.2
    have hdiff : ((arg (fz d.1) : ℝ) : Real.Angle) - (arg (wAB D) : Real.Angle) ∈ A1Dir.H n := by
      have := sub_mem hd (aog D hn)
      convert this using 1
      show _ = (Dir.angle d) - _ - _
      unfold Dir.angle; abel
    obtain ⟨j, hj⟩ := aph hu (aiz D) hdiff
    have hval : fz (dist (D.model.pts k) (D.model.pts (k + 1)) • d.1) * c
        = ((Real.sin ((a (k + 2) : ℝ) * Real.pi / n) : ℝ) : ℂ)
            * Complex.exp (((j : ℝ) * Real.pi / n : ℝ) * I) := by
      rw [map_smul, Complex.real_smul, hsd, ahi, ha, ← hj, hcdef]
      push_cast
      field_simp
    rw [hval]
    exact AddSubgroup.subset_closure ⟨k + 2, j, rfl⟩
  intro v hv
  exact hle hv
theorem alt {n : ℕ} (hn : 0 < n) (a : Fin 3 → ℕ) : ∀ x ∈ wp n a, x ∈ Kf n := by
  intro x hx
  have hle : wp n a ≤ (Kf n).toSubfield.toSubring.toAddSubgroup := by
    rw [wp, AddSubgroup.closure_le]
    rintro _ ⟨k, j, rfl⟩
    exact (show _ ∈ Kf n from mul_mem (aof hn (a k)) (kb hn j))
  exact hle hx
theorem apv (D : CongruentDissection N) : zc D (D.target.pts 0) = 0 := by
  simp [zc]
theorem apu (D : CongruentDissection N) :
    zc D (D.target.pts 1)
      = ((dist (D.target.pts 1) (D.target.pts 0) / rz D.model : ℝ) : ℂ) := by
  have hx := akm D
  have hn : (‖D.target.pts 1 - D.target.pts 0‖ : ℂ) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.mpr hx
  have hz := ml hx
  have hL : ((rz D.model : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (vr D.model).ne'
  rw [zc, wAB, dist_eq_norm]
  push_cast
  field_simp
theorem aej (D : CongruentDissection N) {n : ℕ} (hn : 0 < n) (a : Fin 3 → ℕ)
    (ha : ∀ k, D.model.angleAt k = a k * Real.pi / n) :
    0 < rz D.model ∧
    (∀ k, D.model.oppLen k = rz D.model * Real.sin ((a k : ℝ) * Real.pi / n)) ∧
    zc D (D.target.pts 0) = 0 ∧
    zc D (D.target.pts 1) = ((dist (D.target.pts 1) (D.target.pts 0) / rz D.model : ℝ) : ℂ) ∧
    0 < dist (D.target.pts 1) (D.target.pts 0) / rz D.model ∧
    (∀ i k, (D.tile i).pts k - D.target.pts 0 ∈ A1Pos.agb D n) ∧
    (∀ i k, zc D ((D.tile i).pts k) ∈ wp n a) ∧
    (∀ k, zc D (D.target.pts k) ∈ wp n a) ∧
    (∀ x ∈ wp n a, x ∈ Kf n) := by
  refine ⟨vr _, fun k => by rw [ahi, ha], apv D, apu D, ?_,
    A1Pos.ln D hn a ha, fun i k => ?_, fun k => ?_, alt hn a⟩
  · exact div_pos (dist_pos.mpr fun h => absurd (D.target.indep.injective h) (by decide))
      (vr _)
  · exact ahj D hn a ha _ (A1Pos.ln D hn a ha i k)
  · exact ahj D hn a ha _ (A1Pos.vm D hn a ha k)
end Erdos634.Geometry.A1Field
end
section
open scoped BigOperators
namespace Erdos634.LemmaS
def saw (t : ℚ) : ℚ := if Int.fract t = 0 then 0 else Int.fract t - 1 / 2
def jr (n : ℕ) (a : Fin 3 → ℕ) : Submodule ℚ (Fin 3 → ℚ) :=
  ⨅ (k : ℕ) (_ : k.Coprime n),
    LinearMap.ker (∑ i, saw ((k * a i : ℕ) / (n : ℚ)) •
      LinearMap.proj (R := ℚ) (φ := fun _ : Fin 3 => ℚ) i)
def dw (n : ℕ) (a : Fin 3 → ℕ) : Submodule ℚ (Fin 3 → ℚ) :=
  Submodule.span ℚ ({v | ∃ i j, i ≠ j ∧ a i = a j ∧ v = Pi.single i 1 - Pi.single j 1} ∪
                    {v | ∃ i, 2 * a i = n ∧ v = Pi.single i 1})
theorem wb {n : ℕ} {a : Fin 3 → ℕ} {e : Fin 3 → ℚ} :
    e ∈ jr n a ↔ ∀ k : ℕ, k.Coprime n → ∑ i, saw ((k * a i : ℕ) / (n : ℚ)) * e i = 0 := by
  simp [jr, Submodule.mem_iInf, LinearMap.mem_ker]
end Erdos634.LemmaS
end
section
namespace Erdos634.LemmaS
def mf (n : ℕ) (a : Fin 3 → ℕ) : Submodule ℚ (Fin 3 → ℚ) :=
  ⨅ (k : ℤ) (_ : Int.gcd k n = 1),
    LinearMap.ker (∑ i, saw ((k * (a i : ℤ) : ℤ) / (n : ℚ)) •
      LinearMap.proj (R := ℚ) (φ := fun _ : Fin 3 => ℚ) i)
theorem aii (t : ℚ) (m : ℤ) : saw (t + m) = saw t := by
  unfold saw; rw [Int.fract_add_intCast]
theorem ws {n : ℕ} {a : Fin 3 → ℕ} {e : Fin 3 → ℚ} :
    e ∈ mf n a ↔
      ∀ k : ℤ, Int.gcd k n = 1 → ∑ i, saw ((k * (a i : ℤ) : ℤ) / (n : ℚ)) * e i = 0 := by
  simp [mf, Submodule.mem_iInf, LinearMap.mem_ker]
theorem afk {n : ℕ} (hn : 0 < n) (a : Fin 3 → ℕ) : mf n a = jr n a := by
  ext e
  rw [ws, wb]
  constructor
  · intro h k hk
    have := h k (by simpa [Int.gcd_natCast_natCast] using hk)
    simpa using this
  · intro h k hk
    have hn' : (0 : ℤ) < n := by exact_mod_cast hn
    set k' := (k % n).toNat with hk'
    have hk'z : (k' : ℤ) = k % n := Int.toNat_of_nonneg (Int.emod_nonneg _ hn'.ne')
    have hcop : k'.Coprime n := by
      have : Int.gcd (k % n) n = 1 := by rw [Int.gcd_emod]; exact hk
      rw [← hk'z] at this
      simpa [Int.gcd_natCast_natCast] using this
    have := h k' hcop
    rw [← this]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    congr 1
    have hdecomp : (k : ℚ) = (k' : ℚ) + (n : ℚ) * ((k / n : ℤ) : ℚ) := by
      have := Int.emod_add_mul_ediv k n
      rw [← hk'z] at this
      exact_mod_cast this.symm
    have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    have : (((k * (a i : ℤ) : ℤ) : ℚ) / n) = ((k' * a i : ℕ) : ℚ) / n + ((k / n * a i : ℤ) : ℚ) := by
      push_cast
      rw [hdecomp]
      field_simp
    rw [this, aii]
end Erdos634.LemmaS
end
section
open scoped BigOperators
namespace Erdos634.LemmaKStar
open Erdos634.LemmaS
variable (n : ℕ) (a : Fin 3 → ℕ) (f : Fin 3 → Fin 3 → ℕ)
def yv (k : ℤ) (i : Fin 3) : ℚ := Int.fract (((k * (a i : ℤ) : ℤ) : ℚ) / n)
def sT (k : ℤ) : ℚ := ∑ i, yv n a k i
def uu (j : Fin 3) : ℕ := ∑ i, f j i * a i
def xv (k : ℤ) (j : Fin 3) : ℚ := Int.fract (((k * (uu a f j : ℤ) : ℤ) : ℚ) / n)
def afm (k : ℤ) : ℚ := ∑ j, xv n a f k j
def xp (k : ℤ) (i : Fin 3) : ℚ := if sT n a k = 1 then yv n a k i else 1 - yv n a k i
def xpu (k : ℤ) (j : Fin 3) : ℚ := if sT n a k = 1 then xv n a f k j else 1 - xv n a f k j
def K1 (k : ℤ) : Prop := sT n a k = afm n a f k
def K2 (k : ℤ) : Prop := ∀ j, ∑ i, (f j i : ℚ) * xp n a k i = xpu n a f k j
def FF (i : Fin 3) : ℕ := ∑ j, f j i
def akf : Prop :=
  ∀ k : ℤ, Int.gcd k n = 1 → sT n a k = 1 → ∑ i, (FF f i : ℚ) * yv n a k i = 1
def dv (i : Fin 3) : ℚ := (FF f i : ℚ) - 1
def δ : ℚ := ∑ i, dv f i
def ev (i : Fin 3) : ℚ := dv f i - δ f
variable {n a f}
theorem akx (hsum : ∑ i, a i = n) (ha : ∀ i, 1 ≤ a i) (i : Fin 3) : a i < n := by
  have h0 := ha 0; have h1 := ha 1; have h2 := ha 2
  rw [Fin.sum_univ_three] at hsum
  fin_cases i <;> simp <;> omega
theorem aea (hsum : ∑ i, a i = n) (ha : ∀ i, 1 ≤ a i) {k : ℤ} (hk : Int.gcd k n = 1)
    (i : Fin 3) : yv n a k i ≠ 0 := by
  intro h
  unfold yv at h
  have hn : (0 : ℚ) < n := by
    have := akx hsum ha i; exact_mod_cast (show 0 < n by omega)
  set x : ℚ := (((k * (a i : ℤ) : ℤ) : ℚ) / n)
  have hx : x = ⌊x⌋ := by have := Int.floor_add_fract x; rw [h] at this; linarith
  have hq : ((k * (a i : ℤ) : ℤ) : ℚ) = ((⌊x⌋ * (n : ℤ) : ℤ) : ℚ) := by
    have hxn : ((k * (a i : ℤ) : ℤ) : ℚ) = x * n := by simp only [x]; field_simp
    rw [hxn]; push_cast; rw [← hx]
  have hz : k * (a i : ℤ) = ⌊x⌋ * (n : ℤ) := by exact_mod_cast hq
  have hdvd : (n : ℤ) ∣ (a i : ℤ) * k := ⟨⌊x⌋, by rw [mul_comm, hz, mul_comm]⟩
  have hcop : IsCoprime (n : ℤ) k := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]; exact hk
  have := Int.le_of_dvd (by have := ha i; omega) (hcop.dvd_of_dvd_mul_right hdvd)
  have := akx hsum ha i
  omega
theorem ake (hsum : ∑ i, a i = n) (hn : 0 < n) (k : ℤ) :
    ∑ i, (((k * (a i : ℤ) : ℤ) : ℚ) / n) = k := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hs : ((a 0 : ℚ) + a 1 + a 2) = n := by
    rw [Fin.sum_univ_three] at hsum; exact_mod_cast hsum
  rw [Fin.sum_univ_three]; push_cast
  field_simp
  rw [hs]
theorem aow (hsum : ∑ i, a i = n) (hn : 0 < n) (k : ℤ) : ∃ z : ℤ, sT n a k = z := by
  refine ⟨k - ∑ i, ⌊(((k * (a i : ℤ) : ℤ) : ℚ) / n)⌋, ?_⟩
  unfold sT yv
  simp only [← Int.self_sub_floor, Finset.sum_sub_distrib, ake hsum hn]
  push_cast; ring
theorem ahb (hsum : ∑ i, a i = n) (ha : ∀ i, 1 ≤ a i) {k : ℤ} (hk : Int.gcd k n = 1) :
    sT n a k = 1 ∨ sT n a k = 2 := by
  have hn : 0 < n := by have := akx hsum ha 0; omega
  obtain ⟨z, hz⟩ := aow hsum hn k
  have hpos : ∀ i, 0 < yv n a k i := fun i =>
    lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm (aea hsum ha hk i))
  have hlt : ∀ i, yv n a k i < 1 := fun i => Int.fract_lt_one _
  have h1 : (0 : ℚ) < z := by
    rw [← hz]; unfold sT; rw [Fin.sum_univ_three]; linarith [hpos 0, hpos 1, hpos 2]
  have h2 : (z : ℚ) < 3 := by
    rw [← hz]; unfold sT; rw [Fin.sum_univ_three]; linarith [hlt 0, hlt 1, hlt 2]
  have h1' : 0 < z := by exact_mod_cast h1
  have h2' : z < 3 := by exact_mod_cast h2
  rw [hz]
  rcases (show z = 1 ∨ z = 2 by omega) with h | h <;> simp [h]
theorem afo {k : ℤ} (hk : Int.gcd k n = 1) : Int.gcd (-k) n = 1 := by
  rwa [Int.neg_gcd]
theorem aam (m : ℤ) : (((-m : ℤ) : ℚ) / n) = -(((m : ℤ) : ℚ) / n) := by
  push_cast; ring
theorem afl (hsum : ∑ i, a i = n) (ha : ∀ i, 1 ≤ a i) {k : ℤ} (hk : Int.gcd k n = 1)
    (i : Fin 3) : yv n a (-k) i = 1 - yv n a k i := by
  have := aea hsum ha hk i
  unfold yv at this ⊢
  rw [neg_mul, aam, Int.fract_neg this]
theorem amp (hsum : ∑ i, a i = n) (ha : ∀ i, 1 ≤ a i) {k : ℤ} (hk : Int.gcd k n = 1) :
    sT n a (-k) = 3 - sT n a k := by
  unfold sT; simp only [afl hsum ha hk, Fin.sum_univ_three]; ring
def fy (n : ℕ) (a : Fin 3 → ℕ) (f : Fin 3 → Fin 3 → ℕ) (k : ℤ) (j : Fin 3) : ℚ :=
  ∑ i, (f j i : ℚ) * yv n a k i
theorem ajh (k : ℤ) : ∑ i, (FF f i : ℚ) * yv n a k i = ∑ j, fy n a f k j := by
  unfold FF fy; push_cast
  simp only [Finset.sum_mul]; rw [Finset.sum_comm]
theorem amr (hsum : ∑ i, a i = n) (ha : ∀ i, 1 ≤ a i) (hf : ∀ j, f j ≠ 0) {k : ℤ}
    (hk : Int.gcd k n = 1) (j : Fin 3) : 0 < fy n a f k j := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (hf j)
  have hy : ∀ i, 0 < yv n a k i := fun i =>
    lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm (aea hsum ha hk i))
  apply Finset.sum_pos' (fun i _ => mul_nonneg (by positivity) (hy i).le)
  exact ⟨i, Finset.mem_univ _, mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hi) (hy i)⟩
theorem aox (hn : 0 < n) (k : ℤ) (j : Fin 3) :
    ∃ z : ℤ, (((k * (uu a f j : ℤ) : ℤ) : ℚ) / n) - fy n a f k j = z := by
  refine ⟨∑ i, (f j i : ℤ) * ⌊(((k * (a i : ℤ) : ℤ) : ℚ) / n)⌋, ?_⟩
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold fy yv uu
  simp only [← Int.self_sub_floor]
  push_cast
  simp only [Fin.sum_univ_three]
  field_simp; ring
theorem aij (hsum : ∑ i, a i = n) (ha : ∀ i, 1 ≤ a i) (hf : ∀ j, f j ≠ 0) {k : ℤ}
    (hk : Int.gcd k n = 1) (hF1 : ∑ j, fy n a f k j = 1) (j : Fin 3) :
    xv n a f k j = fy n a f k j := by
  have hn : 0 < n := by have := akx hsum ha 0; omega
  have hp := amr hsum ha hf hk
  have hlt : fy n a f k j < 1 := by
    rw [Fin.sum_univ_three] at hF1
    fin_cases j <;> simp <;> linarith [hp 0, hp 1, hp 2]
  obtain ⟨z, hz⟩ := aox (f := f) hn k j
  unfold xv
  rw [Int.fract_eq_iff]
  exact ⟨(hp j).le, hlt, z, hz⟩
theorem amq (hsum : ∑ i, a i = n) (ha : ∀ i, 1 ≤ a i) (hf : ∀ j, f j ≠ 0) :
    (∀ k : ℤ, Int.gcd k n = 1 → K1 n a f k ∧ K2 n a f k) ↔ akf n a f := by
  constructor
  · intro h k hk hs
    obtain ⟨h1, h2⟩ := h k hk
    rw [ajh]
    have : ∀ j, fy n a f k j = xv n a f k j := by
      intro j; have := h2 j; unfold xp xpu at this; simp only [hs, if_true] at this; exact this
    simp only [this]
    unfold K1 at h1; unfold afm at h1; rw [← h1, hs]
  · intro hK k hk
    rcases ahb hsum ha hk with hs | hs
    · have hF1 : ∑ j, fy n a f k j = 1 := by rw [← ajh]; exact hK k hk hs
      have hx := aij hsum ha hf hk hF1
      refine ⟨?_, ?_⟩
      · unfold K1 afm; simp only [hx]; rw [hF1, hs]
      · intro j; unfold xp xpu; simp only [hs, if_true]; exact (hx j).symm
    · have hk' := afo hk
      have hs' : sT n a (-k) = 1 := by rw [amp hsum ha hk, hs]; norm_num
      have hF1 : ∑ j, fy n a f (-k) j = 1 := by rw [← ajh]; exact hK (-k) hk' hs'
      have hx := aij hsum ha hf hk' hF1
      have hp := amr hsum ha hf hk'
      have hneg : ∀ j, xv n a f (-k) j = 1 - xv n a f k j := by
        intro j
        have hne : xv n a f (-k) j ≠ 0 := by rw [hx j]; exact (hp j).ne'
        unfold xv at hne ⊢
        rw [neg_mul, aam] at hne ⊢
        rw [Int.fract_neg (fun h0 => hne (Int.fract_neg_eq_zero.mpr h0))]
      have hne1 : sT n a k ≠ 1 := by rw [hs]; norm_num
      refine ⟨?_, ?_⟩
      · unfold K1 afm
        have : ∀ j, xv n a f k j = 1 - fy n a f (-k) j := by
          intro j; rw [← hx j, hneg j]; ring
        simp only [this, Fin.sum_univ_three] at hF1 ⊢
        rw [hs]; linarith
      · intro j
        unfold xp xpu; simp only [hne1, if_false]
        have e1 : ∑ i, (f j i : ℚ) * (1 - yv n a k i) = fy n a f (-k) j := by
          unfold fy; simp only [afl hsum ha hk]
        rw [e1, ← hx j, hneg j]
theorem apj (hsum : ∑ i, a i = n) (ha : ∀ i, 1 ≤ a i) {k : ℤ} (hk : Int.gcd k n = 1) :
    ∑ i, saw (((k * (a i : ℤ) : ℤ) : ℚ) / n) * ev f i
      = ∑ i, (FF f i : ℚ) * yv n a k i - sT n a k - δ f * (sT n a k - 1) := by
  have hsaw : ∀ i, saw (((k * (a i : ℤ) : ℤ) : ℚ) / n) = yv n a k i - 1 / 2 := by
    intro i; unfold saw; rw [if_neg (show Int.fract ((((k * (a i : ℤ) : ℤ) : ℚ) / n)) ≠ 0 from aea hsum ha hk i)]; rfl
  simp only [hsaw]
  unfold ev δ dv sT
  simp only [Fin.sum_univ_three]; ring
theorem api (hsum : ∑ i, a i = n) (ha : ∀ i, 1 ≤ a i) :
    akf n a f ↔ ev f ∈ mf n a := by
  rw [ws]
  constructor
  · intro hK k hk
    rw [apj hsum ha hk]
    rcases ahb hsum ha hk with hs | hs
    · rw [hK k hk hs, hs]; ring
    · have hk' := afo hk
      have hs' : sT n a (-k) = 1 := by rw [amp hsum ha hk, hs]; norm_num
      have h1 := hK (-k) hk' hs'
      have hy : ∀ i, yv n a k i = 1 - yv n a (-k) i := by
        intro i; rw [afl hsum ha hk]; ring
      simp only [hy, Fin.sum_univ_three] at h1 ⊢
      rw [hs]; unfold δ dv; simp only [Fin.sum_univ_three]; linarith
  · intro hG k hk hs
    have := hG k hk
    rw [apj hsum ha hk, hs] at this
    linarith
theorem afn (_hn : 3 ≤ n) (ha : ∀ i, 1 ≤ a i) (hsum : ∑ i, a i = n)
    (hf : ∀ j, f j ≠ 0) (_hu : ∑ j, uu a f j = n) :
    ((∀ k : ℤ, Int.gcd k n = 1 → K1 n a f k ∧ K2 n a f k) ↔ akf n a f) ∧
    (akf n a f ↔ ev f ∈ mf n a) :=
  ⟨amq hsum ha hf, api hsum ha⟩
theorem ux (hn : 3 ≤ n) (ha : ∀ i, 1 ≤ a i) (hsum : ∑ i, a i = n)
    (hf : ∀ j, f j ≠ 0) (hu : ∑ j, uu a f j = n)
    (hK : ∀ k : ℤ, Int.gcd k n = 1 → K1 n a f k ∧ K2 n a f k) : ev f ∈ jr n a := by
  have := (afn hn ha hsum hf hu).2.mp ((afn hn ha hsum hf hu).1.mp hK)
  rwa [afk (by omega)] at this
end Erdos634.LemmaKStar
end
section
open scoped BigOperators
namespace Erdos634.LemmaF
open Erdos634.LemmaS Erdos634.LemmaKStar
def wf (a : Fin 3 → ℕ) (f : Fin 3 → Fin 3 → ℕ) : Prop :=
  ∀ x : ℕ, ∑ j, (if uu a f j = x then 1 else 0 : ℕ) = ∑ i, (if a i = x then 1 else 0 : ℕ)
def acj (n : ℕ) (a : Fin 3 → ℕ) (f : Fin 3 → Fin 3 → ℕ) : Prop :=
  ∃ k l : Fin 3, 2 * a k = n ∧ l ≠ k ∧
    ∃ j₁ j₂ : Fin 3, j₁ ≠ j₂ ∧ uu a f j₁ = a l ∧ uu a f j₂ = a l
def aci (n : ℕ) (a : Fin 3 → ℕ) : Prop := (∃ k, 2 * a k = n) ∧ ∃ i, 4 * a i = n
variable {n : ℕ} {a : Fin 3 → ℕ} {f : Fin 3 → Fin 3 → ℕ}
theorem ams : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → ∀ l, l = i ∨ l = j ∨ l = k := by
  decide
theorem aky {M : Type*} [AddCommMonoid M] (g : Fin 3 → M) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : ∑ l, g l = g i + g j + g k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [Fin.sum_univ_three] <;> abel
theorem aay {e : Fin 3 → ℚ} (he : e ∈ dw n a) (c : Fin 3 → ℚ)
    (hc1 : ∀ i j, a i = a j → c i = c j) (hc2 : ∀ k, 2 * a k = n → c k = 0) :
    ∑ i, e i * c i = 0 := by
  unfold dw at he
  induction he using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨i, j, _, hij, rfl⟩ | ⟨k, hk, rfl⟩
    · simp [sub_mul, Finset.sum_sub_distrib, Pi.single_apply, hc1 i j hij]
    · simp [Pi.single_apply, hc2 k hk]
  | zero => simp
  | add x y _ _ hx hy => simp [add_mul, Finset.sum_add_distrib, hx, hy]
  | smul r x _ hx => simp [mul_assoc, ← Finset.mul_sum, hx]
theorem akh {e : Fin 3 → ℚ} (he : e ∈ dw n a) (i : Fin 3)
    (hlone : ∀ q, q ≠ i → a q ≠ a i) (hnr : 2 * a i ≠ n) : e i = 0 := by
  have h := aay he (fun p => if p = i then 1 else 0)
    (fun p q hpq => by
      by_cases hp : p = i <;> by_cases hq : q = i <;> simp only [hp, hq, if_true, if_false]
      · subst hp; exact absurd hpq.symm (hlone q hq)
      · subst hq; exact absurd hpq (hlone p hp))
    (fun k hk => by
      by_cases h : k = i
      · subst h; exact absurd hk hnr
      · simp [h])
  simpa using h
theorem aoj (l : Fin 3) :
    ev f l = (FF f l : ℚ) - 1 - ((FF f 0 : ℚ) - 1 + ((FF f 1 : ℚ) - 1) + ((FF f 2 : ℚ) - 1)) := by
  simp [ev, dv, δ, Fin.sum_univ_three]; ring
theorem yw (hf : ∀ j, f j ≠ 0) (j : Fin 3) : 1 ≤ ∑ i, f j i := by
  by_contra h
  apply hf j
  funext i
  have h0 : ∑ i, f j i = 0 := by omega
  exact (Finset.sum_eq_zero_iff.mp h0) i (Finset.mem_univ _)
theorem akg (f : Fin 3 → Fin 3 → ℕ) : ∑ i, FF f i = ∑ j, ∑ i, f j i := by
  simp only [FF]; exact Finset.sum_comm
theorem anz (hf : ∀ j, f j ≠ 0) : 3 ≤ ∑ i, FF f i := by
  rw [akg, Fin.sum_univ_three]
  have := yw hf 0; have := yw hf 1; have := yw hf 2
  omega
theorem akz (r : Fin 3 → ℕ) (hr : ∑ i, r i = 1) (x : ℕ) :
    (if ∑ i, r i * a i = x then 1 else 0 : ℕ) = ∑ i, r i * (if a i = x then 1 else 0) := by
  simp only [Fin.sum_univ_three] at *
  have : (r 0 = 1 ∧ r 1 = 0 ∧ r 2 = 0) ∨ (r 0 = 0 ∧ r 1 = 1 ∧ r 2 = 0) ∨
      (r 0 = 0 ∧ r 1 = 0 ∧ r 2 = 1) := by omega
  rcases this with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> simp [h0, h1, h2]
theorem aeb (hf : ∀ j, f j ≠ 0) (hM : ∑ i, FF f i = 3) (x : ℕ) :
    ∑ j, (if uu a f j = x then 1 else 0 : ℕ) = ∑ i, FF f i * (if a i = x then 1 else 0) := by
  rw [akg, Fin.sum_univ_three] at hM
  have h0 := yw hf 0; have h1 := yw hf 1; have h2 := yw hf 2
  have hr : ∑ i, f 0 i = 1 ∧ ∑ i, f 1 i = 1 ∧ ∑ i, f 2 i = 1 := by omega
  have hrow : ∀ j, ∑ i, f j i = 1 := by
    intro j; fin_cases j
    exacts [hr.1, hr.2.1, hr.2.2]
  calc ∑ j, (if uu a f j = x then 1 else 0 : ℕ)
      = ∑ j, ∑ i, f j i * (if a i = x then 1 else 0) :=
        Finset.sum_congr rfl fun j _ => akz (f j) (hrow j) x
    _ = ∑ i, FF f i * (if a i = x then 1 else 0) := by
        rw [Finset.sum_comm]; simp only [FF, Finset.sum_mul]
theorem aer (hf : ∀ j, f j ≠ 0) (hR : ∀ k, 2 * a k ≠ n)
    (he : ev f ∈ dw n a) : wf a f := by
  have h1 := aay he (fun _ => 1) (fun _ _ _ => rfl) (fun k hk => absurd hk (hR k))
  simp only [Fin.sum_univ_three, aoj, mul_one] at h1
  have hM : (FF f 0 : ℚ) + FF f 1 + FF f 2 = 3 := by linarith
  have hM' : ∑ i, FF f i = 3 := by rw [Fin.sum_univ_three]; exact_mod_cast hM
  intro x
  rw [aeb hf hM' x]
  have h2 := aay he (fun i => if a i = x then 1 else 0)
    (fun i j hij => by simp [hij]) (fun k hk => absurd hk (hR k))
  simp only [Fin.sum_univ_three, aoj] at h2
  simp only [Fin.sum_univ_three]
  by_cases h0 : a 0 = x <;> by_cases h1' : a 1 = x <;> by_cases h2' : a 2 = x <;>
    simp [h0, h1', h2'] at h2 ⊢ <;> (qify; linarith)
theorem aji (x0 x1 x2 y0 y1 y2 A B : ℕ)
    (hx : x0 + x1 + x2 = 2) (hy : y0 + y1 + y2 = 2)
    (h0 : 1 ≤ x0 + y0) (h1 : 1 ≤ x1 + y1) (h2 : 1 ≤ x2 + y2) :
    (∀ z : ℕ, (if x0 * A + y0 * B = z then 1 else 0 : ℕ) + (if x1 * A + y1 * B = z then 1 else 0)
        + (if x2 * A + y2 * B = z then 1 else 0) =
        (if A = z then 1 else 0) + (if B = z then 1 else 0) + (if A + B = z then 1 else 0)) ∨
    ((x0 * A + y0 * B = B ∧ x1 * A + y1 * B = B) ∨ (x0 * A + y0 * B = B ∧ x2 * A + y2 * B = B) ∨
      (x1 * A + y1 * B = B ∧ x2 * A + y2 * B = B)) ∨
    ((x0 * A + y0 * B = A ∧ x1 * A + y1 * B = A) ∨ (x0 * A + y0 * B = A ∧ x2 * A + y2 * B = A) ∨
      (x1 * A + y1 * B = A ∧ x2 * A + y2 * B = A)) := by
  have : x0 ≤ 2 := by omega
  have : x1 ≤ 2 := by omega
  have : x2 ≤ 2 := by omega
  have : y0 ≤ 2 := by omega
  have : y1 ≤ 2 := by omega
  have : y2 ≤ 2 := by omega
  interval_cases x0 <;> interval_cases x1 <;> interval_cases x2 <;> try omega
  all_goals (interval_cases y0 <;> interval_cases y1 <;> interval_cases y2 <;> try omega)
  all_goals first
    | (left; intro z; (try simp only [zero_mul, one_mul, zero_add, add_zero]);
        (try (split_ifs <;> omega)); done)
    | (right; left; simp; done)
    | (right; right; simp; done)
theorem ajj {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hk : 2 * a k = n) (hrel : a i + a j = a k) (hf : ∀ j, f j ≠ 0)
    (hFk : FF f k = 0) (hFi : FF f i = 2) (hFj : FF f j = 2) : wf a f ∨ acj n a f := by
  have hz : ∀ r, f r k = 0 := fun r =>
    (Finset.sum_eq_zero_iff.mp hFk) r (Finset.mem_univ _)
  have hu : ∀ r, uu a f r = f r i * a i + f r j * a j := by
    intro r
    simp only [uu]
    rw [aky (fun l => f r l * a l) hij hik hjk, hz r]
    simp
  have hx : f 0 i + f 1 i + f 2 i = 2 := by
    have := hFi; simp only [FF, Fin.sum_univ_three] at this; exact this
  have hy : f 0 j + f 1 j + f 2 j = 2 := by
    have := hFj; simp only [FF, Fin.sum_univ_three] at this; exact this
  have hne : ∀ r, 1 ≤ f r i + f r j := by
    intro r
    have := yw hf r
    rw [aky (fun l => f r l) hij hik hjk, hz r] at this
    simpa using this
  rcases aji (f 0 i) (f 1 i) (f 2 i) (f 0 j) (f 1 j) (f 2 j) (a i) (a j) hx hy
    (hne 0) (hne 1) (hne 2) with h | h | h
  · left
    intro z
    rw [Fin.sum_univ_three, hu 0, hu 1, hu 2, aky (fun l => if a l = z then 1 else 0) hij hik hjk,
      ← hrel]
    exact h z
  · right
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨k, j, hk, hjk, 0, 1, by decide, by rw [hu]; exact h1, by rw [hu]; exact h2⟩
    · exact ⟨k, j, hk, hjk, 0, 2, by decide, by rw [hu]; exact h1, by rw [hu]; exact h2⟩
    · exact ⟨k, j, hk, hjk, 1, 2, by decide, by rw [hu]; exact h1, by rw [hu]; exact h2⟩
  · right
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨k, i, hk, hik, 0, 1, by decide, by rw [hu]; exact h1, by rw [hu]; exact h2⟩
    · exact ⟨k, i, hk, hik, 0, 2, by decide, by rw [hu]; exact h1, by rw [hu]; exact h2⟩
    · exact ⟨k, i, hk, hik, 1, 2, by decide, by rw [hu]; exact h1, by rw [hu]; exact h2⟩
theorem wc {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hpos : ∀ i, 1 ≤ a i) (hsum : ∑ i, a i = n) (hf : ∀ j, f j ≠ 0)
    (hk : 2 * a k = n) (hRI : ¬ aci n a) (he : ev f ∈ dw n a) :
    wf a f ∨ acj n a f := by
  have hs := hsum
  rw [aky a hij hik hjk] at hs
  have hrel : a i + a j = a k := by omega
  have hpi := hpos i; have hpj := hpos j
  have hij' : a i ≠ a j := fun h => hRI ⟨⟨k, hk⟩, ⟨i, by omega⟩⟩
  have hei : ev f i = 0 := akh he i (fun q hq => by
      rcases ams i j k hij hik hjk q with rfl | rfl | rfl
      · exact absurd rfl hq
      · exact fun h => hij' h.symm
      · omega) (by omega)
  have hej : ev f j = 0 := akh he j (fun q hq => by
      rcases ams i j k hij hik hjk q with rfl | rfl | rfl
      · exact hij'
      · exact absurd rfl hq
      · omega) (by omega)
  have hδ : ∀ l, ev f l = (FF f l : ℚ) - 1 - ((FF f i : ℚ) - 1 + ((FF f j : ℚ) - 1) + ((FF f k : ℚ) - 1)) := by
    intro l; simp only [ev, dv, δ]; rw [aky (fun l => (FF f l : ℚ) - 1) hij hik hjk]
  rw [hδ] at hei hej
  have e1 : (FF f i : ℚ) = FF f j := by linarith
  have e2 : (FF f i : ℚ) + FF f k = 2 := by linarith
  have n1 : FF f i = FF f j := by exact_mod_cast e1
  have n2 : FF f i + FF f k = 2 := by exact_mod_cast e2
  have hm := anz hf
  rw [aky (FF f) hij hik hjk] at hm
  by_cases h2 : FF f i = 2
  · exact ajj hij hik hjk hk hrel hf (by omega) h2 (by omega)
  ·
    left
    have hall : ∀ l, FF f l = 1 := by
      intro l; rcases ams i j k hij hik hjk l with rfl | rfl | rfl <;> omega
    have hM : ∑ l, FF f l = 3 := by simp [hall]
    intro x
    rw [aeb hf hM x]
    simp [hall]
theorem aoy (hpos : ∀ i, 1 ≤ a i) (hsum : ∑ i, a i = n) (hf : ∀ j, f j ≠ 0)
    (hRI : ¬ aci n a) (he : ev f ∈ dw n a) : wf a f ∨ acj n a f := by
  by_cases hR : ∃ k, 2 * a k = n
  · obtain ⟨k, hk⟩ := hR
    fin_cases k
    · exact wc (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide)
        hpos hsum hf hk hRI he
    · exact wc (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide)
        hpos hsum hf hk hRI he
    · exact wc (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
        hpos hsum hf hk hRI he
  · push Not at hR
    exact Or.inl (aer hf hR he)
theorem adl (hpos : ∀ i, 1 ≤ a i) (hsum : ∑ i, a i = n) (hf : ∀ j, f j ≠ 0)
    (hu : ∑ j, uu a f j = n) (hRI : aci n a) : wf a f := by
  obtain ⟨⟨k, hk⟩, ⟨i, hi⟩⟩ := hRI
  obtain ⟨t, rfl⟩ : ∃ t, n = 4 * t := ⟨a i, hi.symm⟩
  have ht : ∀ l, a l = t ∨ a l = 2 * t := by
    rw [Fin.sum_univ_three] at hsum
    intro l
    fin_cases i <;> fin_cases k <;> fin_cases l <;> simp at hi hk ⊢ <;> omega
  have htp : 1 ≤ t := by have := hpos i; omega
  have hc : ∀ r, ∃ c, uu a f r = t * c ∧ 1 ≤ c := by
    intro r
    have hdvd : t ∣ uu a f r := Finset.dvd_sum fun l _ => by
      rcases ht l with h | h <;> rw [h]
      · exact Dvd.intro_left _ rfl
      · exact Dvd.dvd.mul_left (Dvd.intro_left 2 rfl) _
    have hge : t * ∑ l, f r l ≤ uu a f r := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun l _ => by
        rcases ht l with h | h <;> rw [h] <;> nlinarith
    obtain ⟨c, hc⟩ := hdvd
    refine ⟨c, hc, ?_⟩
    have := yw hf r
    have h2 : t * 1 ≤ t * c := by nlinarith
    exact Nat.le_of_mul_le_mul_left h2 htp
  obtain ⟨c0, hc0, p0⟩ := hc 0
  obtain ⟨c1, hc1, p1⟩ := hc 1
  obtain ⟨c2, hc2, p2⟩ := hc 2
  rw [Fin.sum_univ_three, hc0, hc1, hc2, ← mul_add, ← mul_add] at hu
  have hcs : c0 + c1 + c2 = 4 := by
    have : t * (c0 + c1 + c2) = t * 4 := by rw [hu]; ring
    exact Nat.eq_of_mul_eq_mul_left htp this
  intro x
  rw [Fin.sum_univ_three, Fin.sum_univ_three, hc0, hc1, hc2]
  rw [Fin.sum_univ_three] at hsum
  have hshape : (a 0 = t ∧ a 1 = t ∧ a 2 = 2 * t) ∨ (a 0 = t ∧ a 1 = 2 * t ∧ a 2 = t) ∨
      (a 0 = 2 * t ∧ a 1 = t ∧ a 2 = t) := by
    rcases ht 0 with h0 | h0 <;> rcases ht 1 with h1 | h1 <;> rcases ht 2 with h2 | h2 <;> omega
  have hcases : (c0 = 1 ∧ c1 = 1 ∧ c2 = 2) ∨ (c0 = 1 ∧ c1 = 2 ∧ c2 = 1) ∨
      (c0 = 2 ∧ c1 = 1 ∧ c2 = 1) := by omega
  rcases hshape with ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ <;>
  rcases hcases with ⟨d0, d1, d2⟩ | ⟨d0, d1, d2⟩ | ⟨d0, d1, d2⟩ <;>
    (rw [e0, e1, e2, d0, d1, d2]; split_ifs <;> omega)
theorem afp (hpos : ∀ i, 1 ≤ a i) (hsum : ∑ i, a i = n) (hf : ∀ j, f j ≠ 0)
    (hu : ∑ j, uu a f j = n) (he : ev f ∈ dw n a) : wf a f ∨ acj n a f := by
  by_cases hRI : aci n a
  · exact Or.inl (adl hpos hsum hf hu hRI)
  · exact aoy hpos hsum hf hRI he
theorem aoi (hn : 3 ≤ n) (hpos : ∀ i, 1 ≤ a i) (hsum : ∑ i, a i = n)
    (hf : ∀ j, f j ≠ 0) (hu : ∑ j, uu a f j = n)
    (hS : jr n a = dw n a)
    (hK : ∀ k : ℤ, Int.gcd k n = 1 → K1 n a f k ∧ K2 n a f k) :
    wf a f ∨ acj n a f :=
  afp hpos hsum hf hu (hS ▸ ux hn hpos hsum hf hu hK)
end Erdos634.LemmaF
end
section
namespace Erdos634.Geometry.CaseA.LemmaK1
open Erdos634.Geometry Complex Erdos634.Geometry.CaseA.LemmaV Erdos634.LemmaKStar
theorem acy {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : k.Coprime (4 * n)) :
    ∃ σ : Kf n →ₐ[ℚ] ℂ,
      σ (IntermediateField.AdjoinSimple.gen ℚ (dc n)) = dc n ^ k := by
  have hζ := adv hn
  have hint : IsIntegral ℚ (dc n) := (hζ.isIntegral (by omega)).tower_top
  have hroot : dc n ^ k ∈ (minpoly ℚ (dc n)).aroots ℂ := by
    rw [Polynomial.mem_aroots]
    refine ⟨minpoly.ne_zero hint, ?_⟩
    rw [← Polynomial.cyclotomic_eq_minpoly_rat hζ (by omega)]
    have h := (Polynomial.isRoot_cyclotomic_iff_charZero (R := ℂ) (by omega : 0 < 4 * n)).mpr
      (hζ.pow_of_coprime k hk)
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
    exact h
  exact ⟨(IntermediateField.algHomAdjoinIntegralEquiv ℚ hint).symm ⟨_, hroot⟩,
    IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hint _⟩
noncomputable def eS (n j : ℕ) : Kf n :=
  let g := IntermediateField.AdjoinSimple.gen ℚ (dc n)
  g ^ (3 * n) * g ^ (4 * n - 2 * j) * (g ^ (4 * j) - 1)
theorem anf {n : ℕ} (hn : 0 < n) {j : ℕ} (hj : 2 * j ≤ 4 * n) :
    ((eS n j : Kf n) : ℂ) = ((2 * Real.sin ((j : ℝ) * Real.pi / n) : ℝ) : ℂ) := by
  rw [ajy hn hj, eS]
  simp
theorem alr {n : ℕ} (hn : 0 < n) (k : ℕ) {j : ℕ} (hj : 2 * j ≤ 4 * n) :
    (dc n ^ k) ^ (4 * n - 2 * j) * ((dc n ^ k) ^ (4 * j) - 1)
      = I * ((2 * Real.sin (((j * k : ℕ) : ℝ) * Real.pi / n) : ℝ) : ℂ) := by
  set θ : ℝ := ((j * k : ℕ) : ℝ) * Real.pi / n
  have hE : (dc n ^ k) ^ (2 * j) = Complex.exp ((θ : ℂ) * I) := by
    rw [← pow_mul, show k * (2 * j) = 2 * (j * k) by ring, vl hn]
  have h1 : (dc n ^ k) ^ (4 * n - 2 * j) * (dc n ^ k) ^ (2 * j) = 1 := by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← mul_add, Nat.sub_add_cancel hj, pow_mul',
      (adv hn).pow_eq_one, one_pow]
  rw [hE] at h1
  have h4 : (dc n ^ k) ^ (4 * j) = Complex.exp ((θ : ℂ) * I) ^ 2 := by
    rw [← hE, ← pow_mul]; ring_nf
  have h2 : Complex.exp (-(θ : ℂ) * I) * Complex.exp ((θ : ℂ) * I) = 1 := by
    rw [← Complex.exp_add]; simp
  have hW : (dc n ^ k) ^ (4 * n - 2 * j) = Complex.exp (-(θ : ℂ) * I) :=
    mul_right_cancel₀ (Complex.exp_ne_zero _) (h1.trans h2.symm)
  rw [h4, hW]
  push_cast
  rw [Complex.sin]
  have hI : I * I = -1 := Complex.I_mul_I
  linear_combination (Complex.exp ((θ : ℂ) * I)) * h2
    + (-(Complex.exp (-(θ : ℂ) * I)) + Complex.exp ((θ : ℂ) * I)) * hI
theorem aiw {n : ℕ} (hn : 0 < n) {k : ℕ} (σ : Kf n →ₐ[ℚ] ℂ)
    (hσ : σ (IntermediateField.AdjoinSimple.gen ℚ (dc n)) = dc n ^ k) {j : ℕ}
    (hj : 2 * j ≤ 4 * n) :
    σ (eS n j) = ((dc n ^ k) ^ (3 * n) * I)
      * ((2 * Real.sin (((j * k : ℕ) : ℝ) * Real.pi / n) : ℝ) : ℂ) := by
  simp only [eS, map_mul, map_pow, map_sub, map_one, hσ]
  rw [mul_assoc, alr hn k hj]; ring
def Ψ {R : Type*} [CommRing R] (N : ℕ) (c : Fin 3 → ℕ) (s t : Fin 3 → R) : R :=
  (N : R) * s 0 * s 1 * s 2 * t 0 - (∑ k, (c k : R) * s k) ^ 2 * t 1 * t 2
theorem akl {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (N : ℕ) (c : Fin 3 → ℕ)
    (s t : Fin 3 → R) : f (Ψ N c s t) = Ψ N c (fun i => f (s i)) (fun i => f (t i)) := by
  simp [Ψ, map_sub, map_mul, map_pow, map_sum, map_natCast]
theorem apd {R : Type*} [CommRing R] (N : ℕ) (c : Fin 3 → ℕ) (u : R) (s t : Fin 3 → R) :
    Ψ N c (fun i => u * s i) (fun i => u * t i) = u ^ 4 * Ψ N c s t := by
  simp only [Ψ, Fin.sum_univ_three]; ring
theorem alq {n : ℕ} (hn : 0 < n) {N : ℕ} (c a b : Fin 3 → ℕ) (ha : ∀ i, a i < n)
    (hb : ∀ i, b i < n)
    (h : (N : ℝ) * Real.sin (a 0 * Real.pi / n) * Real.sin (a 1 * Real.pi / n) *
        Real.sin (a 2 * Real.pi / n) * Real.sin (b 0 * Real.pi / n)
      = (∑ k, (c k : ℝ) * Real.sin (a k * Real.pi / n)) ^ 2 *
        Real.sin (b 1 * Real.pi / n) * Real.sin (b 2 * Real.pi / n))
    {k : ℕ} (hk : k.Coprime (4 * n)) :
    Ψ N c (fun i => 2 * Real.sin (((a i * k : ℕ) : ℝ) * Real.pi / n))
      (fun i => 2 * Real.sin (((b i * k : ℕ) : ℝ) * Real.pi / n)) = 0 := by
  obtain ⟨σ, hσ⟩ := acy hn hk
  have hle : ∀ {j : ℕ}, j < n → 2 * j ≤ 4 * n := fun h => by omega
  have hR : Ψ N c (fun i => 2 * Real.sin ((a i : ℝ) * Real.pi / n))
      (fun i => 2 * Real.sin ((b i : ℝ) * Real.pi / n)) = 0 := by
    simp only [Ψ, Fin.sum_univ_three] at h ⊢
    linear_combination 16 * h
  have hK : Ψ N c (fun i => eS n (a i)) (fun i => eS n (b i)) = 0 := by
    apply (algebraMap (Kf n) ℂ).injective
    rw [akl, map_zero]
    have e1 : (fun i => algebraMap (Kf n) ℂ (eS n (a i)))
        = fun i => Complex.ofRealHom (2 * Real.sin ((a i : ℝ) * Real.pi / n)) := by
      funext i; exact anf hn (hle (ha i))
    have e2 : (fun i => algebraMap (Kf n) ℂ (eS n (b i)))
        = fun i => Complex.ofRealHom (2 * Real.sin ((b i : ℝ) * Real.pi / n)) := by
      funext i; exact anf hn (hle (hb i))
    have hm := akl Complex.ofRealHom N c (fun i => 2 * Real.sin ((a i : ℝ) * Real.pi / n))
      (fun i => 2 * Real.sin ((b i : ℝ) * Real.pi / n))
    rw [e1, e2, ← hm, hR, map_zero]
  have hC := congrArg σ.toRingHom hK
  rw [akl, map_zero] at hC
  have e3 : (fun i => σ.toRingHom (eS n (a i))) = fun i => ((dc n ^ k) ^ (3 * n) * I) *
      Complex.ofRealHom (2 * Real.sin (((a i * k : ℕ) : ℝ) * Real.pi / n)) := by
    funext i; exact aiw hn σ hσ (hle (ha i))
  have e4 : (fun i => σ.toRingHom (eS n (b i))) = fun i => ((dc n ^ k) ^ (3 * n) * I) *
      Complex.ofRealHom (2 * Real.sin (((b i * k : ℕ) : ℝ) * Real.pi / n)) := by
    funext i; exact aiw hn σ hσ (hle (hb i))
  have hm := akl Complex.ofRealHom N c
    (fun i => 2 * Real.sin (((a i * k : ℕ) : ℝ) * Real.pi / n))
    (fun i => 2 * Real.sin (((b i * k : ℕ) : ℝ) * Real.pi / n))
  rw [e3, e4, apd, ← hm] at hC
  have hc : ((dc n ^ k) ^ (3 * n) * I) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (Complex.exp_ne_zero _))) Complex.I_ne_zero
  have := (mul_eq_zero.mp hC).resolve_left (pow_ne_zero _ hc)
  exact Complex.ofReal_eq_zero.mp this
theorem acx {n : ℕ} (hn : 0 < n) (m : ℤ) :
    2 * Real.sin ((m : ℝ) * Real.pi / n)
      = (-1 : ℝ) ^ ⌊((m : ℚ) / n)⌋ * (2 * Real.sin (((Int.fract ((m : ℚ) / n) : ℚ) : ℝ) * Real.pi)) := by
  have hq := Int.fract_add_floor ((m : ℚ) / n)
  have hr : (m : ℝ) / n = ((Int.fract ((m : ℚ) / n) : ℚ) : ℝ) + ((⌊((m : ℚ) / n)⌋ : ℤ) : ℝ) := by
    have := congrArg (fun q : ℚ => (q : ℝ)) hq
    simp only [Rat.cast_add, Rat.cast_intCast, Rat.cast_div, Rat.cast_natCast] at this
    exact this.symm
  have : (m : ℝ) * Real.pi / n = ((Int.fract ((m : ℚ) / n) : ℚ) : ℝ) * Real.pi
      + ((⌊((m : ℚ) / n)⌋ : ℤ) : ℝ) * Real.pi := by
    rw [mul_div_right_comm, hr]; ring
  rw [this, Real.sin_add_int_mul_pi]; ring
theorem aas {q : ℚ} (h : Int.fract q ≠ 0) :
    0 < 2 * Real.sin (((Int.fract q : ℚ) : ℝ) * Real.pi) := by
  have h0 : (0 : ℝ) < ((Int.fract q : ℚ) : ℝ) := by
    exact_mod_cast lt_of_le_of_ne (Int.fract_nonneg q) (Ne.symm h)
  have h1 : ((Int.fract q : ℚ) : ℝ) < 1 := by exact_mod_cast Int.fract_lt_one q
  have := Real.sin_pos_of_pos_of_lt_pi (mul_pos h0 Real.pi_pos) (by nlinarith [Real.pi_pos])
  linarith
variable {n : ℕ} {a : Fin 3 → ℕ}
theorem mv {k k' : ℤ} (h : (n : ℤ) ∣ k' - k) (hn : 0 < n) (i : Fin 3) :
    yv n a k' i = yv n a k i := by
  obtain ⟨t, ht⟩ := h
  unfold yv
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have : (((k' * (a i : ℤ) : ℤ) : ℚ) / n) = (((k * (a i : ℤ) : ℤ) : ℚ) / n) + ((t * a i : ℤ) : ℚ) := by
    have hk' : k' = k + n * t := by linarith
    rw [hk']; push_cast; field_simp
  rw [this, Int.fract_add_intCast]
theorem ahh (hsum : ∑ i, a i = n) (hn : 0 < n) (k : ℤ) :
    ((∑ i, ⌊(((k * (a i : ℤ) : ℤ) : ℚ) / n)⌋ : ℤ) : ℚ) = k - sT n a k := by
  have h := ake hsum hn k
  unfold sT yv
  have e : ∀ i, ((⌊(((k * (a i : ℤ) : ℤ) : ℚ) / n)⌋ : ℤ) : ℚ)
      = (((k * (a i : ℤ) : ℤ) : ℚ) / n) - Int.fract ((((k * (a i : ℤ) : ℤ) : ℚ) / n)) :=
    fun i => (Int.self_sub_fract _).symm
  rw [Int.cast_sum, Finset.sum_congr rfl (fun i _ => e i), Finset.sum_sub_distrib, h]
theorem zv (hn : 0 < n) {k : ℤ} (hk : Int.gcd k n = 1) :
    ∃ k' : ℕ, k'.Coprime (4 * n) ∧ (n : ℤ) ∣ (k' : ℤ) - k := by
  classical
  set k0 : ℤ := k + 2 * n * (|k| + 1) + (if Even k then (n : ℤ) else 0) with hk0
  have hn1 : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have hpos : 0 ≤ k0 := by
    have habs := neg_abs_le k
    have : (0 : ℤ) ≤ (if Even k then (n : ℤ) else 0) := by split_ifs <;> omega
    nlinarith [abs_nonneg k, neg_abs_le k, mul_nonneg (sub_nonneg.mpr hn1) (abs_nonneg k)]
  have hodd : Odd k0 := by
    by_cases he : Even k
    · simp only [hk0, he, if_true]
      have hno : Odd (n : ℤ) := by
        rcases Int.even_or_odd (n : ℤ) with h | h
        · exfalso
          have h2k : (2 : ℤ) ∣ k := he.two_dvd
          have h2n : (2 : ℤ) ∣ (n : ℤ) := h.two_dvd
          have := Int.dvd_gcd h2k h2n
          rw [hk] at this; norm_num at this
        · exact h
      have : Even (k + 2 * n * (|k| + 1)) := he.add (by exact ⟨n * (|k| + 1), by ring⟩)
      exact this.add_odd hno
    · simp only [hk0, he, if_false, add_zero]
      rw [Int.not_even_iff_odd] at he
      exact he.add_even ⟨n * (|k| + 1), by ring⟩
  refine ⟨k0.toNat, ?_, ?_⟩
  · have hc : ((k0.toNat : ℕ) : ℤ) = k0 := Int.toNat_of_nonneg hpos
    have hoddN : Odd k0.toNat := by rw [← Int.odd_coe_nat, hc]; exact hodd
    have h4 : k0.toNat.Coprime 4 := by
      have : k0.toNat.Coprime 2 := Nat.coprime_two_right.mpr hoddN
      simpa using Nat.Coprime.pow_right 2 this
    have hcn : k0.toNat.Coprime n := by
      rw [← Nat.isCoprime_iff_coprime, hc]
      have hcop : IsCoprime k (n : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr hk
      have := hcop.add_mul_left_left (2 * (|k| + 1) + (if Even k then 1 else 0))
      convert this using 1 <;> (try rfl) <;> (rw [hk0]; split_ifs <;> ring)
    exact Nat.Coprime.mul_right h4 hcn
  · rw [Int.toNat_of_nonneg hpos, hk0]
    refine ⟨2 * (|k| + 1) + (if Even k then 1 else 0), ?_⟩
    split_ifs <;> ring
theorem agw {N : ℕ} (hN : N ≠ 0) (hn : 0 < n) (c b : Fin 3 → ℕ)
    (ha1 : ∀ i, 1 ≤ a i) (hsa : ∑ i, a i = n) (hb1 : ∀ i, 1 ≤ b i) (hsb : ∑ i, b i = n)
    (h : (N : ℝ) * Real.sin (a 0 * Real.pi / n) * Real.sin (a 1 * Real.pi / n) *
        Real.sin (a 2 * Real.pi / n) * Real.sin (b 0 * Real.pi / n)
      = (∑ k, (c k : ℝ) * Real.sin (a k * Real.pi / n)) ^ 2 *
        Real.sin (b 1 * Real.pi / n) * Real.sin (b 2 * Real.pi / n))
    {k : ℤ} (hk : Int.gcd k n = 1) : sT n a k = sT n b k := by
  obtain ⟨k', hk'c, hk'd⟩ := zv hn hk
  have hΨ := alq hn c a b (fun i => akx hsa ha1 i) (fun i => akx hsb hb1 i) h hk'c
  have hcast : ∀ j : ℕ, (((j * k' : ℕ) : ℝ)) = (((k' : ℤ) * (j : ℤ) : ℤ) : ℝ) := by
    intro j; push_cast; ring
  set fa : Fin 3 → ℤ := fun i => ⌊((((k' : ℤ) * (a i : ℤ) : ℤ) : ℚ) / n)⌋
  set fb : Fin 3 → ℤ := fun i => ⌊((((k' : ℤ) * (b i : ℤ) : ℤ) : ℚ) / n)⌋
  set pa : Fin 3 → ℝ := fun i => 2 * Real.sin (((yv n a k i : ℚ) : ℝ) * Real.pi)
  set pb : Fin 3 → ℝ := fun i => 2 * Real.sin (((yv n b k i : ℚ) : ℝ) * Real.pi)
  have hSa : ∀ i, 2 * Real.sin ((((a i * k' : ℕ)) : ℝ) * Real.pi / n) = (-1 : ℝ) ^ fa i * pa i := by
    intro i
    rw [hcast, acx hn]
    have h' := mv (a := a) hk'd hn i
    unfold yv at h'
    rw [h']
    rfl
  have hSb : ∀ i, 2 * Real.sin ((((b i * k' : ℕ)) : ℝ) * Real.pi / n) = (-1 : ℝ) ^ fb i * pb i := by
    intro i
    rw [hcast, acx hn]
    have h' := mv (a := b) hk'd hn i
    unfold yv at h'
    rw [h']
    rfl
  have hpa : ∀ i, 0 < pa i := fun i => aas (aea hsa ha1 hk i)
  have hpb : ∀ i, 0 < pb i := fun i => aas (aea hsb hb1 hk i)
  unfold Ψ at hΨ
  simp only [hSa, hSb] at hΨ
  set Y := ∑ j, (c j : ℝ) * ((-1 : ℝ) ^ fa j * pa j)
  set sgn : ℝ := (-1 : ℝ) ^ (fa 0 + fa 1 + fa 2 + fb 0 + fb 1 + fb 2) with hsgn_def
  have hsgn : sgn * (pa 0 * pa 1 * pa 2 * pb 0 * pb 1 * pb 2) * N
      = (Y * ((-1 : ℝ) ^ fb 1 * pb 1) * ((-1 : ℝ) ^ fb 2 * pb 2)) ^ 2 := by
    have hz : ∀ x y : ℤ, (-1 : ℝ) ^ (x + y) = (-1 : ℝ) ^ x * (-1 : ℝ) ^ y :=
      fun x y => zpow_add₀ (by norm_num) x y
    rw [hsgn_def]
    simp only [hz]
    linear_combination ((-1 : ℝ) ^ fb 1 * pb 1 * ((-1 : ℝ) ^ fb 2 * pb 2)) * hΨ
  have hP : 0 < pa 0 * pa 1 * pa 2 * pb 0 * pb 1 * pb 2 * N := by
    have : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
    have := hpa 0; have := hpa 1; have := hpa 2; have := hpb 0; have := hpb 1; have := hpb 2
    positivity
  have hsgn_nn : 0 ≤ sgn := by
    by_contra hneg; push Not at hneg
    have : sgn * (pa 0 * pa 1 * pa 2 * pb 0 * pb 1 * pb 2 * N) < 0 := mul_neg_of_neg_of_pos hneg hP
    nlinarith [sq_nonneg (Y * ((-1 : ℝ) ^ fb 1 * pb 1) * ((-1 : ℝ) ^ fb 2 * pb 2))]
  have hFa := ahh hsa hn (k' : ℤ)
  have hFb := ahh hsb hn (k' : ℤ)
  have hTa : sT n a (k' : ℤ) = sT n a k := by
    unfold sT; exact Finset.sum_congr rfl (fun i _ => mv hk'd hn i)
  have hTb : sT n b (k' : ℤ) = sT n b k := by
    unfold sT; exact Finset.sum_congr rfl (fun i _ => mv hk'd hn i)
  rw [hTa] at hFa; rw [hTb] at hFb
  rw [Fin.sum_univ_three] at hFa hFb
  rcases ahb hsa ha1 hk with h1 | h1 <;> rcases ahb hsb hb1 hk with h2 | h2
  · rw [h1, h2]
  · exfalso
    rw [h1] at hFa; rw [h2] at hFb
    have hA : fa 0 + fa 1 + fa 2 = (k' : ℤ) - 1 := by
      have t : ((fa 0 + fa 1 + fa 2 : ℤ) : ℚ) = ((k' : ℤ) : ℚ) - 1 := hFa
      apply Int.cast_injective (α := ℚ); rw [t]; push_cast; ring
    have hB : fb 0 + fb 1 + fb 2 = (k' : ℤ) - 2 := by
      have t : ((fb 0 + fb 1 + fb 2 : ℤ) : ℚ) = ((k' : ℤ) : ℚ) - 2 := hFb
      apply Int.cast_injective (α := ℚ); rw [t]; push_cast; ring
    have hodd : Odd (fa 0 + fa 1 + fa 2 + fb 0 + fb 1 + fb 2) :=
      ⟨(k' : ℤ) - 2, by linarith⟩
    have : sgn = -1 := hodd.neg_one_zpow
    linarith
  · exfalso
    rw [h1] at hFa; rw [h2] at hFb
    have hA : fa 0 + fa 1 + fa 2 = (k' : ℤ) - 2 := by
      have t : ((fa 0 + fa 1 + fa 2 : ℤ) : ℚ) = ((k' : ℤ) : ℚ) - 2 := hFa
      apply Int.cast_injective (α := ℚ); rw [t]; push_cast; ring
    have hB : fb 0 + fb 1 + fb 2 = (k' : ℤ) - 1 := by
      have t : ((fb 0 + fb 1 + fb 2 : ℤ) : ℚ) = ((k' : ℤ) : ℚ) - 1 := hFb
      apply Int.cast_injective (α := ℚ); rw [t]; push_cast; ring
    have hodd : Odd (fa 0 + fa 1 + fa 2 + fb 0 + fb 1 + fb 2) :=
      ⟨(k' : ℤ) - 2, by linarith⟩
    have : sgn = -1 := hodd.neg_one_zpow
    linarith
  · rw [h1, h2]
theorem ahg {N : ℕ} (D : CongruentDissection N) (hn : 0 < n) (a : Fin 3 → ℕ)
    (ha : ∀ i, D.model.angleAt i = a i * Real.pi / n) (f : Fin 3 → Fin 3 → ℕ)
    (hf : ∀ j, D.target.angleAt j = (uu a f j : ℕ) * Real.pi / n)
    {k : ℤ} (hk : Int.gcd k n = 1) : K1 n a f k := by
  obtain ⟨c, hc⟩ := apt D
  have hN : N ≠ 0 := D.toDissection.pos.ne'
  have hA := fun i => lb hn (ha i) (jm _ i) (fc _ i)
  have hB := fun j => lb hn (hf j) (jm _ j) (fc _ j)
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have sum_of : ∀ (T : Tri) (b : Fin 3 → ℕ), (∀ i, T.angleAt i = b i * Real.pi / n) →
      ∑ i, b i = n := by
    intro T b hb
    have hs := T.angleAt_sum
    rw [hb 0, hb 1, hb 2] at hs
    have hnn : (n : ℝ) * (Real.pi / n) = Real.pi := by field_simp
    have key : (((b 0 + b 1 + b 2 : ℕ) : ℝ) - n) * (Real.pi / n) = 0 := by
      push_cast; linear_combination hs - hnn
    have hpn : Real.pi / n ≠ 0 := div_ne_zero Real.pi_ne_zero hn'
    have := sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_right hpn)
    rw [Fin.sum_univ_three]; exact_mod_cast this
  have hsa := sum_of _ a ha
  have hsb := sum_of _ (uu a f) hf
  simp only [ha, hf] at hc
  exact agw hN hn c (uu a f) (fun i => (hA i).1) hsa (fun j => (hB j).1) hsb hc hk
end Erdos634.Geometry.CaseA.LemmaK1
end
section
open Complex
namespace Erdos634.KConj
open Erdos634.Geometry Erdos634.Geometry.CaseA.LemmaV Erdos634.Geometry.CaseA.LemmaK1
open Erdos634.Geometry.A1Field
variable {n : ℕ}
theorem afu (m n : ℕ) (hm : m % 2 = 1) (hmn : m.Coprime n) : m.Coprime (4 * n) := by
  have h2 : m.Coprime 2 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; omega
  have h4 : m.Coprime 4 := by simpa using Nat.Coprime.pow_right 2 h2
  exact Nat.Coprime.mul_right h4 hmn
theorem amv (hn : 0 < n) {k : ℤ} (hk : Int.gcd k n = 1) :
    ∃ m : ℕ, m.Coprime (4 * n) ∧ m % 4 = 1 ∧ ((n : ℤ) ∣ (m : ℤ) - k ∨ (n : ℤ) ∣ (m : ℤ) + k) := by
  obtain ⟨k', hc, hd⟩ := zv hn hk
  have hc4 : k'.Coprime 4 := Nat.Coprime.coprime_mul_right_right hc
  have hcn : k'.Coprime n := Nat.Coprime.coprime_mul_left_right hc
  have hodd : k' % 2 = 1 := by
    by_contra h
    have : 2 ∣ Nat.gcd k' 4 := Nat.dvd_gcd (by omega) (by norm_num)
    rw [hc4] at this; norm_num at this
  by_cases h1 : k' % 4 = 1
  · exact ⟨k', hc, h1, Or.inl hd⟩
  · have h3 : k' % 4 = 3 := by omega
    by_cases hn2 : n % 2 = 1
    · refine ⟨k' + 2 * n, afu _ _ (by omega)
        ((Nat.coprime_add_mul_right_left k' n 2).mpr hcn), by omega, Or.inl ?_⟩
      obtain ⟨t, ht⟩ := hd
      exact ⟨t + 2, by push_cast; linarith⟩
    · by_cases hn4 : n % 4 = 2
      · refine ⟨k' + 1 * n, afu _ _ (by omega)
          ((Nat.coprime_add_mul_right_left k' n 1).mpr hcn), by omega, Or.inl ?_⟩
        obtain ⟨t, ht⟩ := hd
        exact ⟨t + 1, by push_cast; linarith⟩
      · have h4n : (4 : ℤ) ∣ n := by
          have : 4 ∣ n := by omega
          exact_mod_cast this
        obtain ⟨k'', hc', hd'⟩ := zv hn (LemmaKStar.afo hk)
        have hsum : (n : ℤ) ∣ (k'' : ℤ) + k' := by
          have := dvd_add hd' hd
          rwa [show (k'' : ℤ) - -k + ((k' : ℤ) - k) = (k'' : ℤ) + k' by ring] at this
        have h4 : (4 : ℤ) ∣ (k'' : ℤ) + k' := dvd_trans h4n hsum
        refine ⟨k'', hc', by omega, Or.inr ?_⟩
        convert hd' using 1; ring
theorem ps : dc n ∈ Kf n := IntermediateField.mem_adjoin_simple_self ℚ _
theorem adn : (starRingEnd ℂ) (dc n) = (dc n)⁻¹ := by
  rw [dc, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp [map_div₀, Complex.conj_ofReal, map_ofNat]
  ring
noncomputable def cQ : ℂ →ₐ[ℚ] ℂ := (Complex.conjAe.toAlgHom).restrictScalars ℚ
theorem ait (z : ℂ) : cQ z = (starRingEnd ℂ) z := rfl
theorem amw {x : ℂ} (hx : x ∈ Kf n) : (starRingEnd ℂ) x ∈ Kf n := by
  have hmap : (Kf n).map cQ ≤ Kf n := by
    rw [IntermediateField.adjoin_map, Set.image_singleton, IntermediateField.adjoin_simple_le_iff,
      ait, adn]
    exact inv_mem ps
  exact hmap ⟨x, hx, rfl⟩
noncomputable def afv (n : ℕ) : Kf n →ₐ[ℚ] Kf n where
  toFun x := ⟨(starRingEnd ℂ) (x : ℂ), amw x.2⟩
  map_one' := by ext; simp
  map_mul' x y := by ext; simp
  map_zero' := by ext; simp
  map_add' x y := by ext; simp
  commutes' q := by ext; simp
theorem aac (x : Kf n) : ((afv n x : Kf n) : ℂ) = (starRingEnd ℂ) (x : ℂ) := rfl
theorem amz (hn : 0 < n) : I ∈ Kf n := by rw [← kz hn]; exact pow_mem ps n
theorem aef (hn : 0 < n) (j : ℤ) :
    Complex.exp (((j : ℝ) * Real.pi / n : ℝ) * I) = dc n ^ (2 * j) := by
  rw [dc, ← Complex.exp_int_mul]
  congr 1
  have : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  push_cast; field_simp; ring
section Sigma
variable {m : ℕ} (σ : Kf n →ₐ[ℚ] ℂ)
  (hσ : σ (IntermediateField.AdjoinSimple.gen ℚ (dc n)) = dc n ^ m)
include hσ
theorem aba (x : Kf n) : σ (afv n x) = (starRingEnd ℂ) (σ x) := by
  have h : σ.comp (afv n) = cQ.comp σ := by
    apply IntermediateField.adjoin_algHom_ext ℚ
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    have e1 : afv n ⟨dc n, ps⟩ = (IntermediateField.AdjoinSimple.gen ℚ (dc n))⁻¹ := by
      ext; rw [aac]
      show (starRingEnd ℂ) (dc n) = _
      rw [adn, IntermediateField.coe_inv, IntermediateField.AdjoinSimple.coe_gen]
    have e2 : (⟨dc n, ps⟩ : Kf n) = IntermediateField.AdjoinSimple.gen ℚ (dc n) := rfl
    show σ (afv n ⟨dc n, ps⟩) = cQ (σ ⟨dc n, ps⟩)
    rw [e1, map_inv₀, e2, hσ, ait, map_pow, adn, inv_pow]
  exact congrArg (fun φ : Kf n →ₐ[ℚ] ℂ => φ x) h
theorem ajk (x : Kf n) (hx : (starRingEnd ℂ) (x : ℂ) = x) :
    (starRingEnd ℂ) (σ x) = σ x := by
  rw [← aba σ hσ]
  congr 1
  ext; rw [aac, hx]
theorem aob (hn : 0 < n) (hm4 : m % 4 = 1) : σ ⟨I, amz hn⟩ = I := by
  have e : (⟨I, amz hn⟩ : Kf n) = (IntermediateField.AdjoinSimple.gen ℚ (dc n)) ^ n := by
    ext; simp [kz hn]
  rw [e, map_pow, hσ, ← pow_mul, mul_comm, pow_mul, kz hn]
  obtain ⟨q, hq⟩ : ∃ q, m = 4 * q + 1 := ⟨m / 4, by omega⟩
  rw [hq, pow_succ, pow_mul, Complex.I_pow_four, one_pow, one_mul]
theorem aln (hn : 0 < n) (j : ℤ) :
    σ ⟨Complex.exp (((j : ℝ) * Real.pi / n : ℝ) * I), kb hn j⟩
      = Complex.exp ((((j * m : ℤ) : ℝ) * Real.pi / n : ℝ) * I) := by
  have e : (⟨Complex.exp (((j : ℝ) * Real.pi / n : ℝ) * I), kb hn j⟩ : Kf n)
      = (IntermediateField.AdjoinSimple.gen ℚ (dc n)) ^ (2 * j) := by
    ext
    show Complex.exp (((j : ℝ) * Real.pi / n : ℝ) * I) = _
    rw [aef hn]
    exact (map_zpow₀ ((Kf n).val) (IntermediateField.AdjoinSimple.gen ℚ (dc n)) (2 * j)).symm
  rw [e, map_zpow₀, hσ, aef hn, ← zpow_natCast, ← zpow_mul]
  congr 1; ring
end Sigma
end Erdos634.KConj
end
section
open MeasureTheory Set
namespace Erdos634.KMoment
open Erdos634.Geometry Erdos634.AreaDet
def aoa (i j : ℕ) : ℚ :=
  ∑ l ∈ Finset.range (j + 2), ((j + 1).choose l : ℚ) * (-1) ^ l / (((j : ℚ) + 1) * ((i : ℚ) + l + 1))
noncomputable def E2 : ah ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
theorem apk : MeasurePreserving E2 volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
    (volume_preserving_finTwoArrow ℝ)
theorem amt (x : ah) : E2 x = (x 0, x 1) := rfl
def aip : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}
theorem ago : cf = E2 ⁻¹' aip := by
  ext x; rw [abo]; rfl
theorem zf : IsClosed aip := by
  apply IsClosed.inter (isClosed_le continuous_const continuous_fst)
  apply IsClosed.inter (isClosed_le continuous_const continuous_snd)
  exact isClosed_le (continuous_fst.add continuous_snd) continuous_const
theorem ahn : IsCompact aip := by
  apply ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset zf
  rintro ⟨x, y⟩ ⟨h1, h2, h3⟩
  simp only at h1 h2 h3
  exact ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩
theorem alh (i j : ℕ) (x : ℝ) :
    ∫ y, aip.indicator (fun p : ℝ × ℝ => p.1 ^ i * p.2 ^ j) (x, y)
      = (Icc (0 : ℝ) 1).indicator (fun x => x ^ i * ((1 - x) ^ (j + 1) / (j + 1))) x := by
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · rw [indicator_of_mem hx]
    have e : (fun y => aip.indicator (fun p : ℝ × ℝ => p.1 ^ i * p.2 ^ j) (x, y))
        = (Icc (0 : ℝ) (1 - x)).indicator (fun y => x ^ i * y ^ j) := by
      funext y
      by_cases hy : y ∈ Icc (0 : ℝ) (1 - x)
      · rw [indicator_of_mem hy, indicator_of_mem]
        exact ⟨hx.1, hy.1, by linarith [hy.2]⟩
      · rw [indicator_of_notMem hy, indicator_of_notMem]
        rintro ⟨_, h2, h3⟩; exact hy ⟨h2, by simp only at h3; linarith⟩
    rw [e, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [hx.2]), intervalIntegral.integral_const_mul,
      integral_pow]
    congr 1; ring
  · rw [indicator_of_notMem hx]
    have e : (fun y => aip.indicator (fun p : ℝ × ℝ => p.1 ^ i * p.2 ^ j) (x, y)) = fun _ => 0 := by
      funext y
      rw [indicator_of_notMem]
      rintro ⟨h1, h2, h3⟩; exact hx ⟨h1, by simp only at h2 h3; linarith⟩
    rw [e, integral_zero]
theorem ald (i j : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ i * ((1 - x) ^ (j + 1) / (j + 1)) = (aoa i j : ℝ) := by
  have hexp : ∀ x : ℝ, x ^ i * ((1 - x) ^ (j + 1) / (j + 1))
      = ∑ l ∈ Finset.range (j + 2),
          (((j + 1).choose l : ℝ) * (-1) ^ l / ((j : ℝ) + 1)) * x ^ (i + l) := by
    intro x
    have hb : (1 - x) ^ (j + 1) = ∑ l ∈ Finset.range (j + 1 + 1),
        (-x) ^ l * 1 ^ (j + 1 - l) * ((j + 1).choose l : ℝ) := by
      rw [← add_pow]; ring
    rw [hb, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [neg_pow, one_pow, pow_add]; ring
  simp_rw [hexp]
  rw [intervalIntegral.integral_finsetSum (fun l _ => by
    exact (continuous_const.mul (continuous_pow _)).intervalIntegrable _ _)]
  unfold aoa; push_cast
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [intervalIntegral.integral_const_mul, integral_pow]
  push_cast
  have h1 : (j : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (i : ℝ) + l + 1 ≠ 0 := by positivity
  field_simp
  simp
theorem ahm (i j : ℕ) :
    ∫ x in cf, (x 0) ^ i * (x 1) ^ j = (aoa i j : ℝ) := by
  rw [ago]
  have h := apk.setIntegral_preimage_emb E2.measurableEmbedding
    (fun p : ℝ × ℝ => p.1 ^ i * p.2 ^ j) aip
  simp only [amt] at h
  rw [h, ← integral_indicator zf.measurableSet]
  have hint : Integrable (aip.indicator (fun p : ℝ × ℝ => p.1 ^ i * p.2 ^ j)) volume := by
    rw [integrable_indicator_iff zf.measurableSet]
    exact ((continuous_fst.pow i).mul (continuous_snd.pow j)).continuousOn.integrableOn_compact
      ahn
  rw [Measure.volume_eq_prod] at hint ⊢
  rw [integral_prod _ hint]
  simp_rw [alh]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, ald]
end Erdos634.KMoment
end
section
open MeasureTheory Set MvPolynomial
namespace Erdos634.KMoment
open Erdos634.Geometry Erdos634.AreaDet
section Alg
variable {R S : Type*} [Field R] [CharZero R] [Field S] [CharZero S]
noncomputable def Lf (c : Fin 3 → Fin 2 → R) (v : Fin 2) : MvPolynomial (Fin 2) R :=
  C (c 0 v) + X 0 * C (c 1 v - c 0 v) + X 1 * C (c 2 v - c 0 v)
noncomputable def Qm (c : Fin 3 → Fin 2 → R) (i j : ℕ) : MvPolynomial (Fin 2) R :=
  Lf c 0 ^ i * Lf c 1 ^ j
noncomputable def Λ (Q : MvPolynomial (Fin 2) R) : R :=
  ∑ m ∈ Q.support, coeff m Q * ((aoa (m 0) (m 1) : ℚ) : R)
def aaf (c : Fin 3 → Fin 2 → R) : R :=
  (c 1 0 - c 0 0) * (c 2 1 - c 0 1) - (c 1 1 - c 0 1) * (c 2 0 - c 0 0)
theorem ahl (φ : R →+* S) (c : Fin 3 → Fin 2 → R) (i j : ℕ) :
    map φ (Qm c i j) = Qm (fun k v => φ (c k v)) i j := by
  simp [Qm, Lf, map_mul, map_pow, map_add, map_C, map_X, map_sub]
theorem aki (φ : R →+* S) (Q : MvPolynomial (Fin 2) R) : φ (Λ Q) = Λ (map φ Q) := by
  unfold Λ
  rw [support_map_of_injective Q φ.injective, map_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [map_mul, coeff_map, map_ratCast]
theorem yy (φ : R →+* S) (c : Fin 3 → Fin 2 → R) :
    φ (aaf c) = aaf (fun k v => φ (c k v)) := by
  simp [aaf, map_sub, map_mul]
end Alg
def cT (T : Tri) : Fin 3 → Fin 2 → ℝ := fun k v => T.pts k v
theorem akj (T : Tri) : aaf (cT T) = T.det := by
  simp [aaf, cT, Tri.det]
theorem acm (Q : MvPolynomial (Fin 2) ℝ) :
    ∫ x in cf, eval (fun v => x v) Q = Λ Q := by
  simp_rw [eval_eq']
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl (fun m _ => ?_)
    simp_rw [Fin.prod_univ_two]
    rw [integral_const_mul, ahm]
  · intro m _
    apply ContinuousOn.integrableOn_compact (jl)
    apply Continuous.continuousOn
    apply continuous_const.mul
    apply continuous_finsetProd
    intro v _
    exact ((PiLp.continuous_apply 2 _ v)).pow _
theorem afq (T : Tri) (x : ah) :
    gf T x = x 0 • (T.pts 1 - T.pts 0) + x 1 • (T.pts 2 - T.pts 0) := by
  rw [gf, Module.Basis.constr_apply, Finsupp.sum_fintype _ _ (fun i => by simp),
    Fin.sum_univ_two, adb, adb]
  rfl
theorem aec (T : Tri) (x : ah) (v : Fin 2) :
    (T.pts 0 + gf T x) v = eval (fun w => x w) (Lf (cT T) v) := by
  rw [afq]
  simp [Lf, cT]
  ring
theorem acl (T : Tri) (i j : ℕ) :
    ∫ x in T.carrier, (x 0) ^ i * (x 1) ^ j = |T.det| * Λ (Qm (cT T) i j) := by
  set L := (gf T).toContinuousLinearMap with hL
  set f : ah → ah := fun x => T.pts 0 + L x with hf
  have himg : f '' cf = T.carrier := by
    rw [← oq T]
    congr 1
  have hdet0 : LinearMap.det (gf T) = T.det := by
    have := adx T
    rw [ug] at this
    rw [this, Tri.det]; ring
  have hdet : L.det = T.det := by rw [hL, LinearMap.det_toContinuousLinearMap, hdet0]
  have hne : LinearMap.det (gf T) ≠ 0 := by rw [hdet0]; exact T.det_ne_zero
  have hinj : Function.Injective L := fun x y h =>
    (LinearMap.equivOfDetNeZero _ hne).injective h
  rw [← himg, integral_image_eq_integral_abs_det_fderiv_smul volume (f' := fun _ => L)
    jl.measurableSet
    (fun x _ => (L.hasFDerivAt.const_add (T.pts 0)).hasFDerivWithinAt)
    (fun x _ y _ h => hinj (add_left_cancel h))]
  simp only [hdet, smul_eq_mul]
  rw [integral_const_mul, ← acm]
  congr 1
  refine setIntegral_congr_fun jl.measurableSet (fun x _ => ?_)
  simp only [hL, LinearMap.coe_toContinuousLinearMap']
  rw [aec, aec, Qm, map_mul, map_pow, map_pow]
end Erdos634.KMoment
end
section
open MeasureTheory Set MvPolynomial
namespace Erdos634.KMoment
open Erdos634.Geometry
variable {ι : Type*} [Fintype ι] {U : ι → Set ah} (c : ι → ℝ)
noncomputable def xg (U : ι → Set ah) (x : ah) : ℝ := ∑ k, c k * (U k).indicator 1 x
theorem aim (h : ah → ℝ) (x : ah) :
    h x * xg c U x = ∑ k, c k * (U k).indicator h x := by
  rw [xg, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  by_cases hx : x ∈ U k
  · simp [indicator_of_mem hx]; ring
  · simp [indicator_of_notMem hx]
theorem jp (hU : ∀ k, IsCompact (U k)) {h : ah → ℝ} (hh : Continuous h) :
    Integrable (fun x => h x * xg c U x) := by
  simp_rw [aim]
  refine integrable_finsetSum _ (fun k _ => ?_)
  exact ((integrable_indicator_iff (hU k).measurableSet).mpr
    (hh.continuousOn.integrableOn_compact (hU k))).const_mul _
theorem acn (hU : ∀ k, IsCompact (U k)) {h : ah → ℝ} (hh : Continuous h) :
    ∫ x, h x * xg c U x = ∑ k, c k * ∫ x in U k, h x := by
  simp_rw [aim]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [integral_const_mul, integral_indicator (hU k).measurableSet]
  · intro k _
    exact ((integrable_indicator_iff (hU k).measurableSet).mpr
      (hh.continuousOn.integrableOn_compact (hU k))).const_mul _
theorem kw (v : Fin 2) : Continuous (fun x : ah => x v) := PiLp.continuous_apply 2 _ v
theorem ahc (P : MvPolynomial (Fin 2) ℝ) : Continuous (fun x : ah => eval (fun v => x v) P) := by
  simp_rw [eval_eq']
  exact continuous_finsetSum _ (fun m _ => continuous_const.mul
    (continuous_finsetProd _ (fun v _ => (kw v).pow _)))
theorem aik (hU : ∀ k, IsCompact (U k))
    (hmom : ∀ i j : ℕ, ∑ k, c k * ∫ x in U k, (x 0) ^ i * (x 1) ^ j = 0)
    (P : MvPolynomial (Fin 2) ℝ) : ∫ x, eval (fun v => x v) P * xg c U x = 0 := by
  rw [acn c hU (ahc P)]
  simp_rw [eval_eq', Fin.prod_univ_two]
  have : ∀ k, ∫ x in U k, ∑ m ∈ P.support, coeff m P * ((x 0) ^ m 0 * (x 1) ^ m 1)
      = ∑ m ∈ P.support, coeff m P * ∫ x in U k, (x 0) ^ m 0 * (x 1) ^ m 1 := by
    intro k
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul]
    · intro m _
      exact (continuous_const.mul (((kw 0).pow _).mul ((kw 1).pow _))).continuousOn
        |>.integrableOn_compact (hU k)
  simp_rw [this, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero (fun m _ => ?_)
  have h := hmom (m 0) (m 1)
  calc ∑ k, c k * (coeff m P * ∫ x in U k, (x 0) ^ m 0 * (x 1) ^ m 1)
      = coeff m P * ∑ k, c k * ∫ x in U k, (x 0) ^ m 0 * (x 1) ^ m 1 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k _ => by ring)
    _ = 0 := by rw [h, mul_zero]
section SW
variable (R : ℝ)
abbrev Kb := Metric.closedBall (0 : ah) R
instance : CompactSpace (Kb R) := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 R)
def crd (v : Fin 2) : C(Kb R, ℝ) := ⟨fun x => (x : ah) v, (kw v).comp continuous_subtype_val⟩
noncomputable def aok : Subalgebra ℝ C(Kb R, ℝ) := (aeval (crd R)).range
theorem aio (P : MvPolynomial (Fin 2) ℝ) (x : Kb R) :
    (aeval (crd R) P) x = eval (fun v => (x : ah) v) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [_root_.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp => simp [hp, crd]
theorem alb : (aok R).SeparatesPoints := by
  intro x y hxy
  have : ∃ v, (x : ah) v ≠ (y : ah) v := by
    by_contra h; push Not at h
    exact hxy (Subtype.ext (PiLp.ext h))
  obtain ⟨v, hv⟩ := this
  exact ⟨crd R v, ⟨crd R v, ⟨X v, by simp⟩, rfl⟩, hv⟩
end SW
theorem aaz (hU : ∀ k, IsCompact (U k))
    (hmom : ∀ i j : ℕ, ∑ k, c k * ∫ x in U k, (x 0) ^ i * (x 1) ^ j = 0) :
    ∀ᵐ x, xg c U x = 0 := by
  have hint : Integrable (xg c U) := by
    have := jp c hU (h := fun _ => (1 : ℝ)) continuous_const
    simpa using this
  obtain ⟨R, hR⟩ := (isCompact_iUnion hU).isBounded.subset_closedBall (0 : ah)
  have hsupp : ∀ x, x ∉ Metric.closedBall (0 : ah) R → xg c U x = 0 := by
    intro x hx
    refine Finset.sum_eq_zero (fun k _ => ?_)
    rw [indicator_of_notMem (fun h => hx (hR (mem_iUnion.mpr ⟨k, h⟩))), mul_zero]
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hint.locallyIntegrable
  intro g hg _
  have hgc : Continuous g := hg.continuous
  simp only [smul_eq_mul]
  set C := ∫ x, |xg c U x|
  have key : ∀ ε > 0, |∫ x, g x * xg c U x| ≤ ε * C := by
    intro ε hε
    let gK : C(Kb R, ℝ) := ⟨fun x => g x, hgc.comp continuous_subtype_val⟩
    obtain ⟨⟨p, hpA⟩, hp⟩ :=
      ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints (aok R)
        (alb R) gK ε hε
    obtain ⟨P, rfl⟩ := hpA
    have hP := aik c hU hmom P
    have hdiff : ∫ x, g x * xg c U x
        = ∫ x, (g x - eval (fun v => x v) P) * xg c U x := by
      simp_rw [sub_mul]
      rw [integral_sub (jp c hU hgc) (jp c hU (ahc P)), hP,
        sub_zero]
    rw [hdiff, ← Real.norm_eq_abs]
    have hb : ∀ x, ‖(g x - eval (fun v => x v) P) * xg c U x‖ ≤ ε * |xg c U x| := by
      intro x
      by_cases hx : x ∈ Metric.closedBall (0 : ah) R
      · rw [norm_mul, Real.norm_eq_abs]
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        have h1 := ContinuousMap.norm_coe_le_norm ((aeval (crd R)) P - gK) ⟨x, hx⟩
        rw [ContinuousMap.sub_apply, aio, Real.norm_eq_abs] at h1
        have h2 : |g x - eval (fun v => x v) P| = |eval (fun v => x v) P - g x| := abs_sub_comm _ _
        rw [h2]; exact (h1.trans hp.le)
      · rw [hsupp x hx]; simp
    calc ‖∫ x, (g x - eval (fun v => x v) P) * xg c U x‖
        ≤ ∫ x, ε * |xg c U x| :=
          norm_integral_le_of_norm_le (hint.abs.const_mul ε) (Filter.Eventually.of_forall hb)
      _ = ε * C := integral_const_mul _ _
  have hC : 0 ≤ C := integral_nonneg (fun x => abs_nonneg _)
  have : |∫ x, g x * xg c U x| ≤ 0 := by
    apply le_of_forall_pos_le_add
    intro δ hδ
    have := key (δ / (C + 1)) (div_pos hδ (by linarith))
    calc _ ≤ δ / (C + 1) * C := this
      _ ≤ 0 + δ := by
        rw [zero_add, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith
  exact abs_nonpos_iff.mp this
end Erdos634.KMoment
end
section
open Complex MeasureTheory Set
namespace Erdos634.KConj
open Erdos634.Geometry Erdos634.Geometry.CaseA.LemmaV Erdos634.KMoment Erdos634.CertCoord
variable {n m : ℕ} (hn : 0 < n) (σ : Kf n →ₐ[ℚ] ℂ)
  (hσ : σ (IntermediateField.AdjoinSimple.gen ℚ (dc n)) = dc n ^ m) (hm4 : m % 4 = 1)
noncomputable def reK (x : Kf n) : Kf n := (x + afv n x) / 2
noncomputable def imK (x : Kf n) : Kf n := (x - afv n x) / (2 * ⟨I, amz hn⟩)
theorem aoc (x : Kf n) : ((reK x : Kf n) : ℂ) = (((x : ℂ).re : ℝ) : ℂ) := by
  rw [Complex.re_eq_add_conj, reK]; simp [aac]; norm_cast
theorem aod (x : Kf n) : ((imK hn x : Kf n) : ℂ) = (((x : ℂ).im : ℝ) : ℂ) := by
  rw [Complex.im_eq_sub_conj, imK]; simp [aac]; norm_cast
include hσ in
theorem alj (x : Kf n) : σ (reK x) = (((σ x).re : ℝ) : ℂ) := by
  rw [reK, map_div₀, map_add, aba σ hσ, Complex.re_eq_add_conj, map_ofNat]
include hσ hm4 in
theorem alm (x : Kf n) : σ (imK hn x) = (((σ x).im : ℝ) : ℂ) := by
  rw [imK, map_div₀, map_sub, aba σ hσ, map_mul, aob σ hσ hn hm4,
    Complex.im_eq_sub_conj, map_ofNat]
noncomputable def cK (T : Tri) (hT : ∀ k, fz (T.pts k) ∈ Kf n) : Fin 3 → Fin 2 → Kf n :=
  fun k => ![reK ⟨fz (T.pts k), hT k⟩, imK hn ⟨fz (T.pts k), hT k⟩]
theorem amx (T : Tri) (hT : ∀ k, fz (T.pts k) ∈ Kf n) (k : Fin 3) (v : Fin 2) :
    algebraMap (Kf n) ℂ (cK hn T hT k v) = ((cT T k v : ℝ) : ℂ) := by
  fin_cases v
  · show ((reK _ : Kf n) : ℂ) = _; rw [aoc]; simp [ajt, cT]
  · show ((imK hn _ : Kf n) : ℂ) = _; rw [aod]; simp [aju, cT]
theorem ahp (T : Tri) (hT : ∀ k, fz (T.pts k) ∈ Kf n) :
    algebraMap (Kf n) ℂ (aaf (cK hn T hT)) = ((T.det : ℝ) : ℂ) := by
  rw [yy, ← akj]
  simp only [amx]
  rw [← Complex.ofRealHom_eq_coe, yy]; rfl
theorem apn (T : Tri) (hT : ∀ k, fz (T.pts k) ∈ Kf n) (i j : ℕ) :
    algebraMap (Kf n) ℂ (Λ (Qm (cK hn T hT) i j)) = ((Λ (Qm (cT T) i j) : ℝ) : ℂ) := by
  rw [aki, ahl]
  have h2 := aki Complex.ofRealHom (Qm (cT T) i j)
  rw [ahl] at h2
  rw [Complex.ofRealHom_eq_coe] at h2
  rw [h2]
  congr 2
  funext k v
  exact amx hn T hT k v
noncomputable def sw (T : Tri) (hT : ∀ k, fz (T.pts k) ∈ Kf n) (k : Fin 3) : ℂ :=
  σ ⟨fz (T.pts k), hT k⟩
theorem uz {N : ℕ} (D : Dissection N) {h : ah → ℝ} (hh : Continuous h) :
    ∑ i, ∫ x in (D.tile i).carrier, h x = ∫ x in D.target.carrier, h x := by
  rw [← D.covers, integral_iUnion_ae (fun i => (D.tile i).nullMeasurableSet)
    (fun i j hij => D.wn hij), tsum_fintype]
  rw [D.covers]
  exact hh.continuousOn.integrableOn_compact D.target.isCompact
theorem afr (T : Tri) {V : Set ah} (hV : IsOpen V) {x : ah} (hx : x ∈ V)
    (hxT : x ∈ T.carrier) : 0 < volume (V ∩ interior T.carrier) := by
  have hcl : x ∈ closure (interior T.carrier) := by
    rw [T.convex.closure_interior_eq_closure_of_nonempty_interior T.interior_nonempty]
    exact subset_closure hxT
  obtain ⟨y, hyV, hyI⟩ := mem_closure_iff.mp hcl V hV hx
  exact (hV.inter isOpen_interior).measure_pos volume ⟨y, hyV, hyI⟩
noncomputable def aft (tile : Fin N → Tri) (target : Tri) (hN : 0 < N)
    (h : ∀ᵐ x, ∑ i, (tile i).carrier.indicator (1 : ah → ℝ) x
      = target.carrier.indicator 1 x) : Dissection N where
  target := target
  tile := tile
  covers := by
    have hbad : volume {x | ¬ (∑ i, (tile i).carrier.indicator (1 : ah → ℝ) x
        = target.carrier.indicator 1 x)} = 0 := ae_iff.mp h
    have hnn : ∀ x i, 0 ≤ (tile i).carrier.indicator (1 : ah → ℝ) x := fun x i =>
      indicator_nonneg (fun _ _ => zero_le_one) x
    apply Subset.antisymm
    · intro x hx
      by_contra hxT
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      have hpos := afr (tile i) target.isCompact.isClosed.isOpen_compl hxT hi
      apply (ne_of_gt hpos)
      refine measure_mono_null (fun y hy => ?_) hbad
      intro heq
      rw [indicator_of_notMem hy.1] at heq
      have h1 : (tile i).carrier.indicator (1 : ah → ℝ) y = 1 :=
        indicator_of_mem (interior_subset hy.2) _
      have := Finset.single_le_sum (fun j _ => hnn y j) (Finset.mem_univ i)
      linarith
    · intro x hx
      by_contra hxU
      have hcl : IsClosed (⋃ i, (tile i).carrier) :=
        isClosed_iUnion_of_finite (fun i => (tile i).isCompact.isClosed)
      have hpos := afr target hcl.isOpen_compl hxU hx
      apply (ne_of_gt hpos)
      refine measure_mono_null (fun y hy => ?_) hbad
      intro heq
      rw [indicator_of_mem (interior_subset hy.2)] at heq
      have : ∑ i, (tile i).carrier.indicator (1 : ah → ℝ) y = 0 := by
        refine Finset.sum_eq_zero (fun i _ => indicator_of_notMem ?_ _)
        exact fun hi => hy.1 (mem_iUnion.mpr ⟨i, hi⟩)
      rw [this] at heq; norm_num at heq
  interiors_disjoint := by
    intro i j hij
    rw [Set.disjoint_iff]
    rintro x ⟨hxi, hxj⟩
    have hbad : volume {x | ¬ (∑ i, (tile i).carrier.indicator (1 : ah → ℝ) x
        = target.carrier.indicator 1 x)} = 0 := ae_iff.mp h
    have hW : IsOpen (interior (tile i).carrier ∩ interior (tile j).carrier) :=
      isOpen_interior.inter isOpen_interior
    have hpos : 0 < volume (interior (tile i).carrier ∩ interior (tile j).carrier) :=
      hW.measure_pos volume ⟨x, hxi, hxj⟩
    apply (ne_of_gt hpos)
    refine measure_mono_null (fun y hy => ?_) hbad
    intro heq
    have hi1 : (tile i).carrier.indicator (1 : ah → ℝ) y = 1 :=
      indicator_of_mem (interior_subset hy.1) _
    have hj1 : (tile j).carrier.indicator (1 : ah → ℝ) y = 1 :=
      indicator_of_mem (interior_subset hy.2) _
    have hle : (tile i).carrier.indicator (1 : ah → ℝ) y
        + (tile j).carrier.indicator (1 : ah → ℝ) y
        ≤ ∑ k, (tile k).carrier.indicator (1 : ah → ℝ) y := by
      rw [← Finset.sum_pair (f := fun k => (tile k).carrier.indicator (1 : ah → ℝ) y) hij]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun k _ _ => indicator_nonneg (fun _ _ => zero_le_one) y)
    have hT1 : target.carrier.indicator (1 : ah → ℝ) y ≤ 1 := by
      by_cases hy' : y ∈ target.carrier
      · rw [indicator_of_mem hy']; rfl
      · rw [indicator_of_notMem hy']; norm_num
    linarith
section Phi
include hn hσ hm4
theorem ais (T : Tri) (hT : ∀ k, fz (T.pts k) ∈ Kf n) (k : Fin 3) :
    σ (cK hn T hT k 0) = (((sw σ T hT k).re : ℝ) : ℂ) ∧
    σ (cK hn T hT k 1) = (((sw σ T hT k).im : ℝ) : ℂ) := by
  exact ⟨alj σ hσ _, alm hn σ hσ hm4 _⟩
theorem ajo (T : Tri) (hT : ∀ k, fz (T.pts k) ∈ Kf n) :
    ((akc (sw σ T hT 0).re (sw σ T hT 0).im (sw σ T hT 1).re (sw σ T hT 1).im
      (sw σ T hT 2).re (sw σ T hT 2).im : ℝ) : ℂ) = σ (aaf (cK hn T hT)) := by
  rw [show σ (aaf (cK hn T hT)) = σ.toRingHom (aaf (cK hn T hT)) from rfl, yy]
  have h := fun k => ais hn σ hσ hm4 T hT k
  simp only [aaf, akc]
  change _ = (σ (cK hn T hT 1 0) - σ (cK hn T hT 0 0)) * (σ (cK hn T hT 2 1) - σ (cK hn T hT 0 1))
    - (σ (cK hn T hT 1 1) - σ (cK hn T hT 0 1)) * (σ (cK hn T hT 2 0) - σ (cK hn T hT 0 0))
  rw [(h 0).1, (h 0).2, (h 1).1, (h 1).2, (h 2).1, (h 2).2]
  push_cast; ring
theorem ajn (T : Tri) (hT : ∀ k, fz (T.pts k) ∈ Kf n) :
    akc (sw σ T hT 0).re (sw σ T hT 0).im (sw σ T hT 1).re (sw σ T hT 1).im
      (sw σ T hT 2).re (sw σ T hT 2).im ≠ 0 := by
  intro h
  have h1 := ajo hn σ hσ hm4 T hT
  rw [h, Complex.ofReal_zero] at h1
  have h2 : aaf (cK hn T hT) = 0 := σ.toRingHom.injective (by rw [map_zero]; exact h1.symm)
  have h3 := ahp hn T hT
  rw [h2, map_zero] at h3
  exact T.det_ne_zero (by exact_mod_cast h3.symm)
noncomputable def df (T : Tri) (hT : ∀ k, fz (T.pts k) ∈ Kf n) : Tri :=
  aon (sw σ T hT 0).re (sw σ T hT 0).im (sw σ T hT 1).re (sw σ T hT 1).im
    (sw σ T hT 2).re (sw σ T hT 2).im (ajn hn σ hσ hm4 T hT)
theorem abd (T : Tri) (hT : ∀ k, fz (T.pts k) ∈ Kf n) (k : Fin 3) :
    (df hn σ hσ hm4 T hT).pts k = uf (sw σ T hT k).re (sw σ T hT k).im := by
  fin_cases k <;> rfl
theorem jw (T : Tri) (hT : ∀ k, fz (T.pts k) ∈ Kf n) (k : Fin 3) :
    fz ((df hn σ hσ hm4 T hT).pts k) = sw σ T hT k := by
  rw [abd, adq]; simp [Complex.re_add_im]
theorem acq (T : Tri) (hT : ∀ k, fz (T.pts k) ∈ Kf n) (k : Fin 3) (v : Fin 2) :
    σ (cK hn T hT k v) = ((cT (df hn σ hσ hm4 T hT) k v : ℝ) : ℂ) := by
  have h := ais hn σ hσ hm4 T hT k
  fin_cases v
  · simp only [cT, abd]; exact h.1
  · simp only [cT, abd]; exact h.2
theorem akk (T : Tri) (hT : ∀ k, fz (T.pts k) ∈ Kf n) :
    (((df hn σ hσ hm4 T hT).det : ℝ) : ℂ) = σ (aaf (cK hn T hT)) := by
  rw [show σ (aaf (cK hn T hT)) = σ.toRingHom (aaf (cK hn T hT)) from rfl, yy, ← akj]
  have e : (fun k v => σ.toRingHom (cK hn T hT k v))
      = fun k v => ((cT (df hn σ hσ hm4 T hT) k v : ℝ) : ℂ) := by
    funext k v; exact acq hn σ hσ hm4 T hT k v
  rw [e, ← Complex.ofRealHom_eq_coe, yy]; rfl
theorem apl (T : Tri) (hT : ∀ k, fz (T.pts k) ∈ Kf n) (i j : ℕ) :
    σ (Λ (Qm (cK hn T hT) i j)) = ((Λ (Qm (cT (df hn σ hσ hm4 T hT)) i j) : ℝ) : ℂ) := by
  have h1 := aki σ.toRingHom (Qm (cK hn T hT) i j)
  rw [ahl] at h1
  have h2 := aki Complex.ofRealHom (Qm (cT (df hn σ hσ hm4 T hT)) i j)
  rw [ahl] at h2
  change σ _ = _ at h1
  rw [h1, Complex.ofRealHom_eq_coe] at *
  rw [h2]
  congr 2
  funext k v
  exact acq hn σ hσ hm4 T hT k v
variable {N : ℕ} (D : Dissection N) (hK : ∀ i k, fz ((D.tile i).pts k) ∈ Kf n)
  (hKT : ∀ k, fz (D.target.pts k) ∈ Kf n) (P : ℝ) (hP : ∀ i, |(D.tile i).det| = P)
  (hPT : |D.target.det| = N * P)
theorem aee (T T' : Tri) (hT : ∀ k, fz (T.pts k) ∈ Kf n)
    (hT' : ∀ k, fz (T'.pts k) ∈ Kf n) (c : ℚ) (h : T.det = c * T'.det) :
    (df hn σ hσ hm4 T hT).det = c * (df hn σ hσ hm4 T' hT').det := by
  have hK : aaf (cK hn T hT) = (c : Kf n) * aaf (cK hn T' hT') := by
    apply (algebraMap (Kf n) ℂ).injective
    rw [map_mul, ahp, ahp, map_ratCast, h]; push_cast; ring
  have := akk hn σ hσ hm4 T hT
  rw [hK, map_mul, map_ratCast, ← akk hn σ hσ hm4 T' hT'] at this
  exact_mod_cast this
include hP hPT in
theorem ajm (i j : ℕ) :
    ∑ t, ∫ x in (df hn σ hσ hm4 (D.tile t) (hK t)).carrier, (x 0) ^ i * (x 1) ^ j
      = ∫ x in (df hn σ hσ hm4 D.target hKT).carrier, (x 0) ^ i * (x 1) ^ j := by
  have hN := D.pos
  set t0 : Fin N := ⟨0, hN⟩
  have hPpos : 0 < P := by rw [← hP t0]; exact abs_pos.mpr (D.tile t0).det_ne_zero
  have hreal : ∑ t, Λ (Qm (cT (D.tile t)) i j) = N * Λ (Qm (cT D.target) i j) := by
    have h := uz D (h := fun x : ah => (x 0) ^ i * (x 1) ^ j)
      (((kw 0).pow i).mul ((kw 1).pow j))
    simp only [acl, hP, hPT] at h
    rw [← Finset.mul_sum] at h
    apply mul_left_cancel₀ hPpos.ne'
    rw [h]; ring
  have hK' : ∑ t, Λ (Qm (cK hn (D.tile t) (hK t)) i j) = N * Λ (Qm (cK hn D.target hKT) i j) := by
    apply (algebraMap (Kf n) ℂ).injective
    rw [map_sum, map_mul, map_natCast]
    simp only [apn]
    exact_mod_cast hreal
  have hphi : ∑ t, Λ (Qm (cT (df hn σ hσ hm4 (D.tile t) (hK t))) i j)
      = N * Λ (Qm (cT (df hn σ hσ hm4 D.target hKT)) i j) := by
    have := congrArg σ hK'
    rw [map_sum, map_mul, map_natCast] at this
    simp only [apl hn σ hσ hm4] at this
    exact_mod_cast this
  have hdt : ∀ t, ∃ c : ℚ, (c = 1 ∨ c = -1) ∧ (D.tile t).det = c * (D.tile t0).det := by
    intro t
    have := (hP t).trans (hP t0).symm
    rcases abs_eq_abs.mp this with h | h
    · exact ⟨1, Or.inl rfl, by rw [h]; simp⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; simp⟩
  have hdT : ∃ c : ℚ, (c = N ∨ c = -N) ∧ D.target.det = c * (D.tile t0).det := by
    have : |D.target.det| = |(N : ℝ) * (D.tile t0).det| := by
      rw [hPT, abs_mul, Nat.abs_cast, hP]
    rcases abs_eq_abs.mp this with h | h
    · exact ⟨N, Or.inl rfl, by rw [h]; simp⟩
    · exact ⟨-N, Or.inr rfl, by rw [h]; push_cast; ring⟩
  set Q := |(df hn σ hσ hm4 (D.tile t0) (hK t0)).det|
  have hQt : ∀ t, |(df hn σ hσ hm4 (D.tile t) (hK t)).det| = Q := by
    intro t
    obtain ⟨c, hc, h⟩ := hdt t
    rw [aee hn σ hσ hm4 _ _ (hK t) (hK t0) c h, abs_mul]
    rcases hc with rfl | rfl <;> simp [Q]
  have hQT : |(df hn σ hσ hm4 D.target hKT).det| = N * Q := by
    obtain ⟨c, hc, h⟩ := hdT
    rw [aee hn σ hσ hm4 _ _ hKT (hK t0) c h, abs_mul]
    rcases hc with rfl | rfl <;> simp [Q]
  simp only [acl, hQt, hQT]
  rw [← Finset.mul_sum, hphi]; ring
include hP hPT in
theorem aoz :
    ∀ᵐ x, ∑ t, (df hn σ hσ hm4 (D.tile t) (hK t)).carrier.indicator (1 : ah → ℝ) x
      = (df hn σ hσ hm4 D.target hKT).carrier.indicator 1 x := by
  let U : Option (Fin N) → Set ah := fun o => match o with
    | none => (df hn σ hσ hm4 D.target hKT).carrier
    | some t => (df hn σ hσ hm4 (D.tile t) (hK t)).carrier
  let c : Option (Fin N) → ℝ := fun o => match o with
    | none => -1
    | some _ => 1
  have hU : ∀ o, IsCompact (U o) := by
    intro o; cases o <;> exact Tri.isCompact _
  have hmom : ∀ i j : ℕ, ∑ o, c o * ∫ x in U o, (x 0) ^ i * (x 1) ^ j = 0 := by
    intro i j
    rw [Fintype.sum_option]
    simp only [U, c, one_mul, neg_one_mul]
    rw [ajm hn σ hσ hm4 D hK hKT P hP hPT i j]; ring
  filter_upwards [aaz c hU hmom] with x hx
  rw [xg, Fintype.sum_option] at hx
  simp only [U, c, one_mul, neg_one_mul] at hx
  linarith
include hP hPT in
noncomputable def agp : Dissection N :=
  aft (fun t => df hn σ hσ hm4 (D.tile t) (hK t)) (df hn σ hσ hm4 D.target hKT)
    D.pos (aoz hn σ hσ hm4 D hK hKT P hP hPT)
end Phi
end Erdos634.KConj
end
section
open Complex
namespace Erdos634.KConj
open Erdos634.Geometry Erdos634.Geometry.CaseA.LemmaV Erdos634.Geometry.A1Field
theorem aad {θ : ℝ} (h1 : -Real.pi < θ) (h2 : θ ≤ Real.pi) :
    arg (Complex.exp ((θ : ℂ) * I)) = θ := by
  rw [arg_exp]
  simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
  rw [toIocMod_eq_self]
  constructor <;> linarith
theorem ajp (θ : ℝ) :
    Complex.exp ((θ : ℂ) * I) = -Complex.exp (((θ - Real.pi : ℝ) : ℂ) * I) := by
  have : Complex.exp (((θ - Real.pi : ℝ) : ℂ) * I)
      = Complex.exp ((θ : ℂ) * I) * Complex.exp (-(Real.pi : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [this, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; ring
theorem ajq (θ : ℝ) :
    Complex.exp ((θ : ℂ) * I) = -Complex.exp (((θ + Real.pi : ℝ) : ℂ) * I) := by
  have : Complex.exp (((θ + Real.pi : ℝ) : ℂ) * I)
      = Complex.exp ((θ : ℂ) * I) * Complex.exp ((Real.pi : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [this, Complex.exp_pi_mul_I]; ring
theorem ags {ρ y : ℝ} (hρ : ρ ≠ 0) (hy0 : 0 < y) (hy1 : y < 1) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) :
    |arg ((ρ : ℂ) * Complex.exp (((ε * Real.pi * y : ℝ) : ℂ) * I))| = Real.pi * y ∨
    |arg ((ρ : ℂ) * Complex.exp (((ε * Real.pi * y : ℝ) : ℂ) * I))| = Real.pi * (1 - y) := by
  have hp := Real.pi_pos
  rcases lt_or_gt_of_ne hρ with hneg | hpos
  · right
    rcases hε with rfl | rfl
    · rw [ajp, mul_neg, ← neg_mul, ← ofReal_neg, arg_real_mul _ (by linarith),
        aad (by nlinarith) (by nlinarith), abs_of_neg (by nlinarith)]
      ring
    · rw [ajq, mul_neg, ← neg_mul, ← ofReal_neg, arg_real_mul _ (by linarith),
        aad (by nlinarith) (by nlinarith), abs_of_pos (by nlinarith)]
      ring
  · left
    rcases hε with rfl | rfl
    · rw [arg_real_mul _ hpos, aad (by nlinarith) (by nlinarith), abs_of_pos (by nlinarith)]
      ring
    · rw [arg_real_mul _ hpos, aad (by nlinarith) (by nlinarith), abs_of_neg (by nlinarith)]
      ring
theorem jv (p q r : ah) :
    ak p q r = InnerProductGeometry.angle (fz p - fz q) (fz r - fz q) := by
  rw [ak, EuclideanGeometry.angle, ← fz.toLinearIsometry.angle_map]
  simp [vsub_eq_sub, map_sub]
variable {n m : ℕ} (hn : 0 < n) (σ : Kf n →ₐ[ℚ] ℂ)
  (hσ : σ (IntermediateField.AdjoinSimple.gen ℚ (dc n)) = dc n ^ m) (hm4 : m % 4 = 1)
noncomputable def yf (n m b : ℕ) : ℝ := ((Int.fract ((((m : ℤ) * (b : ℤ) : ℤ) : ℚ) / n) : ℚ) : ℝ)
include hn hσ in
theorem aiq (q : Kf n) (hq : q ≠ 0) (b : ℕ)
    (hb : |arg (q : ℂ)| = b * Real.pi / n) :
    ∃ ρ : ℝ, ρ ≠ 0 ∧ ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      σ q = (ρ : ℂ) * Complex.exp (((ε * Real.pi * yf n m b : ℝ) : ℂ) * I) := by
  have hq' : (q : ℂ) ≠ 0 := fun h => hq (Subtype.ext h)
  obtain ⟨ε, hε, hθ⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ arg (q : ℂ) = ((ε * b : ℤ) : ℝ) * Real.pi / n := by
    rcases abs_eq (by positivity : (0 : ℝ) ≤ b * Real.pi / n) |>.mp hb with h | h
    · exact ⟨1, Or.inl rfl, by rw [h]; push_cast; ring⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; push_cast; ring⟩
  set E : Kf n := ⟨Complex.exp ((((ε * b : ℤ) : ℝ) * Real.pi / n : ℝ) * I), kb hn _⟩
  have hE0 : E ≠ 0 := fun h => Complex.exp_ne_zero _ (congrArg Subtype.val h)
  set R : Kf n := q * E⁻¹
  have hRc : ((R : Kf n) : ℂ) = ((‖(q : ℂ)‖ : ℝ) : ℂ) := by
    have h1 := Complex.norm_mul_exp_arg_mul_I (q : ℂ)
    have hE' : ((E : Kf n) : ℂ) = Complex.exp ((arg (q : ℂ) : ℂ) * I) := by
      show Complex.exp (((((ε * b : ℤ) : ℝ) * Real.pi / n : ℝ)) * I) = _
      rw [hθ]
    rw [show ((R : Kf n) : ℂ) = (q : ℂ) * ((E : Kf n) : ℂ)⁻¹ by simp [R], hE', eq_comm,
      eq_mul_inv_iff_mul_eq₀ (Complex.exp_ne_zero _)]
    exact h1
  have hR0 : R ≠ 0 := mul_ne_zero hq (inv_ne_zero hE0)
  have hreal : (starRingEnd ℂ) (σ R) = σ R := ajk σ hσ R (by rw [hRc, Complex.conj_ofReal])
  set r := (σ R).re
  have hr : σ R = (r : ℂ) := (Complex.conj_eq_iff_re.mp hreal).symm
  have hr0 : r ≠ 0 := by
    intro h; rw [h, Complex.ofReal_zero] at hr
    exact hR0 (σ.toRingHom.injective (by rw [map_zero]; exact hr))
  have hσE := aln σ hσ hn (ε * b)
  set x : ℚ := (((m : ℤ) * (b : ℤ) : ℤ) : ℚ) / n
  have hq2 := Int.fract_add_floor x
  have hx : (((ε * b * m : ℤ) : ℝ) * Real.pi / n)
      = (ε : ℝ) * Real.pi * yf n m b + ((ε * ⌊x⌋ : ℤ) : ℝ) * Real.pi := by
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hxr : ((x : ℚ) : ℝ) = (((m : ℤ) * (b : ℤ) : ℤ) : ℝ) / n := by simp [x]
    have hq3 := congrArg (fun t : ℚ => (t : ℝ)) hq2
    simp only [Rat.cast_add, Rat.cast_intCast] at hq3
    have hyf : yf n m b = ((Int.fract x : ℚ) : ℝ) := rfl
    have hmb : (((m : ℤ) * (b : ℤ) : ℤ) : ℝ) = ((Int.fract x : ℚ) : ℝ) * n + (⌊x⌋ : ℝ) * n := by
      rw [← add_mul, hq3, hxr]; field_simp
    have e1 : (((ε * b * m : ℤ) : ℝ)) = (ε : ℝ) * (((m : ℤ) * (b : ℤ) : ℤ) : ℝ) := by push_cast; ring
    have e2 : ((ε * ⌊x⌋ : ℤ) : ℝ) = (ε : ℝ) * (⌊x⌋ : ℝ) := by push_cast; ring
    rw [e1, hmb, hyf, e2]
    field_simp
  refine ⟨r * (-1) ^ ⌊x⌋, ?_, ε, ?_, ?_⟩
  · exact mul_ne_zero hr0 (zpow_ne_zero _ (by norm_num))
  · rcases hε with rfl | rfl <;> simp
  · have hqRE : q = R * E := by simp [R, hE0]
    rw [hqRE, map_mul, hr, hσE]
    have e1 : Complex.exp ((((ε * b * m : ℤ) : ℝ) * Real.pi / n : ℝ) * I)
        = (((-1 : ℝ) ^ ⌊x⌋ : ℝ) : ℂ) * Complex.exp ((((ε : ℝ) * Real.pi * yf n m b : ℝ) : ℂ) * I) := by
      rw [hx]
      push_cast
      rw [add_mul, Complex.exp_add, mul_comm (Complex.exp _)]
      congr 1
      have : ((ε : ℂ) * (⌊x⌋ : ℂ) * (Real.pi : ℂ) * I) = ((ε * ⌊x⌋ : ℤ) : ℂ) * ((Real.pi : ℂ) * I) := by
        push_cast; ring
      rw [this, Complex.exp_int_mul, Complex.exp_pi_mul_I]
      rcases hε with rfl | rfl
      · simp
      · simp only [Int.reduceNeg, neg_mul, one_mul, zpow_neg]
        rw [← inv_zpow, inv_neg, inv_one]
    rw [e1]; push_cast; ring
include hσ hm4 in
theorem ahd (T : Tri) (hT : ∀ k, fz (T.pts k) ∈ Kf n) (v : Fin 3) (b : ℕ)
    (hb : T.angleAt v = b * Real.pi / n) (hy0 : 0 < yf n m b) :
    (df hn σ hσ hm4 T hT).angleAt v = Real.pi * yf n m b ∨
    (df hn σ hσ hm4 T hT).angleAt v = Real.pi * (1 - yf n m b) := by
  set z : Fin 3 → Kf n := fun k => ⟨fz (T.pts k), hT k⟩
  have hne : ∀ j : Fin 3, j ≠ v → z j - z v ≠ 0 := by
    intro j hj h
    have h' : fz (T.pts j) = fz (T.pts v) := by
      have := congrArg Subtype.val h; simpa [z, sub_eq_zero] using this
    exact hj (T.indep.injective (fz.injective h'))
  have h1 : v + 1 ≠ v := (by decide : ∀ w : Fin 3, w + 1 ≠ w) v
  have h2 : v + 2 ≠ v := (by decide : ∀ w : Fin 3, w + 2 ≠ w) v
  set q : Kf n := (z (v + 1) - z v) / (z (v + 2) - z v)
  have hq0 : q ≠ 0 := div_ne_zero (hne _ h1) (hne _ h2)
  have hcoe : ∀ j, ((z j - z v : Kf n) : ℂ) ≠ 0 → True := fun _ _ => trivial
  have hzne : ∀ j : Fin 3, j ≠ v → ((z j : ℂ) - (z v : ℂ)) ≠ 0 := by
    intro j hj h; apply hne j hj; ext; simpa using h
  have hang : T.angleAt v = |arg (q : ℂ)| := by
    rw [Tri.angleAt, jv, Complex.angle_eq_abs_arg (hzne _ h1) (hzne _ h2)]
    simp [q, z]
  rw [hang] at hb
  obtain ⟨ρ, hρ, ε, hε, hσq⟩ := aiq hn σ hσ q hq0 b hb
  have hzne' : ∀ j : Fin 3, j ≠ v → σ (z j) - σ (z v) ≠ 0 := by
    intro j hj h
    rw [← map_sub] at h
    exact hne j hj (σ.toRingHom.injective (by rw [map_zero]; exact h))
  have hang' : (df hn σ hσ hm4 T hT).angleAt v = |arg (σ q)| := by
    rw [Tri.angleAt, jv, jw, jw, jw]
    show InnerProductGeometry.angle (σ (z (v + 1)) - σ (z v)) (σ (z (v + 2)) - σ (z v)) = _
    rw [Complex.angle_eq_abs_arg (hzne' _ h1) (hzne' _ h2)]
    simp [q, map_div₀, map_sub, sw, z]
  have hy1 : yf n m b < 1 := by
    rw [yf]; exact_mod_cast Int.fract_lt_one _
  rw [hang', hσq]
  exact ags hρ hy0 hy1 hε
end Erdos634.KConj
end
section
open Complex MeasureTheory
namespace Erdos634.KConj
open Erdos634.Geometry Erdos634.Geometry.CaseA.LemmaV Erdos634.Geometry.A1Field Erdos634.DissectionMap Erdos634.AreaDet
variable {N : ℕ} (D : CongruentDissection N)
noncomputable def cN : ℂ := (wAB D)⁻¹ / ((rz D.model : ℝ) : ℂ)
theorem aol : cN D ≠ 0 :=
  div_ne_zero (inv_ne_zero (apg D)) (ofReal_ne_zero.mpr (vr _).ne')
noncomputable def apm : ah ≃ₗ[ℝ] ah :=
  fz.toLinearEquiv ≪≫ₗ ((LinearEquiv.smulOfNeZero ℂ ℂ (cN D) (aol D)).restrictScalars ℝ) ≪≫ₗ
    fz.symm.toLinearEquiv
noncomputable def eN : ah ≃ᵃ[ℝ] ah :=
  (AffineEquiv.constVAdd ℝ ah (-D.target.pts 0)).trans (apm D).toAffineEquiv
theorem aho (P : ah) : fz (eN D P) = zc D P := by
  simp only [eN, apm, AffineEquiv.trans_apply, AffineEquiv.constVAdd_apply, vadd_eq_add,
    LinearEquiv.coe_toAffineEquiv, LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply,
    LinearEquiv.smulOfNeZero_apply, LinearIsometryEquiv.coe_toLinearEquiv,
    LinearIsometryEquiv.apply_symm_apply, smul_eq_mul, zc, cN]
  rw [neg_add_eq_sub, mul_comm]
noncomputable def Dn : Dissection N := tz (eN D) D.toDissection
theorem aeg (i : Fin N) (k : Fin 3) : ((Dn D).tile i).pts k = eN D ((D.tile i).pts k) :=
  rfl
theorem aan (k : Fin 3) : (Dn D).target.pts k = eN D (D.target.pts k) := rfl
theorem ana {n : ℕ} (hn : 0 < n) (a : Fin 3 → ℕ)
    (ha : ∀ k, D.model.angleAt k = a k * Real.pi / n) (i : Fin N) (k : Fin 3) :
    fz (((Dn D).tile i).pts k) ∈ Kf n := by
  rw [aeg, aho]
  have h := aej D hn a ha
  exact h.2.2.2.2.2.2.2.2 _ (h.2.2.2.2.2.2.1 i k)
theorem ajs {n : ℕ} (hn : 0 < n) (a : Fin 3 → ℕ)
    (ha : ∀ k, D.model.angleAt k = a k * Real.pi / n) (k : Fin 3) :
    fz ((Dn D).target.pts k) ∈ Kf n := by
  rw [aan, aho]
  have h := aej D hn a ha
  exact h.2.2.2.2.2.2.2.2 _ (h.2.2.2.2.2.2.2.1 k)
theorem dm (T : Tri) : ug T = T.det := by
  rw [adx]; unfold Tri.det; ring
theorem agq {T U : Tri} (h : T.Congruent U) : |T.det| = |U.det| := by
  have hv := Erdos634.CongruentArea.vt h
  rw [cq, cq, dm, dm] at hv
  have hS0 : volume cf ≠ 0 := by
    have hp := U.volume_pos
    rw [cq, dm] at hp
    intro h0; rw [h0, mul_zero] at hp; exact lt_irrefl _ hp
  have hST : volume cf ≠ ⊤ := by
    have hf := U.aap
    rw [cq, dm] at hf
    intro h0; apply hf; rw [h0]
    exact ENNReal.mul_top (by rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact abs_pos.mpr U.det_ne_zero)
  have := (ENNReal.mul_left_inj hS0 hST).mp hv
  exact (ENNReal.ofReal_eq_ofReal_iff (abs_nonneg _) (abs_nonneg _)).mp this
noncomputable def PN : ℝ := |LinearMap.det ((eN D).linear : ah →ₗ[ℝ] ah)| * |D.model.det|
theorem apq (i : Fin N) : |((Dn D).tile i).det| = PN D := by
  rw [Dn, abn, ← dm, aaj, abs_mul, dm,
    agq (D.tiles_congruent i), PN]
theorem apc : |(Dn D).target.det| = N * PN D := by
  rw [Dn, aaa, ← dm, aaj, abs_mul, dm,
    Erdos634.Geometry.Row3.RP.dr D, PN]
  ring
theorem afw (T : Tri) (v : Fin 3) : (qj (eN D) T).angleAt v = T.angleAt v := by
  have key : ∀ p q : ah, fz (eN D p) - fz (eN D q) = (fz p - fz q) * cN D := by
    intro p q
    rw [aho, aho, zc, zc, map_sub, map_sub]
    simp only [cN]; ring
  rw [Tri.angleAt, Tri.angleAt, jv, jv]
  show InnerProductGeometry.angle (fz (eN D _) - fz (eN D _)) (fz (eN D _) - fz (eN D _)) = _
  rw [key, key, Complex.angle_mul_right (aol D)]
theorem apb {p q : ah} : eN D p = eN D q ↔ p = q := (eN D).injective.eq_iff
end Erdos634.KConj
end
section
open Complex
namespace Erdos634.KConj
open Erdos634.Geometry Erdos634.Geometry.CaseA.LemmaV Erdos634.Geometry.CaseA.LemmaK1 Erdos634.LemmaKStar Erdos634.DissectionMap Erdos634.CertCoord
variable {N : ℕ}
theorem zg (T : Tri) (p : ah) (h : ∀ v, p ≠ T.pts v) :
    T.localAngle p = 0 ∨ Real.pi ≤ T.localAngle p := by
  classical
  unfold Tri.localAngle
  rw [dif_neg (fun ⟨j, hj⟩ => h j hj)]
  split_ifs
  · right; linarith [Real.pi_pos]
  · right; exact le_refl _
  · left; rfl
noncomputable def vc (T : Tri) (p : ah) : ℝ := ∑ v, if T.pts v = p then T.angleAt v else 0
theorem acp (T : Tri) (v0 : Fin 3) : vc T (T.pts v0) = T.localAngle (T.pts v0) := by
  rw [vc, Tri.localAngle_vertex]
  have : ∀ v, (T.pts v = T.pts v0) ↔ v = v0 := fun v => T.indep.injective.eq_iff
  simp only [this]
  rw [Finset.sum_ite_eq']; simp; rfl
theorem ww (T : Tri) (p : ah) (h : ∀ v, p ≠ T.pts v) : vc T p = 0 := by
  rw [vc]; exact Finset.sum_eq_zero (fun v _ => if_neg (fun h' => h v h'.symm))
theorem afs (D0 : Dissection N) (j : Fin 3) :
    ∑ i, vc (D0.tile i) (D0.target.pts j) = D0.target.angleAt j := by
  have hsum := D0.sum_localAngle_eq (D0.target.pts j)
  rw [Tri.localAngle_vertex] at hsum
  have hlt : D0.target.angleAt j < Real.pi := fc _ j
  have hnn : ∀ i, 0 ≤ (D0.tile i).localAngle (D0.target.pts j) := fun i => Tri.localAngle_nonneg _ _
  have key : ∀ i, vc (D0.tile i) (D0.target.pts j) = (D0.tile i).localAngle (D0.target.pts j) := by
    intro i
    by_cases hv : ∃ v, D0.target.pts j = (D0.tile i).pts v
    · obtain ⟨v, hv⟩ := hv; rw [hv]; exact acp _ v
    · push Not at hv
      rw [ww _ _ hv]
      rcases zg _ _ hv with h | h
      · exact h.symm
      · exfalso
        have := Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ i)
        rw [hsum] at this
        exact absurd (lt_of_lt_of_le hlt (h.trans this)) (lt_irrefl _)
  rw [Finset.sum_congr rfl (fun i _ => key i), hsum]; rfl
noncomputable def fig (D : CongruentDissection N) (idx : Fin N → Equiv.Perm (Fin 3)) (j l : Fin 3) :
    ℕ :=
  (Finset.univ.filter (fun p : Fin N × Fin 3 =>
    (D.tile p.1).pts p.2 = D.target.pts j ∧ idx p.1 p.2 = l)).card
theorem ahe (D : CongruentDissection N) (idx : Fin N → Equiv.Perm (Fin 3)) (j : Fin 3)
    (g : Fin 3 → ℝ) :
    ∑ i, ∑ v, (if (D.tile i).pts v = D.target.pts j then g (idx i v) else 0)
      = ∑ l, (fig D idx j l : ℝ) * g l := by
  classical
  have h1 : ∀ l, (fig D idx j l : ℝ) * g l = ∑ p : Fin N × Fin 3,
      (if (D.tile p.1).pts p.2 = D.target.pts j ∧ idx p.1 p.2 = l then g l else 0) := by
    intro l
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, fig]
  calc ∑ i, ∑ v, (if (D.tile i).pts v = D.target.pts j then g (idx i v) else 0)
      = ∑ p : Fin N × Fin 3, (if (D.tile p.1).pts p.2 = D.target.pts j then g (idx p.1 p.2) else 0) :=
        by rw [Fintype.sum_prod_type]
    _ = ∑ p : Fin N × Fin 3, ∑ l, (if (D.tile p.1).pts p.2 = D.target.pts j ∧ idx p.1 p.2 = l
          then g l else 0) := by
        refine Finset.sum_congr rfl (fun p _ => ?_)
        by_cases hp : (D.tile p.1).pts p.2 = D.target.pts j
        · simp only [hp, true_and, if_true]
          rw [Finset.sum_ite_eq]; simp
        · simp [hp]
    _ = ∑ l, ∑ p : Fin N × Fin 3, (if (D.tile p.1).pts p.2 = D.target.pts j ∧ idx p.1 p.2 = l
          then g l else 0) := Finset.sum_comm
    _ = ∑ l, (fig D idx j l : ℝ) * g l := by simp_rw [h1]
theorem ajr (D : CongruentDissection N) {n : ℕ} (a : Fin 3 → ℕ)
    (ha : ∀ k, D.model.angleAt k = a k * Real.pi / n) :
    ∃ idx : Fin N → Equiv.Perm (Fin 3), ∀ i v, (D.tile i).angleAt v = a (idx i v) * Real.pi / n := by
  choose idx hidx using fun i => Tri.Congruent.vh (D.tiles_congruent i)
  exact ⟨idx, fun i v => by rw [Tri.angleAt, ← hidx i v]; exact ha (idx i v)⟩
theorem adm (D : CongruentDissection N) {n : ℕ} (a : Fin 3 → ℕ)
    (idx : Fin N → Equiv.Perm (Fin 3))
    (hidx : ∀ i v, (D.tile i).angleAt v = a (idx i v) * Real.pi / n) (j : Fin 3) :
    D.target.angleAt j = (uu a (fig D idx) j : ℕ) * Real.pi / n := by
  have h := afs D.toDissection j
  simp only [vc] at h
  have e : ∀ i v, (if (D.tile i).pts v = D.target.pts j then (D.tile i).angleAt v else 0)
      = (if (D.tile i).pts v = D.target.pts j then (fun l => (a l : ℝ) * Real.pi / n) (idx i v)
          else 0) := by
    intro i v; split_ifs <;> simp [hidx]
  simp only [e] at h
  have hfs := ahe D idx j (fun l => (a l : ℝ) * Real.pi / n)
  beta_reduce at hfs
  rw [hfs] at h
  rw [← h, uu]; push_cast
  rw [Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl (fun l _ => by ring)
theorem amu (y β : Fin 3 → ℝ) (hy : ∀ v, 0 < y v) (hy1 : ∀ v, y v < 1)
    (hβ : ∀ v, β v = y v ∨ β v = 1 - y v) (hβs : β 0 + β 1 + β 2 = 1) {s : ℝ}
    (hs : y 0 + y 1 + y 2 = s) (hs12 : s = 1 ∨ s = 2) (v : Fin 3) :
    β v = if s = 1 then y v else 1 - y v := by
  have h0 := hy 0; have h1 := hy 1; have h2 := hy 2
  have g0 := hy1 0; have g1 := hy1 1; have g2 := hy1 2
  rcases hs12 with rfl | rfl
  · rw [if_pos rfl]
    rcases hβ 0 with a0 | a0 <;> rcases hβ 1 with a1 | a1 <;> rcases hβ 2 with a2 | a2 <;>
      fin_cases v <;> simp <;> linarith
  · rw [if_neg (by norm_num)]
    rcases hβ 0 with a0 | a0 <;> rcases hβ 1 with a1 | a1 <;> rcases hβ 2 with a2 | a2 <;>
      fin_cases v <;> simp <;> linarith
theorem amy {n : ℕ} (hn : 0 < n) {a : Fin 3 → ℕ} {f : Fin 3 → Fin 3 → ℕ}
    (hsum : ∑ i, a i = n) (ha1 : ∀ i, 1 ≤ a i) (hsu : ∑ j, uu a f j = n) (hu1 : ∀ j, 1 ≤ uu a f j)
    {k m : ℤ} (hk : Int.gcd k n = 1) (h : (n : ℤ) ∣ m - k ∨ (n : ℤ) ∣ m + k) :
    K2 n a f m ↔ K2 n a f k := by
  have hxp : ∀ i, xp n a m i = xp n a k i ∧ ∀ j, xpu n a f m j = xpu n a f k j := by
    intro i
    rcases h with h | h
    · have hy : ∀ l, yv n a m l = yv n a k l := fun l => mv h hn l
      have hx : ∀ l, xv n a f m l = xv n a f k l := fun l => mv (a := uu a f) h hn l
      have hs : sT n a m = sT n a k := by unfold sT; simp only [hy]
      refine ⟨by unfold xp; rw [hs, hy], fun j => by unfold xpu; rw [hs, hx]⟩
    · have h' : (n : ℤ) ∣ m - (-k) := by simpa using h
      have hy : ∀ l, yv n a m l = 1 - yv n a k l := fun l => by
        rw [mv h' hn l, afl hsum ha1 hk]
      have hx : ∀ l, xv n a f m l = 1 - xv n a f k l := fun l => by
        rw [show xv n a f m l = yv n (uu a f) m l from rfl, mv (a := uu a f) h' hn l,
          afl hsu hu1 hk]; rfl
      have hs : sT n a m = 3 - sT n a k := by
        unfold sT; simp only [hy, Fin.sum_univ_three]; ring
      rcases ahb hsum ha1 hk with h1 | h1
      · have hm : sT n a m ≠ 1 := by rw [hs, h1]; norm_num
        refine ⟨by unfold xp; rw [if_neg hm, if_pos h1, hy]; ring,
          fun j => by unfold xpu; rw [if_neg hm, if_pos h1, hx]; ring⟩
      · have hm : sT n a m = 1 := by rw [hs, h1]; norm_num
        have hk1 : sT n a k ≠ 1 := by rw [h1]; norm_num
        exact ⟨by unfold xp; rw [if_pos hm, if_neg hk1, hy],
          fun j => by unfold xpu; rw [if_pos hm, if_neg hk1, hx]⟩
  unfold K2
  constructor
  · intro H j; rw [← (hxp 0).2 j, ← H j]; simp only [fun i => (hxp i).1]
  · intro H j; rw [(hxp 0).2 j, ← H j]; simp only [fun i => (hxp i).1]
theorem ajl {n m : ℕ} (hn : 0 < n) (σ : Kf n →ₐ[ℚ] ℂ)
    (hσ : σ (IntermediateField.AdjoinSimple.gen ℚ (dc n)) = dc n ^ m) (hm4 : m % 4 = 1)
    (T T' : Tri) (hT : ∀ k, fz (T.pts k) ∈ Kf n) (hT' : ∀ k, fz (T'.pts k) ∈ Kf n) (v w : Fin 3) :
    (df hn σ hσ hm4 T hT).pts v = (df hn σ hσ hm4 T' hT').pts w ↔ T.pts v = T'.pts w := by
  constructor
  · intro h
    have h1 := congrArg fz h
    rw [jw, jw] at h1
    have h2 : (⟨fz (T.pts v), hT v⟩ : Kf n) = ⟨fz (T'.pts w), hT' w⟩ := σ.toRingHom.injective h1
    exact fz.injective (congrArg Subtype.val h2)
  · intro h
    apply fz.injective
    rw [jw, jw]
    show σ ⟨fz (T.pts v), hT v⟩ = σ ⟨fz (T'.pts w), hT' w⟩
    congr 2; rw [h]
theorem apa (D : CongruentDissection N) {n : ℕ} (hn : 0 < n) (a : Fin 3 → ℕ)
    (ha : ∀ k, D.model.angleAt k = a k * Real.pi / n) (idx : Fin N → Equiv.Perm (Fin 3))
    (hidx : ∀ i v, (D.tile i).angleAt v = a (idx i v) * Real.pi / n) :
    (∀ j, D.target.angleAt j = (uu a (fig D idx) j : ℕ) * Real.pi / n) ∧
    ∀ k : ℤ, Int.gcd k n = 1 → K1 n a (fig D idx) k ∧ K2 n a (fig D idx) k := by
  set f := fig D idx
  have hf := adm D a idx hidx
  refine ⟨hf, fun k hk => ⟨ahg D hn a ha f hf hk, ?_⟩⟩
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have sum_of : ∀ (T : Tri) (b : Fin 3 → ℕ), (∀ i, T.angleAt i = b i * Real.pi / n) →
      ∑ i, b i = n := by
    intro T b hb
    have hs := T.angleAt_sum
    rw [hb 0, hb 1, hb 2] at hs
    have hnn : (n : ℝ) * (Real.pi / n) = Real.pi := by field_simp
    have key : (((b 0 + b 1 + b 2 : ℕ) : ℝ) - n) * (Real.pi / n) = 0 := by
      push_cast; linear_combination hs - hnn
    have := sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_right (div_ne_zero Real.pi_ne_zero hn'))
    rw [Fin.sum_univ_three]; exact_mod_cast this
  have hsum := sum_of _ a ha
  have hsu := sum_of _ (uu a f) hf
  have ha1 : ∀ i, 1 ≤ a i := fun i => (lb hn (ha i) (jm _ i) (fc _ i)).1
  have hu1 : ∀ j, 1 ≤ uu a f j := fun j => (lb hn (hf j) (jm _ j) (fc _ j)).1
  obtain ⟨m, hmc, hm4, hmk⟩ := amv hn hk
  obtain ⟨σ, hσ⟩ := acy hn hmc
  have hmg : Int.gcd (m : ℤ) n = 1 := by
    rw [Int.gcd_natCast_natCast]; exact Nat.Coprime.coprime_mul_left_right hmc
  rw [← amy hn hsum ha1 hsu hu1 hk hmk]
  set Dn' := Dn D
  set E := agp hn σ hσ hm4 Dn' (ana D hn a ha) (ajs D hn a ha) (PN D) (apq D)
    (apc D)
  have hy : ∀ l, yf n m (a l) = ((yv n a m l : ℚ) : ℝ) := fun l => rfl
  have hyp : ∀ l, 0 < yv n a m l := fun l =>
    lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm (aea hsum ha1 hmg l))
  have hyl : ∀ l, yv n a m l < 1 := fun l => Int.fract_lt_one _
  have hs12 : sT n a m = 1 ∨ sT n a m = 2 := ahb hsum ha1 hmg
  have tile_ang : ∀ i v, (E.tile i).angleAt v = Real.pi * ((xp n a m (idx i v) : ℚ) : ℝ) := by
    intro i
    have hang : ∀ v, (E.tile i).angleAt v = Real.pi * yf n m (a (idx i v)) ∨
        (E.tile i).angleAt v = Real.pi * (1 - yf n m (a (idx i v))) := by
      intro v
      refine ahd hn σ hσ hm4 (Dn'.tile i) (ana D hn a ha i) v (a (idx i v)) ?_ ?_
      · rw [show Dn'.tile i = qj (eN D) (D.tile i) from rfl, afw]; exact hidx i v
      · rw [hy]; exact_mod_cast hyp _
    have hsumβ := (E.tile i).angleAt_sum
    set y : Fin 3 → ℝ := fun v => ((yv n a m (idx i v) : ℚ) : ℝ)
    set β : Fin 3 → ℝ := fun v => (E.tile i).angleAt v / Real.pi
    have hpi := Real.pi_pos
    have hsy : y 0 + y 1 + y 2 = ((sT n a m : ℚ) : ℝ) := by
      have : ∑ v, y v = ∑ l, ((yv n a m l : ℚ) : ℝ) :=
        Equiv.sum_comp (idx i) (fun l => ((yv n a m l : ℚ) : ℝ))
      rw [Fin.sum_univ_three, Fin.sum_univ_three] at this
      rw [this, sT, Fin.sum_univ_three]; push_cast; ring
    have hF := amu y β
      (fun v => by show (0 : ℝ) < ((yv n a m (idx i v) : ℚ) : ℝ); exact_mod_cast hyp _)
      (fun v => by show ((yv n a m (idx i v) : ℚ) : ℝ) < 1; exact_mod_cast hyl _)
      (fun v => by
        rcases hang v with h | h
        · left; simp only [β, y, h, ← hy]; field_simp
        · right; simp only [β, y, h, ← hy]; field_simp)
      (by simp only [β]; field_simp; linarith) hsy
      (by rcases hs12 with h | h <;> [left; right] <;> rw [h] <;> norm_num)
    intro v
    have := hF v
    simp only [β] at this
    rw [div_eq_iff hpi.ne'] at this
    rw [this, xp]
    split_ifs with h1 h2 h2
    · simp [y]; ring
    · exact absurd (by exact_mod_cast h1) h2
    · exact absurd (by rw [h2]; norm_num) h1
    · push_cast; simp [y]; ring
  have hK1 := ahg D hn a ha f hf hmg
  have hxp : ∀ l, 0 < xv n a f m l := fun l =>
    lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm (aea (a := uu a f) hsu hu1 hmg l))
  have hxl : ∀ l, xv n a f m l < 1 := fun l => Int.fract_lt_one _
  have targ_ang : ∀ j, E.target.angleAt j = Real.pi * ((xpu n a f m j : ℚ) : ℝ) := by
    have hang : ∀ j, E.target.angleAt j = Real.pi * yf n m (uu a f j) ∨
        E.target.angleAt j = Real.pi * (1 - yf n m (uu a f j)) := by
      intro j
      refine ahd hn σ hσ hm4 Dn'.target (ajs D hn a ha) j (uu a f j) ?_ ?_
      · rw [show Dn'.target = qj (eN D) D.target from rfl, afw]; exact hf j
      · show 0 < ((xv n a f m j : ℚ) : ℝ); exact_mod_cast hxp j
    have hsumβ := E.target.angleAt_sum
    set y : Fin 3 → ℝ := fun j => ((xv n a f m j : ℚ) : ℝ)
    set β : Fin 3 → ℝ := fun j => E.target.angleAt j / Real.pi
    have hpi := Real.pi_pos
    have hsy : y 0 + y 1 + y 2 = ((sT n a m : ℚ) : ℝ) := by
      rw [show sT n a m = afm n a f m from hK1, afm, Fin.sum_univ_three]; push_cast; rfl
    have hF := amu y β
      (fun v => by show (0 : ℝ) < ((xv n a f m v : ℚ) : ℝ); exact_mod_cast hxp _)
      (fun v => by show ((xv n a f m v : ℚ) : ℝ) < 1; exact_mod_cast hxl _)
      (fun v => by
        rcases hang v with h | h
        · left; simp only [β, y, h]; field_simp; rfl
        · right; simp only [β, y, h]; field_simp; rfl)
      (by simp only [β]; field_simp; linarith) hsy
      (by rcases hs12 with h | h <;> [left; right] <;> rw [h] <;> norm_num)
    intro j
    have := hF j
    simp only [β] at this
    rw [div_eq_iff hpi.ne'] at this
    rw [this, xpu]
    split_ifs with h1 h2 h2
    · simp [y]; ring
    · exact absurd (by exact_mod_cast h1) h2
    · exact absurd (by rw [h2]; norm_num) h1
    · push_cast; simp [y]; ring
  intro j
  have hv := afs E j
  simp only [vc] at hv
  have hpred : ∀ i v, ((E.tile i).pts v = E.target.pts j) ↔ ((D.tile i).pts v = D.target.pts j) := by
    intro i v
    rw [show E.tile i = df hn σ hσ hm4 (Dn'.tile i) (ana D hn a ha i) from rfl,
      show E.target = df hn σ hσ hm4 Dn'.target (ajs D hn a ha) from rfl, ajl,
      aeg, aan, apb]
  have e : ∀ i v, (if (E.tile i).pts v = E.target.pts j then (E.tile i).angleAt v else 0)
      = (if (D.tile i).pts v = D.target.pts j then
          (fun l => Real.pi * ((xp n a m l : ℚ) : ℝ)) (idx i v) else 0) := by
    intro i v
    by_cases hp : (D.tile i).pts v = D.target.pts j
    · rw [if_pos ((hpred i v).mpr hp), if_pos hp, tile_ang]
    · rw [if_neg (fun h => hp ((hpred i v).mp h)), if_neg hp]
  simp only [e] at hv
  have hfs := ahe D idx j (fun l => Real.pi * ((xp n a m l : ℚ) : ℝ))
  beta_reduce at hfs
  rw [hfs, targ_ang] at hv
  have hv' : ∑ l, (f j l : ℝ) * ((xp n a m l : ℚ) : ℝ) = ((xpu n a f m j : ℚ) : ℝ) := by
    have hpi := Real.pi_pos
    apply mul_left_cancel₀ hpi.ne'
    rw [← hv, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l _ => by ring)
  exact_mod_cast hv'
end Erdos634.KConj
end
section
open scoped BigOperators
namespace Erdos634.CaseA.R0c
open Erdos634.Geometry Erdos634.LemmaS Erdos634.LemmaKStar Erdos634.LemmaF Erdos634.KConj
open Erdos634.Geometry.CaseA.LemmaV (lb jm fc)
variable {N : ℕ}
theorem agx {T : Tri} {n : ℕ} (hn : 0 < n) {b : Fin 3 → ℕ}
    (hb : ∀ i, T.angleAt i = b i * Real.pi / n) : ∑ i, b i = n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hs := T.angleAt_sum
  rw [hb 0, hb 1, hb 2] at hs
  have hnn : (n : ℝ) * (Real.pi / n) = Real.pi := by field_simp
  have key : (((b 0 + b 1 + b 2 : ℕ) : ℝ) - n) * (Real.pi / n) = 0 := by
    push_cast; linear_combination hs - hnn
  have := sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_right (div_ne_zero Real.pi_ne_zero hn'))
  rw [Fin.sum_univ_three]; exact_mod_cast this
theorem agi (g h : Fin 3 → ℕ)
    (hc : ∀ x : ℕ, ∑ j, (if g j = x then 1 else 0 : ℕ) = ∑ i, (if h i = x then 1 else 0 : ℕ)) :
    ∃ τ : Equiv.Perm (Fin 3), ∀ j, g j = h (τ j) := by
  have hp : List.Perm (List.ofFn g) (List.ofFn h) := by
    rw [List.perm_iff_count]
    intro x
    have := hc x
    simp only [Fin.sum_univ_three] at this
    simp only [List.ofFn_succ, List.ofFn_zero, List.count_cons, List.count_nil, beq_iff_eq]
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at *
    split_ifs at this ⊢ <;> omega
  have hsg := (Equiv.Perm.ofFn_comp_perm (Tuple.sort g) g)
  have hsh := (Equiv.Perm.ofFn_comp_perm (Tuple.sort h) h)
  have heq : List.ofFn (g ∘ Tuple.sort g) = List.ofFn (h ∘ Tuple.sort h) :=
    List.Perm.eq_of_sortedLE (List.sortedLE_ofFn_iff.mpr (Tuple.monotone_sort g))
      (List.sortedLE_ofFn_iff.mpr (Tuple.monotone_sort h)) (hsg.trans (hp.trans hsh.symm))
  have hf := List.ofFn_injective heq
  refine ⟨(Tuple.sort g).symm.trans (Tuple.sort h), fun j => ?_⟩
  have := congrFun hf ((Tuple.sort g).symm j)
  simpa using this
end Erdos634.CaseA.R0c
end
namespace OMA.E634S
open Erdos634.Geometry
abbrev Tr := Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))
def ofS (s : Tr) : Tri := ⟨s.points, s.independent⟩
theorem aid (s : Tr) : (ofS s).carrier = s.closedInterior := by
  simp [Tri.carrier, ofS]
noncomputable def vw (s : Tr) : AffineBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨s.points, s.independent,
    s.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)⟩
theorem ady (s : Tr) : ⇑(vw s) = s.points := rfl
theorem jx (s : Tr) : interior (ofS s).carrier ⊆ s.interior := by
  intro x hx
  have hx' : x ∈ interior (convexHull ℝ (Set.range (vw s))) := by
    rw [ady]; exact hx
  rw [AffineBasis.interior_convexHull] at hx'
  have hpos : ∀ i, 0 < (vw s).coord i x := hx'
  have hsum : ∑ i, (vw s).coord i x = 1 := (vw s).sum_coord_apply_eq_one x
  have hx_eq : Finset.univ.affineCombination ℝ s.points (fun i => (vw s).coord i x) = x := by
    have := (vw s).affineCombination_coord_eq_self x
    rwa [ady] at this
  rw [← hx_eq, Affine.Simplex.affineCombination_mem_interior_iff hsum]
  intro i
  refine ⟨hpos i, ?_⟩
  have h0 := hpos 0
  have h1 := hpos 1
  have h2 := hpos 2
  rw [Fin.sum_univ_three] at hsum
  fin_cases i <;> simp <;> linarith
theorem abp {s t : Tr} (h : Congruent s.points t.points) : (ofS s).Congruent (ofS t) := by
  apply Erdos634.SssCongruent.acg
  intro i j
  have := h i j
  simp only [edist_dist] at this
  exact (ENNReal.ofReal_eq_ofReal_iff dist_nonneg dist_nonneg).mp this
noncomputable def mk {p : ℕ} (T : Tr) (Ts : Fin p → Tr)
    (hc : ∀ i j, Congruent (Ts i).points (Ts j).points)
    (hd : Pairwise (fun i j => Disjoint (Ts i).interior (Ts j).interior))
    (hu : ⋃ i, (Ts i).closedInterior = T.closedInterior) (t : Fin p) : CongruentDissection p :=
  { target := ofS T
    tile := fun i => ofS (Ts i)
    covers := by simp only [aid]; exact hu
    interiors_disjoint := fun i j hij =>
      (hd hij).mono (jx _) (jx _)
    model := ofS (Ts t)
    tiles_congruent := fun i => abp (hc i t) }
theorem afe {p : ℕ} (T : Tr) (Ts : Fin p → Tr)
    (hc : ∀ i j, Congruent (Ts i).points (Ts j).points)
    (hd : Pairwise (fun i j => Disjoint (Ts i).interior (Ts j).interior))
    (hu : ⋃ i, (Ts i).closedInterior = T.closedInterior) (t : Fin p) (k : Fin 3) :
    (mk T Ts hc hd hu t).target.angleAt k =
      EuclideanGeometry.angle (T.points (k + 1)) (T.points k) (T.points (k + 2)) := rfl
theorem agk {p : ℕ} (T : Tr) (Ts : Fin p → Tr)
    (hc : ∀ i j, Congruent (Ts i).points (Ts j).points)
    (hd : Pairwise (fun i j => Disjoint (Ts i).interior (Ts j).interior))
    (hu : ⋃ i, (Ts i).closedInterior = T.closedInterior) (t : Fin p) (k : Fin 3) :
    (mk T Ts hc hd hu t).model.angleAt k =
      EuclideanGeometry.angle ((Ts t).points (k + 1)) ((Ts t).points k) ((Ts t).points (k + 2)) := rfl
end OMA.E634S

/-! ### Pure computable certificates (no Classical in scope) -/

namespace OMA.E634Exc10Comp

def cj (n k x : ℕ) : ℤ :=
  let r := (k * x) % n
  if r == 0 then 0 else 2 * (r : ℤ) - (n : ℤ)

def agz (a b c d : ℤ) : ℤ := a * d - b * c

def aoh (a0 a1 a2 b0 b1 b2 c0 c1 c2 : ℤ) : ℤ :=
  a0 * (b1 * c2 - b2 * c1) - a1 * (b0 * c2 - b2 * c0) + a2 * (b0 * c1 - b1 * c0)

def yh (n : ℕ) (ks : List ℕ) (a0 a1 a2 : ℕ) : Bool :=
  if a0 == a1 then
    ks.any fun k1 => ks.any fun k2 =>
      agz (cj n k1 a0) (cj n k1 a2) (cj n k2 a0) (cj n k2 a2) != 0
  else if a1 == a2 then
    ks.any fun k1 => ks.any fun k2 =>
      agz (cj n k1 a0) (cj n k1 a1) (cj n k2 a0) (cj n k2 a1) != 0
  else if 2 * a2 == n then
    ks.any fun k1 => ks.any fun k2 =>
      agz (cj n k1 a0) (cj n k1 a1) (cj n k2 a0) (cj n k2 a1) != 0
  else
    ks.any fun k1 => ks.any fun k2 => ks.any fun k3 =>
      aoh (cj n k1 a0) (cj n k1 a1) (cj n k1 a2)
            (cj n k2 a0) (cj n k2 a1) (cj n k2 a2)
            (cj n k3 a0) (cj n k3 a1) (cj n k3 a2) != 0

def bz (n : ℕ) (ks : List ℕ) (exc : List (ℕ × ℕ × ℕ)) : Bool :=
  (List.range (n / 3 + 1)).all fun a0 =>
    (List.range (n / 2 + 1)).all fun a1 =>
      if a0 == 0 || decide (a1 < a0) || decide (a0 + 2 * a1 > n) then true
      else
        let a2 := n - a0 - a1
        if Nat.gcd a0 (Nat.gcd a1 a2) != 1 || exc.contains (a0, a1, a2) then true
        else yh n ks a0 a1 a2

def ks3 : List ℕ := [1]
def ks4 : List ℕ := [1]
def ks6 : List ℕ := [1]
def ks8 : List ℕ := [1, 3]
def anp : List ℕ := [1, 3]
def ano : List ℕ := [1, 5]
def ann : List ℕ := [1, 5, 7]
def anm : List ℕ := [1, 5, 7, 11]
def anl : List ℕ := [1, 7, 11, 13]
def anj : List ℕ := [1, 7, 11, 13, 17, 19, 23, 29]

def aov : List (ℕ × ℕ × ℕ) := [(1, 1, 1)]
def aou : List (ℕ × ℕ × ℕ) := [(1, 1, 2)]
def aot : List (ℕ × ℕ × ℕ) := [(1, 1, 4), (1, 2, 3)]
def aos : List (ℕ × ℕ × ℕ) := [(1, 2, 5)]
def aml : List (ℕ × ℕ × ℕ) := [(1, 2, 7), (1, 3, 6)]
def amk : List (ℕ × ℕ × ℕ) := [(1, 2, 9), (1, 3, 8), (1, 4, 7), (2, 3, 7), (3, 4, 5)]
def amj : List (ℕ × ℕ × ℕ) := [(1, 3, 14), (2, 3, 13), (3, 7, 8)]
def ami : List (ℕ × ℕ × ℕ) := [(1, 4, 19), (1, 6, 17), (4, 7, 13), (5, 6, 13)]
def amh : List (ℕ × ℕ × ℕ) := [(1, 5, 24), (1, 10, 19), (5, 6, 19), (5, 7, 18), (5, 12, 13), (7, 10, 13)]
def amg : List (ℕ × ℕ × ℕ) := [(1, 10, 49), (7, 10, 43), (10, 13, 37), (10, 19, 31)]

lemma adg : bz 3 ks3 aov = true := by decide +kernel
lemma adf : bz 4 ks4 aou = true := by decide +kernel
lemma ade : bz 6 ks6 aot = true := by decide +kernel
lemma adc : bz 8 ks8 aos = true := by decide +kernel
lemma abx : bz 10 anp aml = true := by decide +kernel
lemma abw : bz 12 ano amk = true := by decide +kernel
lemma abv : bz 18 ann amj = true := by decide +kernel
lemma abu : bz 24 anm ami = true := by decide +kernel
lemma abt : bz 30 anl amh = true := by decide +kernel
lemma abr : bz 60 anj amg = true := by decide +kernel

def gj (a0 a1 a2 x0 x1 x2 uj xuj : ℕ) : Bool :=
  (List.range (uj / a0 + 1)).all fun f0 =>
    (List.range ((uj - f0 * a0) / a1 + 1)).all fun f1 =>
      let rem := uj - f0 * a0 - f1 * a1
      if rem % a2 != 0 then true
      else
        let f2 := rem / a2
        f0 * x0 + f1 * x1 + f2 * x2 != xuj

def xz (n k a0 a1 a2 u0 u1 u2 : ℕ) : Bool :=
  let ya0 := (k * a0) % n
  let ya1 := (k * a1) % n
  let ya2 := (k * a2) % n
  let yu0 := (k * u0) % n
  let yu1 := (k * u1) % n
  let yu2 := (k * u2) % n
  let sA := ya0 + ya1 + ya2
  let sU := yu0 + yu1 + yu2
  if sA != sU then true
  else
    let x0 := if sA == n then ya0 else n - ya0
    let x1 := if sA == n then ya1 else n - ya1
    let x2 := if sA == n then ya2 else n - ya2
    let xu0 := if sA == n then yu0 else n - yu0
    let xu1 := if sA == n then yu1 else n - yu1
    let xu2 := if sA == n then yu2 else n - yu2
    gj a0 a1 a2 x0 x1 x2 u0 xu0 ||
    gj a0 a1 a2 x0 x1 x2 u1 xu1 ||
    gj a0 a1 a2 x0 x1 x2 u2 xu2

def abq (a0 a1 a2 t : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (t / a0 + 1)).flatMap fun x =>
    (List.range ((t - a0 * x) / a1 + 1)).filterMap fun y =>
      let rem := t - a0 * x - a1 * y
      if rem % a2 == 0 then some (x, y, rem / a2) else none

def afc (n a0 a1 a2 u0 u1 u2 : ℕ) (Y0 Y1 Y2 : ℤ) : Bool :=
  ((abq a0 a1 a2 n ++ abq a0 a1 a2 (2 * n)).all fun c =>
      decide (0 ≤ Y0 * (c.1 : ℤ) + Y1 * (c.2.1 : ℤ) + Y2 * (c.2.2 : ℤ))) &&
    decide (Y0 + Y1 + Y2 ≤ 0) &&
    (abq a0 a1 a2 u0).all fun f0 =>
      (abq a0 a1 a2 u1).all fun f1 =>
        (abq a0 a1 a2 u2).all fun f2 =>
          decide (0 < Y0 * ((f0.1 : ℤ) + (f1.1 : ℤ) + (f2.1 : ℤ)) +
                      Y1 * ((f0.2.1 : ℤ) + (f1.2.1 : ℤ) + (f2.2.1 : ℤ)) +
                      Y2 * ((f0.2.2 : ℤ) + (f1.2.2 : ℤ) + (f2.2.2 : ℤ)))

def yg (n a0 a1 a2 u0 u1 u2 : ℕ) : Bool :=
  (2 * a2 == n) &&
    ((u0 == a0 && u1 == a0) || (u1 == a0 && u2 == a0) ||
     (u0 == a1 && u1 == a1) || (u1 == a1 && u2 == a1))

def vx (n a0 a1 a2 u0 u1 u2 : ℕ) : Bool :=
  (n == 6 && a0 == 1 && a1 == 1 && a2 == 4 && u0 == 2 && u1 == 2 && u2 == 2) ||
  (n == 12 && a0 == 1 && a1 == 4 && a2 == 7 && u0 == 4 && u1 == 4 && u2 == 4) ||
  (n == 30 && a0 == 1 && a1 == 10 && a2 == 19 && u0 == 10 && u1 == 10 && u2 == 10) ||
  (n == 30 && a0 == 7 && a1 == 10 && a2 == 13 && u0 == 10 && u1 == 10 && u2 == 10)

def ye (n a0 a1 a2 u0 u1 u2 : ℕ) : Bool :=
  (n == 6 && a0 == 1 && a1 == 1 && a2 == 4 && u0 == 1 && u1 == 2 && u2 == 3) ||
  (n == 8 && a0 == 1 && a1 == 2 && a2 == 5 && u0 == 2 && u1 == 2 && u2 == 4) ||
  (n == 10 && a0 == 1 && a1 == 2 && a2 == 7 && u0 == 1 && u1 == 1 && u2 == 8) ||
  (n == 10 && a0 == 1 && a1 == 3 && a2 == 6 && u0 == 3 && u1 == 3 && u2 == 4) ||
  (n == 12 && a0 == 1 && a1 == 3 && a2 == 8 && u0 == 3 && u1 == 3 && u2 == 6) ||
  (n == 12 && a0 == 2 && a1 == 3 && a2 == 7 && u0 == 2 && u1 == 2 && u2 == 8) ||
  (n == 12 && a0 == 2 && a1 == 3 && a2 == 7 && u0 == 2 && u1 == 4 && u2 == 6) ||
  (n == 12 && a0 == 2 && a1 == 3 && a2 == 7 && u0 == 4 && u1 == 4 && u2 == 4) ||
  (n == 12 && a0 == 3 && a1 == 4 && a2 == 5 && u0 == 3 && u1 == 3 && u2 == 6)

def aq (n : ℕ) (ks : List ℕ) (a0 a1 a2 : ℕ) : Bool :=
  (List.range (n / 3 + 1)).all fun u0 =>
    (List.range (n / 2 + 1)).all fun u1 =>
      if u0 == 0 || decide (u1 < u0) || decide (u0 + 2 * u1 > n) then true
      else
        let u2 := n - u0 - u1
        if (u0 == a0 && u1 == a1 && u2 == a2) ||
           yg n a0 a1 a2 u0 u1 u2 ||
           vx n a0 a1 a2 u0 u1 u2 ||
           ye n a0 a1 a2 u0 u1 u2 then true
        else
          (ks.any fun k => xz n k a0 a1 a2 u0 u1 u2) ||
          afc n a0 a1 a2 u0 u1 u2 3 1 (-4) ||
          afc n a0 a1 a2 u0 u1 u2 1 2 (-3)

def aor : List ℕ := []
def aoq : List ℕ := []
def aop : List ℕ := []
def aoo : List ℕ := [3]
def ama : List ℕ := [3]
def alz : List ℕ := [5]
def aly : List ℕ := [5, 7]
def alx : List ℕ := [5, 7, 11]
def alw : List ℕ := [7, 11, 13]
def alv : List ℕ := [7, 11, 13, 17, 19, 23, 29]

lemma amf : aov.all (fun t => aq 3 aor t.1 t.2.1 t.2.2) = true := by decide +kernel
lemma amd : aou.all (fun t => aq 4 aoq t.1 t.2.1 t.2.2) = true := by decide +kernel
lemma amc : aot.all (fun t => aq 6 aop t.1 t.2.1 t.2.2) = true := by decide +kernel
lemma amb : aos.all (fun t => aq 8 aoo t.1 t.2.1 t.2.2) = true := by decide +kernel
lemma akt : aml.all (fun t => aq 10 ama t.1 t.2.1 t.2.2) = true := by decide +kernel
lemma aks : amk.all (fun t => aq 12 alz t.1 t.2.1 t.2.2) = true := by decide +kernel
lemma akr : amj.all (fun t => aq 18 aly t.1 t.2.1 t.2.2) = true := by decide +kernel
lemma akq : ami.all (fun t => aq 24 alx t.1 t.2.1 t.2.2) = true := by decide +kernel
lemma akp : amh.all (fun t => aq 30 alw t.1 t.2.1 t.2.2) = true := by decide +kernel
lemma ako : amg.all (fun t => aq 60 alv t.1 t.2.1 t.2.2) = true := by decide +kernel

end OMA.E634Exc10Comp

namespace OMA.E634Exc10

open scoped BigOperators Classical
open Erdos634.Geometry Erdos634.TilePlacement Erdos634.LemmaS Erdos634.LemmaKStar
open Erdos634.LemmaF Erdos634.KConj OMA.E634Exc10Comp

private lemma sk {n : ℕ} (hn : 0 < n) (k x : ℕ) :
    Int.fract ((((k : ℤ) * (x : ℤ) : ℤ) : ℚ) / (n : ℚ)) = ((k * x % n : ℕ) : ℚ) / (n : ℚ) := by
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnq_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  have hdiv : k * x = n * (k * x / n) + (k * x % n) := (Nat.div_add_mod (k * x) n).symm
  have hcast : (((k : ℤ) * (x : ℤ) : ℤ) : ℚ) / (n : ℚ) =
      ((k * x % n : ℕ) : ℚ) / (n : ℚ) + ((k * x / n : ℕ) : ℤ) := by
    have hq : ((k * x : ℕ) : ℚ) = (n : ℚ) * ((k * x / n : ℕ) : ℚ) + ((k * x % n : ℕ) : ℚ) := by
      exact_mod_cast hdiv
    have hq2 : (((k : ℤ) * (x : ℤ) : ℤ) : ℚ) = ((k * x : ℕ) : ℚ) := by push_cast; ring
    rw [hq2, hq, Int.cast_natCast]; field_simp [hnq]; ring
  rw [hcast, Int.fract_add_intCast, Int.fract_eq_self]
  constructor
  · positivity
  · rw [div_lt_one hnq_pos]; exact_mod_cast Nat.mod_lt (k * x) hn

private lemma acb {n : ℕ} (hn : 0 < n) (k x : ℕ) :
    Int.fract (((k * x : ℕ) : ℚ) / (n : ℚ)) = ((k * x % n : ℕ) : ℚ) / (n : ℚ) := by
  have h := sk hn k x
  convert h using 2
  push_cast; rfl

def anw : Equiv.Perm (Fin 3) := Equiv.refl _
def oy : Equiv.Perm (Fin 3) := ⟨![0, 2, 1], ![0, 2, 1], fun k => by fin_cases k <;> rfl, fun k => by fin_cases k <;> rfl⟩
def anv : Equiv.Perm (Fin 3) := ⟨![1, 0, 2], ![1, 0, 2], fun k => by fin_cases k <;> rfl, fun k => by fin_cases k <;> rfl⟩
def abz : Equiv.Perm (Fin 3) := ⟨![1, 2, 0], ![2, 0, 1], fun k => by fin_cases k <;> rfl, fun k => by fin_cases k <;> rfl⟩
def anu : Equiv.Perm (Fin 3) := ⟨![2, 0, 1], ![1, 2, 0], fun k => by fin_cases k <;> rfl, fun k => by fin_cases k <;> rfl⟩
def anr : Equiv.Perm (Fin 3) := ⟨![2, 1, 0], ![2, 1, 0], fun k => by fin_cases k <;> rfl, fun k => by fin_cases k <;> rfl⟩

lemma qq (a : Fin 3 → ℕ) :
    ∃ σ : Equiv.Perm (Fin 3), a (σ 0) ≤ a (σ 1) ∧ a (σ 1) ≤ a (σ 2) := by
  rcases le_total (a 0) (a 1) with h01 | h10
  · rcases le_total (a 1) (a 2) with h12 | h21
    · exact ⟨anw, h01, h12⟩
    · rcases le_total (a 0) (a 2) with h02 | h20
      · exact ⟨oy, h02, h21⟩
      · exact ⟨anu, h20, h01⟩
  · rcases le_total (a 0) (a 2) with h02 | h20
    · exact ⟨anv, h10, h02⟩
    · rcases le_total (a 1) (a 2) with h12 | h21
      · exact ⟨abz, h12, h20⟩
      · exact ⟨anr, h21, h10⟩

lemma akv (a : Fin 3 → ℕ) (σ : Equiv.Perm (Fin 3))
    (hg : Nat.gcd (a 0) (Nat.gcd (a 1) (a 2)) = 1) :
    Nat.gcd (a (σ 0)) (Nat.gcd (a (σ 1)) (a (σ 2))) = 1 := by
  have hd : ∀ d : ℕ, d ∣ a (σ 0) → d ∣ a (σ 1) → d ∣ a (σ 2) → d ∣ 1 := by
    intro d h0 h1 h2
    have hall : ∀ k : Fin 3, d ∣ a k := by
      intro k; obtain ⟨j, rfl⟩ := σ.surjective k
      fin_cases j
      · exact h0
      · exact h1
      · exact h2
    have h12 : d ∣ Nat.gcd (a 1) (a 2) := Nat.dvd_gcd (hall 1) (hall 2)
    have h012 : d ∣ Nat.gcd (a 0) (Nat.gcd (a 1) (a 2)) := Nat.dvd_gcd (hall 0) h12
    rwa [hg] at h012
  set g := Nat.gcd (a (σ 0)) (Nat.gcd (a (σ 1)) (a (σ 2)))
  have h1 : g ∣ 1 := hd g (Nat.gcd_dvd_left _ _)
    (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
    (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
  exact Nat.dvd_one.mp h1

/-! ### Condition S soundness -/

private lemma yj {n : ℕ} (hn : 0 < n) (k x : ℕ) :
    saw (((k * x : ℕ) : ℚ) / (n : ℚ)) = (cj n k x : ℚ) / (2 * (n : ℚ)) := by
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold saw cj
  rw [acb hn k x]
  dsimp only
  by_cases hr : (k * x) % n = 0
  · simp [hr]
  · have hrq : (((k * x) % n : ℕ) : ℚ) / (n : ℚ) ≠ 0 :=
      div_ne_zero (by exact_mod_cast hr) hnq
    have hbf : ((k * x) % n == 0) = false := by simp [hr]
    rw [if_neg hrq, hbf]
    simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
    field_simp [hnq]

private lemma dk {n : ℕ} (hn : 0 < n) {a : Fin 3 → ℕ} {e : Fin 3 → ℚ}
    (he : e ∈ jr n a) {k : ℕ} (hk : k.Coprime n) :
    (cj n k (a 0) : ℚ) * e 0 + (cj n k (a 1) : ℚ) * e 1 + (cj n k (a 2) : ℚ) * e 2 = 0 := by
  have h0 := (wb.mp he) k hk
  rw [Fin.sum_univ_three, yj hn, yj hn, yj hn] at h0
  have h2n : (2 * (n : ℚ)) ≠ 0 := by
    have : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    positivity
  have h1 : ((cj n k (a 0) : ℚ) * e 0 + (cj n k (a 1) : ℚ) * e 1 +
      (cj n k (a 2) : ℚ) * e 2) / (2 * (n : ℚ)) = 0 := by
    linear_combination h0
  exact (div_eq_zero_iff.mp h1).resolve_right h2n

private lemma aha {n k x : ℕ} (hn : 0 < n) (hx : 2 * x = n) (hk : k.Coprime n) :
    cj n k x = 0 := by
  have hodd : k % 2 = 1 := by
    by_contra hev
    have h2k : 2 ∣ k := Nat.dvd_of_mod_eq_zero (by omega)
    have h2n : 2 ∣ n := ⟨x, by omega⟩
    have h2g : 2 ∣ Nat.gcd k n := Nat.dvd_gcd h2k h2n
    rw [hk.gcd_eq_one] at h2g
    omega
  have hmod : (k * x) % n = x := by
    have hkx : k * x = x + n * (k / 2) := by
      have : k = 2 * (k / 2) + 1 := by omega
      nlinarith
    rw [hkx, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  unfold cj; dsimp only; rw [hmod]; split_ifs <;> omega

lemma xd {n : ℕ} {a : Fin 3 → ℕ} (σ : Equiv.Perm (Fin 3))
    {v : Fin 3 → ℚ} (hv : v ∈ dw n (a ∘ σ)) : v ∘ σ.symm ∈ dw n a := by
  unfold dw at hv ⊢
  induction hv using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨i, j, hij, haeq, rfl⟩ | ⟨i, hai, rfl⟩
    · have hEq : (Pi.single i (1 : ℚ) - Pi.single j 1) ∘ σ.symm =
          (Pi.single (σ i) 1 - Pi.single (σ j) 1 : Fin 3 → ℚ) := by
        funext k; simp [Pi.single_apply, Equiv.symm_apply_eq]
      rw [hEq]
      exact Submodule.subset_span (Or.inl ⟨σ i, σ j, σ.injective.ne hij, haeq, rfl⟩)
    · have hEq : (Pi.single i (1 : ℚ)) ∘ σ.symm = (Pi.single (σ i) 1 : Fin 3 → ℚ) := by
        funext k; simp [Pi.single_apply, Equiv.symm_apply_eq]
      rw [hEq]
      exact Submodule.subset_span (Or.inr ⟨σ i, hai, rfl⟩)
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul r x _ hx => exact Submodule.smul_mem _ r hx

lemma agl {n : ℕ} {a : Fin 3 → ℕ} (σ : Equiv.Perm (Fin 3))
    {e : Fin 3 → ℚ} (he : e ∈ jr n a) : e ∘ σ ∈ jr n (a ∘ σ) := by
  rw [wb] at he ⊢
  intro k hk
  have h := he k hk
  rw [← Equiv.sum_comp σ (fun i => saw (((k * a i : ℕ) : ℚ) / (n : ℚ)) * e i)] at h
  exact h

private lemma adh {x y r00 r01 r10 r11 : ℚ}
    (h1 : r00 * x + r01 * y = 0) (h2 : r10 * x + r11 * y = 0)
    (hd : r00 * r11 - r01 * r10 ≠ 0) : x = 0 ∧ y = 0 := by
  have hx : (r00 * r11 - r01 * r10) * x = 0 := by linear_combination r11 * h1 - r01 * h2
  have hy : (r00 * r11 - r01 * r10) * y = 0 := by linear_combination -r10 * h1 + r00 * h2
  exact ⟨(mul_eq_zero.mp hx).resolve_left hd, (mul_eq_zero.mp hy).resolve_left hd⟩

private lemma aku {x y z a0 a1 a2 b0 b1 b2 c0 c1 c2 : ℚ}
    (h1 : a0 * x + a1 * y + a2 * z = 0)
    (h2 : b0 * x + b1 * y + b2 * z = 0)
    (h3 : c0 * x + c1 * y + c2 * z = 0)
    (hd : a0 * (b1 * c2 - b2 * c1) - a1 * (b0 * c2 - b2 * c0) + a2 * (b0 * c1 - b1 * c0) ≠ 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have hx : (a0 * (b1 * c2 - b2 * c1) - a1 * (b0 * c2 - b2 * c0) + a2 * (b0 * c1 - b1 * c0)) * x = 0 := by
    linear_combination (b1 * c2 - b2 * c1) * h1 - (a1 * c2 - a2 * c1) * h2 + (a1 * b2 - a2 * b1) * h3
  have hy : (a0 * (b1 * c2 - b2 * c1) - a1 * (b0 * c2 - b2 * c0) + a2 * (b0 * c1 - b1 * c0)) * y = 0 := by
    linear_combination -(b0 * c2 - b2 * c0) * h1 + (a0 * c2 - a2 * c0) * h2 - (a0 * b2 - a2 * b0) * h3
  have hz : (a0 * (b1 * c2 - b2 * c1) - a1 * (b0 * c2 - b2 * c0) + a2 * (b0 * c1 - b1 * c0)) * z = 0 := by
    linear_combination (b0 * c1 - b1 * c0) * h1 - (a0 * c1 - a1 * c0) * h2 + (a0 * b1 - a1 * b0) * h3
  exact ⟨(mul_eq_zero.mp hx).resolve_left hd,
         (mul_eq_zero.mp hy).resolve_left hd,
         (mul_eq_zero.mp hz).resolve_left hd⟩

lemma afi {n : ℕ} (hn : 0 < n) (ks : List ℕ) (hks : ∀ k ∈ ks, k.Coprime n)
    (a : Fin 3 → ℕ) (e : Fin 3 → ℚ) (he : e ∈ jr n a)
    (hcert : yh n ks (a 0) (a 1) (a 2) = true) :
    e ∈ dw n a := by
  unfold yh at hcert
  split_ifs at hcert with h01 h12 hrt
  · have h01' : a 0 = a 1 := beq_iff_eq.mp h01
    simp only [List.any_eq_true, bne_iff_ne, ne_eq] at hcert
    obtain ⟨k1, hk1, k2, hk2, hdet⟩ := hcert
    have eq1 := dk hn he (hks k1 hk1)
    have eq2 := dk hn he (hks k2 hk2)
    rw [← h01'] at eq1 eq2
    have eq1' : (cj n k1 (a 0) : ℚ) * (e 0 + e 1) + (cj n k1 (a 2) : ℚ) * e 2 = 0 := by linarith
    have eq2' : (cj n k2 (a 0) : ℚ) * (e 0 + e 1) + (cj n k2 (a 2) : ℚ) * e 2 = 0 := by linarith
    have hdq : (cj n k1 (a 0) : ℚ) * (cj n k2 (a 2) : ℚ) -
        (cj n k1 (a 2) : ℚ) * (cj n k2 (a 0) : ℚ) ≠ 0 := by
      unfold agz at hdet; exact_mod_cast hdet
    obtain ⟨hs01, he2⟩ := adh eq1' eq2' hdq
    have hEq : e = e 0 • (Pi.single (0 : Fin 3) (1 : ℚ) - Pi.single 1 1) := by
      funext i; fin_cases i <;> simp [Pi.single_apply] <;> linarith
    rw [hEq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨0, 1, by decide, h01', rfl⟩))
  · have h12' : a 1 = a 2 := beq_iff_eq.mp h12
    simp only [List.any_eq_true, bne_iff_ne, ne_eq] at hcert
    obtain ⟨k1, hk1, k2, hk2, hdet⟩ := hcert
    have eq1 := dk hn he (hks k1 hk1)
    have eq2 := dk hn he (hks k2 hk2)
    rw [← h12'] at eq1 eq2
    have eq1' : (cj n k1 (a 0) : ℚ) * e 0 + (cj n k1 (a 1) : ℚ) * (e 1 + e 2) = 0 := by linarith
    have eq2' : (cj n k2 (a 0) : ℚ) * e 0 + (cj n k2 (a 1) : ℚ) * (e 1 + e 2) = 0 := by linarith
    have hdq : (cj n k1 (a 0) : ℚ) * (cj n k2 (a 1) : ℚ) -
        (cj n k1 (a 1) : ℚ) * (cj n k2 (a 0) : ℚ) ≠ 0 := by
      unfold agz at hdet; exact_mod_cast hdet
    obtain ⟨he0, hs12⟩ := adh eq1' eq2' hdq
    have hEq : e = e 1 • (Pi.single (1 : Fin 3) (1 : ℚ) - Pi.single 2 1) := by
      funext i; fin_cases i <;> simp [Pi.single_apply] <;> linarith
    rw [hEq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨1, 2, by decide, h12', rfl⟩))
  · have hrt' : 2 * a 2 = n := beq_iff_eq.mp hrt
    simp only [List.any_eq_true, bne_iff_ne, ne_eq] at hcert
    obtain ⟨k1, hk1, k2, hk2, hdet⟩ := hcert
    have eq1 := dk hn he (hks k1 hk1)
    have eq2 := dk hn he (hks k2 hk2)
    rw [aha hn hrt' (hks k1 hk1)] at eq1
    rw [aha hn hrt' (hks k2 hk2)] at eq2
    have eq1' : (cj n k1 (a 0) : ℚ) * e 0 + (cj n k1 (a 1) : ℚ) * e 1 = 0 := by simp at eq1; exact eq1
    have eq2' : (cj n k2 (a 0) : ℚ) * e 0 + (cj n k2 (a 1) : ℚ) * e 1 = 0 := by simp at eq2; exact eq2
    have hdq : (cj n k1 (a 0) : ℚ) * (cj n k2 (a 1) : ℚ) -
        (cj n k1 (a 1) : ℚ) * (cj n k2 (a 0) : ℚ) ≠ 0 := by
      unfold agz at hdet; exact_mod_cast hdet
    obtain ⟨he0, he1⟩ := adh eq1' eq2' hdq
    have hEq : e = e 2 • Pi.single (2 : Fin 3) (1 : ℚ) := by
      funext i; fin_cases i <;> simp [Pi.single_apply, he0, he1]
    rw [hEq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨2, hrt', rfl⟩))
  · simp only [List.any_eq_true, bne_iff_ne, ne_eq] at hcert
    obtain ⟨k1, hk1, k2, hk2, k3, hk3, hdet⟩ := hcert
    have eq1 := dk hn he (hks k1 hk1)
    have eq2 := dk hn he (hks k2 hk2)
    have eq3 := dk hn he (hks k3 hk3)
    have hdq :
        (cj n k1 (a 0) : ℚ) * ((cj n k2 (a 1) : ℚ) * (cj n k3 (a 2) : ℚ) -
          (cj n k2 (a 2) : ℚ) * (cj n k3 (a 1) : ℚ)) -
        (cj n k1 (a 1) : ℚ) * ((cj n k2 (a 0) : ℚ) * (cj n k3 (a 2) : ℚ) -
          (cj n k2 (a 2) : ℚ) * (cj n k3 (a 0) : ℚ)) +
        (cj n k1 (a 2) : ℚ) * ((cj n k2 (a 0) : ℚ) * (cj n k3 (a 1) : ℚ) -
          (cj n k2 (a 1) : ℚ) * (cj n k3 (a 0) : ℚ)) ≠ 0 := by
      unfold aoh at hdet; exact_mod_cast hdet
    obtain ⟨he0, he1, he2⟩ := aku eq1 eq2 eq3 hdq
    have hEq : e = 0 := by funext i; fin_cases i <;> assumption
    rw [hEq]; exact Submodule.zero_mem _

lemma cg {n : ℕ} (ks : List ℕ) (exc : List (ℕ × ℕ × ℕ))
    (hall : bz n ks exc = true)
    (a : Fin 3 → ℕ) (ha0 : 1 ≤ a 0) (h01 : a 0 ≤ a 1) (h12 : a 1 ≤ a 2)
    (hsum : a 0 + a 1 + a 2 = n) (hgcd : Nat.gcd (a 0) (Nat.gcd (a 1) (a 2)) = 1) :
    (a 0, a 1, a 2) ∈ exc ∨ yh n ks (a 0) (a 1) (a 2) = true := by
  unfold bz at hall
  have h1 := List.all_eq_true.mp hall (a 0) (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 (a 1) (List.mem_range.mpr (by omega))
  dsimp only at h2
  split_ifs at h2 with hc1 hc2
  · exfalso
    have : a 0 ≠ 0 := by omega
    have : ¬ (a 1 < a 0) := by omega
    have : ¬ (a 0 + 2 * a 1 > n) := by omega
    simp [*] at hc1
  · have ha2 : n - a 0 - a 1 = a 2 := by omega
    rw [ha2] at hc2
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, hgcd, not_true_eq_false, false_or,
      List.contains_eq_mem, decide_eq_true_eq] at hc2
    exact Or.inl hc2
  · have ha2 : n - a 0 - a 1 = a 2 := by omega
    rw [ha2] at h2
    exact Or.inr h2

/-! ### K1 + K2 and Condition (E) soundness -/

private lemma kf {a0 a1 a2 x0 x1 x2 uj xuj : ℕ}
    (ha0 : 0 < a0) (ha1 : 0 < a1) (ha2 : 0 < a2)
    (hk : gj a0 a1 a2 x0 x1 x2 uj xuj = true)
    {f0 f1 f2 : ℕ}
    (h1 : f0 * a0 + f1 * a1 + f2 * a2 = uj)
    (h2 : f0 * x0 + f1 * x1 + f2 * x2 = xuj) : False := by
  unfold gj at hk
  have hf0 : f0 ≤ uj / a0 := (Nat.le_div_iff_mul_le ha0).mpr (by omega)
  have h0 := List.all_eq_true.mp hk f0 (List.mem_range.mpr (by omega))
  have hf1 : f1 ≤ (uj - f0 * a0) / a1 := (Nat.le_div_iff_mul_le ha1).mpr (by omega)
  have h1' := List.all_eq_true.mp h0 f1 (List.mem_range.mpr (by omega))
  have hrem : uj - f0 * a0 - f1 * a1 = f2 * a2 := by omega
  dsimp only at h1'
  rw [hrem, Nat.mul_mod_left, Nat.mul_div_cancel _ ha2] at h1'
  simp [h2] at h1'

private lemma aca {n k : ℕ} (hn : 0 < n) (a : Fin 3 → ℕ) (f : Fin 3 → Fin 3 → ℕ)
    (ha1 : ∀ i, 1 ≤ a i)
    (hk1 : K1 n a f k) (hk2 : K2 n a f k)
    (hcheck : xz n k (a 0) (a 1) (a 2) (uu a f 0) (uu a f 1) (uu a f 2) = true) :
    False := by
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hyv : ∀ i : Fin 3, yv n a k i = ((k * a i % n : ℕ) : ℚ) / (n : ℚ) := fun i =>
    sk hn k (a i)
  have hxv : ∀ j : Fin 3, xv n a f k j = ((k * uu a f j % n : ℕ) : ℚ) / (n : ℚ) := fun j =>
    sk hn k (uu a f j)
  set ya0 := (k * a 0) % n
  set ya1 := (k * a 1) % n
  set ya2 := (k * a 2) % n
  set yu0 := (k * uu a f 0) % n
  set yu1 := (k * uu a f 1) % n
  set yu2 := (k * uu a f 2) % n
  set sA := ya0 + ya1 + ya2
  set sU := yu0 + yu1 + yu2
  have hsT_eq : sT n a k = (sA : ℚ) / (n : ℚ) := by
    simp only [sT, Fin.sum_univ_three, hyv, sA, ya0, ya1, ya2]; push_cast; ring
  have hsABC_eq : afm n a f k = (sU : ℚ) / (n : ℚ) := by
    simp only [afm, Fin.sum_univ_three, hxv, sU, yu0, yu1, yu2]; push_cast; ring
  have hsAU : sA = sU := by
    unfold K1 at hk1; rw [hsT_eq, hsABC_eq, div_left_inj' hnq] at hk1; exact_mod_cast hk1
  have hsA_iff : sT n a k = 1 ↔ sA = n := by
    rw [hsT_eq, div_eq_one_iff_eq hnq]; exact Nat.cast_inj
  have hxp_eq : ∀ i : Fin 3,
      xp n a k i = ((if sA = n then (k * a i) % n else n - (k * a i) % n : ℕ) : ℚ) / (n : ℚ) := by
    intro i; unfold xp
    have hlt : (k * a i) % n < n := Nat.mod_lt _ hn
    by_cases h : sA = n
    · rw [if_pos (hsA_iff.mpr h), if_pos h, hyv i]
    · rw [if_neg (fun h' => h (hsA_iff.mp h')), if_neg h, hyv i, Nat.cast_sub hlt.le]
      field_simp [hnq]
  have hxpu_eq : ∀ j : Fin 3,
      xpu n a f k j = ((if sA = n then (k * uu a f j) % n else n - (k * uu a f j) % n : ℕ) : ℚ) / (n : ℚ) := by
    intro j; unfold xpu
    have hlt : (k * uu a f j) % n < n := Nat.mod_lt _ hn
    by_cases h : sA = n
    · rw [if_pos (hsA_iff.mpr h), if_pos h, hxv j]
    · rw [if_neg (fun h' => h (hsA_iff.mp h')), if_neg h, hxv j, Nat.cast_sub hlt.le]
      field_simp [hnq]
  have hrow_eq : ∀ j : Fin 3,
      f j 0 * (if sA = n then ya0 else n - ya0) +
      f j 1 * (if sA = n then ya1 else n - ya1) +
      f j 2 * (if sA = n then ya2 else n - ya2) =
      (if sA = n then (k * uu a f j) % n else n - (k * uu a f j) % n) := by
    intro j
    have hkj := hk2 j
    rw [Fin.sum_univ_three, hxp_eq 0, hxp_eq 1, hxp_eq 2, hxpu_eq j] at hkj
    have hq : ((f j 0 * (if sA = n then ya0 else n - ya0) +
        f j 1 * (if sA = n then ya1 else n - ya1) +
        f j 2 * (if sA = n then ya2 else n - ya2) : ℕ) : ℚ) / (n : ℚ) =
        ((if sA = n then (k * uu a f j) % n else n - (k * uu a f j) % n : ℕ) : ℚ) / (n : ℚ) := by
      by_cases hs : sA = n <;> simp only [hs, ↓reduceIte] at hkj ⊢
      · simp_rw [← mul_div_assoc, ← add_div] at hkj; push_cast; exact hkj
      · simp_rw [← mul_div_assoc, ← add_div] at hkj; push_cast; exact hkj
    rw [div_left_inj' hnq] at hq
    exact_mod_cast hq
  unfold xz at hcheck
  dsimp only at hcheck
  change (if (sA != sU) = true then true else
    gj (a 0) (a 1) (a 2)
      (if (sA == n) = true then ya0 else n - ya0)
      (if (sA == n) = true then ya1 else n - ya1)
      (if (sA == n) = true then ya2 else n - ya2)
      (uu a f 0) (if (sA == n) = true then yu0 else n - yu0) ||
    gj (a 0) (a 1) (a 2)
      (if (sA == n) = true then ya0 else n - ya0)
      (if (sA == n) = true then ya1 else n - ya1)
      (if (sA == n) = true then ya2 else n - ya2)
      (uu a f 1) (if (sA == n) = true then yu1 else n - yu1) ||
    gj (a 0) (a 1) (a 2)
      (if (sA == n) = true then ya0 else n - ya0)
      (if (sA == n) = true then ya1 else n - ya1)
      (if (sA == n) = true then ya2 else n - ya2)
      (uu a f 2) (if (sA == n) = true then yu2 else n - yu2)) = true at hcheck
  have hneqf : (sA != sU) = false := by simp [hsAU]
  rw [hneqf] at hcheck
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hcheck
  have hu_def : ∀ j : Fin 3, f j 0 * a 0 + f j 1 * a 1 + f j 2 * a 2 = uu a f j := fun j => by
    unfold uu; rw [Fin.sum_univ_three]
  rcases hcheck with (hk0 | hk1') | hk2'
  · exact kf (ha1 0) (ha1 1) (ha1 2) hk0 (hu_def 0) (hrow_eq 0)
  · exact kf (ha1 0) (ha1 1) (ha1 2) hk1' (hu_def 1) (hrow_eq 1)
  · exact kf (ha1 0) (ha1 1) (ha1 2) hk2' (hu_def 2) (hrow_eq 2)

private noncomputable def cnt {N : ℕ} (D : CongruentDissection N) (idx : Fin N → Equiv.Perm (Fin 3))
    (P : ah) (l : Fin 3) : ℕ :=
  (Finset.univ.filter (fun p : Fin N × Fin 3 => (D.tile p.1).pts p.2 = P ∧ idx p.1 p.2 = l)).card

private noncomputable def vertSet {N : ℕ} (D : CongruentDissection N) : Finset ah :=
  Finset.univ.image (fun p : Fin N × Fin 3 => (D.tile p.1).pts p.2)

private lemma aif {N : ℕ} (D : CongruentDissection N) (idx : Fin N → Equiv.Perm (Fin 3))
    (P : ah) (g : Fin 3 → ℝ) :
    ∑ i, ∑ v, (if (D.tile i).pts v = P then g (idx i v) else 0) = ∑ l, (cnt D idx P l : ℝ) * g l := by
  have h1 : ∀ l, (cnt D idx P l : ℝ) * g l = ∑ p : Fin N × Fin 3,
      (if (D.tile p.1).pts p.2 = P ∧ idx p.1 p.2 = l then g l else 0) := by
    intro l; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, cnt]
  calc ∑ i, ∑ v, (if (D.tile i).pts v = P then g (idx i v) else 0)
      = ∑ p : Fin N × Fin 3, (if (D.tile p.1).pts p.2 = P then g (idx p.1 p.2) else 0) := by
        rw [Fintype.sum_prod_type]
    _ = ∑ p : Fin N × Fin 3, ∑ l, (if (D.tile p.1).pts p.2 = P ∧ idx p.1 p.2 = l then g l else 0) := by
        refine Finset.sum_congr rfl (fun p _ => ?_)
        by_cases hp : (D.tile p.1).pts p.2 = P
        · simp only [hp, true_and, if_true]; rw [Finset.sum_ite_eq]; simp
        · simp [hp]
    _ = ∑ l, ∑ p : Fin N × Fin 3, (if (D.tile p.1).pts p.2 = P ∧ idx p.1 p.2 = l then g l else 0) :=
        Finset.sum_comm
    _ = ∑ l, (cnt D idx P l : ℝ) * g l := by simp_rw [h1]

private lemma anq {N : ℕ} (D : CongruentDissection N) (idx : Fin N → Equiv.Perm (Fin 3)) (l : Fin 3) :
    ∑ P ∈ vertSet D, cnt D idx P l = N := by
  set s : Finset (Fin N × Fin 3) := Finset.univ.filter (fun p => idx p.1 p.2 = l) with hs
  have h1 : s.card = N := by
    have : s = Finset.univ.image (fun i : Fin N => (i, (idx i).symm l)) := by
      ext ⟨i, v⟩
      simp only [hs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
      constructor
      · intro h; exact ⟨i, rfl, by rw [← h]; simp⟩
      · rintro ⟨j, rfl, rfl⟩; simp
    rw [this, Finset.card_image_of_injective _ (fun a b h => by simpa using congrArg Prod.fst h)]
    simp
  have h2 := Finset.card_eq_sum_card_fiberwise (f := fun p : Fin N × Fin 3 => (D.tile p.1).pts p.2)
    (s := s) (t := vertSet D) (fun p _ => by simp [vertSet])
  refine Eq.trans ?_ (h2.symm.trans h1)
  refine Finset.sum_congr rfl (fun P _ => ?_)
  unfold cnt; congr 1; ext p
  simp only [hs, Finset.mem_filter, Finset.mem_univ, true_and]; tauto

private lemma aby {N : ℕ} (D : CongruentDissection N) (idx : Fin N → Equiv.Perm (Fin 3))
    (hidx : ∀ i v, D.model.angleAt (idx i v) = (D.tile i).angleAt v) (P : ah)
    (hP : ∃ p : Fin N × Fin 3, (D.tile p.1).pts p.2 = P) :
    (∃ j, P = D.target.pts j ∧
        ∑ l, (cnt D idx P l : ℝ) * D.model.angleAt l = D.target.angleAt j) ∨
    ((∀ j, P ≠ D.target.pts j) ∧
        (∑ l, (cnt D idx P l : ℝ) * D.model.angleAt l = Real.pi ∨
         ∑ l, (cnt D idx P l : ℝ) * D.model.angleAt l = 2 * Real.pi)) := by
  have hpi := Real.pi_pos
  set S : ℝ := ∑ l, (cnt D idx P l : ℝ) * D.model.angleAt l with hS
  have hSvc : S = ∑ i, vc (D.tile i) P := by
    rw [hS, ← aif D idx P D.model.angleAt]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    unfold vc
    refine Finset.sum_congr rfl (fun v _ => ?_)
    split_ifs
    · exact hidx i v
    · rfl
  have hloc : ∀ i, ∃ a : ℕ, a ≤ 2 ∧ (D.tile i).localAngle P = vc (D.tile i) P + a * Real.pi := by
    intro i
    by_cases hv : ∃ v, (D.tile i).pts v = P
    · obtain ⟨v, hv⟩ := hv
      refine ⟨0, by norm_num, ?_⟩
      rw [← hv, acp]; simp
    · push Not at hv
      have hv' : ∀ v, P ≠ (D.tile i).pts v := fun v h => hv v h.symm
      rw [ww _ _ hv']
      rcases Erdos634.PinPlumbing.kv (D.tile i) P with ⟨j, hj, -⟩ | h2 | h1 | h0
      · exact absurd hj (hv' j)
      · exact ⟨2, by norm_num, by rw [h2]; push_cast; ring⟩
      · exact ⟨1, by norm_num, by rw [h1]; push_cast; ring⟩
      · exact ⟨0, by norm_num, by rw [h0]; simp⟩
  choose a ha2 hloc using hloc
  set A : ℕ := ∑ i, a i with hA
  have hsum : ∑ i, (D.tile i).localAngle P = S + A * Real.pi := by
    rw [hSvc, hA]; push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => hloc i)
  have hnn : ∀ i, 0 ≤ vc (D.tile i) P := by
    intro i; unfold vc
    exact Finset.sum_nonneg (fun v _ => by
      split_ifs
      · exact (Erdos634.MarchFlank.mx (D.tile i) v).le
      · exact le_refl _)
  obtain ⟨p0, hp0⟩ := hP
  have hSpos : 0 < S := by
    rw [hSvc]
    have h1 : 0 < vc (D.tile p0.1) P := by
      unfold vc
      have hpos : ∀ T : Tri, ∀ v, 0 < T.angleAt v := fun T v => Erdos634.MarchFlank.mx T v
      have := Finset.single_le_sum
        (f := fun v => if (D.tile p0.1).pts v = P then (D.tile p0.1).angleAt v else 0)
        (fun v _ => by split_ifs <;> [exact (hpos _ v).le; exact le_refl _])
        (Finset.mem_univ p0.2)
      refine lt_of_lt_of_le ?_ this
      rw [if_pos hp0]; exact hpos _ _
    exact lt_of_lt_of_le h1 (Finset.single_le_sum (f := fun i => vc (D.tile i) P)
      (fun i _ => hnn i) (Finset.mem_univ p0.1))
  have htot := D.toDissection.sum_localAngle_eq P
  rw [hsum] at htot
  have hAnn : (0 : ℝ) ≤ A := by positivity
  by_cases hc : ∃ j, P = D.target.pts j
  · obtain ⟨j, hj⟩ := hc
    left; refine ⟨j, hj, ?_⟩
    have hT : D.target.localAngle P = D.target.angleAt j := by rw [hj, Tri.localAngle_vertex]; rfl
    have hlt : D.target.angleAt j < Real.pi := Erdos634.RouteOneVertexKill.qv D.target j
    rw [hT] at htot
    have hA0 : A = 0 := by
      by_contra hne
      have : (1 : ℝ) ≤ A := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
      nlinarith
    rw [hA0] at htot; simp at htot; linarith
  · right; push Not at hc; refine ⟨hc, ?_⟩
    rcases Erdos634.PinPlumbing.kv D.target P with ⟨j, hj, -⟩ | h2 | h1 | h0
    · exact absurd hj (hc j)
    · rw [h2] at htot
      have : A = 0 ∨ A = 1 ∨ 2 ≤ A := by omega
      rcases this with h | h | h
      · right; rw [h] at htot; simp at htot; linarith
      · left; rw [h] at htot; simp at htot; linarith
      · exfalso; have h2r : (2 : ℝ) ≤ A := (by exact_mod_cast h); nlinarith [hpi]
    · rw [h1] at htot
      have : A = 0 ∨ 1 ≤ A := by omega
      rcases this with h | h
      · left; rw [h] at htot; simp at htot; linarith
      · exfalso; have h1r : (1 : ℝ) ≤ A := (by exact_mod_cast h); nlinarith [hpi]
    · rw [h0] at htot; exfalso; nlinarith [hpi]

private lemma anx {ι : Type*} (V : Finset ι) (c : ι → Fin 3 → ℕ) (Y : Fin 3 → ℤ) (M : ℕ)
    (cor : Fin 3 → ι) (hinj : Function.Injective cor) (hcV : ∀ j, cor j ∈ V)
    (hsum : ∀ i, ∑ P ∈ V, c P i = M)
    (hnon : ∀ P ∈ V, (∀ j, P ≠ cor j) → 0 ≤ ∑ i, Y i * (c P i : ℤ))
    (hY : ∑ i, Y i ≤ 0)
    (hcor : 0 < ∑ j, ∑ i, Y i * (c (cor j) i : ℤ)) : False := by
  have htot : ∑ P ∈ V, ∑ i, Y i * (c P i : ℤ) = (M : ℤ) * ∑ i, Y i := by
    rw [Finset.sum_comm]
    have : ∀ i, ∑ P ∈ V, Y i * (c P i : ℤ) = Y i * M := fun i => by
      rw [← Finset.mul_sum]; congr 1; exact_mod_cast hsum i
    simp only [this]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hle : (M : ℤ) * ∑ i, Y i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hY
  rw [← Finset.sum_filter_add_sum_filter_not V (fun P => ∃ j, P = cor j)] at htot
  have himg : V.filter (fun P => ∃ j, P = cor j) = Finset.univ.image cor := by
    ext P; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨-, j, rfl⟩; exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩; exact ⟨hcV j, j, rfl⟩
  rw [himg, Finset.sum_image (fun a _ b _ h => hinj h)] at htot
  have hrest : 0 ≤ ∑ P ∈ V.filter (fun P => ¬ ∃ j, P = cor j), ∑ i, Y i * (c P i : ℤ) :=
    Finset.sum_nonneg (fun P hP => by
      rw [Finset.mem_filter] at hP
      exact hnon P hP.1 (fun j h => hP.2 ⟨j, h⟩))
  linarith

private lemma uk {a0 a1 a2 : ℕ} (h0 : 0 < a0) (h1 : 0 < a1) (h2 : 0 < a2) {t x y z : ℕ}
    (heq : a0 * x + a1 * y + a2 * z = t) : (x, y, z) ∈ abq a0 a1 a2 t := by
  unfold abq
  simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap]
  refine ⟨x, ?_, y, ?_, ?_⟩
  · rw [Nat.lt_succ_iff]; exact (Nat.le_div_iff_mul_le h0).mpr (by nlinarith)
  · rw [Nat.lt_succ_iff]; exact (Nat.le_div_iff_mul_le h1).mpr (by rw [mul_comm]; omega)
  · have hrem : t - a0 * x - a1 * y = a2 * z := by omega
    rw [hrem, Nat.mul_mod_right, Nat.mul_div_right z h2]
    simp

lemma afj {N : ℕ} (D : CongruentDissection N) (n : ℕ) (hn : 0 < n)
    (a0 a1 a2 u0 u1 u2 : ℕ) (Y0 Y1 Y2 : ℤ)
    (h0 : 0 < a0) (h1 : 0 < a1) (h2 : 0 < a2)
    (σ σt : Equiv.Perm (Fin 3))
    (hm0 : D.model.angleAt (σ 0) = (a0 : ℝ) * Real.pi / n)
    (hm1 : D.model.angleAt (σ 1) = (a1 : ℝ) * Real.pi / n)
    (hm2 : D.model.angleAt (σ 2) = (a2 : ℝ) * Real.pi / n)
    (ht0 : D.target.angleAt (σt 0) = (u0 : ℝ) * Real.pi / n)
    (ht1 : D.target.angleAt (σt 1) = (u1 : ℝ) * Real.pi / n)
    (ht2 : D.target.angleAt (σt 2) = (u2 : ℝ) * Real.pi / n)
    (hok : afc n a0 a1 a2 u0 u1 u2 Y0 Y1 Y2 = true) : False := by
  unfold afc at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_append] at hok
  obtain ⟨⟨hc1, hc2⟩, hc3⟩ := hok
  let a : Fin 3 → ℕ := ![a0, a1, a2]
  let u : Fin 3 → ℕ := ![u0, u1, u2]
  let Y : Fin 3 → ℤ := ![Y0, Y1, Y2]
  have hm : ∀ i, D.model.angleAt (σ i) = (a i : ℝ) * Real.pi / n := fun i => by
    fin_cases i <;> [exact hm0; exact hm1; exact hm2]
  have ht : ∀ j, D.target.angleAt (σt j) = (u j : ℝ) * Real.pi / n := fun j => by
    fin_cases j <;> [exact ht0; exact ht1; exact ht2]
  have hpi := Real.pi_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  choose idx hidx using fun i => Tri.Congruent.vh (D.tiles_congruent i)
  set c : ah → Fin 3 → ℕ := fun P i => cnt D idx P (σ i) with hc
  have hconv : ∀ P, ∑ l, (cnt D idx P l : ℝ) * D.model.angleAt l =
      ((∑ i, a i * c P i : ℕ) : ℝ) * Real.pi / n := by
    intro P
    rw [← Equiv.sum_comp σ (fun l => (cnt D idx P l : ℝ) * D.model.angleAt l)]
    push_cast; rw [Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hm i]; simp only [hc]; ring
  have hcast : ∀ (X K : ℕ), (X : ℝ) * Real.pi / n = K * Real.pi → X = K * n := by
    intro X K h
    have : (X : ℝ) = K * n := by field_simp at h; nlinarith
    exact_mod_cast this
  have hinj : Function.Injective (fun j => D.target.pts (σt j)) :=
    D.target.indep.injective.comp σt.injective
  have hcV : ∀ j, D.target.pts (σt j) ∈ vertSet D := fun j => by
    obtain ⟨i, m, h⟩ := Erdos634.Geometry.A1Pos.ew D.toDissection (σt j)
    exact Finset.mem_image.mpr ⟨(i, m), Finset.mem_univ _, h.symm⟩
  refine anx (vertSet D) c Y N (fun j => D.target.pts (σt j)) hinj hcV
    (fun i => anq D idx (σ i)) ?_ (by simpa [Fin.sum_univ_three, Y] using hc2) ?_
  · intro P hP hnc
    have hP' : ∃ p : Fin N × Fin 3, (D.tile p.1).pts p.2 = P := by
      obtain ⟨p, -, hp⟩ := Finset.mem_image.mp hP; exact ⟨p, hp⟩
    rcases aby D idx hidx P hP' with ⟨j, hj, -⟩ | ⟨-, h⟩
    · exact absurd (by simpa using hj) (hnc (σt.symm j))
    · rw [hconv P] at h
      have hsum_eq : a0 * c P 0 + a1 * c P 1 + a2 * c P 2 = n ∨
          a0 * c P 0 + a1 * c P 1 + a2 * c P 2 = 2 * n := by
        rcases h with h | h
        · left
          have h1' := hcast (∑ i, a i * c P i) 1 (by simpa only [Nat.cast_one, one_mul] using h)
          simpa [Fin.sum_univ_three, a] using h1'
        · right
          have h2' := hcast (∑ i, a i * c P i) 2 (by simpa only [Nat.cast_ofNat] using h)
          simpa [Fin.sum_univ_three, a, mul_comm] using h2'
      have hmem : (c P 0, c P 1, c P 2) ∈ abq a0 a1 a2 n ∨
          (c P 0, c P 1, c P 2) ∈ abq a0 a1 a2 (2 * n) := by
        rcases hsum_eq with h' | h'
        · exact Or.inl (uk h0 h1 h2 h')
        · exact Or.inr (uk h0 h1 h2 h')
      have := hc1 _ hmem
      simpa [Fin.sum_univ_three, Y] using this
  · have hcor_eq : ∀ j : Fin 3, a0 * c (D.target.pts (σt j)) 0 +
        a1 * c (D.target.pts (σt j)) 1 + a2 * c (D.target.pts (σt j)) 2 = u j := by
      intro j
      have hP' : ∃ p : Fin N × Fin 3, (D.tile p.1).pts p.2 = D.target.pts (σt j) := by
        obtain ⟨p, -, hp⟩ := Finset.mem_image.mp (hcV j); exact ⟨p, hp⟩
      rcases aby D idx hidx _ hP' with ⟨j', hj', h⟩ | ⟨h0', -⟩
      · have : j' = σt j := (D.target.indep.injective hj').symm
        subst this
        rw [hconv, ht j] at h
        have hX : ((∑ i, a i * c (D.target.pts (σt j)) i : ℕ) : ℝ) = (u j : ℝ) := by
          field_simp at h; exact h
        have hnat : ∑ i, a i * c (D.target.pts (σt j)) i = u j := by exact_mod_cast hX
        simpa [Fin.sum_univ_three, a] using hnat
      · exact absurd rfl (h0' (σt j))
    have m0 := uk h0 h1 h2 (hcor_eq 0)
    have m1 := uk h0 h1 h2 (hcor_eq 1)
    have m2 := uk h0 h1 h2 (hcor_eq 2)
    have hpos := hc3 _ m0 _ m1 _ m2
    simp only [Fin.sum_univ_three, Y, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linarith

lemma px {N : ℕ} (D : CongruentDissection N) {n : ℕ} (hn : 0 < n)
    (ks : List ℕ) (σ τ : Equiv.Perm (Fin 3))
    (a : Fin 3 → ℕ) (f : Fin 3 → Fin 3 → ℕ)
    (ha1 : ∀ i, 1 ≤ a i)
    (hu0 : 1 ≤ uu a f 0) (hu01 : uu a f 0 ≤ uu a f 1) (hu12 : uu a f 1 ≤ uu a f 2)
    (hsu : uu a f 0 + uu a f 1 + uu a f 2 = n)
    (hM : ∀ i, D.model.angleAt (σ i) = (a i : ℝ) * Real.pi / n)
    (hT : ∀ j, D.target.angleAt (τ j) = (uu a f j : ℝ) * Real.pi / n)
    (hK : ∀ k ∈ ks, K1 n a f k ∧ K2 n a f k)
    (htile : aq n ks (a 0) (a 1) (a 2) = true) :
    (uu a f 0 = a 0 ∧ uu a f 1 = a 1 ∧ uu a f 2 = a 2) ∨
    yg n (a 0) (a 1) (a 2) (uu a f 0) (uu a f 1) (uu a f 2) = true ∨
    vx n (a 0) (a 1) (a 2) (uu a f 0) (uu a f 1) (uu a f 2) = true ∨
    ye n (a 0) (a 1) (a 2) (uu a f 0) (uu a f 1) (uu a f 2) = true := by
  unfold aq at htile
  have h1 := List.all_eq_true.mp htile (uu a f 0) (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 (uu a f 1) (List.mem_range.mpr (by omega))
  dsimp only at h2
  split_ifs at h2 with hc1 hallow
  · exfalso
    have : uu a f 0 ≠ 0 := by omega
    have : ¬ (uu a f 1 < uu a f 0) := by omega
    have : ¬ (uu a f 0 + 2 * uu a f 1 > n) := by omega
    simp [*] at hc1
  · have hu2 : n - uu a f 0 - uu a f 1 = uu a f 2 := by omega
    rw [hu2] at hallow
    simp only [Bool.or_eq_true] at hallow
    rcases hallow with ((hsim | hrr) | haeq) | hsp
    · left; simp only [Bool.and_eq_true, beq_iff_eq] at hsim; exact ⟨hsim.1.1, hsim.1.2, hsim.2⟩
    · exact Or.inr (Or.inl hrr)
    · exact Or.inr (Or.inr (Or.inl haeq))
    · exact Or.inr (Or.inr (Or.inr hsp))
  · exfalso
    have hu2 : n - uu a f 0 - uu a f 1 = uu a f 2 := by omega
    rw [hu2] at h2
    simp only [Bool.or_eq_true] at h2
    rcases h2 with (hk | he1) | he2
    · simp only [List.any_eq_true] at hk
      obtain ⟨k, hk_mem, hkill⟩ := hk
      obtain ⟨hk1, hk2⟩ := hK k hk_mem
      exact aca hn a f ha1 hk1 hk2 hkill
    · exact afj D n hn (a 0) (a 1) (a 2) (uu a f 0) (uu a f 1) (uu a f 2) 3 1 (-4)
        (ha1 0) (ha1 1) (ha1 2) σ τ (hM 0) (hM 1) (hM 2) (hT 0) (hT 1) (hT 2) he1
    · exact afj D n hn (a 0) (a 1) (a 2) (uu a f 0) (uu a f 1) (uu a f 2) 1 2 (-3)
        (ha1 0) (ha1 1) (ha1 2) σ τ (hM 0) (hM 1) (hM 2) (hT 0) (hT 1) (hT 2) he2

/-! ### Shared geometry & number theory for the 9 special pairs -/

private lemma uh (p q : ℤ) (hq : q ≠ 0) : (p : ℝ) ≠ (q : ℝ) * Real.sqrt 3 := by
  intro h
  have hsq : p ^ 2 = 3 * q ^ 2 := by
    have h1 : ((p ^ 2 : ℤ) : ℝ) = ((3 * q ^ 2 : ℤ) : ℝ) := by
      push_cast
      have := congrArg (fun x : ℝ => x ^ 2) h
      rw [mul_pow, Real.sq_sqrt (by norm_num)] at this
      linarith
    exact_mod_cast h1
  set g := Nat.gcd p.natAbs q.natAbs
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr hq)
  set a := p.natAbs / g
  set b := q.natAbs / g
  have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hg_pos
  have ha_eq : p.natAbs = g * a := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have hb_eq : q.natAbs = g * b := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  have hnat : a ^ 2 = 3 * b ^ 2 := by
    have h1 : p.natAbs ^ 2 = 3 * q.natAbs ^ 2 := by
      have : ((p.natAbs ^ 2 : ℕ) : ℤ) = ((3 * q.natAbs ^ 2 : ℕ) : ℤ) := by
        simp only [Nat.cast_mul, Nat.cast_pow, Int.natCast_natAbs, sq_abs]; exact hsq
      exact_mod_cast this
    rw [ha_eq, hb_eq] at h1
    have h2 : g ^ 2 * a ^ 2 = g ^ 2 * (3 * b ^ 2) := by linarith
    exact mul_left_cancel₀ (pow_ne_zero 2 hg_pos.ne') h2
  have h3a : 3 ∣ a := Nat.prime_three.dvd_of_dvd_pow ⟨b ^ 2, hnat⟩
  obtain ⟨k, hk⟩ := h3a
  rw [hk] at hnat
  have h3b2 : 3 ∣ b ^ 2 := ⟨k ^ 2, by nlinarith⟩
  have h3b : 3 ∣ b := Nat.prime_three.dvd_of_dvd_pow h3b2
  have h3g := Nat.dvd_gcd ⟨k, hk⟩ h3b
  rw [hcop.gcd_eq_one] at h3g
  exact absurd (Nat.le_of_dvd Nat.zero_lt_one h3g) (by decide)

/-- Helper: 1D coordinate along a target edge [A0, B0]. -/
private noncomputable def edgeCoord (A0 B0 x : ah) : ℝ :=
  inner ℝ (x - A0) (B0 - A0) / ‖B0 - A0‖ ^ 2

private lemma ao {A0 B0 x : ah} (hne : A0 ≠ B0) (hx : x ∈ segment ℝ A0 B0) :
    0 ≤ edgeCoord A0 B0 x ∧ edgeCoord A0 B0 x ≤ 1 ∧
    x = (1 - edgeCoord A0 B0 x) • A0 + edgeCoord A0 B0 x • B0 := by
  rw [segment_eq_image] at hx
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hx
  have hv : B0 - A0 ≠ 0 := sub_ne_zero.mpr hne.symm
  have hn2 : ‖B0 - A0‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  have hsub : (1 - t) • A0 + t • B0 - A0 = t • (B0 - A0) := by
    rw [sub_smul, one_smul, smul_sub]; abel
  have hc : edgeCoord A0 B0 ((1 - t) • A0 + t • B0) = t := by
    unfold edgeCoord
    rw [hsub, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp [hn2]
  rw [hc]
  exact ⟨ht0, ht1, rfl⟩

private lemma aak {A0 B0 x y : ah} (hne : A0 ≠ B0)
    (hx : x ∈ segment ℝ A0 B0) (hy : y ∈ segment ℝ A0 B0)
    (heq : edgeCoord A0 B0 x = edgeCoord A0 B0 y) : x = y := by
  have hx' := (ao hne hx).2.2
  have hy' := (ao hne hy).2.2
  rw [hx', hy', heq]

private lemma yo (T : Tri) (i : Fin 3) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    T.localAngle ((1 - t) • T.pts i + t • T.pts (i + 1)) = Real.pi := by
  classical
  set P : ah := (1 - t) • T.pts i + t • T.pts (i + 1)
  have hci : T.basis.coord i P = 1 - t := by
    have hsum1 : ∑ k : Fin 3, (if k = i then (1 - t : ℝ) else if k = i + 1 then t else 0) = 1 := by
      fin_cases i <;> simp [Fin.sum_univ_three]
    have hcomb : P = Finset.univ.affineCombination ℝ T.pts (fun k : Fin 3 =>
        if k = i then 1 - t else if k = i + 1 then t else 0) := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum1]
      fin_cases i <;> (simp [P, Fin.sum_univ_three]; try abel)
    rw [hcomb]
    have hc := T.basis.coord_apply_combination_of_mem (Finset.mem_univ i) hsum1
    have hbc : ⇑T.basis = T.pts := rfl
    rw [hbc] at hc
    simpa using hc
  have hci1 : T.basis.coord (i + 1) P = t := by
    have hsum1 : ∑ k : Fin 3, (if k = i then (1 - t : ℝ) else if k = i + 1 then t else 0) = 1 := by
      fin_cases i <;> simp [Fin.sum_univ_three]
    have hcomb : P = Finset.univ.affineCombination ℝ T.pts (fun k : Fin 3 =>
        if k = i then 1 - t else if k = i + 1 then t else 0) := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum1]
      fin_cases i <;> (simp [P, Fin.sum_univ_three]; try abel)
    rw [hcomb]
    have hc := T.basis.coord_apply_combination_of_mem (Finset.mem_univ (i + 1)) hsum1
    have hbc : ⇑T.basis = T.pts := rfl
    rw [hbc] at hc
    have hne : i + 1 ≠ i := by fin_cases i <;> decide
    simpa [hne] using hc
  have hci2 : T.basis.coord (i + 2) P = 0 := by
    have hsum := T.basis.sum_coord_apply_eq_one P
    rw [Fin.sum_univ_three] at hsum
    have htot : T.basis.coord i P + T.basis.coord (i + 1) P + T.basis.coord (i + 2) P = 1 := by
      fin_cases i
      · change T.basis.coord 0 P + T.basis.coord 1 P + T.basis.coord 2 P = 1; linarith
      · change T.basis.coord 1 P + T.basis.coord 2 P + T.basis.coord 0 P = 1; linarith
      · change T.basis.coord 2 P + T.basis.coord 0 P + T.basis.coord 1 P = 1; linarith
    linarith
  have hnotv : ¬ ∃ j : Fin 3, P = T.pts j := by
    rintro ⟨j, hj⟩
    have hc1 : T.basis.coord j P = 1 := by
      rw [hj]; change T.basis.coord j (T.basis j) = 1; rw [T.basis.coord_apply j j]; simp
    have hji : j = i ∨ j = i + 1 ∨ j = i + 2 := by fin_cases i <;> fin_cases j <;> decide
    rcases hji with rfl | rfl | rfl <;> linarith
  have hnotin : ¬ ∀ j : Fin 3, 0 < T.basis.coord j P := fun h => by
    have := h (i + 2); linarith
  have hon : ∃ k : Fin 3, T.basis.coord k P = 0 ∧ ∀ j : Fin 3, j ≠ k → 0 < T.basis.coord j P := by
    refine ⟨i + 2, hci2, fun j hj => ?_⟩
    have hji : j = i ∨ j = i + 1 := by fin_cases i <;> fin_cases j <;> simp_all
    rcases hji with rfl | rfl <;> linarith
  rw [Tri.localAngle, dif_neg hnotv, if_neg hnotin, if_pos hon]

/-- Self-contained Beeson Lemma R: if all corner angles of T are < 2π/3 and some side i of T
is packed exclusively with tile edges that each have a 2π/3 angle at one of their endpoints,
then two 2π/3 angles meet on the open edge of T, contradiction (4π/3 ≤ π). -/
private lemma yq {p : ℕ} (D : CongruentDissection p) (i : Fin 3)
    (hT_lt : ∀ k : Fin 3, D.target.angleAt k < 2 * Real.pi / 3)
    (part : Finset (Fin p × Fin 3))
    (hcov : (⋃ e ∈ part, (D.tile e.1).edge e.2) = segment ℝ (D.target.pts i) (D.target.pts (i + 1)))
    (hdisj : ∀ e₁ ∈ part, ∀ e₂ ∈ part, e₁ ≠ e₂ →
      ((D.tile e₁.1).edge e₁.2 ∩ (D.tile e₂.1).edge e₂.2).Subsingleton)
    (hend : ∀ e ∈ part,
      ((D.tile e.1).angleAt e.2 = 2 * Real.pi / 3) ∨
      ((D.tile e.1).angleAt (e.2 + 1) = 2 * Real.pi / 3)) : False := by
  set A0 := D.target.pts i
  set B0 := D.target.pts (i + 1)
  have hfin3_succ_ne : ∀ k : Fin 3, k ≠ k + 1 := fun k => by fin_cases k <;> decide
  have hAB : A0 ≠ B0 := fun h => hfin3_succ_ne i (D.target.indep.injective h)
  have hsub_seg : ∀ e ∈ part, (D.tile e.1).edge e.2 ⊆ segment ℝ A0 B0 := by
    intro e he; rw [← hcov]; exact fun x hx => Set.mem_biUnion he hx
  -- For each e ∈ part, pick an endpoint vertex v_e of e with angle 2π/3.
  have hex_g : ∀ e ∈ part, ∃ v : Fin 3, (v = e.2 ∨ v = e.2 + 1) ∧
      (D.tile e.1).angleAt v = 2 * Real.pi / 3 := by
    intro e he
    rcases hend e he with h | h
    · exact ⟨e.2, Or.inl rfl, h⟩
    · exact ⟨e.2 + 1, Or.inr rfl, h⟩
  let gV : Fin p × Fin 3 → Fin 3 := fun e =>
    if (D.tile e.1).angleAt e.2 = 2 * Real.pi / 3 then e.2 else e.2 + 1
  have hgV_ang : ∀ e ∈ part, (D.tile e.1).angleAt (gV e) = 2 * Real.pi / 3 := by
    intro e he; dsimp [gV]; split_ifs with h
    · exact h
    · exact (hend e he).resolve_left h
  have hgV_mem : ∀ e ∈ part, (D.tile e.1).pts (gV e) ∈ (D.tile e.1).edge e.2 := by
    intro e _; dsimp [gV]; split_ifs
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _
  -- No 2π/3 vertex of any tile can coincide with a vertex of T.
  have hno_corner : ∀ (j : Fin p) (v m : Fin 3), (D.tile j).angleAt v = 2 * Real.pi / 3 →
      (D.tile j).pts v ≠ D.target.pts m := by
    intro j v m hang heq
    have hsum := D.toDissection.sum_localAngle_eq (D.target.pts m)
    have hle : (D.tile j).localAngle (D.target.pts m) ≤ ∑ j', (D.tile j').localAngle (D.target.pts m) :=
      Finset.single_le_sum (fun j' _ => (D.tile j').localAngle_nonneg _) (Finset.mem_univ j)
    have h1 : (D.tile j).localAngle (D.target.pts m) = (D.tile j).angleAt v := by
      rw [← heq, (D.tile j).localAngle_vertex v]; rfl
    have h2 : D.target.localAngle (D.target.pts m) = D.target.angleAt m := D.target.localAngle_vertex m
    rw [hsum, h1, h2] at hle
    linarith [hT_lt m]
  let c : ah → ℝ := edgeCoord A0 B0
  let lo : Fin p × Fin 3 → ℝ := fun e =>
    min (c ((D.tile e.1).pts e.2)) (c ((D.tile e.1).pts (e.2 + 1)))
  let hi : Fin p × Fin 3 → ℝ := fun e =>
    max (c ((D.tile e.1).pts e.2)) (c ((D.tile e.1).pts (e.2 + 1)))
  have hcoord_edge : ∀ e ∈ part, ∀ x ∈ (D.tile e.1).edge e.2, lo e ≤ c x ∧ c x ≤ hi e := by
    intro e he x hx
    rw [Tri.edge, segment_eq_image] at hx
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hx
    set p1 := (D.tile e.1).pts e.2
    set p2 := (D.tile e.1).pts (e.2 + 1)
    have hlin : c ((1 - t) • p1 + t • p2) = (1 - t) * c p1 + t * c p2 := by
      unfold c edgeCoord
      have hsub : (1 - t) • p1 + t • p2 - A0 = (1 - t) • (p1 - A0) + t • (p2 - A0) := by
        simp only [smul_sub, sub_smul, one_smul]; abel
      rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      ring
    rw [hlin]
    constructor
    · have : min (c p1) (c p2) ≤ c p1 := min_le_left _ _
      have : min (c p1) (c p2) ≤ c p2 := min_le_right _ _
      dsimp [lo]; nlinarith
    · have : c p1 ≤ max (c p1) (c p2) := le_max_left _ _
      have : c p2 ≤ max (c p1) (c p2) := le_max_right _ _
      dsimp [hi]; nlinarith
  have hmem_of_Icc : ∀ e ∈ part, ∀ t : ℝ, lo e ≤ t → t ≤ hi e →
      (1 - t) • A0 + t • B0 ∈ (D.tile e.1).edge e.2 := by
    intro e he t hlo hhi
    set p1 := (D.tile e.1).pts e.2
    set p2 := (D.tile e.1).pts (e.2 + 1)
    have hp1_seg : p1 ∈ segment ℝ A0 B0 := hsub_seg e he (left_mem_segment ℝ _ _)
    have hp2_seg : p2 ∈ segment ℝ A0 B0 := hsub_seg e he (right_mem_segment ℝ _ _)
    have hp1_eq := (ao hAB hp1_seg).2.2
    have hp2_eq := (ao hAB hp2_seg).2.2
    have hne12 : p1 ≠ p2 := fun h => hfin3_succ_ne e.2 ((D.tile e.1).indep.injective h)
    have hcne : c p1 ≠ c p2 := fun h => hne12 (aak hAB hp1_seg hp2_seg h)
    change (1 - t) • A0 + t • B0 ∈ segment ℝ p1 p2
    rw [segment_eq_image]
    rcases lt_or_gt_of_ne hcne with hlt | hgt
    · have hlo' : lo e = c p1 := min_eq_left hlt.le
      have hhi' : hi e = c p2 := max_eq_right hlt.le
      rw [hlo'] at hlo; rw [hhi'] at hhi
      set α : ℝ := (t - c p1) / (c p2 - c p1)
      have hden : 0 < c p2 - c p1 := sub_pos.mpr hlt
      refine ⟨α, ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).mpr (by linarith)⟩, ?_⟩
      rw [hp1_eq, hp2_eq]
      have hα : α * (c p2 - c p1) = t - c p1 := div_mul_cancel₀ _ hden.ne'
      have h1 : (1 - α) * (1 - c p1) + α * (1 - c p2) = 1 - t := by linear_combination -hα
      have h2 : (1 - α) * c p1 + α * c p2 = t := by linear_combination hα
      calc (1 - α) • ((1 - c p1) • A0 + c p1 • B0) + α • ((1 - c p2) • A0 + c p2 • B0)
          = ((1 - α) * (1 - c p1) + α * (1 - c p2)) • A0 + ((1 - α) * c p1 + α * c p2) • B0 := by
            simp only [smul_add, smul_smul, add_smul]; abel
        _ = (1 - t) • A0 + t • B0 := by rw [h1, h2]
    · have hlo' : lo e = c p2 := min_eq_right hgt.le
      have hhi' : hi e = c p1 := max_eq_left hgt.le
      rw [hlo'] at hlo; rw [hhi'] at hhi
      set α : ℝ := (c p1 - t) / (c p1 - c p2)
      have hden : 0 < c p1 - c p2 := sub_pos.mpr hgt
      refine ⟨α, ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).mpr (by linarith)⟩, ?_⟩
      rw [hp1_eq, hp2_eq]
      have hα : α * (c p1 - c p2) = c p1 - t := div_mul_cancel₀ _ hden.ne'
      have h1 : (1 - α) * (1 - c p1) + α * (1 - c p2) = 1 - t := by linear_combination hα
      have h2 : (1 - α) * c p1 + α * c p2 = t := by linear_combination -hα
      calc (1 - α) • ((1 - c p1) • A0 + c p1 • B0) + α • ((1 - c p2) • A0 + c p2 • B0)
          = ((1 - α) * (1 - c p1) + α * (1 - c p2)) • A0 + ((1 - α) * c p1 + α * c p2) • B0 := by
            simp only [smul_add, smul_smul, add_smul]; abel
        _ = (1 - t) • A0 + t • B0 := by rw [h1, h2]
  have hgV_strict : ∀ e ∈ part, 0 < c ((D.tile e.1).pts (gV e)) ∧ c ((D.tile e.1).pts (gV e)) < 1 := by
    intro e he
    have hseg := hsub_seg e he (hgV_mem e he)
    obtain ⟨h0, h1, heq⟩ := ao hAB hseg
    constructor
    · rcases eq_or_lt_of_le h0 with hc0 | hpos
      · exfalso
        rw [← hc0] at heq
        simp only [sub_zero, one_smul, zero_smul, add_zero] at heq
        exact hno_corner e.1 (gV e) i (hgV_ang e he) heq
      · exact hpos
    · rcases eq_or_lt_of_le h1 with hc1 | hlt
      · exfalso
        rw [hc1] at heq
        simp only [sub_self, zero_smul, one_smul, zero_add] at heq
        exact hno_corner e.1 (gV e) (i + 1) (hgV_ang e he) heq
      · exact hlt
  have hgV_lohi : ∀ e ∈ part, c ((D.tile e.1).pts (gV e)) = lo e ∨ c ((D.tile e.1).pts (gV e)) = hi e := by
    intro e _
    dsimp [gV, lo, hi]
    rcases le_total (c ((D.tile e.1).pts e.2)) (c ((D.tile e.1).pts (e.2 + 1))) with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]; split_ifs <;> [left; right] <;> rfl
    · rw [min_eq_right hle, max_eq_left hle]; split_ifs <;> [right; left] <;> rfl
  have hlo_lt_hi : ∀ e ∈ part, lo e < hi e := by
    intro e he
    have hp1 := hsub_seg e he (left_mem_segment ℝ _ _)
    have hp2 := hsub_seg e he (right_mem_segment ℝ _ _)
    have hne : (D.tile e.1).pts e.2 ≠ (D.tile e.1).pts (e.2 + 1) :=
      fun h => hfin3_succ_ne e.2 ((D.tile e.1).indep.injective h)
    have hcne : c ((D.tile e.1).pts e.2) ≠ c ((D.tile e.1).pts (e.2 + 1)) :=
      fun h => hne (aak hAB hp1 hp2 h)
    dsimp [lo, hi]
    rcases lt_or_gt_of_ne hcne with h | h
    · rwa [min_eq_left h.le, max_eq_right h.le]
    · rwa [min_eq_right h.le, max_eq_left h.le]
  have hlo_ge0 : ∀ e ∈ part, 0 ≤ lo e := fun e he =>
    le_min (ao hAB (hsub_seg e he (left_mem_segment ℝ _ _))).1
           (ao hAB (hsub_seg e he (right_mem_segment ℝ _ _))).1
  have hhi_le1 : ∀ e ∈ part, hi e ≤ 1 := fun e he =>
    max_le (ao hAB (hsub_seg e he (left_mem_segment ℝ _ _))).2.1
           (ao hAB (hsub_seg e he (right_mem_segment ℝ _ _))).2.1
  have hcA0 : c A0 = 0 := by unfold c edgeCoord; simp
  have hcB0 : c B0 = 1 := by
    unfold c edgeCoord
    have hv : B0 - A0 ≠ 0 := sub_ne_zero.mpr hAB.symm
    rw [real_inner_self_eq_norm_sq, div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv))]
  -- Rset: edges in part whose 2π/3 vertex is at hi e.
  set Rset := part.filter (fun e => c ((D.tile e.1).pts (gV e)) = hi e)
  have hR_ne : Rset.Nonempty := by
    have hA_mem : A0 ∈ ⋃ e ∈ part, (D.tile e.1).edge e.2 := hcov.symm ▸ left_mem_segment ℝ A0 B0
    rw [Set.mem_iUnion₂] at hA_mem
    obtain ⟨eA, heA, hAeA⟩ := hA_mem
    have hloA : lo eA ≤ 0 := by have := (hcoord_edge eA heA A0 hAeA).1; rwa [hcA0] at this
    refine ⟨eA, Finset.mem_filter.mpr ⟨heA, ?_⟩⟩
    rcases hgV_lohi eA heA with h | h
    · exfalso; linarith [(hgV_strict eA heA).1]
    · exact h
  obtain ⟨eS, heSR, heS_max⟩ := Rset.exists_max_image hi hR_ne
  have heS_part : eS ∈ part := (Finset.mem_filter.mp heSR).1
  have heS_hi : c ((D.tile eS.1).pts (gV eS)) = hi eS := (Finset.mem_filter.mp heSR).2
  set s : ℝ := hi eS
  have hs0 : 0 < s := by rw [← heS_hi]; exact (hgV_strict eS heS_part).1
  have hs1 : s < 1 := by rw [← heS_hi]; exact (hgV_strict eS heS_part).2
  -- Fset: edges in part with s < hi e.
  set Fset := part.filter (fun e => s < hi e)
  have hF_ne : Fset.Nonempty := by
    have hB_mem : B0 ∈ ⋃ e ∈ part, (D.tile e.1).edge e.2 := hcov.symm ▸ right_mem_segment ℝ A0 B0
    rw [Set.mem_iUnion₂] at hB_mem
    obtain ⟨eB, heB, hBeB⟩ := hB_mem
    have hhiB : 1 ≤ hi eB := by have := (hcoord_edge eB heB B0 hBeB).2; rwa [hcB0] at this
    exact ⟨eB, Finset.mem_filter.mpr ⟨heB, by linarith⟩⟩
  obtain ⟨e', he'F, he'_min⟩ := Fset.exists_min_image lo hF_ne
  have he'_part : e' ∈ part := (Finset.mem_filter.mp he'F).1
  have he'_gt : s < hi e' := (Finset.mem_filter.mp he'F).2
  have hlo'_le : lo e' ≤ s := by
    by_contra hgt; push Not at hgt
    set tm := (s + lo e') / 2 with htm_def
    have htm0 : 0 ≤ tm := by rw [htm_def]; linarith [hlo_ge0 e' he'_part]
    have htm1 : tm ≤ 1 := by rw [htm_def]; linarith [hlo_lt_hi e' he'_part, hhi_le1 e' he'_part]
    have hxm : (1 - tm) • A0 + tm • B0 ∈ ⋃ e ∈ part, (D.tile e.1).edge e.2 := by
      rw [hcov, segment_eq_image]; exact ⟨tm, ⟨htm0, htm1⟩, rfl⟩
    rw [Set.mem_iUnion₂] at hxm
    obtain ⟨e'', he'', hxe''⟩ := hxm
    have hc_tm : c ((1 - tm) • A0 + tm • B0) = tm := by
      have hseg : (1 - tm) • A0 + tm • B0 ∈ segment ℝ A0 B0 := by
        rw [segment_eq_image]; exact ⟨tm, ⟨htm0, htm1⟩, rfl⟩
      have heq := (ao hAB hseg).2.2
      have h1 : (tm - c ((1 - tm) • A0 + tm • B0)) • (B0 - A0) = 0 := by
        have : ((1 - tm) • A0 + tm • B0) - ((1 - c ((1 - tm) • A0 + tm • B0)) • A0 +
            c ((1 - tm) • A0 + tm • B0) • B0) = (tm - c ((1 - tm) • A0 + tm • B0)) • (B0 - A0) := by
          simp only [sub_smul, one_smul, smul_sub]; abel
        rw [← this, ← heq, sub_self]
      rcases smul_eq_zero.mp h1 with h0' | h0'
      · linarith
      · exact absurd (sub_eq_zero.mp h0').symm hAB
    obtain ⟨hlo'', hhi''⟩ := hcoord_edge e'' he'' _ hxe''
    rw [hc_tm] at hlo'' hhi''
    have he''F : e'' ∈ Fset := Finset.mem_filter.mpr ⟨he'', by rw [htm_def] at hhi''; linarith⟩
    have hmin := he'_min e'' he''F
    rw [htm_def] at hlo''; linarith
  have hlo'_ge : s ≤ lo e' := by
    by_contra hlt; push Not at hlt
    have hne : eS ≠ e' := fun h => by subst h; exact lt_irrefl _ he'_gt
    set m0 := max (lo eS) (lo e')
    have hm0_lt : m0 < s := max_lt (hlo_lt_hi eS heS_part) hlt
    set t1 := (m0 + s) / 2 with ht1_def
    set p1 := (1 - t1) • A0 + t1 • B0
    set p2 := (1 - s) • A0 + s • B0
    have ht1_lo : m0 < t1 := by rw [ht1_def]; linarith
    have ht1_hi : t1 < s := by rw [ht1_def]; linarith
    have hp1_S : p1 ∈ (D.tile eS.1).edge eS.2 :=
      hmem_of_Icc eS heS_part t1 (le_trans (le_max_left _ _) ht1_lo.le) ht1_hi.le
    have hp1_e' : p1 ∈ (D.tile e'.1).edge e'.2 :=
      hmem_of_Icc e' he'_part t1 (le_trans (le_max_right _ _) ht1_lo.le) (lt_trans ht1_hi he'_gt).le
    have hp2_S : p2 ∈ (D.tile eS.1).edge eS.2 :=
      hmem_of_Icc eS heS_part s (hlo_lt_hi eS heS_part).le le_rfl
    have hp2_e' : p2 ∈ (D.tile e'.1).edge e'.2 :=
      hmem_of_Icc e' he'_part s hlt.le he'_gt.le
    have hp12 : p1 = p2 := hdisj eS heS_part e' he'_part hne ⟨hp1_S, hp1_e'⟩ ⟨hp2_S, hp2_e'⟩
    have hzero : (s - t1) • (B0 - A0) = 0 := by
      have : p2 - p1 = (s - t1) • (B0 - A0) := by
        dsimp [p1, p2]; simp only [sub_smul, one_smul, smul_sub]; abel
      rw [← this, hp12, sub_self]
    rcases smul_eq_zero.mp hzero with h0' | h0'
    · linarith
    · exact absurd (sub_eq_zero.mp h0').symm hAB
  have hlo'_eq : lo e' = s := le_antisymm hlo'_le hlo'_ge
  have he'_lo : c ((D.tile e'.1).pts (gV e')) = s := by
    rcases hgV_lohi e' he'_part with h | h
    · rw [h, hlo'_eq]
    · exfalso
      have he'R : e' ∈ Rset := Finset.mem_filter.mpr ⟨he'_part, h⟩
      linarith [heS_max e' he'R]
  set P : ah := (1 - s) • A0 + s • B0
  have hP_eS : (D.tile eS.1).pts (gV eS) = P := by
    have h := (ao hAB (hsub_seg eS heS_part (hgV_mem eS heS_part))).2.2
    change _ = (1 - c ((D.tile eS.1).pts (gV eS))) • A0 + c ((D.tile eS.1).pts (gV eS)) • B0 at h
    rw [heS_hi] at h; exact h
  have hP_e' : (D.tile e'.1).pts (gV e') = P := by
    have h := (ao hAB (hsub_seg e' he'_part (hgV_mem e' he'_part))).2.2
    change _ = (1 - c ((D.tile e'.1).pts (gV e'))) • A0 + c ((D.tile e'.1).pts (gV e')) • B0 at h
    rw [he'_lo] at h; exact h
  -- The two tiles eS.1 and e'.1 must be distinct (otherwise all 3 vertices lie on line A0 B0).
  have htiles_ne : eS.1 ≠ e'.1 := by
    intro hsame
    have hne : eS ≠ e' := fun h => by subst h; exact lt_irrefl _ he'_gt
    have he2_ne : eS.2 ≠ e'.2 := fun h => hne (Prod.ext hsame h)
    have hall_on_line : ∀ k : Fin 3, ∃ t : ℝ, (D.tile eS.1).pts k = (1 - t) • A0 + t • B0 := by
      intro k
      have hmem : k = eS.2 ∨ k = eS.2 + 1 ∨ k = e'.2 ∨ k = e'.2 + 1 := by
        revert he2_ne; generalize eS.2 = x; generalize e'.2 = y
        fin_cases x <;> fin_cases y <;> fin_cases k <;> decide
      rcases hmem with rfl | rfl | rfl | rfl
      · exact ⟨c _, (ao hAB (hsub_seg eS heS_part (left_mem_segment ℝ _ _))).2.2⟩
      · exact ⟨c _, (ao hAB (hsub_seg eS heS_part (right_mem_segment ℝ _ _))).2.2⟩
      · rw [hsame]; exact ⟨c _, (ao hAB (hsub_seg e' he'_part (left_mem_segment ℝ _ _))).2.2⟩
      · rw [hsame]; exact ⟨c _, (ao hAB (hsub_seg e' he'_part (right_mem_segment ℝ _ _))).2.2⟩
    obtain ⟨t0, ht0⟩ := hall_on_line 0
    obtain ⟨t1, ht1⟩ := hall_on_line 1
    obtain ⟨t2, ht2⟩ := hall_on_line 2
    have hdet0 : (D.tile eS.1).det = 0 := by
      unfold Tri.det
      have h1 : (D.tile eS.1).pts 1 - (D.tile eS.1).pts 0 = (t1 - t0) • (B0 - A0) := by
        rw [ht1, ht0]; simp only [sub_smul, one_smul, smul_sub]; abel
      have h2 : (D.tile eS.1).pts 2 - (D.tile eS.1).pts 0 = (t2 - t0) • (B0 - A0) := by
        rw [ht2, ht0]; simp only [sub_smul, one_smul, smul_sub]; abel
      rw [h1, h2]
      simp only [PiLp.smul_apply, smul_eq_mul]; ring
    exact (D.tile eS.1).det_ne_zero hdet0
  -- Sum of local angles at P gives 2π/3 + 2π/3 ≤ π!
  have hsumP := D.toDissection.sum_localAngle_eq P
  rw [yo D.target i hs0 hs1] at hsumP
  have hsub2 : ({eS.1, e'.1} : Finset (Fin p)) ⊆ Finset.univ := Finset.subset_univ _
  have hle2 := Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun j _ _ => (D.tile j).localAngle_nonneg P)
  rw [Finset.sum_pair htiles_ne, hsumP] at hle2
  have haS : (D.tile eS.1).localAngle P = 2 * Real.pi / 3 := by
    rw [← hP_eS, (D.tile eS.1).localAngle_vertex]; exact hgV_ang eS heS_part
  have ha' : (D.tile e'.1).localAngle P = 2 * Real.pi / 3 := by
    rw [← hP_e', (D.tile e'.1).localAngle_vertex]; exact hgV_ang e' he'_part
  rw [haS, ha'] at hle2
  linarith [Real.pi_pos]

/-- Kill the unique n = 6 non-similar scalene case: tile (1, 1, 4) pi / 6 on target (1, 2, 3) pi / 6. -/
lemma afh {p : ℕ} (D : CongruentDissection p)
    (σ τ : Equiv.Perm (Fin 3))
    (hM0 : D.model.angleAt (σ 0) = Real.pi / 6)
    (hM1 : D.model.angleAt (σ 1) = Real.pi / 6)
    (hM2 : D.model.angleAt (σ 2) = 2 * Real.pi / 3)
    (hT0 : D.target.angleAt (τ 0) = Real.pi / 6)
    (hT1 : D.target.angleAt (τ 1) = Real.pi / 3)
    (hT2 : D.target.angleAt (τ 2) = Real.pi / 2) : False := by
  have hlaw : ∀ (T : Tri) (u v : Fin 3),
      Real.sin (T.angleAt u) * T.oppLen v = Real.sin (T.angleAt v) * T.oppLen u := by
    intro T u v
    have h0 := Erdos634.TriLawSin.bv T 0
    have h1 := Erdos634.TriLawSin.bv T 1
    have h2 := Erdos634.TriLawSin.bv T 2
    fin_cases u <;> fin_cases v
    · rfl
    · exact h0.symm
    · exact h2
    · exact h0
    · rfl
    · exact h1.symm
    · exact h2.symm
    · exact h1
    · rfl
  have hs6 : Real.sin (Real.pi / 6) = 1 / 2 := Real.sin_pi_div_six
  have hs3 : Real.sin (Real.pi / 3) = Real.sqrt 3 / 2 := Real.sin_pi_div_three
  have hs2 : Real.sin (Real.pi / 2) = 1 := Real.sin_pi_div_two
  have hs23 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, hs3]
  set R0 : ℝ := D.model.oppLen (σ 0)
  have hR0_pos : 0 < R0 := Erdos634.Geometry.Row3.RP.gv D.model (σ 0)
  have hM_opp1 : D.model.oppLen (σ 1) = R0 := by
    have hl := hlaw D.model (σ 0) (σ 1)
    rw [hM0, hM1, hs6] at hl; linarith
  have hM_opp2 : D.model.oppLen (σ 2) = R0 * Real.sqrt 3 := by
    have hl := hlaw D.model (σ 0) (σ 2)
    rw [hM0, hM2, hs6, hs23] at hl; linarith
  set X : ℝ := D.target.oppLen (τ 0)
  have hX_pos : 0 < X := Erdos634.Geometry.Row3.RP.gv D.target (τ 0)
  have hT_opp1 : D.target.oppLen (τ 1) = X * Real.sqrt 3 := by
    have hl := hlaw D.target (τ 0) (τ 1)
    rw [hT0, hT1, hs6, hs3] at hl; linarith
  have hT_opp2 : D.target.oppLen (τ 2) = 2 * X := by
    have hl := hlaw D.target (τ 0) (τ 2)
    rw [hT0, hT2, hs6, hs2] at hl; linarith
  -- Area ratio: |T.det| = X * (X √3) * 1, |M.det| = R0 * R0 * (√3 / 2) -> 2 * (X / R0)^2 = p.
  have hdet_eq : ∀ (T : Tri) (k : Fin 3),
      |T.det| = T.oppLen (k + 1) * T.oppLen (k + 2) * Real.sin (T.angleAt k) := by
    intro T k
    have h0 := Erdos634.Geometry.Row3.RP.wm T
    have h1 := hlaw T 0 k
    have h2 := hlaw T 0 (k + 1)
    have h3 := hlaw T 0 (k + 2)
    fin_cases k
    · exact h0
    · have hl := hlaw T 0 1
      have hpos : 0 < T.oppLen 0 := Erdos634.Geometry.Row3.RP.gv T 0
      rw [h0]
      change T.oppLen 1 * T.oppLen 2 * Real.sin (T.angleAt 0) = T.oppLen 2 * T.oppLen 0 * Real.sin (T.angleAt 1)
      linear_combination T.oppLen 2 * hl
    · have hl := hlaw T 0 2
      rw [h0]
      change T.oppLen 1 * T.oppLen 2 * Real.sin (T.angleAt 0) = T.oppLen 0 * T.oppLen 1 * Real.sin (T.angleAt 2)
      linear_combination T.oppLen 1 * hl
  have hfin3_o : ∀ (ρ : Equiv.Perm (Fin 3)) (k : Fin 3),
      (ρ (k + 1) = ρ k + 1 ∧ ρ (k + 2) = ρ k + 2) ∨
      (ρ (k + 1) = ρ k + 2 ∧ ρ (k + 2) = ρ k + 1) := by
    intro ρ k
    have d1 : ρ (k + 1) ≠ ρ k := ρ.injective.ne (by fin_cases k <;> decide)
    have d2 : ρ (k + 2) ≠ ρ k := ρ.injective.ne (by fin_cases k <;> decide)
    have d3 : ρ (k + 1) ≠ ρ (k + 2) := ρ.injective.ne (by fin_cases k <;> decide)
    generalize ρ k = x at d1 d2; generalize ρ (k + 1) = y at d1 d3; generalize ρ (k + 2) = z at d2 d3
    fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all
  have hMdet : |D.model.det| = R0 ^ 2 * (Real.sqrt 3 / 2) := by
    have hd := hdet_eq D.model (σ 2)
    rw [hM2, hs23] at hd
    have h12 : D.model.oppLen (σ 2 + 1) * D.model.oppLen (σ 2 + 2) = R0 ^ 2 := by
      rcases hfin3_o σ 2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [show (2 : Fin 3) + 1 = 0 from rfl] at e1; rw [show (2 : Fin 3) + 2 = 1 from rfl] at e2
        rw [← e1, ← e2, hM_opp1]; ring
      · rw [show (2 : Fin 3) + 1 = 0 from rfl] at e1; rw [show (2 : Fin 3) + 2 = 1 from rfl] at e2
        rw [← e1, ← e2, hM_opp1]; ring
    rw [h12] at hd; exact hd
  have hTdet : |D.target.det| = X ^ 2 * Real.sqrt 3 := by
    have hd := hdet_eq D.target (τ 2)
    rw [hT2, hs2, mul_one] at hd
    have h12 : D.target.oppLen (τ 2 + 1) * D.target.oppLen (τ 2 + 2) = X ^ 2 * Real.sqrt 3 := by
      rcases hfin3_o τ 2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [show (2 : Fin 3) + 1 = 0 from rfl] at e1; rw [show (2 : Fin 3) + 2 = 1 from rfl] at e2
        rw [← e1, ← e2, hT_opp1]; ring
      · rw [show (2 : Fin 3) + 1 = 0 from rfl] at e1; rw [show (2 : Fin 3) + 2 = 1 from rfl] at e2
        rw [← e1, ← e2, hT_opp1]; ring
    rw [h12] at hd; exact hd
  set Y : ℝ := X / R0
  have hY_sq : 2 * Y ^ 2 = (p : ℝ) := by
    have harea := Erdos634.Geometry.Row3.RP.dr D
    rw [hTdet, hMdet] at harea
    have hX_eq : X = Y * R0 := by dsimp [Y]; field_simp [hR0_pos.ne']
    rw [hX_eq] at harea
    have h1 : (R0 ^ 2 * Real.sqrt 3) * (2 * Y ^ 2 - (p : ℝ)) = 0 := by linarith
    have hpos : 0 < R0 ^ 2 * Real.sqrt 3 := by positivity
    linarith [(mul_eq_zero.mp h1).resolve_left hpos.ne']
  -- Every tile edge has length R0 or R0 * sqrt 3; if length = R0, one endpoint has angle 2π/3.
  have hedge_len_or : ∀ (j : Fin p) (u : Fin 3),
      dist ((D.tile j).pts u) ((D.tile j).pts (u + 1)) = R0 ∨
      dist ((D.tile j).pts u) ((D.tile j).pts (u + 1)) = R0 * Real.sqrt 3 := by
    intro j u
    obtain ⟨ρ, hdist⟩ := (D.tiles_congruent j).dist_eq
    have hne : ρ u ≠ ρ (u + 1) := ρ.injective.ne (by fin_cases u <;> decide)
    have hpair : ∃ r : Fin 3, dist (D.model.pts (ρ u)) (D.model.pts (ρ (u + 1))) = D.model.oppLen r := by
      generalize ρ u = x at hne; generalize ρ (u + 1) = y at hne
      fin_cases x <;> fin_cases y <;> simp_all
      · exact ⟨2, rfl⟩
      · exact ⟨1, dist_comm _ _⟩
      · exact ⟨2, dist_comm _ _⟩
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨0, dist_comm _ _⟩
    obtain ⟨r, hr⟩ := hpair
    rw [hdist u (u + 1), hr]
    obtain ⟨w, hw⟩ := σ.surjective r; rw [← hw]
    fin_cases w
    · exact Or.inl rfl
    · exact Or.inl hM_opp1
    · exact Or.inr hM_opp2
  have hend_of_len : ∀ (j : Fin p) (u : Fin 3),
      dist ((D.tile j).pts u) ((D.tile j).pts (u + 1)) = R0 →
      (D.tile j).angleAt u = 2 * Real.pi / 3 ∨ (D.tile j).angleAt (u + 1) = 2 * Real.pi / 3 := by
    intro j u hlen
    obtain ⟨f, ρ, hf⟩ := D.tiles_congruent j
    have hang_eq : ∀ v : Fin 3, (D.tile j).angleAt v = D.model.angleAt (ρ v) := by
      intro v
      unfold Tri.angleAt ak
      have hmap : EuclideanGeometry.angle (f ((D.tile j).pts (v + 1))) (f ((D.tile j).pts v)) (f ((D.tile j).pts (v + 2))) =
          EuclideanGeometry.angle ((D.tile j).pts (v + 1)) ((D.tile j).pts v) ((D.tile j).pts (v + 2)) := by
        rw [show (f : ah → ah) = f.toRealAffineIsometryEquiv from
          (IsometryEquiv.coeFn_toRealAffineIsometryEquiv f).symm]
        exact f.toRealAffineIsometryEquiv.toAffineIsometry.angle_map _ _ _
      rw [← hmap, hf, hf, hf]
      rcases hfin3_o ρ v with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1, e2]
      · rw [e1, e2, EuclideanGeometry.angle_comm]
    have hdist_u : dist (D.model.pts (ρ u)) (D.model.pts (ρ (u + 1))) = R0 := by
      rw [← hf, ← hf, f.dist_eq]; exact hlen
    have hne_2 : ρ (u + 2) ≠ σ 2 := by
      intro h2
      have hopp : dist (D.model.pts (ρ u)) (D.model.pts (ρ (u + 1))) = D.model.oppLen (σ 2) := by
        rcases hfin3_o ρ (u + 2) with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · rw [show u + 2 + 1 = u by fin_cases u <;> rfl, h2] at e1
          rw [show u + 2 + 2 = u + 1 by fin_cases u <;> rfl, h2] at e2
          rw [e1, e2]; rfl
        · rw [show u + 2 + 1 = u by fin_cases u <;> rfl, h2] at e1
          rw [show u + 2 + 2 = u + 1 by fin_cases u <;> rfl, h2] at e2
          rw [e1, e2, dist_comm]; rfl
      rw [hdist_u, hM_opp2] at hopp
      have h1 : Real.sqrt 3 = 1 := mul_left_cancel₀ hR0_pos.ne' (by linarith)
      have h2' := congrArg (fun x : ℝ => x ^ 2) h1
      rw [Real.sq_sqrt (by norm_num)] at h2'; norm_num at h2'
    obtain ⟨w, hw⟩ := ρ.surjective (σ 2)
    have hw_or : w = u ∨ w = u + 1 := by
      have : w ≠ u + 2 := fun h => hne_2 (by rw [← h, hw])
      fin_cases u <;> fin_cases w <;> simp_all
    rcases hw_or with rfl | rfl
    · left; rw [hang_eq, hw, hM2]
    · right; rw [hang_eq, hw, hM2]
  have hT_lt : ∀ k : Fin 3, D.target.angleAt k < 2 * Real.pi / 3 := by
    intro k; obtain ⟨w, hw⟩ := τ.surjective k; rw [← hw]
    fin_cases w
    · change D.target.angleAt (τ 0) < _; rw [hT0]; linarith [Real.pi_pos]
    · change D.target.angleAt (τ 1) < _; rw [hT1]; linarith [Real.pi_pos]
    · change D.target.angleAt (τ 2) < _; rw [hT2]; linarith [Real.pi_pos]
  -- Helper: from side_walk i, decompose dist = P * R0 + Q * (R0 * √3), where Q = 0 implies all edges have len = R0.
  have hside_decomp : ∀ i : Fin 3,
      ∃ (part : Finset (Fin p × Fin 3)) (P Q : ℕ),
        (⋃ e ∈ part, (D.tile e.1).edge e.2) = segment ℝ (D.target.pts i) (D.target.pts (i + 1)) ∧
        (∀ e₁ ∈ part, ∀ e₂ ∈ part, e₁ ≠ e₂ →
          ((D.tile e₁.1).edge e₁.2 ∩ (D.tile e₂.1).edge e₂.2).Subsingleton) ∧
        (P : ℝ) * R0 + (Q : ℝ) * (R0 * Real.sqrt 3) = dist (D.target.pts i) (D.target.pts (i + 1)) ∧
        (Q = 0 → ∀ e ∈ part, dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) = R0) := by
    intro i
    obtain ⟨part, hcov, hdisj, hsum⟩ := D.toDissection.side_walk i
    set s1 := part.filter (fun e => dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) = R0)
    set s2 := part.filter (fun e => ¬ dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) = R0)
    refine ⟨part, s1.card, s2.card, hcov, hdisj, ?_, ?_⟩
    · have hsp := Finset.sum_filter_add_sum_filter_not part
        (fun e => dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) = R0)
        (fun e => dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)))
      have hA : ∑ e ∈ s1, dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) = (s1.card : ℝ) * R0 := by
        rw [Finset.sum_congr rfl (fun e he => (Finset.mem_filter.mp he).2), Finset.sum_const, nsmul_eq_mul]
      have hB : ∑ e ∈ s2, dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) =
          (s2.card : ℝ) * (R0 * Real.sqrt 3) := by
        rw [Finset.sum_congr rfl (fun e he => (hedge_len_or e.1 e.2).resolve_left (Finset.mem_filter.mp he).2),
          Finset.sum_const, nsmul_eq_mul]
      linarith
    · intro hQ0 e he
      by_contra hne
      have : e ∈ s2 := Finset.mem_filter.mpr ⟨he, hne⟩
      have := Finset.card_pos.mpr ⟨e, this⟩
      omega
  -- Apply to side (τ 0 + 1) (length X) and side (τ 1 + 1) (length X * √3).
  obtain ⟨part0, P0, Q0, hcov0, hdisj0, hlen0, hQ0_all⟩ := hside_decomp (τ 0 + 1)
  have hX_s0 : dist (D.target.pts (τ 0 + 1)) (D.target.pts (τ 0 + 1 + 1)) = X := by
    show dist (D.target.pts (τ 0 + 1)) (D.target.pts (τ 0 + 1 + 1)) = D.target.oppLen (τ 0)
    unfold Tri.oppLen; rw [show τ 0 + 1 + 1 = τ 0 + 2 by rw [add_assoc]; rfl]
  rw [hX_s0] at hlen0
  have hY_0 : Y = (P0 : ℝ) + (Q0 : ℝ) * Real.sqrt 3 := by
    have h1 : R0 * (Y - ((P0 : ℝ) + (Q0 : ℝ) * Real.sqrt 3)) = 0 := by
      have hX_eq : X = Y * R0 := by dsimp [Y]; field_simp [hR0_pos.ne']
      rw [hX_eq] at hlen0
      linear_combination -hlen0
    linarith [(mul_eq_zero.mp h1).resolve_left hR0_pos.ne']
  have hPQ0 : P0 * Q0 = 0 := by
    by_contra hne
    rw [hY_0] at hY_sq
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have heq : (((p : ℤ) - 2 * (P0 : ℤ) ^ 2 - 6 * (Q0 : ℤ) ^ 2 : ℤ) : ℝ) =
        ((4 * (P0 : ℤ) * (Q0 : ℤ) : ℤ) : ℝ) * Real.sqrt 3 := by
      push_cast
      linear_combination -hY_sq + 2 * (Q0 : ℝ) ^ 2 * hsq3
    have h4ne : (4 * (P0 : ℤ) * (Q0 : ℤ)) ≠ 0 := by
      rw [mul_assoc]; exact mul_ne_zero (by norm_num) (by exact_mod_cast hne)
    exact uh _ _ h4ne heq
  rcases mul_eq_zero.mp hPQ0 with hP0 | hQ0
  · -- P0 = 0, so Y = Q0 * √3, hence X * √3 = R0 * (3 * Q0) -> side (τ 1 + 1) has Q1 = 0!
    obtain ⟨amq, P1, Q1, hcov1, hdisj1, hlen1, hQ1_all⟩ := hside_decomp (τ 1 + 1)
    have hX_s1 : dist (D.target.pts (τ 1 + 1)) (D.target.pts (τ 1 + 1 + 1)) = X * Real.sqrt 3 := by
      rw [← hT_opp1]; unfold Tri.oppLen; rw [show τ 1 + 1 + 1 = τ 1 + 2 by rw [add_assoc]; rfl]
    rw [hX_s1] at hlen1
    have hY_1 : Y * Real.sqrt 3 = (P1 : ℝ) + (Q1 : ℝ) * Real.sqrt 3 := by
      have h1 : R0 * (Y * Real.sqrt 3 - ((P1 : ℝ) + (Q1 : ℝ) * Real.sqrt 3)) = 0 := by
        have hX_eq : X = Y * R0 := by dsimp [Y]; field_simp [hR0_pos.ne']
        rw [hX_eq] at hlen1
        linear_combination -hlen1
      linarith [(mul_eq_zero.mp h1).resolve_left hR0_pos.ne']
    rw [hP0, Nat.cast_zero, zero_add] at hY_0
    rw [hY_0] at hY_1
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hQ1_0 : Q1 = 0 := by
      by_contra hQ1_ne
      have heq : (((3 * (Q0 : ℤ) - (P1 : ℤ) : ℤ) : ℝ)) = ((Q1 : ℤ) : ℝ) * Real.sqrt 3 := by
        push_cast
        linear_combination hY_1 - (Q0 : ℝ) * hsq3
      exact uh _ _ (by exact_mod_cast hQ1_ne) heq
    exact yq D (τ 1 + 1) hT_lt amq hcov1 hdisj1
      (fun e he => hend_of_len e.1 e.2 (hQ1_all hQ1_0 e he))
  · exact yq D (τ 0 + 1) hT_lt part0 hcov0 hdisj0
      (fun e he => hend_of_len e.1 e.2 (hQ0_all hQ0 e he))

private lemma ay {q m : ℕ} (hq : q.Prime) (hm : ¬ q ∣ m)
    {u v : ℤ} (hv : v ≠ 0) : u ^ 2 ≠ (q * m : ℤ) * v ^ 2 := by
  intro hsq
  set g := Nat.gcd u.natAbs v.natAbs
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr hv)
  set a := u.natAbs / g
  set b := v.natAbs / g
  have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hg_pos
  have ha_eq : u.natAbs = g * a := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have hb_eq : v.natAbs = g * b := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  have hnat : a ^ 2 = q * m * b ^ 2 := by
    have h1 : u.natAbs ^ 2 = q * m * v.natAbs ^ 2 := by
      have : ((u.natAbs ^ 2 : ℕ) : ℤ) = ((q * m * v.natAbs ^ 2 : ℕ) : ℤ) := by
        simp only [Nat.cast_mul, Nat.cast_pow, Int.natCast_natAbs, sq_abs]; exact hsq
      exact_mod_cast this
    rw [ha_eq, hb_eq] at h1
    have h2 : g ^ 2 * a ^ 2 = g ^ 2 * (q * m * b ^ 2) := by ring_nf at h1 ⊢; linarith
    exact mul_left_cancel₀ (pow_ne_zero 2 hg_pos.ne') h2
  have hqa : q ∣ a := hq.dvd_of_dvd_pow (n := 2) ⟨m * b ^ 2, by rw [hnat, mul_assoc]⟩
  obtain ⟨k, hk⟩ := hqa
  rw [hk] at hnat
  have hqmb2 : q ∣ m * b ^ 2 := ⟨k ^ 2, by
    have h1 : q * (m * b ^ 2) = q * (q * k ^ 2) := by linarith
    exact mul_left_cancel₀ hq.ne_zero h1⟩
  have hqb2 : q ∣ b ^ 2 := (hq.dvd_mul.mp hqmb2).resolve_left hm
  have hqb : q ∣ b := hq.dvd_of_dvd_pow (n := 2) hqb2
  have hqg := Nat.dvd_gcd ⟨k, hk⟩ hqb
  rw [hcop.gcd_eq_one] at hqg
  exact absurd (Nat.le_of_dvd Nat.zero_lt_one hqg) (by have := hq.two_le; omega)

private lemma adz {u v : ℤ} (h : (u : ℝ) = (v : ℝ) * Real.sqrt 2) : u = 0 ∧ v = 0 := by
  have hv0 : v = 0 := by
    by_contra hv
    have hsq : u ^ 2 = (2 * 1 : ℤ) * v ^ 2 := by
      have h1 : ((u ^ 2 : ℤ) : ℝ) = (((2 * 1 : ℤ) * v ^ 2 : ℤ) : ℝ) := by
        push_cast; have := congrArg (fun x : ℝ => x ^ 2) h
        rw [mul_pow, Real.sq_sqrt (by norm_num)] at this; linarith
      exact_mod_cast h1
    exact ay Nat.prime_two (by decide) hv hsq
  have hu0 : u = 0 := by rw [hv0, Int.cast_zero, zero_mul] at h; exact_mod_cast h
  exact ⟨hu0, hv0⟩

private lemma aie {u v : ℤ} (h : (u : ℝ) = (v : ℝ) * Real.sqrt 3) : u = 0 ∧ v = 0 := by
  have hv0 : v = 0 := by
    by_contra hv
    have hsq : u ^ 2 = (3 * 1 : ℤ) * v ^ 2 := by
      have h1 : ((u ^ 2 : ℤ) : ℝ) = (((3 * 1 : ℤ) * v ^ 2 : ℤ) : ℝ) := by
        push_cast; have := congrArg (fun x : ℝ => x ^ 2) h
        rw [mul_pow, Real.sq_sqrt (by norm_num)] at this; linarith
      exact_mod_cast h1
    exact ay Nat.prime_three (by decide) hv hsq
  have hu0 : u = 0 := by rw [hv0, Int.cast_zero, zero_mul] at h; exact_mod_cast h
  exact ⟨hu0, hv0⟩

private lemma jy {u v : ℤ} (h : (u : ℝ) = (v : ℝ) * Real.sqrt 5) : u = 0 ∧ v = 0 := by
  have hv0 : v = 0 := by
    by_contra hv
    have hsq : u ^ 2 = (5 * 1 : ℤ) * v ^ 2 := by
      have h1 : ((u ^ 2 : ℤ) : ℝ) = (((5 * 1 : ℤ) * v ^ 2 : ℤ) : ℝ) := by
        push_cast; have := congrArg (fun x : ℝ => x ^ 2) h
        rw [mul_pow, Real.sq_sqrt (by norm_num)] at this; linarith
      exact_mod_cast h1
    exact ay Nat.prime_five (by decide) hv hsq
  have hu0 : u = 0 := by rw [hv0, Int.cast_zero, zero_mul] at h; exact_mod_cast h
  exact ⟨hu0, hv0⟩

private lemma lz {r1 r2 r3 r4 : ℤ}
    (h : (r1 : ℝ) + (r2 : ℝ) * Real.sqrt 3 + ((r3 : ℝ) + (r4 : ℝ) * Real.sqrt 3) * Real.sqrt 2 = 0) :
    r1 = 0 ∧ r2 = 0 ∧ r3 = 0 ∧ r4 = 0 := by
  have hsq_r : ((r1 : ℝ) + (r2 : ℝ) * Real.sqrt 3) ^ 2 =
      2 * ((r3 : ℝ) + (r4 : ℝ) * Real.sqrt 3) ^ 2 := by
    have h1 : (r1 : ℝ) + (r2 : ℝ) * Real.sqrt 3 =
        -((r3 : ℝ) + (r4 : ℝ) * Real.sqrt 3) * Real.sqrt 2 := by linarith
    have h2 := congrArg (fun x : ℝ => x ^ 2) h1
    rw [mul_pow, neg_sq, Real.sq_sqrt (by norm_num)] at h2; linarith
  have h3 : (((r1 ^ 2 + 3 * r2 ^ 2 - 2 * r3 ^ 2 - 6 * r4 ^ 2 : ℤ) : ℝ)) =
      (((4 * r3 * r4 - 2 * r1 * r2 : ℤ) : ℝ)) * Real.sqrt 3 := by
    push_cast; have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    linear_combination hsq_r - (r2 : ℝ) ^ 2 * hs3 + 2 * (r4 : ℝ) ^ 2 * hs3
  obtain ⟨heq1, heq2⟩ := aie h3
  have hprod : (r1 ^ 2 - 3 * r2 ^ 2 - 2 * (r3 ^ 2 - 3 * r4 ^ 2)) *
      (r1 ^ 2 - 3 * r2 ^ 2 + 2 * (r3 ^ 2 - 3 * r4 ^ 2)) = 0 := by
    linear_combination (r1 ^ 2 + 3 * r2 ^ 2 + 2 * r3 ^ 2 + 6 * r4 ^ 2) * heq1 +
      3 * (2 * r1 * r2 + 4 * r3 * r4) * heq2
  rcases mul_eq_zero.mp hprod with hA | hB
  · have hr13 : r1 ^ 2 = (2 * 1 : ℤ) * r3 ^ 2 := by linarith
    have hr24 : r2 ^ 2 = (2 * 1 : ℤ) * r4 ^ 2 := by linarith
    have hr3 : r3 = 0 := by by_contra hne; exact ay Nat.prime_two (by decide) hne hr13
    have hr4 : r4 = 0 := by by_contra hne; exact ay Nat.prime_two (by decide) hne hr24
    have hr1 : r1 = 0 := by rw [hr3] at hr13; nlinarith
    have hr2 : r2 = 0 := by rw [hr4] at hr24; nlinarith
    exact ⟨hr1, hr2, hr3, hr4⟩
  · have hr14 : r1 ^ 2 = (2 * 3 : ℤ) * r4 ^ 2 := by linarith
    have hr23 : (3 * r2) ^ 2 = (2 * 3 : ℤ) * r3 ^ 2 := by linarith
    have hr4 : r4 = 0 := by by_contra hne; exact ay Nat.prime_two (by decide) hne hr14
    have hr3 : r3 = 0 := by by_contra hne; exact ay Nat.prime_two (by decide) hne hr23
    have hr1 : r1 = 0 := by rw [hr4] at hr14; nlinarith
    have hr2 : r2 = 0 := by rw [hr3] at hr23; nlinarith
    exact ⟨hr1, hr2, hr3, hr4⟩

private lemma aae {x y u v : ℤ}
    (h : ((x : ℝ) + (y : ℝ) * Real.sqrt 2) ^ 2 =
         ((u : ℝ) + (v : ℝ) * Real.sqrt 2) ^ 2 * (2 + Real.sqrt 2)) : u = 0 ∧ v = 0 := by
  set A : ℤ := u ^ 2 + 2 * v ^ 2
  set B : ℤ := 2 * u * v
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : (((x ^ 2 + 2 * y ^ 2 - (2 * A + 2 * B) : ℤ) : ℝ)) =
      (((A + 2 * B - 2 * x * y : ℤ) : ℝ)) * Real.sqrt 2 := by
    dsimp [A, B]; push_cast
    linear_combination h - ((y : ℝ) ^ 2 - 2 * (v : ℝ) ^ 2 - 2 * (u : ℝ) * (v : ℝ) -
      (v : ℝ) ^ 2 * Real.sqrt 2) * hs2
  obtain ⟨e1, e2⟩ := adz h1
  have hnorm : (x ^ 2 - 2 * y ^ 2) ^ 2 = (2 * 1 : ℤ) * (u ^ 2 - 2 * v ^ 2) ^ 2 := by
    have hAB : A ^ 2 - 2 * B ^ 2 = (u ^ 2 - 2 * v ^ 2) ^ 2 := by dsimp [A, B]; ring
    linear_combination (x ^ 2 + 2 * y ^ 2 + 2 * A + 2 * B) * e1 +
      2 * (A + 2 * B + 2 * x * y) * e2 + 2 * hAB
  have huv : u ^ 2 - 2 * v ^ 2 = 0 := by
    by_contra hne; exact ay Nat.prime_two (by decide) hne hnorm
  have hv0 : v = 0 := by
    by_contra hne; exact ay Nat.prime_two (by decide) hne (by linarith : u ^ 2 = (2 * 1 : ℤ) * v ^ 2)
  have hu0 : u = 0 := by rw [hv0] at huv; nlinarith
  exact ⟨hu0, hv0⟩

private lemma nh {x y u v : ℤ}
    (h : 2 * ((x : ℝ) + (y : ℝ) * Real.sqrt 5) ^ 2 =
         ((u : ℝ) + (v : ℝ) * Real.sqrt 5) ^ 2 * (5 + Real.sqrt 5)) : u = 0 ∧ v = 0 := by
  set A : ℤ := u ^ 2 + 5 * v ^ 2
  set B : ℤ := 2 * u * v
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h1 : (((2 * (x ^ 2 + 5 * y ^ 2) - (5 * A + 5 * B) : ℤ) : ℝ)) =
      (((A + 5 * B - 4 * x * y : ℤ) : ℝ)) * Real.sqrt 5 := by
    dsimp [A, B]; push_cast
    linear_combination h - (2 * (y : ℝ) ^ 2 - 5 * (v : ℝ) ^ 2 - 2 * (u : ℝ) * (v : ℝ) -
      (v : ℝ) ^ 2 * Real.sqrt 5) * hs5
  obtain ⟨e1, e2⟩ := jy h1
  have hnorm4 : 4 * (x ^ 2 - 5 * y ^ 2) ^ 2 = 4 * ((5 * 1 : ℤ) * (u ^ 2 - 5 * v ^ 2) ^ 2) := by
    have hAB : A ^ 2 - 5 * B ^ 2 = (u ^ 2 - 5 * v ^ 2) ^ 2 := by dsimp [A, B]; ring
    linear_combination (2 * (x ^ 2 + 5 * y ^ 2) + 5 * A + 5 * B) * e1 +
      5 * (A + 5 * B + 4 * x * y) * e2 + 20 * hAB
  have hnorm : (x ^ 2 - 5 * y ^ 2) ^ 2 = (5 * 1 : ℤ) * (u ^ 2 - 5 * v ^ 2) ^ 2 := by linarith
  have huv : u ^ 2 - 5 * v ^ 2 = 0 := by
    by_contra hne; exact ay Nat.prime_five (by decide) hne hnorm
  have hv0 : v = 0 := by
    by_contra hne; exact ay Nat.prime_five (by decide) hne (by linarith : u ^ 2 = (5 * 1 : ℤ) * v ^ 2)
  have hu0 : u = 0 := by rw [hv0] at huv; nlinarith
  exact ⟨hu0, hv0⟩

private lemma lx {x y u v : ℤ}
    (h : ((x : ℝ) + (y : ℝ) * Real.sqrt 5) ^ 2 =
         ((u : ℝ) + (v : ℝ) * Real.sqrt 5) ^ 2 * (5 + 2 * Real.sqrt 5)) : u = 0 ∧ v = 0 := by
  set A : ℤ := u ^ 2 + 5 * v ^ 2
  set B : ℤ := 2 * u * v
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h1 : (((x ^ 2 + 5 * y ^ 2 - (5 * A + 10 * B) : ℤ) : ℝ)) =
      (((2 * A + 5 * B - 2 * x * y : ℤ) : ℝ)) * Real.sqrt 5 := by
    dsimp [A, B]; push_cast
    linear_combination h - ((y : ℝ) ^ 2 - 5 * (v : ℝ) ^ 2 - 4 * (u : ℝ) * (v : ℝ) -
      2 * (v : ℝ) ^ 2 * Real.sqrt 5) * hs5
  obtain ⟨e1, e2⟩ := jy h1
  have hnorm : (x ^ 2 - 5 * y ^ 2) ^ 2 = (5 * 1 : ℤ) * (u ^ 2 - 5 * v ^ 2) ^ 2 := by
    have hAB : A ^ 2 - 5 * B ^ 2 = (u ^ 2 - 5 * v ^ 2) ^ 2 := by dsimp [A, B]; ring
    linear_combination (x ^ 2 + 5 * y ^ 2 + 5 * A + 10 * B) * e1 +
      5 * (2 * A + 5 * B + 2 * x * y) * e2 + 5 * hAB
  have huv : u ^ 2 - 5 * v ^ 2 = 0 := by
    by_contra hne; exact ay Nat.prime_five (by decide) hne hnorm
  have hv0 : v = 0 := by
    by_contra hne; exact ay Nat.prime_five (by decide) hne (by linarith : u ^ 2 = (5 * 1 : ℤ) * v ^ 2)
  have hu0 : u = 0 := by rw [hv0] at huv; nlinarith
  exact ⟨hu0, hv0⟩

private lemma bj (T : Tri) (u v : Fin 3) :
    Real.sin (T.angleAt u) * T.oppLen v = Real.sin (T.angleAt v) * T.oppLen u := by
  have h0 := Erdos634.TriLawSin.bv T 0
  have h1 := Erdos634.TriLawSin.bv T 1
  have h2 := Erdos634.TriLawSin.bv T 2
  fin_cases u <;> fin_cases v
  · rfl
  · exact h0.symm
  · exact h2
  · exact h0
  · rfl
  · exact h1.symm
  · exact h2.symm
  · exact h1
  · rfl

private lemma ajd (T : Tri) (k : Fin 3) :
    |T.det| = T.oppLen (k + 1) * T.oppLen (k + 2) * Real.sin (T.angleAt k) := by
  have h0 := Erdos634.Geometry.Row3.RP.wm T
  fin_cases k
  · exact h0
  · have hl := bj T 0 1
    rw [h0]
    change T.oppLen 1 * T.oppLen 2 * Real.sin (T.angleAt 0) = T.oppLen 2 * T.oppLen 0 * Real.sin (T.angleAt 1)
    linear_combination T.oppLen 2 * hl
  · have hl := bj T 0 2
    rw [h0]
    change T.oppLen 1 * T.oppLen 2 * Real.sin (T.angleAt 0) = T.oppLen 0 * T.oppLen 1 * Real.sin (T.angleAt 2)
    linear_combination T.oppLen 1 * hl

private lemma agm (ρ : Equiv.Perm (Fin 3)) (k : Fin 3) :
    (ρ (k + 1) = ρ k + 1 ∧ ρ (k + 2) = ρ k + 2) ∨
    (ρ (k + 1) = ρ k + 2 ∧ ρ (k + 2) = ρ k + 1) := by
  have h1 : ρ (k + 1) ≠ ρ k := ρ.injective.ne (by fin_cases k <;> decide)
  have h2 : ρ (k + 2) ≠ ρ k := ρ.injective.ne (by fin_cases k <;> decide)
  have h3 : ρ (k + 1) ≠ ρ (k + 2) := ρ.injective.ne (by fin_cases k <;> decide)
  generalize ρ k = a at h1 h2; generalize ρ (k + 1) = b at h1 h3; generalize ρ (k + 2) = c at h2 h3
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

private lemma cx (T : Tri) (σ : Equiv.Perm (Fin 3)) :
    |T.det| = T.oppLen (σ 0) * T.oppLen (σ 1) * Real.sin (T.angleAt (σ 2)) := by
  have hd := ajd T (σ 2)
  rcases agm σ 2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [show (2 : Fin 3) + 1 = 0 from rfl] at e1; rw [show (2 : Fin 3) + 2 = 1 from rfl] at e2
    rw [← e1, ← e2] at hd; exact hd
  · rw [show (2 : Fin 3) + 1 = 0 from rfl] at e1; rw [show (2 : Fin 3) + 2 = 1 from rfl] at e2
    rw [← e1, ← e2] at hd; linarith

private lemma iy {p : ℕ} (D : CongruentDissection p) (σ : Equiv.Perm (Fin 3)) (k : Fin 3) :
    ∃ P Q S : ℕ, D.target.oppLen k =
      (P : ℝ) * D.model.oppLen (σ 0) + (Q : ℝ) * D.model.oppLen (σ 1) + (S : ℝ) * D.model.oppLen (σ 2) := by
  set L0 := D.model.oppLen (σ 0)
  set L1 := D.model.oppLen (σ 1)
  set L2 := D.model.oppLen (σ 2)
  have hedge : ∀ (j : Fin p) (u : Fin 3),
      dist ((D.tile j).pts u) ((D.tile j).pts (u + 1)) = L0 ∨
      dist ((D.tile j).pts u) ((D.tile j).pts (u + 1)) = L1 ∨
      dist ((D.tile j).pts u) ((D.tile j).pts (u + 1)) = L2 := by
    intro j u
    obtain ⟨ρ, hdist⟩ := (D.tiles_congruent j).dist_eq
    have hne : ρ u ≠ ρ (u + 1) := ρ.injective.ne (by fin_cases u <;> decide)
    have hpair : ∃ r : Fin 3, dist (D.model.pts (ρ u)) (D.model.pts (ρ (u + 1))) = D.model.oppLen r := by
      generalize ρ u = x at hne; generalize ρ (u + 1) = y at hne
      fin_cases x <;> fin_cases y <;> simp_all
      · exact ⟨2, rfl⟩
      · exact ⟨1, dist_comm _ _⟩
      · exact ⟨2, dist_comm _ _⟩
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨0, dist_comm _ _⟩
    obtain ⟨r, hr⟩ := hpair
    rw [hdist u (u + 1), hr]
    obtain ⟨w, hw⟩ := σ.surjective r; rw [← hw]
    fin_cases w
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  obtain ⟨part, -, -, hsum⟩ := D.toDissection.side_walk (k + 1)
  have hk_eq : dist (D.target.pts (k + 1)) (D.target.pts (k + 1 + 1)) = D.target.oppLen k := by
    unfold Tri.oppLen; rw [show k + 1 + 1 = k + 2 by rw [add_assoc]; rfl]
  rw [hk_eq] at hsum
  set s1 := part.filter (fun e => dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) = L0)
  set sR := part.filter (fun e => ¬ dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) = L0)
  set s2 := sR.filter (fun e => dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) = L1)
  set s3 := sR.filter (fun e => ¬ dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) = L1)
  have hsp1 := Finset.sum_filter_add_sum_filter_not part
    (fun e => dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) = L0)
    (fun e => dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)))
  have hsp2 := Finset.sum_filter_add_sum_filter_not sR
    (fun e => dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) = L1)
    (fun e => dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)))
  have hA1 : ∑ e ∈ s1, dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) = (s1.card : ℝ) * L0 := by
    rw [Finset.sum_congr rfl (fun e he => (Finset.mem_filter.mp he).2), Finset.sum_const, nsmul_eq_mul]
  have hA2 : ∑ e ∈ s2, dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) = (s2.card : ℝ) * L1 := by
    rw [Finset.sum_congr rfl (fun e he => (Finset.mem_filter.mp he).2), Finset.sum_const, nsmul_eq_mul]
  have hA3 : ∑ e ∈ s3, dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) = (s3.card : ℝ) * L2 := by
    rw [Finset.sum_congr rfl (fun e he => by
      have h1 := Finset.mem_filter.mp he; have h2 := Finset.mem_filter.mp h1.1
      exact ((hedge e.1 e.2).resolve_left h2.2).resolve_left h1.2), Finset.sum_const, nsmul_eq_mul]
  exact ⟨s1.card, s2.card, s3.card, by linarith⟩

/-! ### Algebraic kills for the remaining 8 special pairs -/

/-- Kills (12, (2,3,7), (2,4,6)) [k=1], (12, (2,3,7), (2,2,8)) [k=2], (12, (2,3,7), (4,4,4)) [k=2]. -/
lemma kg {p : ℕ} (D : CongruentDissection p) (σ : Equiv.Perm (Fin 3))
    (k_area : ℕ) (hk : 0 < k_area) (jX : Fin 3)
    (hM0 : D.model.angleAt (σ 0) = Real.pi / 6)
    (hM1 : D.model.angleAt (σ 1) = Real.pi / 4)
    (hM2 : D.model.angleAt (σ 2) = 7 * Real.pi / 12)
    (hTdet : |D.target.det| * (k_area : ℝ) = D.target.oppLen jX ^ 2 * Real.sqrt 3) : False := by
  have hs6 : Real.sin (Real.pi / 6) = 1 / 2 := Real.sin_pi_div_six
  have hs4 : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have hc4 : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hs3 : Real.sin (Real.pi / 3) = Real.sqrt 3 / 2 := Real.sin_pi_div_three
  have hc3 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
  have hs7 : Real.sin (7 * Real.pi / 12) = (Real.sqrt 3 + 1) * Real.sqrt 2 / 4 := by
    rw [show (7 : ℝ) * Real.pi / 12 = Real.pi / 3 + Real.pi / 4 by ring,
      Real.sin_add, hs3, hc4, hc3, hs4]; ring
  set R0 := D.model.oppLen (σ 0)
  have hR0_pos : 0 < R0 := Erdos634.Geometry.Row3.RP.gv D.model (σ 0)
  have hM_opp1 : D.model.oppLen (σ 1) = R0 * Real.sqrt 2 := by
    have h := bj D.model (σ 0) (σ 1); rw [hM0, hM1, hs6, hs4] at h; linarith
  have hM_opp2 : D.model.oppLen (σ 2) = R0 * ((Real.sqrt 3 + 1) * Real.sqrt 2 / 2) := by
    have h := bj D.model (σ 0) (σ 2); rw [hM0, hM2, hs6, hs7] at h; linarith
  have hMdet : |D.model.det| = R0 ^ 2 * ((Real.sqrt 3 + 1) / 2) := by
    have h := cx D.model σ; rw [hM_opp1, hM2, hs7] at h
    have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    linear_combination h + R0 ^ 2 * ((Real.sqrt 3 + 1) / 4) * hs2_sq
  have harea := Erdos634.Geometry.Row3.RP.dr D
  set X := D.target.oppLen jX
  set m : ℕ := k_area * p
  have hm_pos : (0 : ℤ) < (m : ℤ) := by
    have := D.toDissection.pos; exact_mod_cast Nat.mul_pos hk this
  have hdet_m : X ^ 2 * Real.sqrt 3 = (m : ℝ) * (R0 ^ 2 * ((Real.sqrt 3 + 1) / 2)) := by
    have h1 : |D.target.det| * (k_area : ℝ) = ((k_area * p : ℕ) : ℝ) * |D.model.det| := by
      rw [harea]; push_cast; ring
    rw [hTdet, hMdet] at h1; exact h1
  set Y : ℝ := 2 * X / R0
  have h3Y2 : 3 * Y ^ 2 = 6 * (m : ℝ) + 2 * (m : ℝ) * Real.sqrt 3 := by
    have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h1 : 12 * X ^ 2 = R0 ^ 2 * (6 * (m : ℝ) + 2 * (m : ℝ) * Real.sqrt 3) := by
      have hmul : 4 * Real.sqrt 3 * (X ^ 2 * Real.sqrt 3) =
          4 * Real.sqrt 3 * ((m : ℝ) * (R0 ^ 2 * ((Real.sqrt 3 + 1) / 2))) :=
        congrArg (fun z : ℝ => 4 * Real.sqrt 3 * z) hdet_m
      linear_combination hmul - (4 * X ^ 2 - 2 * (m : ℝ) * R0 ^ 2) * hs3_sq
    have hR2 : R0 ^ 2 ≠ 0 := pow_ne_zero 2 hR0_pos.ne'
    dsimp [Y]; rw [div_pow]; field_simp [hR2]; linarith
  obtain ⟨P, Q, S, hwalk⟩ := iy D σ jX
  rw [hM_opp1, hM_opp2] at hwalk
  set A : ℤ := 2 * (P : ℤ)
  set B : ℤ := 2 * (Q : ℤ) + (S : ℤ)
  set C : ℤ := (S : ℤ)
  have hY_eq : Y = (A : ℝ) + ((B : ℝ) + (C : ℝ) * Real.sqrt 3) * Real.sqrt 2 := by
    have h1 : R0 * (Y - ((A : ℝ) + ((B : ℝ) + (C : ℝ) * Real.sqrt 3) * Real.sqrt 2)) = 0 := by
      have h2X : 2 * X = Y * R0 := by dsimp [Y]; field_simp [hR0_pos.ne']
      dsimp [A, B, C]; push_cast; linear_combination 2 * hwalk - h2X
    linarith [(mul_eq_zero.mp h1).resolve_left hR0_pos.ne']
  have hlin : (((3 * (A ^ 2 + 2 * B ^ 2 + 6 * C ^ 2) - 6 * (m : ℤ) : ℤ) : ℝ)) +
      (((12 * B * C - 2 * (m : ℤ) : ℤ) : ℝ)) * Real.sqrt 3 +
      ((((6 * A * B : ℤ) : ℝ)) + (((6 * A * C : ℤ) : ℝ)) * Real.sqrt 3) * Real.sqrt 2 = 0 := by
    rw [hY_eq] at h3Y2
    have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    push_cast
    linear_combination h3Y2 - 3 * ((B : ℝ) + (C : ℝ) * Real.sqrt 3) ^ 2 * hs2_sq -
      6 * (C : ℝ) ^ 2 * hs3_sq
  obtain ⟨hr1, hr2, hr3, hr4⟩ := lz hlin
  by_cases hA0 : A = 0
  · rw [hA0] at hr1
    have hC0 : C = 0 := by
      by_contra hCne
      have hsq6 : (B - 3 * C) ^ 2 = (2 * 3 : ℤ) * C ^ 2 := by
        have hm1 : (m : ℤ) = B ^ 2 + 3 * C ^ 2 := by linarith
        have hm2 : (m : ℤ) = 6 * B * C := by linarith
        nlinarith
      exact ay Nat.prime_two (by decide) hCne hsq6
    rw [hC0] at hr2; linarith
  · have hB0 : B = 0 := by
      have : (6 * A) * B = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (by omega)
    rw [hB0] at hr2; linarith

/-- Kills (12, (3,4,5), (3,3,6)) [s=1] and (12, (1,3,8), (3,3,6)) [s=-1]. -/
lemma uq {p : ℕ} (D : CongruentDissection p) (σ τ : Equiv.Perm (Fin 3))
    (s : ℤ) (hs : s = 1 ∨ s = -1)
    (hM_45 : Real.sin (D.model.angleAt (σ 0)) = Real.sqrt 2 / 2)
    (hM_60 : Real.sin (D.model.angleAt (σ 1)) = Real.sqrt 3 / 2)
    (hM_s : Real.sin (D.model.angleAt (σ 2)) = (Real.sqrt 3 + (s : ℝ)) * Real.sqrt 2 / 4)
    (hT0 : D.target.angleAt (τ 0) = Real.pi / 4)
    (hT1 : D.target.angleAt (τ 1) = Real.pi / 4)
    (hT2 : D.target.angleAt (τ 2) = Real.pi / 2) : False := by
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  set D0 : ℝ := D.model.oppLen (σ 0) / (2 * Real.sqrt 2)
  have hD0_pos : 0 < D0 := div_pos (Erdos634.Geometry.Row3.RP.gv D.model (σ 0)) (by positivity)
  have hM_opp0 : D.model.oppLen (σ 0) = D0 * (2 * Real.sqrt 2) := by
    dsimp [D0]; field_simp [hs2_pos.ne']
  have hM_opp1 : D.model.oppLen (σ 1) = D0 * (2 * Real.sqrt 3) := by
    have h := bj D.model (σ 0) (σ 1)
    rw [hM_45, hM_60, hM_opp0] at h
    have h1 : Real.sqrt 2 * (D.model.oppLen (σ 1) - D0 * (2 * Real.sqrt 3)) = 0 := by linarith
    linarith [(mul_eq_zero.mp h1).resolve_left hs2_pos.ne']
  have hM_opp2 : D.model.oppLen (σ 2) = D0 * ((Real.sqrt 3 + (s : ℝ)) * Real.sqrt 2) := by
    have h := bj D.model (σ 0) (σ 2)
    rw [hM_45, hM_s, hM_opp0] at h
    have h1 : Real.sqrt 2 * (D.model.oppLen (σ 2) - D0 * ((Real.sqrt 3 + (s : ℝ)) * Real.sqrt 2)) = 0 := by
      linarith
    linarith [(mul_eq_zero.mp h1).resolve_left hs2_pos.ne']
  have hMdet : |D.model.det| = D0 ^ 2 * (6 + 2 * (s : ℝ) * Real.sqrt 3) := by
    have h := cx D.model σ
    rw [hM_opp0, hM_opp1, hM_s] at h
    linear_combination h + D0 ^ 2 * (Real.sqrt 3 * (Real.sqrt 3 + (s : ℝ))) * hs2_sq +
      2 * D0 ^ 2 * hs3_sq
  set X := D.target.oppLen (τ 0)
  have hT_opp1 : D.target.oppLen (τ 1) = X := by
    have h := bj D.target (τ 0) (τ 1)
    rw [hT0, hT1, Real.sin_pi_div_four] at h
    have h1 : Real.sqrt 2 * (D.target.oppLen (τ 1) - X) = 0 := by linarith
    linarith [(mul_eq_zero.mp h1).resolve_left hs2_pos.ne']
  have hTdet : |D.target.det| = X ^ 2 := by
    have h := cx D.target τ
    rw [hT_opp1, hT2, Real.sin_pi_div_two] at h; linarith
  have harea := Erdos634.Geometry.Row3.RP.dr D
  rw [hTdet, hMdet] at harea
  set Y : ℝ := X / D0
  have hY2 : Y ^ 2 = 6 * (p : ℝ) + 2 * (s : ℝ) * (p : ℝ) * Real.sqrt 3 := by
    have hD2 : D0 ^ 2 ≠ 0 := pow_ne_zero 2 hD0_pos.ne'
    dsimp [Y]; rw [div_pow]; field_simp [hD2]; linarith
  obtain ⟨P, Q, S, hwalk⟩ := iy D σ (τ 0)
  rw [hM_opp0, hM_opp1, hM_opp2] at hwalk
  set A : ℤ := 2 * (P : ℤ) + s * (S : ℤ)
  set B : ℤ := (S : ℤ)
  set C : ℤ := 2 * (Q : ℤ)
  have hY_eq : Y = (C : ℝ) * Real.sqrt 3 + ((A : ℝ) + (B : ℝ) * Real.sqrt 3) * Real.sqrt 2 := by
    have h1 : D0 * (Y - ((C : ℝ) * Real.sqrt 3 + ((A : ℝ) + (B : ℝ) * Real.sqrt 3) * Real.sqrt 2)) = 0 := by
      have hX_eq : X = Y * D0 := by dsimp [Y]; field_simp [hD0_pos.ne']
      dsimp [A, B, C]; push_cast; linear_combination hwalk - hX_eq
    linarith [(mul_eq_zero.mp h1).resolve_left hD0_pos.ne']
  have hlin : (((3 * C ^ 2 + 2 * A ^ 2 + 6 * B ^ 2 - 6 * (p : ℤ) : ℤ) : ℝ)) +
      (((4 * A * B - 2 * s * (p : ℤ) : ℤ) : ℝ)) * Real.sqrt 3 +
      ((((6 * B * C : ℤ) : ℝ)) + (((2 * A * C : ℤ) : ℝ)) * Real.sqrt 3) * Real.sqrt 2 = 0 := by
    rw [hY_eq] at hY2
    push_cast
    linear_combination hY2 - ((A : ℝ) + (B : ℝ) * Real.sqrt 3) ^ 2 * hs2_sq -
      ((C : ℝ) ^ 2 + 2 * (B : ℝ) ^ 2 + 2 * (B : ℝ) * (C : ℝ) * Real.sqrt 2) * hs3_sq
  obtain ⟨hr1, hr2, hr3, hr4⟩ := lz hlin
  have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast D.toDissection.pos
  have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> rfl
  have hBne : B ≠ 0 := by
    intro hB0; rw [hB0] at hr2; rcases hs with rfl | rfl <;> linarith
  have hC0 : C = 0 := by
    have : (6 * B) * C = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (by omega)
  rw [hC0] at hr1
  have hsq6 : (A - 3 * s * B) ^ 2 = (2 * 3 : ℤ) * B ^ 2 := by
    have hp1 : 6 * (p : ℤ) = 2 * A ^ 2 + 6 * B ^ 2 := by linarith
    have hp2 : 2 * s * (p : ℤ) = 4 * A * B := by linarith
    rcases hs with rfl | rfl <;> nlinarith
  exact ay Nat.prime_two (by decide) hBne hsq6

/-- Kills (8, (1,2,5), (2,2,4)) for prime p > 3. -/
lemma afg {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (D : CongruentDissection p)
    (σ τ : Equiv.Perm (Fin 3))
    (hM0 : D.model.angleAt (σ 0) = Real.pi / 8)
    (hM1 : D.model.angleAt (σ 1) = Real.pi / 4)
    (hM2 : D.model.angleAt (σ 2) = 5 * Real.pi / 8)
    (hT0 : D.target.angleAt (τ 0) = Real.pi / 4)
    (hT1 : D.target.angleAt (τ 1) = Real.pi / 4)
    (hT2 : D.target.angleAt (τ 2) = Real.pi / 2) : False := by
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs8_pos : 0 < Real.sin (Real.pi / 8) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hc8_sq : Real.cos (Real.pi / 8) ^ 2 = (2 + Real.sqrt 2) / 4 := by
    have h := Real.cos_two_mul (Real.pi / 8)
    rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.cos_pi_div_four] at h; linarith
  have hs8_sq : Real.sin (Real.pi / 8) ^ 2 = (2 - Real.sqrt 2) / 4 := by
    have h := Real.sin_sq_add_cos_sq (Real.pi / 8); linarith
  have hsc8 : Real.sin (Real.pi / 8) * Real.cos (Real.pi / 8) = Real.sqrt 2 / 4 := by
    have h := Real.sin_two_mul (Real.pi / 8)
    rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.sin_pi_div_four] at h; linarith
  have hs58 : Real.sin (5 * Real.pi / 8) = Real.cos (Real.pi / 8) := by
    rw [show (5 : ℝ) * Real.pi / 8 = Real.pi / 8 + Real.pi / 2 by ring, Real.sin_add_pi_div_two]
  set a := D.model.oppLen (σ 0)
  have ha_pos : 0 < a := Erdos634.Geometry.Row3.RP.gv D.model (σ 0)
  set w : ℝ := D.model.oppLen (σ 1) / a
  have hM_opp1 : D.model.oppLen (σ 1) = a * w := by dsimp [w]; field_simp [ha_pos.ne']
  have hw_sq : w ^ 2 = 2 + Real.sqrt 2 := by
    have hl := bj D.model (σ 0) (σ 1)
    rw [hM0, hM1, Real.sin_pi_div_four, hM_opp1] at hl
    have h1 : Real.sin (Real.pi / 8) * w = Real.sqrt 2 / 2 := by
      have : a * (Real.sin (Real.pi / 8) * w - Real.sqrt 2 / 2) = 0 := by linarith
      linarith [(mul_eq_zero.mp this).resolve_left ha_pos.ne']
    have h2 := congrArg (fun z : ℝ => z ^ 2) h1
    rw [mul_pow, hs8_sq] at h2
    have hden : 2 - Real.sqrt 2 ≠ 0 := by nlinarith
    have h3 : (2 - Real.sqrt 2) * (w ^ 2 - (2 + Real.sqrt 2)) = 0 := by
      linear_combination 4 * h2 + 2 * hs2_sq
    linarith [(mul_eq_zero.mp h3).resolve_left hden]
  have hM_opp2 : D.model.oppLen (σ 2) = a * (Real.sqrt 2 + 1) := by
    have hl := bj D.model (σ 0) (σ 2)
    rw [hM0, hM2, hs58] at hl
    have hcos_eq : Real.cos (Real.pi / 8) = Real.sin (Real.pi / 8) * (Real.sqrt 2 + 1) := by
      have h1 : Real.cos (Real.pi / 8) * (Real.cos (Real.pi / 8) - Real.sin (Real.pi / 8) * (Real.sqrt 2 + 1)) = 0 := by
        linear_combination hc8_sq - (Real.sqrt 2 + 1) * hsc8 - hs2_sq / 4
      have hc8_pos : 0 < Real.cos (Real.pi / 8) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      linarith [(mul_eq_zero.mp h1).resolve_left hc8_pos.ne']
    rw [hcos_eq] at hl
    have h1 : Real.sin (Real.pi / 8) * (D.model.oppLen (σ 2) - a * (Real.sqrt 2 + 1)) = 0 := by linarith
    linarith [(mul_eq_zero.mp h1).resolve_left hs8_pos.ne']
  have hMdet : |D.model.det| = a ^ 2 * ((2 + Real.sqrt 2) / 2) := by
    have h := cx D.model (oy.trans σ)
    have h0' : (oy.trans σ) 0 = σ 0 := rfl
    have h1' : (oy.trans σ) 1 = σ 2 := rfl
    have h2' : (oy.trans σ) 2 = σ 1 := rfl
    rw [h0', h1', h2', hM_opp2, hM1, Real.sin_pi_div_four] at h
    linear_combination h + (a ^ 2 / 2) * hs2_sq
  set X := D.target.oppLen (τ 0)
  have hT_opp1 : D.target.oppLen (τ 1) = X := by
    have h := bj D.target (τ 0) (τ 1); rw [hT0, hT1, Real.sin_pi_div_four] at h
    have h1 : Real.sqrt 2 * (D.target.oppLen (τ 1) - X) = 0 := by linarith
    linarith [(mul_eq_zero.mp h1).resolve_left hs2_pos.ne']
  have hTdet : |D.target.det| = X ^ 2 := by
    have h := cx D.target τ; rw [hT_opp1, hT2, Real.sin_pi_div_two] at h; linarith
  have harea := Erdos634.Geometry.Row3.RP.dr D
  rw [hTdet, hMdet] at harea
  set Y : ℝ := X / a
  have h2Y2 : 2 * Y ^ 2 = (p : ℝ) * (2 + Real.sqrt 2) := by
    have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha_pos.ne'
    dsimp [Y]; rw [div_pow]; field_simp [ha2]; linarith
  obtain ⟨P, Q, S, hwalk⟩ := iy D σ (τ 0)
  rw [hM_opp1, hM_opp2] at hwalk
  set U : ℤ := (P : ℤ) + (S : ℤ)
  set V : ℤ := (S : ℤ)
  set W : ℤ := (Q : ℤ)
  have hY_eq : Y = ((U : ℝ) + (V : ℝ) * Real.sqrt 2) + (W : ℝ) * w := by
    have h1 : a * (Y - (((U : ℝ) + (V : ℝ) * Real.sqrt 2) + (W : ℝ) * w)) = 0 := by
      have hX_eq : X = Y * a := by dsimp [Y]; field_simp [ha_pos.ne']
      dsimp [U, V, W]; push_cast; linear_combination hwalk - hX_eq
    linarith [(mul_eq_zero.mp h1).resolve_left ha_pos.ne']
  rw [hY_eq] at h2Y2
  have hsq : (((2 * (U ^ 2 + 2 * V ^ 2 + 2 * W ^ 2 - (p : ℤ)) : ℤ) : ℝ) +
      ((4 * U * V + 2 * W ^ 2 - (p : ℤ) : ℤ) : ℝ) * Real.sqrt 2) ^ 2 =
      ((((-4 * W * U : ℤ) : ℝ)) + (((-4 * W * V : ℤ) : ℝ)) * Real.sqrt 2) ^ 2 * (2 + Real.sqrt 2) := by
    have hlin : ((2 * (U ^ 2 + 2 * V ^ 2 + 2 * W ^ 2 - (p : ℤ)) : ℤ) : ℝ) +
        ((4 * U * V + 2 * W ^ 2 - (p : ℤ) : ℤ) : ℝ) * Real.sqrt 2 =
        (((-4 * W * U : ℤ) : ℝ) + ((-4 * W * V : ℤ) : ℝ) * Real.sqrt 2) * w := by
      simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast]
      linear_combination h2Y2 - 2 * (W : ℝ) ^ 2 * hw_sq - 2 * (V : ℝ) ^ 2 * hs2_sq
    calc _ = ((((-4 * W * U : ℤ) : ℝ) + ((-4 * W * V : ℤ) : ℝ) * Real.sqrt 2) * w) ^ 2 :=
            congrArg (fun z : ℝ => z ^ 2) hlin
      _ = (((-4 * W * U : ℤ) : ℝ) + ((-4 * W * V : ℤ) : ℝ) * Real.sqrt 2) ^ 2 * w ^ 2 := mul_pow _ _ 2
      _ = _ := by rw [hw_sq]
  obtain ⟨hwu, hwv⟩ := aae hsq
  by_cases hW0 : W = 0
  · rw [hW0] at h2Y2
    have h1 : (((2 * (U ^ 2 + 2 * V ^ 2 - (p : ℤ)) : ℤ) : ℝ)) =
        ((((p : ℤ) - 4 * U * V : ℤ) : ℝ)) * Real.sqrt 2 := by
      simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast]
      linear_combination h2Y2 - 2 * (V : ℝ) ^ 2 * hs2_sq
    obtain ⟨e1, e2⟩ := adz h1
    have hV0 : V = 0 := by
      by_contra hVne
      have hsq2 : (U - 2 * V) ^ 2 = (2 * 1 : ℤ) * V ^ 2 := by nlinarith only [e1, e2]
      exact ay Nat.prime_two (by decide) hVne hsq2
    rw [hV0] at e2; omega
  · have hU0 : U = 0 := (mul_eq_zero.mp (by linarith : (-4 * W) * U = 0)).resolve_left (by omega)
    have hV0 : V = 0 := (mul_eq_zero.mp (by linarith : (-4 * W) * V = 0)).resolve_left (by omega)
    rw [hU0, hV0] at h2Y2
    have h2pos : (0 : ℝ) < 2 + Real.sqrt 2 := by positivity
    have hW2p : (2 * W ^ 2 : ℤ) = (p : ℤ) := by
      have h1 : (2 + Real.sqrt 2) * ((2 * (W : ℝ) ^ 2) - (p : ℝ)) = 0 := by
        linear_combination h2Y2 - 2 * (W : ℝ) ^ 2 * hw_sq
      have h2 : (2 * (W : ℝ) ^ 2) = (p : ℝ) := by linarith [(mul_eq_zero.mp h1).resolve_left h2pos.ne']
      exact_mod_cast h2
    have h2dvd : 2 ∣ p := by
      have : 2 ∣ (p : ℤ) := ⟨W ^ 2, hW2p.symm⟩
      exact_mod_cast this
    rcases hp.eq_one_or_self_of_dvd 2 h2dvd with h | h <;> omega

/-- Kills (10, (1,2,7), (1,1,8)). -/
lemma aem {p : ℕ} (D : CongruentDissection p) (σ τ : Equiv.Perm (Fin 3))
    (hM0 : D.model.angleAt (σ 0) = Real.pi / 10)
    (hM1 : D.model.angleAt (σ 1) = Real.pi / 5)
    (hM2 : D.model.angleAt (σ 2) = 7 * Real.pi / 10)
    (hT0 : D.target.angleAt (τ 0) = Real.pi / 10)
    (hT1 : D.target.angleAt (τ 1) = Real.pi / 10)
    (hT2 : D.target.angleAt (τ 2) = 4 * Real.pi / 5) : False := by
  have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hc5 : Real.cos (Real.pi / 5) = (1 + Real.sqrt 5) / 4 := Real.cos_pi_div_five
  have hs10 : Real.sin (Real.pi / 10) = (Real.sqrt 5 - 1) / 4 := by
    rw [show Real.pi / 10 = Real.pi / 2 - 2 * (Real.pi / 5) by ring,
      Real.sin_pi_div_two_sub, Real.cos_two_mul, hc5]
    linear_combination (1 / 8 : ℝ) * hs5_sq
  have hs710 : Real.sin (7 * Real.pi / 10) = (Real.sqrt 5 + 1) / 4 := by
    rw [show (7 : ℝ) * Real.pi / 10 = Real.pi - (Real.pi / 2 - Real.pi / 5) by ring,
      Real.sin_pi_sub, Real.sin_pi_div_two_sub, hc5]; ring
  have hs5_2 : Real.sin (Real.pi / 5) ^ 2 = (5 - Real.sqrt 5) / 8 := by
    have h := Real.sin_sq_add_cos_sq (Real.pi / 5); rw [hc5] at h
    linear_combination h - (1 / 16 : ℝ) * hs5_sq
  have hs45 : Real.sin (4 * Real.pi / 5) = Real.sin (Real.pi / 5) := by
    rw [show (4 : ℝ) * Real.pi / 5 = Real.pi - Real.pi / 5 by ring, Real.sin_pi_sub]
  have hs10_pos : 0 < Real.sin (Real.pi / 10) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hs5_pos : 0 < Real.sin (Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  set a := D.model.oppLen (σ 0)
  have ha_pos : 0 < a := Erdos634.Geometry.Row3.RP.gv D.model (σ 0)
  set w : ℝ := D.model.oppLen (σ 1) / a
  have hM_opp1 : D.model.oppLen (σ 1) = a * w := by dsimp [w]; field_simp [ha_pos.ne']
  have hM_opp2 : D.model.oppLen (σ 2) = a * ((3 + Real.sqrt 5) / 2) := by
    have hl := bj D.model (σ 0) (σ 2); rw [hM0, hM2, hs10, hs710] at hl
    have h1 : (Real.sqrt 5 - 1) * (D.model.oppLen (σ 2) - a * ((3 + Real.sqrt 5) / 2)) = 0 := by
      linear_combination 4 * hl - (a / 2) * hs5_sq
    have hne : Real.sqrt 5 - 1 ≠ 0 := by linarith [hs10, hs10_pos]
    linarith [(mul_eq_zero.mp h1).resolve_left hne]
  have hw_sq : 2 * w ^ 2 = 5 + Real.sqrt 5 := by
    have hl := bj D.model (σ 0) (σ 1); rw [hM0, hM1, hM_opp1] at hl
    have h1 : Real.sin (Real.pi / 10) * w = Real.sin (Real.pi / 5) := by
      have : a * (Real.sin (Real.pi / 10) * w - Real.sin (Real.pi / 5)) = 0 := by linarith
      linarith [(mul_eq_zero.mp this).resolve_left ha_pos.ne']
    have h2 := congrArg (fun z : ℝ => z ^ 2) h1
    rw [mul_pow, hs10, hs5_2] at h2
    have h3 : (3 - Real.sqrt 5) * (2 * w ^ 2 - (5 + Real.sqrt 5)) = 0 := by
      linear_combination 16 * h2 - (w ^ 2 - 1) * hs5_sq
    have hne : 3 - Real.sqrt 5 ≠ 0 := by nlinarith [hs5_sq]
    linarith [(mul_eq_zero.mp h3).resolve_left hne]
  have hMdet : |D.model.det| = a ^ 2 * ((3 + Real.sqrt 5) / 2) * Real.sin (Real.pi / 5) := by
    have h := cx D.model (oy.trans σ)
    have h0' : (oy.trans σ) 0 = σ 0 := rfl
    have h1' : (oy.trans σ) 1 = σ 2 := rfl
    have h2' : (oy.trans σ) 2 = σ 1 := rfl
    rw [h0', h1', h2', hM_opp2, hM1] at h; linarith
  set X := D.target.oppLen (τ 0)
  have hT_opp1 : D.target.oppLen (τ 1) = X := by
    have h := bj D.target (τ 0) (τ 1); rw [hT0, hT1] at h
    have h1 : Real.sin (Real.pi / 10) * (D.target.oppLen (τ 1) - X) = 0 := by linarith
    linarith [(mul_eq_zero.mp h1).resolve_left hs10_pos.ne']
  have hT_opp2 : D.target.oppLen (τ 2) = X * w := by
    have h1 := bj D.target (τ 0) (τ 2)
    have h2 := bj D.model (σ 0) (σ 1)
    rw [hT0, hT2, hs45] at h1; rw [hM0, hM1, hM_opp1] at h2
    have h3 : a * Real.sin (Real.pi / 10) * (D.target.oppLen (τ 2) - X * w) = 0 := by
      linear_combination a * h1 - X * h2
    linarith [(mul_eq_zero.mp h3).resolve_left (mul_pos ha_pos hs10_pos).ne']
  have hTdet : |D.target.det| = X ^ 2 * Real.sin (Real.pi / 5) := by
    have h := cx D.target τ; rw [hT_opp1, hT2, hs45] at h; linarith
  have harea := Erdos634.Geometry.Row3.RP.dr D
  rw [hTdet, hMdet] at harea
  set Y : ℝ := X / a
  have h2Y2 : 2 * Y ^ 2 = (p : ℝ) * (3 + Real.sqrt 5) := by
    have h1 : Real.sin (Real.pi / 5) * (2 * X ^ 2 - (p : ℝ) * a ^ 2 * (3 + Real.sqrt 5)) = 0 := by
      linarith
    have h2 : 2 * X ^ 2 = (p : ℝ) * a ^ 2 * (3 + Real.sqrt 5) := by
      linarith [(mul_eq_zero.mp h1).resolve_left hs5_pos.ne']
    have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha_pos.ne'
    dsimp [Y]; rw [div_pow]; field_simp [ha2]; linarith
  obtain ⟨P, Q, S, hwalk⟩ := iy D σ (τ 0)
  rw [hM_opp1, hM_opp2] at hwalk
  set U : ℤ := 2 * (P : ℤ) + 3 * (S : ℤ)
  set V : ℤ := (S : ℤ)
  set W : ℤ := 2 * (Q : ℤ)
  have h2Y : 2 * Y = ((U : ℝ) + (V : ℝ) * Real.sqrt 5) + (W : ℝ) * w := by
    have h1 : a * (2 * Y - (((U : ℝ) + (V : ℝ) * Real.sqrt 5) + (W : ℝ) * w)) = 0 := by
      have hX_eq : X = Y * a := by dsimp [Y]; field_simp [ha_pos.ne']
      dsimp [U, V, W]; push_cast; linear_combination 2 * hwalk - 2 * hX_eq
    linarith [(mul_eq_zero.mp h1).resolve_left ha_pos.ne']
  have h4Y2 : 2 * (2 * Y) ^ 2 = 4 * (p : ℝ) * (3 + Real.sqrt 5) := by linarith
  rw [h2Y] at h4Y2
  have hsq : 2 * (((2 * (U ^ 2 + 5 * V ^ 2) + 5 * W ^ 2 - 12 * (p : ℤ) : ℤ) : ℝ) +
      ((4 * U * V + W ^ 2 - 4 * (p : ℤ) : ℤ) : ℝ) * Real.sqrt 5) ^ 2 =
      ((((-4 * W * U : ℤ) : ℝ)) + (((-4 * W * V : ℤ) : ℝ)) * Real.sqrt 5) ^ 2 * (5 + Real.sqrt 5) := by
    have hlin : ((2 * (U ^ 2 + 5 * V ^ 2) + 5 * W ^ 2 - 12 * (p : ℤ) : ℤ) : ℝ) +
        ((4 * U * V + W ^ 2 - 4 * (p : ℤ) : ℤ) : ℝ) * Real.sqrt 5 =
        (((-4 * W * U : ℤ) : ℝ) + ((-4 * W * V : ℤ) : ℝ) * Real.sqrt 5) * w := by
      simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast]
      linear_combination h4Y2 - (W : ℝ) ^ 2 * hw_sq - 2 * (V : ℝ) ^ 2 * hs5_sq
    calc _ = 2 * ((((-4 * W * U : ℤ) : ℝ) + ((-4 * W * V : ℤ) : ℝ) * Real.sqrt 5) * w) ^ 2 :=
            congrArg (fun z : ℝ => 2 * z ^ 2) hlin
      _ = (((-4 * W * U : ℤ) : ℝ) + ((-4 * W * V : ℤ) : ℝ) * Real.sqrt 5) ^ 2 * (2 * w ^ 2) := by ring
      _ = _ := by rw [hw_sq]
  obtain ⟨hwu, hwv⟩ := nh hsq
  have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast D.toDissection.pos
  by_cases hW0 : W = 0
  · rw [hW0] at h4Y2
    have h1 : (((2 * (U ^ 2 + 5 * V ^ 2) - 12 * (p : ℤ) : ℤ) : ℝ)) =
        (((4 * (p : ℤ) - 4 * U * V : ℤ) : ℝ)) * Real.sqrt 5 := by
      simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast]
      linear_combination h4Y2 - 2 * (V : ℝ) ^ 2 * hs5_sq
    obtain ⟨e1, e2⟩ := jy h1
    have hPS : (P : ℤ) = (S : ℤ) := by
      have hU' : U = 2 * (P : ℤ) + 3 * (S : ℤ) := rfl
      have hV' : V = (S : ℤ) := rfl
      have hdiff : (P : ℤ) ^ 2 = (S : ℤ) ^ 2 := by nlinarith only [e1, e2, hU', hV']
      have hnnP : (0 : ℤ) ≤ (P : ℤ) := Int.natCast_nonneg P
      have hnnS : (0 : ℤ) ≤ (S : ℤ) := Int.natCast_nonneg S
      nlinarith only [hdiff, hnnP, hnnS]
    have hPpos : (0 : ℤ) < (P : ℤ) := by
      have hU' : U = 2 * (P : ℤ) + 3 * (S : ℤ) := rfl
      have hV' : V = (S : ℤ) := rfl
      have hnnP : (0 : ℤ) ≤ (P : ℤ) := Int.natCast_nonneg P
      nlinarith only [e2, hU', hV', hPS, hp_pos, hnnP]
    -- Now walk the base Z = X * w = P * (a + c) * w = P * ((5 + √5)/2) * a * w!
    obtain ⟨P', Q', S', hwalkZ⟩ := iy D σ (τ 2)
    rw [hM_opp1, hM_opp2, hT_opp2] at hwalkZ
    have hQ0 : W = 0 → Q = 0 := fun h => by dsimp [W] at h; omega
    have hX_P : X = (P : ℝ) * a * ((5 + Real.sqrt 5) / 2) := by
      rw [hQ0 hW0, Nat.cast_zero, zero_mul, add_zero] at hwalk
      have hPSr : (S : ℝ) = (P : ℝ) := by exact_mod_cast hPS.symm
      rw [hPSr] at hwalk; linarith
    rw [hX_P] at hwalkZ
    have hZ_lin : (((2 * (P' : ℤ) + 3 * (S' : ℤ) : ℤ) : ℝ)) + (((S' : ℤ) : ℝ)) * Real.sqrt 5 =
        (((((5 * (P : ℤ) - 2 * (Q' : ℤ) : ℤ) : ℝ)) + (((P : ℤ) : ℝ)) * Real.sqrt 5)) * w := by
      have h1 : a * (((2 * (P' : ℤ) + 3 * (S' : ℤ) : ℤ) : ℝ) + ((S' : ℤ) : ℝ) * Real.sqrt 5 -
          (((5 * (P : ℤ) - 2 * (Q' : ℤ) : ℤ) : ℝ) + ((P : ℤ) : ℝ) * Real.sqrt 5) * w) = 0 := by
        simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_natCast]
        linear_combination -2 * hwalkZ
      linarith [(mul_eq_zero.mp h1).resolve_left ha_pos.ne']
    have hZsq : 2 * (((2 * (P' : ℤ) + 3 * (S' : ℤ) : ℤ) : ℝ) + ((S' : ℤ) : ℝ) * Real.sqrt 5) ^ 2 =
        ((((5 * (P : ℤ) - 2 * (Q' : ℤ) : ℤ) : ℝ) + ((P : ℤ) : ℝ) * Real.sqrt 5)) ^ 2 * (5 + Real.sqrt 5) := by
      calc _ = 2 * (((((5 * (P : ℤ) - 2 * (Q' : ℤ) : ℤ) : ℝ) + ((P : ℤ) : ℝ) * Real.sqrt 5)) * w) ^ 2 :=
              congrArg (fun z : ℝ => 2 * z ^ 2) hZ_lin
        _ = ((((5 * (P : ℤ) - 2 * (Q' : ℤ) : ℤ) : ℝ) + ((P : ℤ) : ℝ) * Real.sqrt 5)) ^ 2 * (2 * w ^ 2) := by ring
        _ = _ := by rw [hw_sq]
    obtain ⟨-, hP0⟩ := nh hZsq
    omega
  · have hU0 : U = 0 := (mul_eq_zero.mp (by linarith : (-4 * W) * U = 0)).resolve_left (by omega)
    have hV0 : V = 0 := (mul_eq_zero.mp (by linarith : (-4 * W) * V = 0)).resolve_left (by omega)
    rw [hU0, hV0] at h4Y2
    have h1 : (((5 * W ^ 2 - 12 * (p : ℤ) : ℤ) : ℝ)) = (((4 * (p : ℤ) - W ^ 2 : ℤ) : ℝ)) * Real.sqrt 5 := by
      simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast]
      linear_combination h4Y2 - (W : ℝ) ^ 2 * hw_sq
    obtain ⟨e1, e2⟩ := jy h1
    omega

/-- Kills (10, (1,3,6), (3,3,4)). -/
lemma ael {p : ℕ} (D : CongruentDissection p) (σ τ : Equiv.Perm (Fin 3))
    (hM0 : D.model.angleAt (σ 0) = Real.pi / 10)
    (hM1 : D.model.angleAt (σ 1) = 3 * Real.pi / 10)
    (hM2 : D.model.angleAt (σ 2) = 3 * Real.pi / 5)
    (hT0 : D.target.angleAt (τ 0) = 3 * Real.pi / 10)
    (hT1 : D.target.angleAt (τ 1) = 3 * Real.pi / 10)
    (hT2 : D.target.angleAt (τ 2) = 2 * Real.pi / 5) : False := by
  have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hc5 : Real.cos (Real.pi / 5) = (1 + Real.sqrt 5) / 4 := Real.cos_pi_div_five
  have hs10 : Real.sin (Real.pi / 10) = (Real.sqrt 5 - 1) / 4 := by
    rw [show Real.pi / 10 = Real.pi / 2 - 2 * (Real.pi / 5) by ring,
      Real.sin_pi_div_two_sub, Real.cos_two_mul, hc5]
    linear_combination (1 / 8 : ℝ) * hs5_sq
  have hs310 : Real.sin (3 * Real.pi / 10) = (Real.sqrt 5 + 1) / 4 := by
    rw [show (3 : ℝ) * Real.pi / 10 = Real.pi / 2 - Real.pi / 5 by ring,
      Real.sin_pi_div_two_sub, hc5]; ring
  have hs35_eq : Real.sin (3 * Real.pi / 5) = Real.sin (2 * Real.pi / 5) := by
    rw [show (3 : ℝ) * Real.pi / 5 = Real.pi - 2 * Real.pi / 5 by ring, Real.sin_pi_sub]
  have hs25_2 : Real.sin (2 * Real.pi / 5) ^ 2 = (5 + Real.sqrt 5) / 8 := by
    have hc25 : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
      rw [show (2 : ℝ) * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul, hc5]
      linear_combination (1 / 8 : ℝ) * hs5_sq
    have h := Real.sin_sq_add_cos_sq (2 * Real.pi / 5); rw [hc25] at h
    linear_combination h - (1 / 16 : ℝ) * hs5_sq
  have hs10_pos : 0 < Real.sin (Real.pi / 10) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hs310_pos : 0 < Real.sin (3 * Real.pi / 10) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hs25_pos : 0 < Real.sin (2 * Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  set a := D.model.oppLen (σ 0)
  have ha_pos : 0 < a := Erdos634.Geometry.Row3.RP.gv D.model (σ 0)
  have hM_opp1 : D.model.oppLen (σ 1) = a * ((3 + Real.sqrt 5) / 2) := by
    have hl := bj D.model (σ 0) (σ 1); rw [hM0, hM1, hs10, hs310] at hl
    have h1 : (Real.sqrt 5 - 1) * (D.model.oppLen (σ 1) - a * ((3 + Real.sqrt 5) / 2)) = 0 := by
      linear_combination 4 * hl - (a / 2) * hs5_sq
    have hne : Real.sqrt 5 - 1 ≠ 0 := by linarith [hs10, hs10_pos]
    linarith [(mul_eq_zero.mp h1).resolve_left hne]
  set w : ℝ := D.model.oppLen (σ 2) / a
  have hM_opp2 : D.model.oppLen (σ 2) = a * w := by dsimp [w]; field_simp [ha_pos.ne']
  have hw_sq : w ^ 2 = 5 + 2 * Real.sqrt 5 := by
    have hl := bj D.model (σ 0) (σ 2); rw [hM0, hM2, hs35_eq, hM_opp2] at hl
    have h1 : Real.sin (Real.pi / 10) * w = Real.sin (2 * Real.pi / 5) := by
      have : a * (Real.sin (Real.pi / 10) * w - Real.sin (2 * Real.pi / 5)) = 0 := by linarith
      linarith [(mul_eq_zero.mp this).resolve_left ha_pos.ne']
    have h2 := congrArg (fun z : ℝ => z ^ 2) h1
    rw [mul_pow, hs10, hs25_2] at h2
    have h3 : (3 - Real.sqrt 5) * (w ^ 2 - (5 + 2 * Real.sqrt 5)) = 0 := by
      linear_combination 8 * h2 - (w ^ 2 / 2 - 2) * hs5_sq
    have hne : 3 - Real.sqrt 5 ≠ 0 := by nlinarith [hs5_sq]
    linarith [(mul_eq_zero.mp h3).resolve_left hne]
  have hMdet : |D.model.det| = a ^ 2 * ((3 + Real.sqrt 5) / 2) * Real.sin (2 * Real.pi / 5) := by
    have h := cx D.model σ; rw [hM_opp1, hM2, hs35_eq] at h; linarith
  set X := D.target.oppLen (τ 0)
  have hT_opp1 : D.target.oppLen (τ 1) = X := by
    have h := bj D.target (τ 0) (τ 1); rw [hT0, hT1] at h
    have h1 : Real.sin (3 * Real.pi / 10) * (D.target.oppLen (τ 1) - X) = 0 := by linarith
    linarith [(mul_eq_zero.mp h1).resolve_left hs310_pos.ne']
  have hT_opp2 : D.target.oppLen (τ 2) * ((3 + Real.sqrt 5) / 2) = X * w := by
    have h1 := bj D.target (τ 0) (τ 2)
    have h2 := bj D.model (σ 1) (σ 2)
    rw [hT0, hT2] at h1; rw [hM1, hM2, hs35_eq, hM_opp1, hM_opp2] at h2
    have h3 : a * Real.sin (3 * Real.pi / 10) * (D.target.oppLen (τ 2) * ((3 + Real.sqrt 5) / 2) - X * w) = 0 := by
      linear_combination a * ((3 + Real.sqrt 5) / 2) * h1 - X * h2
    linarith [(mul_eq_zero.mp h3).resolve_left (mul_pos ha_pos hs310_pos).ne']
  have hTdet : |D.target.det| = X ^ 2 * Real.sin (2 * Real.pi / 5) := by
    have h := cx D.target τ; rw [hT_opp1, hT2] at h; linarith
  have harea := Erdos634.Geometry.Row3.RP.dr D
  rw [hTdet, hMdet] at harea
  set Y : ℝ := X / a
  have h2Y2 : 2 * Y ^ 2 = (p : ℝ) * (3 + Real.sqrt 5) := by
    have h1 : Real.sin (2 * Real.pi / 5) * (2 * X ^ 2 - (p : ℝ) * a ^ 2 * (3 + Real.sqrt 5)) = 0 := by
      linarith
    have h2 : 2 * X ^ 2 = (p : ℝ) * a ^ 2 * (3 + Real.sqrt 5) := by
      linarith [(mul_eq_zero.mp h1).resolve_left hs25_pos.ne']
    have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha_pos.ne'
    dsimp [Y]; rw [div_pow]; field_simp [ha2]; linarith
  obtain ⟨P, Q, S, hwalk⟩ := iy D σ (τ 0)
  rw [hM_opp1, hM_opp2] at hwalk
  set U : ℤ := 2 * (P : ℤ) + 3 * (Q : ℤ)
  set V : ℤ := (Q : ℤ)
  set W : ℤ := 2 * (S : ℤ)
  have h2Y : 2 * Y = ((U : ℝ) + (V : ℝ) * Real.sqrt 5) + (W : ℝ) * w := by
    have h1 : a * (2 * Y - (((U : ℝ) + (V : ℝ) * Real.sqrt 5) + (W : ℝ) * w)) = 0 := by
      have hX_eq : X = Y * a := by dsimp [Y]; field_simp [ha_pos.ne']
      dsimp [U, V, W]; push_cast; linear_combination 2 * hwalk - 2 * hX_eq
    linarith [(mul_eq_zero.mp h1).resolve_left ha_pos.ne']
  have h4Y2 : (2 * Y) ^ 2 = 2 * (p : ℝ) * (3 + Real.sqrt 5) := by linarith
  rw [h2Y] at h4Y2
  have hsq : (((U ^ 2 + 5 * V ^ 2 + 5 * W ^ 2 - 6 * (p : ℤ) : ℤ) : ℝ) +
      ((2 * U * V + 2 * W ^ 2 - 2 * (p : ℤ) : ℤ) : ℝ) * Real.sqrt 5) ^ 2 =
      ((((-2 * W * U : ℤ) : ℝ)) + (((-2 * W * V : ℤ) : ℝ)) * Real.sqrt 5) ^ 2 * (5 + 2 * Real.sqrt 5) := by
    have hlin : ((U ^ 2 + 5 * V ^ 2 + 5 * W ^ 2 - 6 * (p : ℤ) : ℤ) : ℝ) +
        ((2 * U * V + 2 * W ^ 2 - 2 * (p : ℤ) : ℤ) : ℝ) * Real.sqrt 5 =
        (((-2 * W * U : ℤ) : ℝ) + ((-2 * W * V : ℤ) : ℝ) * Real.sqrt 5) * w := by
      simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast]
      linear_combination h4Y2 - (W : ℝ) ^ 2 * hw_sq - (V : ℝ) ^ 2 * hs5_sq
    calc _ = ((((-2 * W * U : ℤ) : ℝ) + ((-2 * W * V : ℤ) : ℝ) * Real.sqrt 5) * w) ^ 2 :=
            congrArg (fun z : ℝ => z ^ 2) hlin
      _ = (((-2 * W * U : ℤ) : ℝ) + ((-2 * W * V : ℤ) : ℝ) * Real.sqrt 5) ^ 2 * w ^ 2 := mul_pow _ _ 2
      _ = _ := by rw [hw_sq]
  obtain ⟨hwu, hwv⟩ := lx hsq
  have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast D.toDissection.pos
  by_cases hW0 : W = 0
  · rw [hW0] at h4Y2
    have h1 : (((U ^ 2 + 5 * V ^ 2 - 6 * (p : ℤ) : ℤ) : ℝ)) =
        (((2 * (p : ℤ) - 2 * U * V : ℤ) : ℝ)) * Real.sqrt 5 := by
      simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast]
      linear_combination h4Y2 - (V : ℝ) ^ 2 * hs5_sq
    obtain ⟨e1, e2⟩ := jy h1
    have hPQ : (P : ℤ) = (Q : ℤ) := by
      have hU' : U = 2 * (P : ℤ) + 3 * (Q : ℤ) := rfl
      have hV' : V = (Q : ℤ) := rfl
      have hdiff : (P : ℤ) ^ 2 = (Q : ℤ) ^ 2 := by nlinarith only [e1, e2, hU', hV']
      have hnnP : (0 : ℤ) ≤ (P : ℤ) := Int.natCast_nonneg P
      have hnnQ : (0 : ℤ) ≤ (Q : ℤ) := Int.natCast_nonneg Q
      nlinarith only [hdiff, hnnP, hnnQ]
    have hPpos : (0 : ℤ) < (P : ℤ) := by
      have hU' : U = 2 * (P : ℤ) + 3 * (Q : ℤ) := rfl
      have hV' : V = (Q : ℤ) := rfl
      have hnnP : (0 : ℤ) ≤ (P : ℤ) := Int.natCast_nonneg P
      nlinarith only [e2, hU', hV', hPQ, hp_pos, hnnP]
    obtain ⟨P', Q', S', hwalkZ⟩ := iy D σ (τ 2)
    rw [hM_opp1, hM_opp2] at hwalkZ
    have hS0 : S = 0 := by dsimp [W] at hW0; omega
    have hX_P : X = (P : ℝ) * a * ((5 + Real.sqrt 5) / 2) := by
      rw [hS0, Nat.cast_zero, zero_mul, add_zero] at hwalk
      have hPQr : (Q : ℝ) = (P : ℝ) := by exact_mod_cast hPQ.symm
      rw [hPQr] at hwalk; linarith
    have hZ_eq : D.target.oppLen (τ 2) = (P : ℝ) * a * ((5 - Real.sqrt 5) / 2) * w := by
      have h1 : ((3 + Real.sqrt 5) / 2) *
          (D.target.oppLen (τ 2) - (P : ℝ) * a * ((5 - Real.sqrt 5) / 2) * w) = 0 := by
        rw [hX_P] at hT_opp2
        linear_combination hT_opp2 + ((P : ℝ) * a * w / 4) * hs5_sq
      have hpos : (0 : ℝ) < (3 + Real.sqrt 5) / 2 := by positivity
      linarith [(mul_eq_zero.mp h1).resolve_left hpos.ne']
    rw [hZ_eq] at hwalkZ
    have hZ_lin : (((2 * (P' : ℤ) + 3 * (Q' : ℤ) : ℤ) : ℝ)) + (((Q' : ℤ) : ℝ)) * Real.sqrt 5 =
        (((((5 * (P : ℤ) - 2 * (S' : ℤ) : ℤ) : ℝ)) + (((-(P : ℤ) : ℤ) : ℝ)) * Real.sqrt 5)) * w := by
      have h1 : a * (((2 * (P' : ℤ) + 3 * (Q' : ℤ) : ℤ) : ℝ) + ((Q' : ℤ) : ℝ) * Real.sqrt 5 -
          (((5 * (P : ℤ) - 2 * (S' : ℤ) : ℤ) : ℝ) + ((-(P : ℤ) : ℤ) : ℝ) * Real.sqrt 5) * w) = 0 := by
        simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_natCast]
        linear_combination -2 * hwalkZ
      linarith [(mul_eq_zero.mp h1).resolve_left ha_pos.ne']
    have hZsq : (((2 * (P' : ℤ) + 3 * (Q' : ℤ) : ℤ) : ℝ) + ((Q' : ℤ) : ℝ) * Real.sqrt 5) ^ 2 =
        ((((5 * (P : ℤ) - 2 * (S' : ℤ) : ℤ) : ℝ) + ((-(P : ℤ) : ℤ) : ℝ) * Real.sqrt 5)) ^ 2 *
          (5 + 2 * Real.sqrt 5) := by
      calc _ = (((((5 * (P : ℤ) - 2 * (S' : ℤ) : ℤ) : ℝ) + ((-(P : ℤ) : ℤ) : ℝ) * Real.sqrt 5)) * w) ^ 2 :=
              congrArg (fun z : ℝ => z ^ 2) hZ_lin
        _ = ((((5 * (P : ℤ) - 2 * (S' : ℤ) : ℤ) : ℝ) + ((-(P : ℤ) : ℤ) : ℝ) * Real.sqrt 5)) ^ 2 * w ^ 2 := mul_pow _ _ 2
        _ = _ := by rw [hw_sq]
    obtain ⟨-, hP0⟩ := lx hZsq
    omega
  · have hU0 : U = 0 := (mul_eq_zero.mp (by linarith : (-2 * W) * U = 0)).resolve_left (by omega)
    have hV0 : V = 0 := (mul_eq_zero.mp (by linarith : (-2 * W) * V = 0)).resolve_left (by omega)
    rw [hU0, hV0] at h4Y2
    have h1 : (((5 * W ^ 2 - 6 * (p : ℤ) : ℤ) : ℝ)) = (((2 * (p : ℤ) - 2 * W ^ 2 : ℤ) : ℝ)) * Real.sqrt 5 := by
      simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast]
      linear_combination h4Y2 - (W : ℝ) ^ 2 * hw_sq
    obtain ⟨e1, e2⟩ := jy h1
    omega

lemma cv {n : ℕ} {ks : List ℕ} {exc : List (ℕ × ℕ × ℕ)}
    (hall : exc.all (fun t => OMA.E634Exc10Comp.aq n ks t.1 t.2.1 t.2.2) = true)
    {a0 a1 a2 : ℕ} (hmem : (a0, a1, a2) ∈ exc) :
    OMA.E634Exc10Comp.aq n ks a0 a1 a2 = true :=
  List.all_eq_true.mp hall (a0, a1, a2) hmem

end OMA.E634Exc10

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_erdos_634_R1_H2_R1_H2_R1.H4 := by
  intro p hp hp3 T Ts hc hd hu t A B hA hB n a ha0 hsum hg hBa hne
  let D := OMA.E634S.mk T Ts hc hd hu t
  have hn : 0 < n := by
    rw [Fin.sum_univ_three] at hsum; have := ha0 0; have := ha0 1; have := ha0 2; omega
  have ha' : ∀ k, D.model.angleAt k = (a k : ℕ) * Real.pi / n := fun k => by
    rw [OMA.E634S.agk T Ts hc hd hu t k, ← hB k, hBa k]
  obtain ⟨idx, hidx⟩ := Erdos634.KConj.ajr D a ha'
  obtain ⟨hf, hKK⟩ := Erdos634.KConj.apa D hn a ha' idx hidx
  set f := Erdos634.KConj.fig D idx
  set u := Erdos634.LemmaKStar.uu a f
  have hsu := Erdos634.CaseA.R0c.agx hn hf
  have ha1 : ∀ i, 1 ≤ a i := fun i => ha0 i
  have hu1 : ∀ j, 1 ≤ u j := fun j =>
    (Erdos634.Geometry.CaseA.LemmaV.lb hn (hf j)
      (Erdos634.Geometry.CaseA.LemmaV.jm _ j)
      (Erdos634.Geometry.CaseA.LemmaV.fc _ j)).1
  have hfne : ∀ j, f j ≠ 0 := by
    intro j h; have := hu1 j; rw [show u j = Erdos634.LemmaKStar.uu a f j from rfl,
      Erdos634.LemmaKStar.uu, h] at this; simp at this
  have hA_eq : ∀ k, A k = (u k : ℝ) * Real.pi / n := fun k => by
    rw [hA k, ← OMA.E634S.afe T Ts hc hd hu t k, hf k]
  have hfinish_sim : (∃ σ : Equiv.Perm (Fin 3), ∀ k : Fin 3, u k = a (σ k)) →
      ∃ σ : Equiv.Perm (Fin 3), A = B ∘ σ := by
    rintro ⟨σ, hσ⟩; refine ⟨σ, funext fun k => ?_⟩
    simp only [Function.comp_apply, hA_eq k, hBa (σ k), hσ k]
  obtain ⟨σ, hσ01, hσ12⟩ := OMA.E634Exc10.qq a
  obtain ⟨τ, hτ01, hτ12⟩ := OMA.E634Exc10.qq u
  set aS : Fin 3 → ℕ := a ∘ σ
  set fS : Fin 3 → Fin 3 → ℕ := fun j i => f (τ j) (σ i)
  have huS_eq : ∀ j, Erdos634.LemmaKStar.uu aS fS j = u (τ j) := fun j => by
    unfold Erdos634.LemmaKStar.uu; exact Equiv.sum_comp σ (fun i => f (τ j) i * a i)
  have haS_sum : aS 0 + aS 1 + aS 2 = n := by
    have h := Equiv.sum_comp σ a; rw [hsum, Fin.sum_univ_three] at h; exact h
  have huS_sum : Erdos634.LemmaKStar.uu aS fS 0 + Erdos634.LemmaKStar.uu aS fS 1 +
      Erdos634.LemmaKStar.uu aS fS 2 = n := by
    simp only [huS_eq]; have h := Equiv.sum_comp τ u; rw [hsu, Fin.sum_univ_three] at h; exact h
  have haS_gcd : Nat.gcd (aS 0) (Nat.gcd (aS 1) (aS 2)) = 1 := OMA.E634Exc10.akv a σ hg
  have haS1 : ∀ i, 1 ≤ aS i := fun i => ha1 (σ i)
  have huS0 : 1 ≤ Erdos634.LemmaKStar.uu aS fS 0 := by rw [huS_eq 0]; exact hu1 (τ 0)
  have huS01 : Erdos634.LemmaKStar.uu aS fS 0 ≤ Erdos634.LemmaKStar.uu aS fS 1 := by
    rw [huS_eq 0, huS_eq 1]; exact hτ01
  have huS12 : Erdos634.LemmaKStar.uu aS fS 1 ≤ Erdos634.LemmaKStar.uu aS fS 2 := by
    rw [huS_eq 1, huS_eq 2]; exact hτ12
  have hM_ang : ∀ i, D.model.angleAt (σ i) = (aS i : ℝ) * Real.pi / n := fun i => ha' (σ i)
  have hT_ang : ∀ j, D.target.angleAt (τ j) = (Erdos634.LemmaKStar.uu aS fS j : ℝ) * Real.pi / n := fun j => by
    rw [huS_eq j]; exact hf (τ j)
  have hKS : ∀ k : ℕ, k.Coprime n →
      Erdos634.LemmaKStar.K1 n aS fS k ∧ Erdos634.LemmaKStar.K2 n aS fS k := by
    intro k hk
    have hkZ : Int.gcd (k : ℤ) n = 1 := by simpa [Int.gcd_natCast_natCast] using hk
    obtain ⟨hk1, hk2⟩ := hKK k hkZ
    have hsT_eq : Erdos634.LemmaKStar.sT n aS k = Erdos634.LemmaKStar.sT n a k :=
      Equiv.sum_comp σ (fun i => Erdos634.LemmaKStar.yv n a k i)
    have hsABC_eq : Erdos634.LemmaKStar.afm n aS fS k = Erdos634.LemmaKStar.afm n a f k := by
      have hxv : ∀ j, Erdos634.LemmaKStar.xv n aS fS k j = Erdos634.LemmaKStar.xv n a f k (τ j) := by
        intro j; unfold Erdos634.LemmaKStar.xv; rw [huS_eq j]
      unfold Erdos634.LemmaKStar.afm; simp only [hxv]
      exact Equiv.sum_comp τ (fun j => Erdos634.LemmaKStar.xv n a f k j)
    constructor
    · unfold Erdos634.LemmaKStar.K1 at hk1 ⊢; rw [hsT_eq, hsABC_eq]; exact hk1
    · intro j
      have h2 := hk2 (τ j)
      have hxp_eq : ∀ i, Erdos634.LemmaKStar.xp n aS k i = Erdos634.LemmaKStar.xp n a k (σ i) := by
        intro i; unfold Erdos634.LemmaKStar.xp Erdos634.LemmaKStar.yv; rw [hsT_eq]; rfl
      have hxpu_eq : Erdos634.LemmaKStar.xpu n aS fS k j = Erdos634.LemmaKStar.xpu n a f k (τ j) := by
        unfold Erdos634.LemmaKStar.xpu Erdos634.LemmaKStar.xv; rw [hsT_eq, huS_eq]
      rw [hxpu_eq, ← h2]; simp only [hxp_eq, fS]
      exact Equiv.sum_comp σ (fun i => (f (τ j) i : ℚ) * Erdos634.LemmaKStar.xp n a k i)
  -- Helper: close goal from Condition S certificate.
  have hgoal_of_S : ∀ (ks : List ℕ), (∀ k ∈ ks, k.Coprime n) →
      OMA.E634Exc10Comp.yh n ks (aS 0) (aS 1) (aS 2) = true →
      (∃ ρ : Equiv.Perm (Fin 3), A = B ∘ ρ) ∨
      (∃ k l : Fin 3, l ≠ k ∧ B k = Real.pi / 2 ∧ ∃ i j : Fin 3, i ≠ j ∧ A i = B l ∧ A j = B l) := by
    intro ks hks hcert
    have hn3 : 3 ≤ n := by have := haS1 0; have := haS1 1; have := haS1 2; omega
    have hev_rel : Erdos634.LemmaKStar.ev f ∈ Erdos634.LemmaS.jr n a :=
      Erdos634.LemmaKStar.ux hn3 ha1 hsum hfne hsu hKK
    have hev_trivS : (Erdos634.LemmaKStar.ev f) ∘ σ ∈ Erdos634.LemmaS.dw n aS :=
      OMA.E634Exc10.afi hn ks hks aS _ (OMA.E634Exc10.agl σ hev_rel) hcert
    have hev_triv : Erdos634.LemmaKStar.ev f ∈ Erdos634.LemmaS.dw n a := by
      have h := OMA.E634Exc10.xd σ hev_trivS
      convert h using 1; funext i; simp
    rcases Erdos634.LemmaF.afp ha1 hsum hfne hsu hev_triv with hsim | ⟨k, l, hk2, hlk, j₁, j₂, hj, h1, h2⟩
    · exact Or.inl (hfinish_sim (Erdos634.CaseA.R0c.agi u a hsim))
    · right
      have hBk : B k = Real.pi / 2 := by
        rw [hBa k]; have : (2 * a k : ℝ) = n := by exact_mod_cast hk2
        have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
        field_simp; linarith
      exact ⟨k, l, hlk, hBk, j₁, j₂, hj,
        by rw [hA_eq j₁, hBa l]; exact congrArg (fun x : ℕ => (x : ℝ) * Real.pi / (n : ℝ)) h1,
        by rw [hA_eq j₂, hBa l]; exact congrArg (fun x : ℕ => (x : ℝ) * Real.pi / (n : ℝ)) h2⟩
  -- Helper: close goal from aq!
  have hgoal_of_exc : ∀ (ks : List ℕ), (∀ k ∈ ks, k.Coprime n) →
      OMA.E634Exc10Comp.aq n ks (aS 0) (aS 1) (aS 2) = true →
      (∃ ρ : Equiv.Perm (Fin 3), A = B ∘ ρ) ∨
      (∃ k l : Fin 3, l ≠ k ∧ B k = Real.pi / 2 ∧ ∃ i j : Fin 3, i ≠ j ∧ A i = B l ∧ A j = B l) ∨
      ((∀ k, A k = Real.pi / 3) ∧ ∃ ρ : Equiv.Perm (Fin 3),
        B ∘ ρ = ![Real.pi / 6, Real.pi / 6, 2 * Real.pi / 3] ∨
        B ∘ ρ = ![Real.pi / 12, Real.pi / 3, 7 * Real.pi / 12] ∨
        B ∘ ρ = ![Real.pi / 30, Real.pi / 3, 19 * Real.pi / 30] ∨
        B ∘ ρ = ![7 * Real.pi / 30, Real.pi / 3, 13 * Real.pi / 30]) := by
    intro ks hks htile
    have hK' : ∀ k ∈ ks, Erdos634.LemmaKStar.K1 n aS fS k ∧ Erdos634.LemmaKStar.K2 n aS fS k :=
      fun k hk => hKS k (hks k hk)
    rcases OMA.E634Exc10.px D hn ks σ τ aS fS haS1 huS0 huS01 huS12 huS_sum
        hM_ang hT_ang hK' htile with ⟨e0, e1, e2⟩ | hrr | haeq | hsp
    · left; apply hfinish_sim
      refine ⟨τ.symm.trans σ, fun k => ?_⟩
      obtain ⟨j, rfl⟩ := τ.surjective k
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
      fin_cases j
      · exact (huS_eq 0).symm.trans e0
      · exact (huS_eq 1).symm.trans e1
      · exact (huS_eq 2).symm.trans e2
    · right; left
      unfold OMA.E634Exc10Comp.yg at hrr
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hrr
      obtain ⟨hrt, hcases⟩ := hrr
      have hBk : B (σ 2) = Real.pi / 2 := by
        rw [hBa (σ 2)]
        have : (2 * a (σ 2) : ℝ) = n := by exact_mod_cast hrt
        have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
        field_simp; linarith
      rcases hcases with (((⟨e0, e1⟩ | ⟨e0, e1⟩) | ⟨e0, e1⟩) | ⟨e0, e1⟩)
      · exact ⟨σ 2, σ 0, σ.injective.ne (by decide), hBk, τ 0, τ 1, τ.injective.ne (by decide),
          by rw [hA_eq, ← huS_eq 0, e0, hBa]; rfl, by rw [hA_eq, ← huS_eq 1, e1, hBa]; rfl⟩
      · exact ⟨σ 2, σ 0, σ.injective.ne (by decide), hBk, τ 1, τ 2, τ.injective.ne (by decide),
          by rw [hA_eq, ← huS_eq 1, e0, hBa]; rfl, by rw [hA_eq, ← huS_eq 2, e1, hBa]; rfl⟩
      · exact ⟨σ 2, σ 1, σ.injective.ne (by decide), hBk, τ 0, τ 1, τ.injective.ne (by decide),
          by rw [hA_eq, ← huS_eq 0, e0, hBa]; rfl, by rw [hA_eq, ← huS_eq 1, e1, hBa]; rfl⟩
      · exact ⟨σ 2, σ 1, σ.injective.ne (by decide), hBk, τ 1, τ 2, τ.injective.ne (by decide),
          by rw [hA_eq, ← huS_eq 1, e0, hBa]; rfl, by rw [hA_eq, ← huS_eq 2, e1, hBa]; rfl⟩
    · right; right
      unfold OMA.E634Exc10Comp.vx at haeq
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at haeq
      have hEqOf : ∀ c : ℕ, 3 * c = n →
          Erdos634.LemmaKStar.uu aS fS 0 = c → Erdos634.LemmaKStar.uu aS fS 1 = c →
          Erdos634.LemmaKStar.uu aS fS 2 = c → ∀ k, A k = Real.pi / 3 := by
        intro c hc u0 u1 u2 k
        obtain ⟨j, rfl⟩ := τ.surjective k
        rw [hA_eq, ← huS_eq j]
        have hj : Erdos634.LemmaKStar.uu aS fS j = c := by fin_cases j <;> assumption
        rw [hj]
        have hcr : (3 * c : ℝ) = n := by exact_mod_cast hc
        have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
        field_simp; linarith
      rcases haeq with (((⟨⟨⟨⟨⟨⟨hn', e0⟩, e1⟩, e2⟩, u0⟩, u1⟩, u2⟩ |
                         ⟨⟨⟨⟨⟨⟨hn', e0⟩, e1⟩, e2⟩, u0⟩, u1⟩, u2⟩) |
                         ⟨⟨⟨⟨⟨⟨hn', e0⟩, e1⟩, e2⟩, u0⟩, u1⟩, u2⟩) |
                         ⟨⟨⟨⟨⟨⟨hn', e0⟩, e1⟩, e2⟩, u0⟩, u1⟩, u2⟩)
      · refine ⟨hEqOf 2 (by omega) u0 u1 u2, σ, Or.inl (funext fun k => ?_)⟩
        simp only [Function.comp_apply, hBa (σ k), hn']
        fin_cases k
        · change (aS 0 : ℝ) * Real.pi / (6 : ℕ) = Real.pi / 6; rw [e0]; push_cast; ring
        · change (aS 1 : ℝ) * Real.pi / (6 : ℕ) = Real.pi / 6; rw [e1]; push_cast; ring
        · change (aS 2 : ℝ) * Real.pi / (6 : ℕ) = 2 * Real.pi / 3; rw [e2]; push_cast; ring
      · refine ⟨hEqOf 4 (by omega) u0 u1 u2, σ, Or.inr (Or.inl (funext fun k => ?_))⟩
        simp only [Function.comp_apply, hBa (σ k), hn']
        fin_cases k
        · change (aS 0 : ℝ) * Real.pi / (12 : ℕ) = Real.pi / 12; rw [e0]; push_cast; ring
        · change (aS 1 : ℝ) * Real.pi / (12 : ℕ) = Real.pi / 3; rw [e1]; push_cast; ring
        · change (aS 2 : ℝ) * Real.pi / (12 : ℕ) = 7 * Real.pi / 12; rw [e2]; push_cast; ring
      · refine ⟨hEqOf 10 (by omega) u0 u1 u2, σ, Or.inr (Or.inr (Or.inl (funext fun k => ?_)))⟩
        simp only [Function.comp_apply, hBa (σ k), hn']
        fin_cases k
        · change (aS 0 : ℝ) * Real.pi / (30 : ℕ) = Real.pi / 30; rw [e0]; push_cast; ring
        · change (aS 1 : ℝ) * Real.pi / (30 : ℕ) = Real.pi / 3; rw [e1]; push_cast; ring
        · change (aS 2 : ℝ) * Real.pi / (30 : ℕ) = 19 * Real.pi / 30; rw [e2]; push_cast; ring
      · refine ⟨hEqOf 10 (by omega) u0 u1 u2, σ, Or.inr (Or.inr (Or.inr (funext fun k => ?_)))⟩
        simp only [Function.comp_apply, hBa (σ k), hn']
        fin_cases k
        · change (aS 0 : ℝ) * Real.pi / (30 : ℕ) = 7 * Real.pi / 30; rw [e0]; push_cast; ring
        · change (aS 1 : ℝ) * Real.pi / (30 : ℕ) = Real.pi / 3; rw [e1]; push_cast; ring
        · change (aS 2 : ℝ) * Real.pi / (30 : ℕ) = 13 * Real.pi / 30; rw [e2]; push_cast; ring
    · exfalso
      unfold OMA.E634Exc10Comp.ye at hsp
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hsp
      rcases hsp with ((((((((⟨⟨⟨⟨⟨⟨hn', e0⟩, e1⟩, e2⟩, u0⟩, u1⟩, u2⟩ |
                             ⟨⟨⟨⟨⟨⟨hn', e0⟩, e1⟩, e2⟩, u0⟩, u1⟩, u2⟩) |
                             ⟨⟨⟨⟨⟨⟨hn', e0⟩, e1⟩, e2⟩, u0⟩, u1⟩, u2⟩) |
                             ⟨⟨⟨⟨⟨⟨hn', e0⟩, e1⟩, e2⟩, u0⟩, u1⟩, u2⟩) |
                             ⟨⟨⟨⟨⟨⟨hn', e0⟩, e1⟩, e2⟩, u0⟩, u1⟩, u2⟩) |
                             ⟨⟨⟨⟨⟨⟨hn', e0⟩, e1⟩, e2⟩, u0⟩, u1⟩, u2⟩) |
                             ⟨⟨⟨⟨⟨⟨hn', e0⟩, e1⟩, e2⟩, u0⟩, u1⟩, u2⟩) |
                             ⟨⟨⟨⟨⟨⟨hn', e0⟩, e1⟩, e2⟩, u0⟩, u1⟩, u2⟩) |
                             ⟨⟨⟨⟨⟨⟨hn', e0⟩, e1⟩, e2⟩, u0⟩, u1⟩, u2⟩)
      · -- (6, (1,1,4), (1,2,3))
        exact OMA.E634Exc10.afh D σ τ
          (by rw [hM_ang 0, e0, hn']; push_cast; ring) (by rw [hM_ang 1, e1, hn']; push_cast; ring)
          (by rw [hM_ang 2, e2, hn']; push_cast; ring) (by rw [hT_ang 0, u0, hn']; push_cast; ring)
          (by rw [hT_ang 1, u1, hn']; push_cast; ring) (by rw [hT_ang 2, u2, hn']; push_cast; ring)
      · -- (8, (1,2,5), (2,2,4))
        exact OMA.E634Exc10.afg hp hp3 D σ τ
          (by rw [hM_ang 0, e0, hn']; push_cast; ring) (by rw [hM_ang 1, e1, hn']; push_cast; ring)
          (by rw [hM_ang 2, e2, hn']; push_cast; ring) (by rw [hT_ang 0, u0, hn']; push_cast; ring)
          (by rw [hT_ang 1, u1, hn']; push_cast; ring) (by rw [hT_ang 2, u2, hn']; push_cast; ring)
      · -- (10, (1,2,7), (1,1,8))
        exact OMA.E634Exc10.aem D σ τ
          (by rw [hM_ang 0, e0, hn']; push_cast; ring) (by rw [hM_ang 1, e1, hn']; push_cast; ring)
          (by rw [hM_ang 2, e2, hn']; push_cast; ring) (by rw [hT_ang 0, u0, hn']; push_cast; ring)
          (by rw [hT_ang 1, u1, hn']; push_cast; ring) (by rw [hT_ang 2, u2, hn']; push_cast; ring)
      · -- (10, (1,3,6), (3,3,4))
        exact OMA.E634Exc10.ael D σ τ
          (by rw [hM_ang 0, e0, hn']; push_cast; ring) (by rw [hM_ang 1, e1, hn']; push_cast; ring)
          (by rw [hM_ang 2, e2, hn']; push_cast; ring) (by rw [hT_ang 0, u0, hn']; push_cast; ring)
          (by rw [hT_ang 1, u1, hn']; push_cast; ring) (by rw [hT_ang 2, u2, hn']; push_cast; ring)
      · -- (12, (1,3,8), (3,3,6)) -> s = -1, permute (1,3,8) as (3,8,1) via abz.trans σ
        have hM45 : Real.sin (D.model.angleAt ((OMA.E634Exc10.abz.trans σ) 0)) = Real.sqrt 2 / 2 := by
          change Real.sin (D.model.angleAt (σ 1)) = _
          rw [hM_ang 1, e1, hn', show ((3 : ℕ) : ℝ) * Real.pi / (12 : ℕ) = Real.pi / 4 by push_cast; ring,
            Real.sin_pi_div_four]
        have hM60 : Real.sin (D.model.angleAt ((OMA.E634Exc10.abz.trans σ) 1)) = Real.sqrt 3 / 2 := by
          change Real.sin (D.model.angleAt (σ 2)) = _
          rw [hM_ang 2, e2, hn', show ((8 : ℕ) : ℝ) * Real.pi / (12 : ℕ) = Real.pi - Real.pi / 3 by push_cast; ring,
            Real.sin_pi_sub, Real.sin_pi_div_three]
        have hM15 : Real.sin (D.model.angleAt ((OMA.E634Exc10.abz.trans σ) 2)) =
            (Real.sqrt 3 + ((-1 : ℤ) : ℝ)) * Real.sqrt 2 / 4 := by
          change Real.sin (D.model.angleAt (σ 0)) = _
          rw [hM_ang 0, e0, hn', show ((1 : ℕ) : ℝ) * Real.pi / (12 : ℕ) = Real.pi / 4 - Real.pi / 6 by push_cast; ring,
            Real.sin_sub, Real.sin_pi_div_four, Real.cos_pi_div_six, Real.cos_pi_div_four, Real.sin_pi_div_six]
          push_cast; ring
        exact OMA.E634Exc10.uq D (OMA.E634Exc10.abz.trans σ) τ (-1) (Or.inr rfl)
          hM45 hM60 hM15
          (by rw [hT_ang 0, u0, hn']; push_cast; ring) (by rw [hT_ang 1, u1, hn']; push_cast; ring)
          (by rw [hT_ang 2, u2, hn']; push_cast; ring)
      · -- (12, (2,3,7), (2,2,8)) -> k_area = 2
        have hTdet : |D.target.det| * (2 : ℕ) = D.target.oppLen (τ 0) ^ 2 * Real.sqrt 3 := by
          have h1 := OMA.E634Exc10.bj D.target (τ 0) (τ 1)
          have hT0' : D.target.angleAt (τ 0) = Real.pi / 6 := by rw [hT_ang 0, u0, hn']; push_cast; ring
          have hT1' : D.target.angleAt (τ 1) = Real.pi / 6 := by rw [hT_ang 1, u1, hn']; push_cast; ring
          have hT2' : D.target.angleAt (τ 2) = 2 * Real.pi / 3 := by rw [hT_ang 2, u2, hn']; push_cast; ring
          rw [hT0', hT1', Real.sin_pi_div_six] at h1
          have hopp1 : D.target.oppLen (τ 1) = D.target.oppLen (τ 0) := by linarith
          have hd := OMA.E634Exc10.cx D.target τ
          rw [hopp1, hT2', show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
            Real.sin_pi_div_three] at hd
          push_cast; linarith
        exact OMA.E634Exc10.kg D σ 2 (by decide) (τ 0)
          (by rw [hM_ang 0, e0, hn']; push_cast; ring) (by rw [hM_ang 1, e1, hn']; push_cast; ring)
          (by rw [hM_ang 2, e2, hn']; push_cast; ring) hTdet
      · -- (12, (2,3,7), (2,4,6)) -> k_area = 1
        have hTdet : |D.target.det| * (1 : ℕ) = D.target.oppLen (τ 0) ^ 2 * Real.sqrt 3 := by
          have h1 := OMA.E634Exc10.bj D.target (τ 0) (τ 1)
          have hT0' : D.target.angleAt (τ 0) = Real.pi / 6 := by rw [hT_ang 0, u0, hn']; push_cast; ring
          have hT1' : D.target.angleAt (τ 1) = Real.pi / 3 := by rw [hT_ang 1, u1, hn']; push_cast; ring
          have hT2' : D.target.angleAt (τ 2) = Real.pi / 2 := by rw [hT_ang 2, u2, hn']; push_cast; ring
          rw [hT0', hT1', Real.sin_pi_div_six, Real.sin_pi_div_three] at h1
          have hopp1 : D.target.oppLen (τ 1) = D.target.oppLen (τ 0) * Real.sqrt 3 := by linarith
          have hd := OMA.E634Exc10.cx D.target τ
          rw [hopp1, hT2', Real.sin_pi_div_two] at hd
          push_cast; linarith
        exact OMA.E634Exc10.kg D σ 1 (by decide) (τ 0)
          (by rw [hM_ang 0, e0, hn']; push_cast; ring) (by rw [hM_ang 1, e1, hn']; push_cast; ring)
          (by rw [hM_ang 2, e2, hn']; push_cast; ring) hTdet
      · -- (12, (2,3,7), (4,4,4)) -> k_area = 2
        have hTdet : |D.target.det| * (2 : ℕ) = D.target.oppLen (τ 0) ^ 2 * Real.sqrt 3 := by
          have h1 := OMA.E634Exc10.bj D.target (τ 0) (τ 1)
          have hT0' : D.target.angleAt (τ 0) = Real.pi / 3 := by rw [hT_ang 0, u0, hn']; push_cast; ring
          have hT1' : D.target.angleAt (τ 1) = Real.pi / 3 := by rw [hT_ang 1, u1, hn']; push_cast; ring
          have hT2' : D.target.angleAt (τ 2) = Real.pi / 3 := by rw [hT_ang 2, u2, hn']; push_cast; ring
          rw [hT0', hT1', Real.sin_pi_div_three] at h1
          have hs3pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
          have hopp1 : D.target.oppLen (τ 1) = D.target.oppLen (τ 0) := by
            have : Real.sqrt 3 * (D.target.oppLen (τ 1) - D.target.oppLen (τ 0)) = 0 := by linarith
            linarith [(mul_eq_zero.mp this).resolve_left hs3pos.ne']
          have hd := OMA.E634Exc10.cx D.target τ
          rw [hopp1, hT2', Real.sin_pi_div_three] at hd
          push_cast; linarith
        exact OMA.E634Exc10.kg D σ 2 (by decide) (τ 0)
          (by rw [hM_ang 0, e0, hn']; push_cast; ring) (by rw [hM_ang 1, e1, hn']; push_cast; ring)
          (by rw [hM_ang 2, e2, hn']; push_cast; ring) hTdet
      · -- (12, (3,4,5), (3,3,6)) -> s = 1
        have hM45 : Real.sin (D.model.angleAt (σ 0)) = Real.sqrt 2 / 2 := by
          rw [hM_ang 0, e0, hn', show ((3 : ℕ) : ℝ) * Real.pi / (12 : ℕ) = Real.pi / 4 by push_cast; ring,
            Real.sin_pi_div_four]
        have hM60 : Real.sin (D.model.angleAt (σ 1)) = Real.sqrt 3 / 2 := by
          rw [hM_ang 1, e1, hn', show ((4 : ℕ) : ℝ) * Real.pi / (12 : ℕ) = Real.pi / 3 by push_cast; ring,
            Real.sin_pi_div_three]
        have hM75 : Real.sin (D.model.angleAt (σ 2)) =
            (Real.sqrt 3 + ((1 : ℤ) : ℝ)) * Real.sqrt 2 / 4 := by
          rw [hM_ang 2, e2, hn', show ((5 : ℕ) : ℝ) * Real.pi / (12 : ℕ) = Real.pi / 4 + Real.pi / 6 by push_cast; ring,
            Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_six, Real.cos_pi_div_four, Real.sin_pi_div_six]
          push_cast; ring
        exact OMA.E634Exc10.uq D σ τ 1 (Or.inl rfl)
          hM45 hM60 hM75
          (by rw [hT_ang 0, u0, hn']; push_cast; ring) (by rw [hT_ang 1, u1, hn']; push_cast; ring)
          (by rw [hT_ang 2, u2, hn']; push_cast; ring)
  rcases hne with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases OMA.E634Exc10.cg OMA.E634Exc10Comp.ks3 OMA.E634Exc10Comp.aov
        OMA.E634Exc10Comp.adg aS (haS1 0) hσ01 hσ12 haS_sum haS_gcd with hmem | hS
    · exact hgoal_of_exc OMA.E634Exc10Comp.aor (fun _ h => by simp [OMA.E634Exc10Comp.aor] at h)
        (OMA.E634Exc10.cv OMA.E634Exc10Comp.amf hmem)
    · exact Or.imp_right Or.inl (hgoal_of_S OMA.E634Exc10Comp.ks3 (fun k hk => by
        simp [OMA.E634Exc10Comp.ks3] at hk; subst hk; decide) hS)
  · rcases OMA.E634Exc10.cg OMA.E634Exc10Comp.ks4 OMA.E634Exc10Comp.aou
        OMA.E634Exc10Comp.adf aS (haS1 0) hσ01 hσ12 haS_sum haS_gcd with hmem | hS
    · exact hgoal_of_exc OMA.E634Exc10Comp.aoq (fun _ h => by simp [OMA.E634Exc10Comp.aoq] at h)
        (OMA.E634Exc10.cv OMA.E634Exc10Comp.amd hmem)
    · exact Or.imp_right Or.inl (hgoal_of_S OMA.E634Exc10Comp.ks4 (fun k hk => by
        simp [OMA.E634Exc10Comp.ks4] at hk; subst hk; decide) hS)
  · rcases OMA.E634Exc10.cg OMA.E634Exc10Comp.ks6 OMA.E634Exc10Comp.aot
        OMA.E634Exc10Comp.ade aS (haS1 0) hσ01 hσ12 haS_sum haS_gcd with hmem | hS
    · exact hgoal_of_exc OMA.E634Exc10Comp.aop (fun _ h => by simp [OMA.E634Exc10Comp.aop] at h)
        (OMA.E634Exc10.cv OMA.E634Exc10Comp.amc hmem)
    · exact Or.imp_right Or.inl (hgoal_of_S OMA.E634Exc10Comp.ks6 (fun k hk => by
        simp [OMA.E634Exc10Comp.ks6] at hk; subst hk; decide) hS)
  · rcases OMA.E634Exc10.cg OMA.E634Exc10Comp.ks8 OMA.E634Exc10Comp.aos
        OMA.E634Exc10Comp.adc aS (haS1 0) hσ01 hσ12 haS_sum haS_gcd with hmem | hS
    · exact hgoal_of_exc OMA.E634Exc10Comp.aoo (fun k hk => by
        simp [OMA.E634Exc10Comp.aoo] at hk; subst hk; decide)
        (OMA.E634Exc10.cv OMA.E634Exc10Comp.amb hmem)
    · exact Or.imp_right Or.inl (hgoal_of_S OMA.E634Exc10Comp.ks8 (fun k hk => by
        simp [OMA.E634Exc10Comp.ks8] at hk; rcases hk with rfl | rfl <;> decide) hS)
  · rcases OMA.E634Exc10.cg OMA.E634Exc10Comp.anp OMA.E634Exc10Comp.aml
        OMA.E634Exc10Comp.abx aS (haS1 0) hσ01 hσ12 haS_sum haS_gcd with hmem | hS
    · exact hgoal_of_exc OMA.E634Exc10Comp.ama (fun k hk => by
        simp [OMA.E634Exc10Comp.ama] at hk; subst hk; decide)
        (OMA.E634Exc10.cv OMA.E634Exc10Comp.akt hmem)
    · exact Or.imp_right Or.inl (hgoal_of_S OMA.E634Exc10Comp.anp (fun k hk => by
        simp [OMA.E634Exc10Comp.anp] at hk; rcases hk with rfl | rfl <;> decide) hS)
  · rcases OMA.E634Exc10.cg OMA.E634Exc10Comp.ano OMA.E634Exc10Comp.amk
        OMA.E634Exc10Comp.abw aS (haS1 0) hσ01 hσ12 haS_sum haS_gcd with hmem | hS
    · exact hgoal_of_exc OMA.E634Exc10Comp.alz (fun k hk => by
        simp [OMA.E634Exc10Comp.alz] at hk; subst hk; decide)
        (OMA.E634Exc10.cv OMA.E634Exc10Comp.aks hmem)
    · exact Or.imp_right Or.inl (hgoal_of_S OMA.E634Exc10Comp.ano (fun k hk => by
        simp [OMA.E634Exc10Comp.ano] at hk; rcases hk with rfl | rfl <;> decide) hS)
  · rcases OMA.E634Exc10.cg OMA.E634Exc10Comp.ann OMA.E634Exc10Comp.amj
        OMA.E634Exc10Comp.abv aS (haS1 0) hσ01 hσ12 haS_sum haS_gcd with hmem | hS
    · exact hgoal_of_exc OMA.E634Exc10Comp.aly (fun k hk => by
        simp [OMA.E634Exc10Comp.aly] at hk; rcases hk with rfl | rfl <;> decide)
        (OMA.E634Exc10.cv OMA.E634Exc10Comp.akr hmem)
    · exact Or.imp_right Or.inl (hgoal_of_S OMA.E634Exc10Comp.ann (fun k hk => by
        simp [OMA.E634Exc10Comp.ann] at hk; rcases hk with rfl | rfl | rfl <;> decide) hS)
  · rcases OMA.E634Exc10.cg OMA.E634Exc10Comp.anm OMA.E634Exc10Comp.ami
        OMA.E634Exc10Comp.abu aS (haS1 0) hσ01 hσ12 haS_sum haS_gcd with hmem | hS
    · exact hgoal_of_exc OMA.E634Exc10Comp.alx (fun k hk => by
        simp [OMA.E634Exc10Comp.alx] at hk; rcases hk with rfl | rfl | rfl <;> decide)
        (OMA.E634Exc10.cv OMA.E634Exc10Comp.akq hmem)
    · exact Or.imp_right Or.inl (hgoal_of_S OMA.E634Exc10Comp.anm (fun k hk => by
        simp [OMA.E634Exc10Comp.anm] at hk; rcases hk with rfl | rfl | rfl | rfl <;> decide) hS)
  · rcases OMA.E634Exc10.cg OMA.E634Exc10Comp.anl OMA.E634Exc10Comp.amh
        OMA.E634Exc10Comp.abt aS (haS1 0) hσ01 hσ12 haS_sum haS_gcd with hmem | hS
    · exact hgoal_of_exc OMA.E634Exc10Comp.alw (fun k hk => by
        simp [OMA.E634Exc10Comp.alw] at hk; rcases hk with rfl | rfl | rfl <;> decide)
        (OMA.E634Exc10.cv OMA.E634Exc10Comp.akp hmem)
    · exact Or.imp_right Or.inl (hgoal_of_S OMA.E634Exc10Comp.anl (fun k hk => by
        simp [OMA.E634Exc10Comp.anl] at hk; rcases hk with rfl | rfl | rfl | rfl <;> decide) hS)
  · rcases OMA.E634Exc10.cg OMA.E634Exc10Comp.anj OMA.E634Exc10Comp.amg
        OMA.E634Exc10Comp.abr aS (haS1 0) hσ01 hσ12 haS_sum haS_gcd with hmem | hS
    · exact hgoal_of_exc OMA.E634Exc10Comp.alv (fun k hk => by
        simp [OMA.E634Exc10Comp.alv] at hk; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
        (OMA.E634Exc10.cv OMA.E634Exc10Comp.ako hmem)
    · exact Or.imp_right Or.inl (hgoal_of_S OMA.E634Exc10Comp.anj (fun k hk => by
        simp [OMA.E634Exc10Comp.anj] at hk; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide) hS)
