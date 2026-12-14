import OMAReductions.R_erdos_634_R1_H2_R1_H1_R1_H2_R1
import Mathlib
abbrev Fs:=Finset
abbrev Zm:=ZMod
abbrev Ms:=Multiset
namespace OMA.R_erdos_634_R1_H2_R1_H1_R1_H2_R1_H1_R1
def H1 : Prop:=∀ (p : ℕ),p.Prime->3 < p->∀ (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (Ts : Fin p->Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))),(∀ i j,Congruent (Ts i).points (Ts j).points)->Pairwise (fun i j=>Disjoint (Ts i).interior (Ts j).interior)->⋃ i,(Ts i).closedInterior = T.closedInterior->∀ t : Fin p,∀ A B L : Fin 3->ℝ,(∀ k,A k = EuclideanGeometry.angle (T.points (k + 1)) (T.points k) (T.points (k + 2)))->(∀ k,B k = EuclideanGeometry.angle ((Ts t).points (k + 1)) ((Ts t).points k) ((Ts t).points (k + 2)))->(∀ k,L k = dist ((Ts t).points (k + 1)) ((Ts t).points (k + 2)))->(∀ k,A k = Real.pi / 3)->∀ α a b c : ℝ,(¬ ∃ q : ℚ,α = q * Real.pi)->(∃ σ : Equiv.Perm (Fin 3),B ∘ σ = ![α,2 * Real.pi / 3 - α,Real.pi / 3] /\ L ∘ σ = ![a,b,c])->(∀ r m n : ℕ,0 < r->(r : ℝ) * a ≠ m * b + n * c)->False
def H2 : Prop:=∀ (p : ℕ),p.Prime->3 < p->∀ (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (Ts : Fin p->Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))),(∀ i j,Congruent (Ts i).points (Ts j).points)->Pairwise (fun i j=>Disjoint (Ts i).interior (Ts j).interior)->⋃ i,(Ts i).closedInterior = T.closedInterior->∀ t : Fin p,∀ A B L : Fin 3->ℝ,(∀ k,A k = EuclideanGeometry.angle (T.points (k + 1)) (T.points k) (T.points (k + 2)))->(∀ k,B k = EuclideanGeometry.angle ((Ts t).points (k + 1)) ((Ts t).points k) ((Ts t).points (k + 2)))->(∀ k,L k = dist ((Ts t).points (k + 1)) ((Ts t).points (k + 2)))->(∀ k,A k = Real.pi / 3)->∀ α a b c : ℝ,(¬ ∃ q : ℚ,α = q * Real.pi)->(∃ σ : Equiv.Perm (Fin 3),B ∘ σ = ![α,2 * Real.pi / 3 - α,Real.pi / 3] /\ L ∘ σ = ![a,b,c])->(∃ m n : ℕ,0 < m /\ 0 < n /\ (m : ℝ) * a = n * b)->¬ (∃ m n : ℕ,0 < m /\ 0 < n /\ (m : ℝ) * a = n * c)->False
theorem qH {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) {r p q : ℕ} (hr : 0 < r)
    (e1 : (r : ℝ) * a = p * b + q * c) {r' p' q' : ℕ} (hr' : 0 < r')
    (e2 : (r' : ℝ) * b = p' * a + q' * c) : ∃ m n : ℕ,0 < m /\ 0 < n /\ (m : ℝ) * a = n * b:=by
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq
    rcases Nat.eq_zero_or_pos p with hp | hp
    · subst hp
      have : (0 : ℝ) < r * a:=mul_pos (by exact_mod_cast hr) ha
      have e0 : (r : ℝ) * a = 0:=by rw [e1]; simp
      linarith
    · exact ⟨r,p,hr,hp,by simpa using e1⟩
  rcases Nat.eq_zero_or_pos q' with hq' | hq'
  · subst hq'
    rcases Nat.eq_zero_or_pos p' with hp' | hp'
    · subst hp'
      have : (0 : ℝ) < r' * b:=mul_pos (by exact_mod_cast hr') hb
      have e0 : (r' : ℝ) * b = 0:=by rw [e2]; simp
      linarith
    · exact ⟨p',r',hp',hr',by simpa using e2.symm⟩
  refine ⟨q * p' + q' * r,q * r' + q' * p,Nat.add_pos_right _ (Nat.mul_pos hq' hr),
    Nat.add_pos_left (Nat.mul_pos hq hr') _,?_⟩
  push_cast
  linear_combination (q' : ℝ) * e1 - (q : ℝ) * e2
theorem pm {x y z : ℝ} (h1 : ∃ m n : ℕ,0 < m /\ 0 < n /\ (m : ℝ) * x = n * y) (h2 : ∃ m n : ℕ,0 < m /\ 0 < n /\ (m : ℝ) * y = n * z) : ∃ m n : ℕ,0 < m /\ 0 < n /\ (m : ℝ) * x = n * z:=by
  obtain ⟨p,q,hp,hq,e1⟩:=h1
  obtain ⟨p',q',hp',hq',e2⟩:=h2
  refine ⟨p * p',q * q',Nat.mul_pos hp hp',Nat.mul_pos hq hq',?_⟩
  push_cast
  linear_combination (p' : ℝ) * e1 + (q : ℝ) * e2
theorem qG {x y : ℝ} (h : ∃ m n : ℕ,0 < m /\ 0 < n /\ (m : ℝ) * x = n * y) : ∃ m n : ℕ,0 < m /\ 0 < n /\ (m : ℝ) * y = n * x:=by
  obtain ⟨p,q,hp,hq,e⟩:=h
  exact ⟨q,p,hq,hp,e.symm⟩
theorem po {B L : Fin 3->ℝ} {σ : Equiv.Perm (Fin 3)} {x y z a b c : ℝ} (h1 : B ∘ σ = ![x,y,z])
    (h2 : L ∘ σ = ![a,b,c]) :
    B ∘ (σ * Equiv.swap (0 : Fin 3) 1) = ![y,x,z] /\ L ∘ (σ * Equiv.swap (0 : Fin 3) 1) = ![b,a,c]:=by
  have a0 : B (σ 0) = x:=by simpa using congrFun h1 0
  have a1 : B (σ 1) = y:=by simpa using congrFun h1 1
  have a2 : B (σ 2) = z:=by simpa using congrFun h1 2
  have b0 : L (σ 0) = a:=by simpa using congrFun h2 0
  have b1 : L (σ 1) = b:=by simpa using congrFun h2 1
  have b2 : L (σ 2) = c:=by simpa using congrFun h2 2
  refine ⟨?_,?_⟩ <;> funext k <;> fin_cases k <;> simp [Equiv.Perm.mul_apply,Equiv.swap_apply_def,a0,a1,a2,b0,b1,b2]
theorem main : H1->H2->OMA.R_erdos_634_R1_H2_R1_H1_R1_H2_R1.H1:=
  by
  intro h1 h3 p hp h3p T Ts hc hd hu t A B L hA hB hL hEq α a b c hα hT ha hb
  obtain ⟨σ,hσ1,hσ2⟩:=hT
  have n1 : ¬ (∀ r m n : ℕ,0 < r->(r : ℝ) * a ≠ m * b + n * c):=fun h=>h1 p hp h3p T Ts hc hd hu t A B L hA hB hL hEq α a b c hα ⟨σ,hσ1,hσ2⟩ h
  have hα' : ¬ ∃ q : ℚ,2 * Real.pi / 3 - α = q * Real.pi:=fun ⟨q,hq⟩=>
    hα ⟨2 / 3 - q,by push_cast; linarith⟩
  obtain ⟨s1,s2⟩:=po hσ1 hσ2
  have n2 : ¬ (∀ r m n : ℕ,0 < r->(r : ℝ) * b ≠ m * a + n * c):=fun h=>h1 p hp h3p T Ts hc hd hu t A B L hA hB hL hEq (2 * Real.pi / 3 - α) b a c hα'
    ⟨σ * Equiv.swap (0 : Fin 3) 1,by rw [s1,sub_sub_cancel],s2⟩ h
  simp only [not_forall,not_not,exists_prop] at n1 n2
  obtain ⟨r,m,n,hr,e1⟩:=n1
  obtain ⟨r',m',n',hr',e2⟩:=n2
  have hab:=qH ha hb hr e1 hr' e2
  have hac : ∃ m n : ℕ,0 < m /\ 0 < n /\ (m : ℝ) * a = n * c:=by
    by_contra hac
    exact h3 p hp h3p T Ts hc hd hu t A B L hA hB hL hEq α a b c hα ⟨σ,hσ1,hσ2⟩ hab hac
  exact ⟨hac,pm (qG hab) hac⟩
end OMA.R_erdos_634_R1_H2_R1_H1_R1_H2_R1_H1_R1
namespace OMACombCase1
section
open scoped ENNReal
namespace Erdos634.Geometry
open MeasureTheory Set
abbrev aa : Type:=EuclideanSpace ℝ (Fin 2)
structure Tri where
  pts : Fin 3->aa
  indep : AffineIndependent ℝ pts
namespace Tri
def carrier (T : Tri) : Set aa:=convexHull ℝ (Set.range T.pts)
theorem convex (T : Tri) : Convex ℝ T.carrier:=convex_convexHull ℝ _
theorem isCompact (T : Tri) : IsCompact T.carrier:=
  (Set.finite_range _).isCompact_convexHull ℝ
theorem measurableSet (T : Tri) : MeasurableSet T.carrier:=T.isCompact.measurableSet
theorem nullMeasurableSet (T : Tri) : NullMeasurableSet T.carrier volume:=
  T.measurableSet.nullMeasurableSet
theorem volume_frontier (T : Tri) : volume (frontier T.carrier) = 0:=
  T.convex.addHaar_frontier volume
theorem affineSpan_eq_top (T : Tri) : affineSpan ℝ T.carrier = ⊤:=by
  have h : affineSpan ℝ T.carrier = affineSpan ℝ (Set.range T.pts):=
    affineSpan_convexHull _
  rw [h]
  exact T.indep.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)
theorem interior_nonempty (T : Tri) : (interior T.carrier).Nonempty:=
  T.convex.interior_nonempty_iff_affineSpan_eq_top.mpr T.affineSpan_eq_top
end Tri
structure Dissection (N : ℕ) where
  target : Tri
  tile : Fin N->Tri
  covers : (⋃ i,(tile i).carrier) = target.carrier
  interiors_disjoint :
    Pairwise fun i j=>Disjoint (interior (tile i).carrier) (interior (tile j).carrier)
namespace Dissection
variable {N : ℕ}
end Dissection
noncomputable def cornerAngle (p q r : aa) : ℝ:=
  EuclideanGeometry.angle (V:=aa) p q r
noncomputable def Tri.basis (T : Tri) : AffineBasis (Fin 3) ℝ aa:=
  AffineBasis.mk T.pts T.indep (by
    have:=T.affineSpan_eq_top
    rwa [Tri.carrier,affineSpan_convexHull] at this)
theorem Tri.carrier_eq_nonneg_coord (T : Tri) :
    T.carrier = {y | ∀ i,0 ≤ T.basis.coord i y}:=by
  have h : Set.range T.pts = Set.range (T.basis : Fin 3->aa):=rfl
  rw [Tri.carrier,h]
  exact T.basis.convexHull_eq_nonneg_coord
theorem Tri.inter_ball_eq_halfplane (T : Tri) (k : Fin 3) {x : aa}
    (h1 : 0 < T.basis.coord (k + 1) x) (h2 : 0 < T.basis.coord (k + 2) x) :
    ∃ r > 0,T.carrier ∩ Metric.ball x r
           = {y | 0 ≤ T.basis.coord k y} ∩ Metric.ball x r:=by
  have eS : ∀ j i : Fin 3,i = j \/ i = j + 1 \/ i = j + 2:=by decide
  have hc1 : Continuous (T.basis.coord (k + 1)):=AffineMap.continuous_of_finiteDimensional _
  have hc2 : Continuous (T.basis.coord (k + 2)):=AffineMap.continuous_of_finiteDimensional _
  have bE : IsOpen {y | 0 < T.basis.coord (k + 1) y /\ 0 < T.basis.coord (k + 2) y}:=
    (isOpen_lt continuous_const hc1).inter (isOpen_lt continuous_const hc2)
  obtain ⟨r,hr,hball⟩:=Metric.isOpen_iff.mp bE x ⟨h1,h2⟩
  refine ⟨r,hr,?_⟩
  ext y
  simp only [Set.mem_inter_iff,Set.mem_setOf_eq,T.carrier_eq_nonneg_coord]
  constructor
  · rintro ⟨hy,hyb⟩; exact ⟨hy k,hyb⟩
  · rintro ⟨hyk,hyb⟩
    refine ⟨fun i=>?_,hyb⟩
    obtain ⟨hp1,hp2⟩:=hball hyb
    rcases eS k i with rfl | rfl | rfl
    · exact hyk
    · exact hp1.le
    · exact hp2.le
theorem Tri.ball_subset_of_pos (T : Tri) {x : aa}
    (ag : ∀ i,0 < T.basis.coord i x) :
    ∃ r > 0,Metric.ball x r ⊆ T.carrier:=by
  have bE : IsOpen {y : aa | ∀ i,0 < T.basis.coord i y}:=by
    have : {y : aa | ∀ i,0 < T.basis.coord i y} = ⋂ i,{y | 0 < T.basis.coord i y}:=by
      ext y; simp [Set.mem_iInter]
    rw [this]
    exact isOpen_iInter_of_finite fun i=>
      isOpen_lt continuous_const (AffineMap.continuous_of_finiteDimensional _)
  obtain ⟨r,hr,hball⟩:=Metric.isOpen_iff.mp bE x ag
  refine ⟨r,hr,fun y hy=>?_⟩
  rw [T.carrier_eq_nonneg_coord]
  exact fun i=>(hball hy i).le
theorem Tri.ball_disjoint_of_neg (T : Tri) {x : aa} {k : Fin 3}
    (bf : T.basis.coord k x < 0) :
    ∃ r > 0,Metric.ball x r ∩ T.carrier = ∅:=by
  have bE : IsOpen {y : aa | T.basis.coord k y < 0}:=
    isOpen_lt (AffineMap.continuous_of_finiteDimensional _) continuous_const
  obtain ⟨r,hr,hball⟩:=Metric.isOpen_iff.mp bE x bf
  refine ⟨r,hr,Set.eq_empty_iff_forall_notMem.mpr ?_⟩
  rintro y ⟨hy1,hy2⟩
  rw [T.carrier_eq_nonneg_coord] at hy2
  exact absurd (hy2 k) (not_le.mpr (hball hy1))
theorem aR (L : aa →ₗ[ℝ] ℝ) (hL : L ≠ 0) (r : ℝ) :
    2 * volume ({v : aa | 0 ≤ L v} ∩ Metric.ball 0 r) = volume (Metric.ball (0 : aa) r):=by
  classical
  have gJ : Continuous L:=L.continuous_of_finiteDimensional
  set A : Set aa:={v | 0 ≤ L v} ∩ Metric.ball 0 r with hAdef
  set B : Set aa:={v | L v ≤ 0} ∩ Metric.ball 0 r with hBdef
  have lR : MeasurableSet B:=
    ((isClosed_le gJ continuous_const).measurableSet).inter Metric.isOpen_ball.measurableSet
  have hBA : B = (fun v : aa=>(-1 : ℝ) • v) ⁻¹' A:=by
    ext v
    simp only [hAdef,hBdef,Set.mem_preimage,Set.mem_inter_iff,Set.mem_setOf_eq,
      Metric.mem_ball,dist_zero_right,neg_one_smul,map_neg,norm_neg,neg_nonneg]
  have mT : volume B = volume A:=by
    rw [hBA,Measure.addHaar_preimage_smul volume (by norm_num : (-1 : ℝ) ≠ 0)]
    simp
  have jz : A ∪ B = Metric.ball (0 : aa) r:=by
    ext v
    constructor
    · rintro (⟨_,h⟩ | ⟨_,h⟩) <;> exact h
    · intro hv
      rcases le_total (0 : ℝ) (L v) with h | h
      · exact Or.inl ⟨h,hv⟩
      · exact Or.inr ⟨h,hv⟩
  have dg : LinearMap.ker L ≠ ⊤:=fun h=>hL (LinearMap.ker_eq_top.mp h)
  have lN : volume (A ∩ B) = 0:=by
    refine measure_mono_null (fun v hv=>?_) (Measure.addHaar_submodule volume _ dg)
    exact le_antisymm hv.2.1 hv.1.1
  have hie:=measure_union_add_inter (μ:=volume) A lR
  rw [jz,lN,mT,add_zero] at hie
  rw [hie,two_mul]
theorem aK (g : aa →ᵃ[ℝ] ℝ) (hL : g.linear ≠ 0)
    {x : aa} (hx : g x = 0) (r : ℝ) :
    2 * volume ({y : aa | 0 ≤ g y} ∩ Metric.ball x r) = volume (Metric.ball x r):=by
  have hg : ∀ v : aa,g (x + v) = g.linear v:=by
    intro v
    have h:=g.map_vadd x v
    simpa [add_comm,hx] using h
  have fy : (fun v : aa=>x + v) ⁻¹' Metric.ball x r = Metric.ball 0 r:=by
    ext v; simp [Metric.mem_ball,dist_eq_norm,dist_zero_right]
  have fw : (fun v : aa=>x + v) ⁻¹' ({y : aa | 0 ≤ g y} ∩ Metric.ball x r)
            = {v : aa | 0 ≤ g.linear v} ∩ Metric.ball 0 r:=by
    rw [Set.preimage_inter,fy]
    congr 1
    ext v; simp only [Set.mem_preimage,Set.mem_setOf_eq,hg]
  calc 2 * volume ({y : aa | 0 ≤ g y} ∩ Metric.ball x r)
      = 2 * volume ((fun v : aa=>x + v) ⁻¹' ({y : aa | 0 ≤ g y} ∩ Metric.ball x r)):=by
        rw [measure_preimage_add]
    _ = 2 * volume ({v : aa | 0 ≤ g.linear v} ∩ Metric.ball 0 r):=by rw [fw]
    _ = volume (Metric.ball (0 : aa) r):=aR _ hL r
    _ = volume (Metric.ball x r):=by rw [← fy,measure_preimage_add]
theorem Tri.coord_linear_ne_zero (T : Tri) (k : Fin 3) : (T.basis.coord k).linear ≠ 0:=by
  intro h
  have hne : ∀ j : Fin 3,j ≠ j + 1:=by decide
  have e1 : T.basis.coord k (T.pts k) = 1:=T.basis.coord_apply_eq k
  have e2 : T.basis.coord k (T.pts (k + 1)) = 0:=T.basis.coord_apply_ne (hne k)
  have kh : T.basis.coord k (T.pts k) - T.basis.coord k (T.pts (k + 1)) = 0:=by
    have hv:=(T.basis.coord k).linearMap_vsub (T.pts k) (T.pts (k + 1))
    rw [h] at hv
    simpa using hv.symm
  rw [e1,e2] at kh
  norm_num at kh
theorem cm {A B : Set aa} {x : aa} {r : ℝ}
    (h : A ∩ Metric.ball x r = B ∩ Metric.ball x r) {r' : ℝ} (hr' : r' ≤ r) :
    A ∩ Metric.ball x r' = B ∩ Metric.ball x r':=by
  have aE : Metric.ball x r' ⊆ Metric.ball x r:=Metric.ball_subset_ball hr'
  ext y
  simp only [Set.mem_inter_iff]
  constructor
  · rintro ⟨hy,hb⟩; exact ⟨((Set.ext_iff.mp h y).mp ⟨hy,aE hb⟩).1,hb⟩
  · rintro ⟨hy,hb⟩; exact ⟨((Set.ext_iff.mp h y).mpr ⟨hy,aE hb⟩).1,hb⟩
theorem Tri.volume_inter_ball_edge (T : Tri) (k : Fin 3) {x : aa}
    (h0 : T.basis.coord k x = 0)
    (h1 : 0 < T.basis.coord (k + 1) x) (h2 : 0 < T.basis.coord (k + 2) x) :
    ∃ r > 0,∀ r',0 < r'->r' ≤ r->
      2 * volume (T.carrier ∩ Metric.ball x r') = volume (Metric.ball x r'):=by
  obtain ⟨r,hr,hEq⟩:=T.inter_ball_eq_halfplane k h1 h2
  refine ⟨r,hr,fun r' _ hle=>?_⟩
  rw [cm hEq hle]
  exact aK (T.basis.coord k) (T.coord_linear_ne_zero k) h0 r'
theorem Tri.volume_inter_ball_interior (T : Tri) {x : aa}
    (ag : ∀ i,0 < T.basis.coord i x) :
    ∃ r > 0,∀ r',0 < r'->r' ≤ r->
      volume (T.carrier ∩ Metric.ball x r') = volume (Metric.ball x r'):=by
  obtain ⟨r,hr,aE⟩:=T.ball_subset_of_pos ag
  refine ⟨r,hr,fun r' _ hle=>?_⟩
  congr 1
  exact Set.inter_eq_self_of_subset_right
    (fun y hy=>aE (Metric.ball_subset_ball hle hy))
theorem Tri.volume_inter_ball_exterior (T : Tri) {x : aa} {k : Fin 3}
    (bf : T.basis.coord k x < 0) :
    ∃ r > 0,∀ r',0 < r'->r' ≤ r->
      volume (T.carrier ∩ Metric.ball x r') = 0:=by
  obtain ⟨r,hr,ak⟩:=T.ball_disjoint_of_neg bf
  refine ⟨r,hr,fun r' _ hle=>?_⟩
  have : T.carrier ∩ Metric.ball x r' = ∅:=by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro y ⟨hy1,hy2⟩
    have : y ∈ Metric.ball x r ∩ T.carrier:=⟨Metric.ball_subset_ball hle hy2,hy1⟩
    rw [ak] at this
    exact this
  rw [this,measure_empty]
theorem Tri.eq_vertex_of_two_coords_zero (T : Tri) {x : aa} {j k : Fin 3} (hjk : j ≠ k)
    (hj : T.basis.coord j x = 0) (hk : T.basis.coord k x = 0) :
    ∃ m,x = T.pts m:=by
  classical
  have key : ∀ u v : Fin 3,u ≠ v->
      ∃ m : Fin 3,m ≠ u /\ m ≠ v /\ ∀ b : Fin 3,b ≠ m->b = u \/ b = v:=by decide
  obtain ⟨m,hmj,hmk,aW⟩:=key j k hjk
  have cu : ∀ b : Fin 3,b ≠ m->T.basis.coord b x = 0:=by
    intro b hb; rcases aW b hb with rfl | rfl
    · exact hj
    · exact hk
  have hm : T.basis.coord m x = 1:=by
    rw [← T.basis.sum_coord_apply_eq_one x]
    exact (Finset.sum_eq_single_of_mem m (Finset.mem_univ m)
      (fun b _ hb=>cu b hb)).symm
  refine ⟨m,T.basis.ext_elem (fun i=>?_)⟩
  by_cases hi : i = m
  · rw [hi,hm]; exact (T.basis.coord_apply_eq m).symm
  · rw [cu i hi]; exact (T.basis.coord_apply_ne hi).symm
theorem Tri.classify (T : Tri) {x : aa} (hx : ∀ k,x ≠ T.pts k) :
    (∀ i,0 < T.basis.coord i x)
  \/ (∃ k,T.basis.coord k x = 0 /\ ∀ j,j ≠ k->0 < T.basis.coord j x)
  \/ (∃ k,T.basis.coord k x < 0):=by
  classical
  by_cases bf : ∃ k,T.basis.coord k x < 0
  · exact Or.inr (Or.inr bf)
  push_neg at bf
  by_cases ag : ∀ i,0 < T.basis.coord i x
  · exact Or.inl ag
  push_neg at ag
  obtain ⟨k,hk⟩:=ag
  have hk0 : T.basis.coord k x = 0:=le_antisymm hk (bf k)
  refine Or.inr (Or.inl ⟨k,hk0,fun j hj=>?_⟩)
  rcases (bf j).lt_or_eq with h | h
  · exact h
  ·
    exact absurd (T.eq_vertex_of_two_coords_zero hj h.symm hk0) (by
      rintro ⟨m,rfl⟩; exact hx m rfl)
theorem bV {N : ℕ} (hN : 0 < N) (f : Fin N->ℝ) (hf : ∀ i,0 < f i) :
    ∃ r > 0,∀ i,r ≤ f i:=by
  have hne : (Finset.univ : Fs (Fin N)).Nonempty:=⟨⟨0,hN⟩,Finset.mem_univ _⟩
  refine ⟨Finset.univ.inf' hne f,?_,fun i=>Finset.inf'_le _ (Finset.mem_univ i)⟩
  rw [gt_iff_lt,Finset.lt_inf'_iff]
  exact fun i _=>hf i
noncomputable def Tri.det (T : Tri) : ℝ:=
  (T.pts 1 - T.pts 0) 0 * (T.pts 2 - T.pts 0) 1 - (T.pts 1 - T.pts 0) 1 * (T.pts 2 - T.pts 0) 0
def ae (u v : aa) : ℝ:=u 0 * v 1 - u 1 * v 0
@[simp] theorem cross_neg_left (u v : aa) : ae (-u) v = - ae u v:=by
  simp only [ae]; simp; ring
@[simp] theorem cross_self (u : aa) : ae u u = 0:=by simp only [ae]; ring
@[simp] theorem cross_zero_right (u : aa) : ae u 0 = 0:=by simp only [ae]; simp
theorem bj (u v w : aa) : ae u (v + w) = ae u v + ae u w:=by
  simp only [ae]; simp; ring
theorem am (t : ℝ) (u v : aa) : ae u (t • v) = t * ae u v:=by
  simp only [ae]; simp; ring
theorem dj {n : ℕ} (u : aa) (g : Fin n->aa) :
    ae u (∑ i,g i) = ∑ i,ae u (g i):=by
  classical
  induction n with
  | zero => simp
  | succ m ih => 
      rw [Fin.sum_univ_castSucc,bj,ih,Fin.sum_univ_castSucc]
theorem Tri.det_cyclic (T : Tri) (k : Fin 3) :
    ae (T.pts (k + 1) - T.pts k) (T.pts (k + 2) - T.pts k) = T.det:=by
  fin_cases k <;> simp [ae,Tri.det] <;> ring
theorem Tri.coord_mul_det (T : Tri) (k : Fin 3) (y : aa) :
    T.basis.coord (k + 2) y * T.det = ae (T.pts (k + 1) - T.pts k) (y - T.pts k):=by
  have hsum : ∑ i,T.basis.coord i y = 1:=T.basis.sum_coord_apply_eq_one y
  have hy : ∑ i,T.basis.coord i y • T.pts i = y:=T.basis.linear_combination_coord_eq_self y
  have di : y - T.pts k = ∑ i,T.basis.coord i y • (T.pts i - T.pts k):=by
    simp only [smul_sub,Finset.sum_sub_distrib,hy,← Finset.sum_smul,hsum,one_smul]
  rw [di,dj]
  have hk : ae (T.pts (k + 1) - T.pts k) (T.pts k - T.pts k) = 0:=by simp
  have hk1 : ae (T.pts (k + 1) - T.pts k) (T.pts (k + 1) - T.pts k) = 0:=cross_self _
  have hk2:=T.det_cyclic k
  have eS : ∀ j : Fin 3,j = k \/ j = k + 1 \/ j = k + 2:=by
    have : ∀ u v : Fin 3,v = u \/ v = u + 1 \/ v = u + 2:=by decide
    exact fun j=>this k j
  rw [Finset.sum_eq_single (k + 2)]
  · rw [am,hk2]
  · intro j _ hj
    rcases eS j with rfl | rfl | rfl
    · rw [am,hk,mul_zero]
    · rw [am,hk1,mul_zero]
    · exact absurd rfl hj
  · intro h; exact absurd (Finset.mem_univ _) h
theorem Tri.det_ne_zero (T : Tri) : T.det ≠ 0:=by
  intro h
  have aW : ∀ w : aa,ae (T.pts 1 - T.pts 0) w = 0:=by
    intro w
    have hid:=T.coord_mul_det 0 (T.pts 0 + w)
    simp only [h,mul_zero,add_sub_cancel_left] at hid
    exact hid.symm
  have h0 : (T.pts 1 - T.pts 0) 0 = 0:=by
    have hw:=aW (EuclideanSpace.single 1 (1 : ℝ))
    simpa [ae] using hw
  have h1 : (T.pts 1 - T.pts 0) 1 = 0:=by
    have hw:=aW (EuclideanSpace.single 0 (1 : ℝ))
    simp [ae] at hw
    simp only [PiLp.sub_apply]
    linarith
  have cu : T.pts 1 - T.pts 0 = 0:=by
    ext i; fin_cases i
    · simpa using h0
    · simpa using h1
  have hne : (0 : Fin 3) ≠ 1:=by decide
  exact hne (T.indep.injective (sub_eq_zero.mp cu).symm)
noncomputable def crossL (u : aa) : aa →ₗ[ℝ] ℝ where
  toFun:=ae u
  map_add':=bj u
  map_smul':=fun t v=>am t u v
@[simp] theorem crossL_apply (u v : aa) : crossL u v = ae u v:=rfl
end Erdos634.Geometry
end
section
namespace Erdos634.Geometry
open MeasureTheory Set
theorem dk (u a b : aa) : ae u (a - b) = ae u a - ae u b:=by
  simp only [ae,PiLp.sub_apply]; ring
theorem bL (t : ℝ) (u v : aa) : ae (t • u) v = t * ae u v:=by
  simp only [ae,PiLp.smul_apply,smul_eq_mul]; ring
theorem dJ {a b : aa} (ha : a ≠ 0) (h : ae a b = 0) :
    ∃ τ : ℝ,b = τ • a:=by
  have lk : a 0 ≠ 0 \/ a 1 ≠ 0:=by
    by_contra hc
    push_neg at hc
    exact ha (by ext i; fin_cases i <;> simp [hc.1,hc.2])
  simp only [ae] at h
  rcases lk with h0 | h1
  · refine ⟨b 0 / a 0,?_⟩
    have ou : b 0 = b 0 / a 0 * a 0:=by field_simp
    have ot : b 1 = b 0 / a 0 * a 1:=by field_simp; linear_combination h
    ext i
    fin_cases i
    · simpa [smul_eq_mul] using ou
    · simpa [smul_eq_mul] using ot
  · refine ⟨b 1 / a 1,?_⟩
    have ou : b 0 = b 1 / a 1 * a 0:=by field_simp; linear_combination -h
    have ot : b 1 = b 1 / a 1 * a 1:=by field_simp
    ext i
    fin_cases i
    · simpa [smul_eq_mul] using ou
    · simpa [smul_eq_mul] using ot
theorem dq {x v : aa} (hv : v ≠ 0) {r : ℝ} (hr : 0 < r) :
    x + (r / (2 * ‖v‖)) • v ∈ Metric.ball x r /\ 0 < r / (2 * ‖v‖):=by
  have kX : 0 < ‖v‖:=norm_pos_iff.mpr hv
  have dm : 0 < r / (2 * ‖v‖):=by positivity
  refine ⟨?_,dm⟩
  rw [Metric.mem_ball,dist_eq_norm]
  have hxy : x + (r / (2 * ‖v‖)) • v - x = (r / (2 * ‖v‖)) • v:=by abel
  rw [hxy,norm_smul,Real.norm_eq_abs,abs_of_pos dm]
  have mU : r / (2 * ‖v‖) * ‖v‖ = r / 2:=by field_simp
  rw [mU]; linarith
theorem Tri.interior_coord_pos (T : Tri) {y : aa} (hy : y ∈ interior T.carrier) :
    ∀ j,0 < T.basis.coord j y:=by
  intro j
  have hnn : 0 ≤ T.basis.coord j y:=by
    have ay:=interior_subset hy
    rw [T.carrier_eq_nonneg_coord] at ay
    exact ay j
  rcases hnn.lt_or_eq with h | h
  · exact h
  · exfalso
    obtain ⟨r,hr,hball⟩:=Metric.isOpen_iff.mp isOpen_interior y hy
    obtain ⟨w,hw⟩ : ∃ w,(T.basis.coord j).linear w ≠ 0:=by
      by_contra hc
      push_neg at hc
      exact T.coord_linear_ne_zero j (LinearMap.ext fun w=>by simpa using hc w)
    obtain ⟨v,hv⟩ : ∃ v,(T.basis.coord j).linear v < 0:=by
      rcases lt_or_gt_of_ne hw with h' | h'
      · exact ⟨w,h'⟩
      · exact ⟨-w,by rw [map_neg]; linarith⟩
    have jU : v ≠ 0:=by
      rintro rfl
      rw [map_zero] at hv
      exact absurd hv (lt_irrefl 0)
    obtain ⟨ay,dm⟩:=dq (x:=y) jU hr
    have hin : y + (r / (2 * ‖v‖)) • v ∈ T.carrier:=interior_subset (hball ay)
    rw [T.carrier_eq_nonneg_coord] at hin
    have ic : T.basis.coord j (y + (r / (2 * ‖v‖)) • v)
        = (T.basis.coord j).linear ((r / (2 * ‖v‖)) • v) + T.basis.coord j y:=by
      have h1:=(T.basis.coord j).map_vadd y ((r / (2 * ‖v‖)) • v)
      simp only [vadd_eq_add] at h1
      rw [add_comm ((r / (2 * ‖v‖)) • v) y] at h1
      exact h1
    have bf : T.basis.coord j (y + (r / (2 * ‖v‖)) • v) < 0:=by
      rw [ic,map_smul,smul_eq_mul,h.symm,add_zero]
      exact mul_neg_of_pos_of_neg dm hv
    exact absurd (hin j) (not_le.mpr bf)
end Erdos634.Geometry
end
section
open MeasureTheory Set
namespace Erdos634.SectorArea
def bR (θ : ℝ) : Set (ℝ × ℝ):=Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) θ
def sector (θ : ℝ) : Set (ℝ × ℝ):=polarCoord.symm '' bR θ
theorem ew {θ : ℝ} (hθ' : θ < Real.pi) :
    bR θ ⊆ polarCoord.target:=by
  rintro ⟨r,φ⟩ ⟨⟨hr0,hr1⟩,hφ0,hφθ⟩
  exact ⟨hr0,by linarith [Real.pi_pos],by linarith⟩
theorem hJ : ∫⁻ r in Ioo (0:ℝ) 1,ENNReal.ofReal r = ENNReal.ofReal (1/2):=by
  have nm : MeasurableSet (Ioo (0:ℝ) 1):=measurableSet_Ioo
  have cT : IntegrableOn (fun r : ℝ=>r) (Ioo (0:ℝ) 1):=
    (continuous_id.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0:ℝ) 1)] fun r : ℝ=>r:=by
    filter_upwards [ae_restrict_mem nm] with r hr using le_of_lt hr.1
  rw [← ofReal_integral_eq_lintegral_ofReal cT hnn]
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),integral_id]
  norm_num
theorem gi {θ : ℝ} (hθ : 0 ≤ θ) :
    ∫⁻ p in bR θ,ENNReal.ofReal p.1 = ENNReal.ofReal (θ / 2):=by
  have it : (volume : Measure (ℝ × ℝ)).restrict (bR θ)
      = ((volume.restrict (Ioo (0:ℝ) 1)).prod (volume.restrict (Ioo (0:ℝ) θ))):=by
    rw [Measure.prod_restrict,bR,← Measure.volume_eq_prod]
  rw [it,MeasureTheory.lintegral_prod _ (by fun_prop)]
  have oO : ∀ r : ℝ,∫⁻ _ in Ioo (0:ℝ) θ,ENNReal.ofReal r
      = ENNReal.ofReal r * ENNReal.ofReal θ:=by
    intro r
    rw [MeasureTheory.setLIntegral_const,Real.volume_Ioo]
    congr 1
    rw [ENNReal.ofReal_eq_ofReal_iff (by linarith) hθ]
    ring
  simp_rw [oO]
  rw [MeasureTheory.lintegral_mul_const _ (by fun_prop),hJ,
      ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring
theorem volume_sector {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < Real.pi) :
    volume (sector θ) = ENNReal.ofReal (θ / 2):=by
  have aE:=ew hθ'
  have ll : IsOpen (bR θ):=isOpen_Ioo.prod isOpen_Ioo
  have rr : MeasurableSet (bR θ):=ll.measurableSet
  have qQ : MeasurableSet (sector θ):=
    (OpenPartialHomeomorph.isOpen_image_symm_of_subset_target polarCoord ll aE).measurableSet
  have key:=lintegral_comp_polarCoord_symm ((sector θ).indicator (fun _=>(1 : ENNReal)))
  rw [lintegral_indicator qQ,setLIntegral_one] at key
  have hpt : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 • (sector θ).indicator (fun _=>(1 : ENNReal)) (polarCoord.symm p)
        = (bR θ).indicator (fun q=>ENNReal.ofReal q.1) p:=by
    intro p hp
    by_cases hpb : p ∈ bR θ
    · have ay : polarCoord.symm p ∈ sector θ:=mem_image_of_mem _ hpb
      rw [Set.indicator_of_mem ay,Set.indicator_of_mem hpb,smul_eq_mul,mul_one]
    · have cS : polarCoord.symm p ∉ sector θ:=by
        rintro ⟨q,hq,hqp⟩
        exact hpb (polarCoord.symm.injOn (aE hq) hp hqp ▸ hq)
      rw [Set.indicator_of_notMem cS,Set.indicator_of_notMem hpb,smul_zero]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hpt,
    setLIntegral_indicator rr,Set.inter_eq_self_of_subset_left aE,
    gi hθ] at key
  exact key.symm
end Erdos634.SectorArea
end
section
open Set Real
namespace Erdos634.Wedge
def bR (θ : ℝ) : Set (ℝ × ℝ):=Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) θ
def sector (θ : ℝ) : Set (ℝ × ℝ):=polarCoord.symm '' bR θ
theorem lE (r φ : ℝ) : polarCoord.symm (r,φ) = (r * Real.cos φ,r * Real.sin φ):=rfl
theorem ea {θ : ℝ} (hπ : θ < Real.pi) :
    sector θ ⊆ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1}
             ∩ {p : ℝ × ℝ | 0 < p.2}
             ∩ {p : ℝ × ℝ | 0 < Real.sin θ * p.1 - Real.cos θ * p.2}:=by
  rintro _ ⟨⟨r,φ⟩,⟨hr,hφ⟩,rfl⟩
  obtain ⟨hr0,hr1⟩:=hr
  obtain ⟨hφ0,hφθ⟩:=hφ
  have hφπ : φ < Real.pi:=lt_trans hφθ hπ
  have hsinφ : 0 < Real.sin φ:=Real.sin_pos_of_pos_of_lt_pi hφ0 hφπ
  rw [lE]
  simp only [Set.mem_inter_iff,Set.mem_setOf_eq]
  refine ⟨⟨?_,?_⟩,?_⟩
  ·
    have : (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 = r ^ 2:=by
      have:=Real.sin_sq_add_cos_sq φ
      nlinarith [this]
    rw [this]
    nlinarith
  ·
    exact mul_pos hr0 hsinφ
  ·
    have oR : Real.sin θ * (r * Real.cos φ) - Real.cos θ * (r * Real.sin φ)
        = r * Real.sin (θ - φ):=by
      rw [Real.sin_sub]; ring
    rw [oR]
    have : 0 < Real.sin (θ - φ):=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    exact mul_pos hr0 this
theorem fk {x : ℝ} (hlo : -Real.pi < x) (hs : 0 < Real.sin x) : 0 < x:=by
  by_contra h
  simp only [not_lt] at h
  have : Real.sin x ≤ 0:=by
    rcases eq_or_lt_of_le h with rfl | bf
    · simp
    · have h1 : 0 < -x:=by linarith
      have h2 : -x < Real.pi:=by linarith
      have:=Real.sin_pos_of_pos_of_lt_pi h1 h2
      rw [Real.sin_neg] at this; linarith
  linarith
theorem ed {θ : ℝ} (h0 : 0 < θ) (hπ : θ < Real.pi) :
    {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1}
      ∩ {p : ℝ × ℝ | 0 < p.2}
      ∩ {p : ℝ × ℝ | 0 < Real.sin θ * p.1 - Real.cos θ * p.2} ⊆ sector θ:=by
  rintro p ⟨⟨hball,hy⟩,hwedge⟩
  simp only [Set.mem_setOf_eq] at hball hy hwedge
  have pE : p ∈ polarCoord.source:=Or.inr (by simpa using ne_of_gt hy)
  set q:=polarCoord p with hq
  have oN : polarCoord.symm q = p:=polarCoord.left_inv pE
  have hqt : q ∈ polarCoord.target:=polarCoord.map_source pE
  obtain ⟨hr,hφ⟩:=hqt
  simp only [Set.mem_Ioi] at hr
  simp only [Set.mem_Ioo] at hφ
  have hp1 : p.1 = q.1 * Real.cos q.2:=by rw [← oN]; rfl
  have hp2 : p.2 = q.1 * Real.sin q.2:=by rw [← oN]; rfl
  have hsinφ : 0 < Real.sin q.2:=by
    by_contra h
    simp only [not_lt] at h
    rw [hp2] at hy
    nlinarith
  have hφpos : 0 < q.2:=fk hφ.1 hsinφ
  have eR : Real.sin θ * p.1 - Real.cos θ * p.2 = q.1 * Real.sin (θ - q.2):=by
    rw [hp1,hp2,Real.sin_sub]; ring
  have nO : 0 < Real.sin (θ - q.2):=by
    by_contra h
    simp only [not_lt] at h
    rw [eR] at hwedge
    nlinarith
  have hφθ : q.2 < θ:=by
    have:=fk (by linarith [hφ.2]) nO
    linarith
  have qR : q.1 < 1:=by
    have hsq : q.1 ^ 2 = p.1 ^ 2 + p.2 ^ 2:=by
      rw [hp1,hp2]; nlinarith [Real.sin_sq_add_cos_sq q.2]
    nlinarith
  exact ⟨q,⟨⟨hr,qR⟩,⟨hφpos,hφθ⟩⟩,oN⟩
theorem sector_eq_halfplanes {θ : ℝ} (h0 : 0 < θ) (hπ : θ < Real.pi) :
    sector θ = {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1}
             ∩ {p : ℝ × ℝ | 0 < p.2}
             ∩ {p : ℝ × ℝ | 0 < Real.sin θ * p.1 - Real.cos θ * p.2}:=
  Set.Subset.antisymm (ea hπ) (ed h0 hπ)
end Erdos634.Wedge
end
section
open MeasureTheory Set
namespace Erdos634.E2Join
theorem kq (θ : ℝ) : Wedge.sector θ = SectorArea.sector θ:=rfl
theorem er {θ : ℝ} (h0 : 0 < θ) (hπ : θ < Real.pi) :
    volume ({p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1}
          ∩ {p : ℝ × ℝ | 0 < p.2}
          ∩ {p : ℝ × ℝ | 0 < Real.sin θ * p.1 - Real.cos θ * p.2})
      = ENNReal.ofReal (θ / 2):=by
  rw [← Wedge.sector_eq_halfplanes h0 hπ,kq]
  exact SectorArea.volume_sector (le_of_lt h0) hπ
def toPair (p : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ:=
  MeasurableEquiv.finTwoArrow (WithLp.ofLp p)
theorem ec : MeasurePreserving toPair:=
  (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
def wedge (θ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)):=
  toPair ⁻¹' ({p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1}
            ∩ {p : ℝ × ℝ | 0 < p.2}
            ∩ {p : ℝ × ℝ | 0 < Real.sin θ * p.1 - Real.cos θ * p.2})
theorem volume_wedge {θ : ℝ} (h0 : 0 < θ) (hπ : θ < Real.pi) :
    volume (wedge θ) = ENNReal.ofReal (θ / 2):=by
  have bE : IsOpen ({p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1}
      ∩ {p : ℝ × ℝ | 0 < p.2} ∩ {p : ℝ × ℝ | 0 < Real.sin θ * p.1 - Real.cos θ * p.2}):=by
    refine IsOpen.inter (IsOpen.inter ?_ ?_) ?_
    · exact isOpen_lt (by fun_prop) continuous_const
    · exact isOpen_lt continuous_const (by fun_prop)
    · exact isOpen_lt continuous_const (by fun_prop)
  rw [wedge,ec.measure_preimage bE.measurableSet.nullMeasurableSet]
  exact er h0 hπ
end Erdos634.E2Join
end
section
namespace Erdos634.Geometry
open MeasureTheory Set Metric InnerProductGeometry
open scoped RealInnerProductSpace Pointwise
theorem inner_coords (x y : aa) : ⟪x,y⟫ = x 0 * y 0 + x 1 * y 1:=by
  simp only [PiLp.inner_apply,RCLike.inner_apply,starRingEnd_apply,star_trivial,
    Fin.sum_univ_two]
  ring
theorem norm_sq_coords (x : aa) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2:=by
  rw [← real_inner_self_eq_norm_sq,inner_coords]
  ring
theorem az (u v : aa) : ae u v = - ae v u:=by
  simp only [ae]; ring
theorem is (y : aa) : y ∈ Metric.ball (0 : aa) 1 ↔ y 0 ^ 2 + y 1 ^ 2 < 1:=by
  rw [Metric.mem_ball,dist_zero_right,← norm_sq_coords]
  constructor
  · intro h
    nlinarith [norm_nonneg y]
  · intro h
    nlinarith [norm_nonneg y]
noncomputable def rot90 (u : aa) : aa:=
  EuclideanSpace.single 0 (-(u 1)) + EuclideanSpace.single 1 (u 0)
@[simp] theorem rot90_apply0 (u : aa) : rot90 u 0 = -(u 1):=by
  simp [rot90]
@[simp] theorem rot90_apply1 (u : aa) : rot90 u 1 = u 0:=by
  simp [rot90]
noncomputable def frame (u n : aa) : aa →ₗ[ℝ] aa where
  toFun q:=q 0 • u + q 1 • n
  map_add' a b:=by
    show ((a + b) 0) • u + ((a + b) 1) • n = (a 0 • u + a 1 • n) + (b 0 • u + b 1 • n)
    simp only [PiLp.add_apply]
    module
  map_smul' c a:=by
    show ((c • a) 0) • u + ((c • a) 1) • n = c • (a 0 • u + a 1 • n)
    simp only [PiLp.smul_apply,smul_eq_mul]
    module
theorem fE (u n q : aa) (i : Fin 2) :
    frame u n q i = q 0 * u i + q 1 * n i:=by
  show (q 0 • u + q 1 • n) i = _
  simp [PiLp.add_apply,PiLp.smul_apply]
theorem mu (u n : aa) : LinearMap.det (frame u n) = u 0 * n 1 - n 0 * u 1:=by
  classical
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (frame u n),
    Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply,EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply,fE,PiLp.single_apply]
  norm_num
theorem eQ (u v : aa) :
    ⟪u,v⟫ ^ 2 + ae u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2:=by
  rw [inner_coords,norm_sq_coords,norm_sq_coords]
  simp only [ae]
  ring
theorem gr (u v : aa) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    Real.cos (angle u v) = ⟪u,v⟫:=by
  rw [cos_angle,hu,hv]
  norm_num
theorem dA (u v : aa) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (ag : 0 < ae u v) : Real.sin (angle u v) = ae u v:=by
  have h:=sin_angle_mul_norm_mul_norm u v
  rw [hu,hv] at h
  have qY : ⟪u,u⟫ * ⟪v,v⟫ - ⟪u,v⟫ * ⟪u,v⟫ = ae u v ^ 2:=by
    have hl:=eQ u v
    rw [hu,hv] at hl
    have huu : ⟪u,u⟫ = (1:ℝ):=by
      rw [real_inner_self_eq_norm_sq,hu]; norm_num
    have hvv : ⟪v,v⟫ = (1:ℝ):=by
      rw [real_inner_self_eq_norm_sq,hv]; norm_num
    rw [huu,hvv]
    linear_combination - hl
  rw [qY] at h
  rw [Real.sqrt_sq ag.le] at h
  simpa using h
theorem kb (u v : aa) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (ag : 0 < ae u v) : 0 < angle u v /\ angle u v < Real.pi:=by
  have iJ : 0 < Real.sin (angle u v):=by
    rw [dA u v hu hv ag]; exact ag
  constructor
  · rcases (angle_nonneg u v).lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h,Real.sin_zero] at iJ
      exact lt_irrefl 0 iJ
  · rcases (angle_le_pi u v).lt_or_eq with h | h
    · exact h
    · exfalso
      rw [h,Real.sin_pi] at iJ
      exact lt_irrefl 0 iJ
theorem gc (θ : ℝ) (q : aa) :
    q ∈ Erdos634.E2Join.wedge θ ↔
      q 0 ^ 2 + q 1 ^ 2 < 1 /\ 0 < q 1 /\ 0 < Real.sin θ * q 0 - Real.cos θ * q 1:=by
  constructor
  · rintro ⟨⟨h1,h2⟩,h3⟩
    exact ⟨by simpa [pow_two,Erdos634.E2Join.toPair] using h1,h2,h3⟩
  · rintro ⟨h1,h2,h3⟩
    exact ⟨⟨by simpa [pow_two,Erdos634.E2Join.toPair] using h1,h2⟩,h3⟩
theorem gM (u v : aa) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (ag : 0 < ae u v) :
    frame u (rot90 u) '' Erdos634.E2Join.wedge (angle u v)
      = {y : aa | 0 < ae u y} ∩ {y : aa | 0 < ae y v}
          ∩ Metric.ball (0 : aa) 1:=by
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1:=by rw [← norm_sq_coords,hu]; norm_num
  have iJ:=dA u v hu hv ag
  have lP:=gr u v hu hv
  have hF0 : ∀ q : aa,frame u (rot90 u) q 0 = q 0 * u 0 - q 1 * u 1:=by
    intro q; rw [fE,rot90_apply0]; ring
  have hF1 : ∀ q : aa,frame u (rot90 u) q 1 = q 0 * u 1 + q 1 * u 0:=by
    intro q; rw [fE,rot90_apply1]
  have dE : ∀ q : aa,
      (frame u (rot90 u) q) 0 ^ 2 + (frame u (rot90 u) q) 1 ^ 2 = q 0 ^ 2 + q 1 ^ 2:=by
    intro q
    rw [hF0,hF1]
    linear_combination (q 0 ^ 2 + q 1 ^ 2) * hu2
  have rn : ∀ q : aa,ae u (frame u (rot90 u) q) = q 1:=by
    intro q
    simp only [ae]
    rw [hF0,hF1]
    linear_combination (q 1) * hu2
  have rm : ∀ q : aa,ae (frame u (rot90 u) q) v
      = Real.sin (angle u v) * q 0 - Real.cos (angle u v) * q 1:=by
    intro q
    rw [iJ,lP,inner_coords]
    simp only [ae]
    rw [hF0,hF1]
    ring
  ext y
  constructor
  · rintro ⟨q,hq,rfl⟩
    rw [gc] at hq
    obtain ⟨h1,h2,h3⟩:=hq
    refine ⟨⟨?_,?_⟩,?_⟩
    · show 0 < ae u (frame u (rot90 u) q)
      rw [rn]; exact h2
    · show 0 < ae (frame u (rot90 u) q) v
      rw [rm]; exact h3
    · rw [is,dE]; exact h1
  · rintro ⟨⟨hy1,hy2⟩,hy3⟩
    set q : aa:=EuclideanSpace.single (0 : Fin 2) (u 0 * y 0 + u 1 * y 1)
      + EuclideanSpace.single (1 : Fin 2) (ae u y) with hqdef
    have hq0 : q 0 = u 0 * y 0 + u 1 * y 1:=by
      rw [hqdef]; simp
    have hq1 : q 1 = ae u y:=by
      rw [hqdef]; simp
    have nT : ae u y = u 0 * y 1 - u 1 * y 0:=rfl
    have hy2' : 0 < y 0 * v 1 - y 1 * v 0:=hy2
    have hy1' : 0 < ae u y:=hy1
    refine ⟨q,?_,?_⟩
    · rw [gc]
      rw [is] at hy3
      refine ⟨?_,?_,?_⟩
      · rw [hq0,hq1,nT]
        have hid : (u 0 * y 0 + u 1 * y 1) ^ 2 + (u 0 * y 1 - u 1 * y 0) ^ 2
            = y 0 ^ 2 + y 1 ^ 2:=by
          linear_combination (y 0 ^ 2 + y 1 ^ 2) * hu2
        rw [hid]
        exact hy3
      · rw [hq1]; exact hy1'
      · rw [hq0,hq1,iJ,lP,inner_coords,nT]
        have hid : ae u v * (u 0 * y 0 + u 1 * y 1)
            - (u 0 * v 0 + u 1 * v 1) * (u 0 * y 1 - u 1 * y 0)
            = y 0 * v 1 - y 1 * v 0:=by
          simp only [ae]
          linear_combination (y 0 * v 1 - y 1 * v 0) * hu2
        rw [hid]
        exact hy2'
    · ext i
      fin_cases i
      · show frame u (rot90 u) q 0 = y 0
        rw [hF0,hq0,hq1,nT]
        linear_combination (y 0) * hu2
      · show frame u (rot90 u) q 1 = y 1
        rw [hF1,hq0,hq1,nT]
        linear_combination (y 1) * hu2
def aj (u v : aa) : Set aa:=
  {y | 0 ≤ ae u y * ae u v /\ 0 ≤ ae y v * ae u v}
theorem iy (u v : aa) : aj v u = aj u v:=by
  ext y
  simp only [aj,Set.mem_setOf_eq]
  constructor
  · rintro ⟨h1,h2⟩
    constructor
    · calc (0:ℝ) ≤ ae y u * ae v u:=h2
        _ = ae u y * ae u v:=by rw [az y u,az v u]; ring
    · calc (0:ℝ) ≤ ae v y * ae v u:=h1
        _ = ae y v * ae u v:=by rw [az v y,az v u]; ring
  · rintro ⟨h1,h2⟩
    constructor
    · calc (0:ℝ) ≤ ae y v * ae u v:=h2
        _ = ae v y * ae v u:=by rw [az v y,az v u]; ring
    · calc (0:ℝ) ≤ ae u y * ae u v:=h1
        _ = ae y u * ae v u:=by rw [az y u,az v u]; ring
theorem cb' {a c : ℝ} (h : 0 ≤ c * a) (hc : 0 < c) : 0 ≤ a:=by
  nlinarith
theorem iz (u v : aa) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    aj (s • u) (t • v) = aj u v:=by
  have e1 : ∀ y : aa,ae (s • u) y * ae (s • u) (t • v)
      = (s * s * t) * (ae u y * ae u v):=by
    intro y
    rw [bL,bL,am]
    ring
  have e2 : ∀ y : aa,ae y (t • v) * ae (s • u) (t • v)
      = (s * t * t) * (ae y v * ae u v):=by
    intro y
    rw [am,bL,am]
    ring
  have h1 : (0:ℝ) < s * s * t:=by positivity
  have h2 : (0:ℝ) < s * t * t:=by positivity
  ext y
  simp only [aj,Set.mem_setOf_eq,e1,e2]
  constructor
  · rintro ⟨ha,hb⟩
    exact ⟨cb' ha h1,cb' hb h2⟩
  · rintro ⟨ha,hb⟩
    exact ⟨mul_nonneg h1.le ha,mul_nonneg h2.le hb⟩
theorem dQ (u v : aa) (hne : ae u v ≠ 0) :
    volume {y : aa | ae u y = 0} = 0:=by
  have hu0 : u ≠ 0:=by
    rintro rfl
    apply hne
    show (0:aa) 0 * v 1 - (0:aa) 1 * v 0 = 0
    simp
  have aE : {y : aa | ae u y = 0} ⊆ (Submodule.span ℝ {u} : Submodule ℝ aa):=by
    intro y hy
    obtain ⟨τ,hτ⟩:=dJ hu0 hy
    rw [SetLike.mem_coe,Submodule.mem_span_singleton]
    exact ⟨τ,hτ.symm⟩
  have oz : (Submodule.span ℝ ({u} : Set aa)) ≠ ⊤:=by
    intro oz
    have hv : v ∈ Submodule.span ℝ ({u} : Set aa):=by
      rw [oz]; trivial
    obtain ⟨τ,hτ⟩:=Submodule.mem_span_singleton.mp hv
    apply hne
    rw [← hτ,am,cross_self,mul_zero]
  have pP:=MeasureTheory.Measure.addHaar_submodule (volume : Measure aa) _ oz
  have hle : volume {y : aa | ae u y = 0}
      ≤ volume ((Submodule.span ℝ ({u} : Set aa) : Submodule ℝ aa) : Set aa):=
    measure_mono aE
  rw [pP] at hle
  exact nonpos_iff_eq_zero.mp hle
theorem bO (u v : aa) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (ag : 0 < ae u v) :
    volume (aj u v ∩ Metric.ball (0 : aa) 1)
      = ENNReal.ofReal (angle u v / 2):=by
  set θ:=angle u v with hθ
  obtain ⟨hθ0,hθπ⟩:=kb u v hu hv ag
  have bE : volume ({y : aa | 0 < ae u y} ∩ {y : aa | 0 < ae y v}
      ∩ Metric.ball (0 : aa) 1) = ENNReal.ofReal (θ / 2):=by
    rw [← gM u v hu hv ag,
      Measure.addHaar_image_linearMap volume (frame u (rot90 u))]
    have dh : LinearMap.det (frame u (rot90 u)) = 1:=by
      rw [mu,rot90_apply0,rot90_apply1]
      have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1:=by rw [← norm_sq_coords,hu]; norm_num
      linear_combination hu2
    rw [dh]
    simp only [abs_one,ENNReal.ofReal_one,one_mul]
    exact Erdos634.E2Join.volume_wedge hθ0 hθπ
  have oo : aj u v = {y : aa | 0 ≤ ae u y /\ 0 ≤ ae y v}:=by
    ext y
    simp only [aj,Set.mem_setOf_eq]
    constructor
    · rintro ⟨h1,h2⟩
      constructor
      · nlinarith [h1,ag]
      · nlinarith [h2,ag]
    · rintro ⟨h1,h2⟩
      exact ⟨mul_nonneg h1 ag.le,mul_nonneg h2 ag.le⟩
  have fu : aj u v ∩ Metric.ball (0 : aa) 1
      ⊆ ({y : aa | 0 < ae u y} ∩ {y : aa | 0 < ae y v}
          ∩ Metric.ball (0 : aa) 1)
        ∪ ({y : aa | ae u y = 0} ∪ {y : aa | ae y v = 0}):=by
    rintro y ⟨hy,hyb⟩
    rw [oo] at hy
    obtain ⟨h1,h2⟩:=hy
    rcases h1.lt_or_eq with h1' | h1'
    · rcases h2.lt_or_eq with h2' | h2'
      · exact Or.inl ⟨⟨h1',h2'⟩,hyb⟩
      · exact Or.inr (Or.inr h2'.symm)
    · exact Or.inr (Or.inl h1'.symm)
  have oH : volume {y : aa | ae u y = 0} = 0:=
    dQ u v ag.ne'
  have oG : volume {y : aa | ae y v = 0} = 0:=by
    have hvu : ae v u ≠ 0:=by
      rw [az v u]
      simpa using ag.ne'
    have h:=dQ v u hvu
    have hEq : {y : aa | ae y v = 0} = {y : aa | ae v y = 0}:=by
      ext y
      simp only [Set.mem_setOf_eq]
      rw [az y v]
      constructor <;> intro h' <;> linarith
    rw [hEq]
    exact h
  have lg : volume (aj u v ∩ Metric.ball (0 : aa) 1)
      ≤ ENNReal.ofReal (θ / 2):=by
    calc volume (aj u v ∩ Metric.ball (0 : aa) 1)
        ≤ volume (({y : aa | 0 < ae u y} ∩ {y : aa | 0 < ae y v}
            ∩ Metric.ball (0 : aa) 1)
          ∪ ({y : aa | ae u y = 0} ∪ {y : aa | ae y v = 0})):=
          measure_mono fu
      _ ≤ volume ({y : aa | 0 < ae u y} ∩ {y : aa | 0 < ae y v}
            ∩ Metric.ball (0 : aa) 1)
          + volume ({y : aa | ae u y = 0} ∪ {y : aa | ae y v = 0}):=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal (θ / 2) + (volume {y : aa | ae u y = 0}
          + volume {y : aa | ae y v = 0}):=by
          rw [bE]
          have hun : volume ({y : aa | ae u y = 0} ∪ {y : aa | ae y v = 0})
              ≤ volume {y : aa | ae u y = 0} + volume {y : aa | ae y v = 0}:=
            measure_union_le _ _
          exact add_le_add le_rfl hun
      _ = ENNReal.ofReal (θ / 2):=by rw [oH,oG,add_zero,add_zero]
  have lf : ENNReal.ofReal (θ / 2)
      ≤ volume (aj u v ∩ Metric.ball (0 : aa) 1):=by
    rw [← bE]
    refine measure_mono ?_
    rintro y ⟨⟨h1,h2⟩,hyb⟩
    refine ⟨?_,hyb⟩
    rw [oo]
    exact ⟨h1.le,h2.le⟩
  exact le_antisymm lg lf
theorem ep (u v : aa) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hne : ae u v ≠ 0) :
    volume (aj u v ∩ Metric.ball (0 : aa) 1)
      = ENNReal.ofReal (angle u v / 2):=by
  rcases lt_or_gt_of_ne hne with bf | ag
  · have ag' : 0 < ae v u:=by
      rw [az v u]; linarith
    rw [← iy,angle_comm]
    exact bO v u hv hu ag'
  · exact bO u v hu hv ag
theorem eX (u v : aa) {r : ℝ} (hr : 0 < r) :
    aj u v ∩ Metric.ball (0 : aa) r
      = r • (aj u v ∩ Metric.ball (0 : aa) 1):=by
  have oi : 0 < r⁻¹:=inv_pos.mpr hr
  ext y
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne']
  simp only [aj,Set.mem_inter_iff,Set.mem_setOf_eq,Metric.mem_ball,
    dist_zero_right,am,norm_smul,Real.norm_eq_abs,abs_of_pos oi]
  have hcl : ∀ z : aa,ae (r⁻¹ • y) z = r⁻¹ * ae y z:=fun z=>
    bL r⁻¹ y z
  rw [hcl]
  constructor
  · rintro ⟨⟨h1,h2⟩,h3⟩
    refine ⟨⟨?_,?_⟩,?_⟩
    · calc (0:ℝ) ≤ r⁻¹ * (ae u y * ae u v):=by positivity
        _ = r⁻¹ * ae u y * ae u v:=by ring
    · calc (0:ℝ) ≤ r⁻¹ * (ae y v * ae u v):=by positivity
        _ = r⁻¹ * ae y v * ae u v:=by ring
    · calc r⁻¹ * ‖y‖ < r⁻¹ * r:=mul_lt_mul_of_pos_left h3 oi
        _ = 1:=inv_mul_cancel₀ hr.ne'
  · rintro ⟨⟨h1,h2⟩,h3⟩
    refine ⟨⟨?_,?_⟩,?_⟩
    · have h1' : 0 ≤ r * (r⁻¹ * ae u y * ae u v):=by positivity
      calc (0:ℝ) ≤ r * (r⁻¹ * ae u y * ae u v):=h1'
        _ = ae u y * ae u v:=by
            field_simp
    · have h2' : 0 ≤ r * (r⁻¹ * ae y v * ae u v):=by positivity
      calc (0:ℝ) ≤ r * (r⁻¹ * ae y v * ae u v):=h2'
        _ = ae y v * ae u v:=by
            field_simp
    · have:=mul_lt_mul_of_pos_left h3 hr
      rw [← mul_assoc,mul_inv_cancel₀ hr.ne',one_mul,mul_one] at this
      exact this
theorem eq (u v : aa) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hne : ae u v ≠ 0) {r : ℝ} (hr : 0 < r) :
    volume (aj u v ∩ Metric.ball (0 : aa) r)
      = ENNReal.ofReal (angle u v / 2 * r ^ 2):=by
  rw [eX u v hr,Measure.addHaar_smul,
    ep u v hu hv hne]
  have hfr : Module.finrank ℝ aa = 2:=finrank_euclideanSpace_fin
  rw [hfr]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ r ^ 2)]
  ring
noncomputable def Tri.edgeVec (T : Tri) (j : Fin 3) : aa:=T.pts (j + 1) - T.pts j
theorem Tri.edgeVec_ne_zero (T : Tri) (j : Fin 3) : T.edgeVec j ≠ 0:=by
  rw [Tri.edgeVec,sub_ne_zero]
  intro h
  have h1 : j + 1 = j:=T.indep.injective h
  have h2 : ∀ m : Fin 3,m + 1 ≠ m:=by decide
  exact h2 j h1
noncomputable def Tri.edgeVec' (T : Tri) (j : Fin 3) : aa:=T.pts (j + 2) - T.pts j
theorem Tri.edgeVec'_ne_zero (T : Tri) (j : Fin 3) : T.edgeVec' j ≠ 0:=by
  rw [Tri.edgeVec',sub_ne_zero]
  intro h
  have h1 : j + 2 = j:=T.indep.injective h
  have h2 : ∀ m : Fin 3,m + 2 ≠ m:=by decide
  exact h2 j h1
theorem Tri.cross_edgeVec (T : Tri) (j : Fin 3) :
    ae (T.edgeVec j) (T.edgeVec' j) = T.det:=T.det_cyclic j
theorem Tri.inter_ball_eq_vertexCone (T : Tri) (j : Fin 3) :
    ∃ r > 0,T.carrier ∩ Metric.ball (T.pts j) r
      = {y : aa | y - T.pts j ∈ aj (T.edgeVec j) (T.edgeVec' j)}
        ∩ Metric.ball (T.pts j) r:=by
  have gJ : Continuous (T.basis.coord j):=AffineMap.continuous_of_finiteDimensional _
  have hj1 : T.basis.coord j (T.pts j) = 1:=T.basis.coord_apply_eq j
  have bE : IsOpen {y : aa | 0 < T.basis.coord j y}:=
    isOpen_lt continuous_const gJ
  obtain ⟨r,hr,hball⟩:=Metric.isOpen_iff.mp bE (T.pts j) (by
    rw [Set.mem_setOf_eq,hj1]; norm_num)
  refine ⟨r,hr,?_⟩
  have eS : ∀ m : Fin 3,(m + 2) + 2 = m + 1 /\ (m + 2) + 1 = m:=by decide
  have hc2 : ∀ y : aa,T.basis.coord (j + 2) y * T.det
      = ae (T.edgeVec j) (y - T.pts j):=fun y=>T.coord_mul_det j y
  have hc1 : ∀ y : aa,T.basis.coord (j + 1) y * T.det
      = ae (y - T.pts j) (T.edgeVec' j):=by
    intro y
    have h:=T.coord_mul_det (j + 2) y
    rw [(eS j).1,(eS j).2] at h
    rw [h]
    have fu : y - T.pts (j + 2) = (y - T.pts j) - T.edgeVec' j:=by
      rw [Tri.edgeVec']; abel
    have h1 : T.pts j - T.pts (j + 2) = -(T.edgeVec' j):=by
      rw [Tri.edgeVec']; abel
    rw [fu,dk,h1,cross_neg_left,cross_neg_left,cross_self,
      neg_zero,sub_zero]
    rw [az (T.edgeVec' j) ((y - T.pts j))]
    ring
  have hsq : (0:ℝ) < T.det ^ 2:=by
    have:=T.det_ne_zero
    positivity
  ext y
  simp only [Set.mem_inter_iff,Set.mem_setOf_eq,T.carrier_eq_nonneg_coord,aj]
  constructor
  · rintro ⟨hy,hyb⟩
    refine ⟨⟨?_,?_⟩,hyb⟩
    · rw [T.cross_edgeVec j]
      have h:=hc2 y
      have hcd : ae (T.edgeVec j) (y - T.pts j) * T.det
          = T.basis.coord (j + 2) y * T.det ^ 2:=by rw [← h]; ring
      rw [hcd]
      exact mul_nonneg (hy (j + 2)) hsq.le
    · rw [T.cross_edgeVec j]
      have h:=hc1 y
      have hcd : ae (y - T.pts j) (T.edgeVec' j) * T.det
          = T.basis.coord (j + 1) y * T.det ^ 2:=by rw [← h]; ring
      rw [hcd]
      exact mul_nonneg (hy (j + 1)) hsq.le
  · rintro ⟨⟨h1,h2⟩,hyb⟩
    rw [T.cross_edgeVec j] at h1 h2
    refine ⟨fun i=>?_,hyb⟩
    have oS : ∀ m i : Fin 3,i = m \/ i = m + 1 \/ i = m + 2:=by decide
    rcases oS j i with rfl | rfl | rfl
    · exact (hball hyb).le
    · have h:=hc1 y
      have hcd : ae (y - T.pts j) (T.edgeVec' j) * T.det
          = T.basis.coord (j + 1) y * T.det ^ 2:=by rw [← h]; ring
      rw [hcd] at h2
      nlinarith [h2,hsq]
    · have h:=hc2 y
      have hcd : ae (T.edgeVec j) (y - T.pts j) * T.det
          = T.basis.coord (j + 2) y * T.det ^ 2:=by rw [← h]; ring
      rw [hcd] at h1
      nlinarith [h1,hsq]
theorem Tri.cornerAngle_eq_angle (T : Tri) (j : Fin 3) :
    cornerAngle (T.pts (j + 1)) (T.pts j) (T.pts (j + 2))
      = angle (T.edgeVec j) (T.edgeVec' j):=by
  rw [cornerAngle,EuclideanGeometry.angle,Tri.edgeVec,Tri.edgeVec']
  simp [vsub_eq_sub]
theorem Tri.volume_inter_ball_vertex (T : Tri) (j : Fin 3) :
    ∃ r > 0,∀ r',0 < r'->r' ≤ r->
      volume (T.carrier ∩ Metric.ball (T.pts j) r')
        = ENNReal.ofReal
            (cornerAngle (T.pts (j + 1)) (T.pts j) (T.pts (j + 2)) / 2 * r' ^ 2):=by
  obtain ⟨r,hr,hEq⟩:=T.inter_ball_eq_vertexCone j
  refine ⟨r,hr,fun r' hr' hle=>?_⟩
  rw [cm hEq hle]
  set u:=T.edgeVec j with hudef
  set v:=T.edgeVec' j with hvdef
  have hu0 : u ≠ 0:=T.edgeVec_ne_zero j
  have hv0 : v ≠ 0:=T.edgeVec'_ne_zero j
  have hun : (0:ℝ) < ‖u‖:=norm_pos_iff.mpr hu0
  have hvn : (0:ℝ) < ‖v‖:=norm_pos_iff.mpr hv0
  have lL : 0 < ‖u‖⁻¹:=inv_pos.mpr hun
  have lK : 0 < ‖v‖⁻¹:=inv_pos.mpr hvn
  have ox : ‖‖u‖⁻¹ • u‖ = 1:=by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos lL,inv_mul_cancel₀ hun.ne']
  have ow : ‖‖v‖⁻¹ • v‖ = 1:=by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos lK,inv_mul_cancel₀ hvn.ne']
  have qj : aj u v = aj (‖u‖⁻¹ • u) (‖v‖⁻¹ • v):=
    (iz u v lL lK).symm
  have fz : angle (‖u‖⁻¹ • u) (‖v‖⁻¹ • v) = angle u v:=by
    rw [angle_smul_left_of_pos _ _ lL,angle_smul_right_of_pos _ _ lK]
  have lO : ae (‖u‖⁻¹ • u) (‖v‖⁻¹ • v) ≠ 0:=by
    rw [bL,am,T.cross_edgeVec j]
    have hd:=T.det_ne_zero
    positivity
  have oy : (fun z : aa=>T.pts j + z) ⁻¹'
      ({y : aa | y - T.pts j ∈ aj u v} ∩ Metric.ball (T.pts j) r')
      = aj u v ∩ Metric.ball (0 : aa) r':=by
    ext z
    simp only [Set.mem_preimage,Set.mem_inter_iff,Set.mem_setOf_eq,Metric.mem_ball]
    rw [add_sub_cancel_left,dist_eq_norm,add_sub_cancel_left,dist_zero_right]
  calc volume ({y : aa | y - T.pts j ∈ aj u v} ∩ Metric.ball (T.pts j) r')
      = volume ((fun z : aa=>T.pts j + z) ⁻¹'
          ({y : aa | y - T.pts j ∈ aj u v} ∩ Metric.ball (T.pts j) r')):=by
        rw [measure_preimage_add]
    _ = volume (aj u v ∩ Metric.ball (0 : aa) r'):=by rw [oy]
    _ = volume (aj (‖u‖⁻¹ • u) (‖v‖⁻¹ • v) ∩ Metric.ball (0 : aa) r'):=by
        rw [← qj]
    _ = ENNReal.ofReal (angle (‖u‖⁻¹ • u) (‖v‖⁻¹ • v) / 2 * r' ^ 2):=
        eq _ _ ox ow lO hr'
    _ = ENNReal.ofReal
          (cornerAngle (T.pts (j + 1)) (T.pts j) (T.pts (j + 2)) / 2 * r' ^ 2):=by
        rw [fz,hudef,hvdef,← T.cornerAngle_eq_angle j]
theorem cy (x : aa) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball x r) = ENNReal.ofReal (Real.pi * r ^ 2):=by
  rw [EuclideanSpace.volume_ball]
  have cj : Fintype.card (Fin 2) = 2:=by simp
  rw [cj]
  have hg : Real.Gamma (1 + 1) = 1:=by
    have h:=Real.Gamma_add_one (s:=1) one_ne_zero
    rw [Real.Gamma_one] at h
    simpa using h
  rw [← ENNReal.ofReal_pow hr,← ENNReal.ofReal_mul (by positivity)]
  congr 1
  push_cast
  rw [show (2 : ℝ) / 2 + 1 = 1 + 1 by norm_num,hg,Real.sq_sqrt Real.pi_pos.le]
  ring
end Erdos634.Geometry
end
section
namespace Erdos634.Geometry
open MeasureTheory Set Metric
open scoped ENNReal
open Classical in
noncomputable def Tri.localAngle (T : Tri) (p : aa) : ℝ:=
  if h : ∃ j,p = T.pts j then
    cornerAngle (T.pts (h.choose + 1)) (T.pts h.choose) (T.pts (h.choose + 2))
  else if ∀ j,0 < T.basis.coord j p then 2 * Real.pi
  else if ∃ k,T.basis.coord k p = 0 /\ ∀ j,j ≠ k->0 < T.basis.coord j p then Real.pi
  else 0
theorem Tri.localAngle_nonneg (T : Tri) (p : aa) : 0 ≤ T.localAngle p:=by
  classical
  rw [Tri.localAngle]
  split
  · exact EuclideanGeometry.angle_nonneg _ _ _
  · split
    · positivity
    · split
      · exact Real.pi_pos.le
      · exact le_refl 0
theorem Tri.volume_inter_ball_localAngle (T : Tri) (p : aa) :
    ∃ r > 0,∀ r',0 < r'->r' ≤ r->
      volume (T.carrier ∩ Metric.ball p r')
        = ENNReal.ofReal (T.localAngle p / 2 * r' ^ 2):=by
  classical
  by_cases hv : ∃ j,p = T.pts j
  ·
    obtain ⟨r,hr,h⟩:=T.volume_inter_ball_vertex hv.choose
    refine ⟨r,hr,fun r' h1 h2=>?_⟩
    rw [Tri.localAngle,dif_pos hv]
    have hspec:=hv.choose_spec
    set j0:=hv.choose with hj0
    rw [hspec]
    exact h r' h1 h2
  · push_neg at hv
    rcases T.classify hv with ag | ⟨k,hk0,gH⟩ | ⟨k,hkneg⟩
    ·
      obtain ⟨r,hr,h⟩:=T.volume_inter_ball_interior ag
      refine ⟨r,hr,fun r' h1 h2=>?_⟩
      rw [Tri.localAngle,dif_neg (not_exists.mpr hv),if_pos ag,
        h r' h1 h2,cy p h1.le]
      congr 1
      ring
    ·
      have hne : ∀ j : Fin 3,j + 1 ≠ j /\ j + 2 ≠ j:=by decide
      obtain ⟨r,hr,h⟩:=T.volume_inter_ball_edge k hk0
        (gH _ (hne k).1) (gH _ (hne k).2)
      refine ⟨r,hr,fun r' h1 h2=>?_⟩
      have hIn : ¬ ∀ j,0 < T.basis.coord j p:=fun hI=>absurd hk0 (ne_of_gt (hI k))
      rw [Tri.localAngle,dif_neg (not_exists.mpr hv),if_neg hIn,
        if_pos ⟨k,hk0,gH⟩]
      have h2v:=h r' h1 h2
      rw [cy p h1.le] at h2v
      have np : (2 : ℝ≥0∞) * ENNReal.ofReal (Real.pi / 2 * r' ^ 2)
          = ENNReal.ofReal (Real.pi * r' ^ 2):=by
        rw [show ((2 : ℝ≥0∞)) = ENNReal.ofReal (2 : ℝ) by simp,
          ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
        congr 1
        ring
      rw [← np] at h2v
      exact (ENNReal.mul_right_inj (by norm_num) (by norm_num)).mp h2v
    ·
      obtain ⟨r,hr,h⟩:=T.volume_inter_ball_exterior hkneg
      refine ⟨r,hr,fun r' h1 h2=>?_⟩
      have hIn : ¬ ∀ j,0 < T.basis.coord j p:=fun hI=>
        absurd (hI k) (not_lt.mpr hkneg.le)
      have hOn : ¬ ∃ m,T.basis.coord m p = 0 /\ ∀ j,j ≠ m->0 < T.basis.coord j p:=by
        rintro ⟨m,hm,hrest⟩
        by_cases hmk : k = m
        · rw [hmk] at hkneg; exact absurd hm (ne_of_lt hkneg)
        · exact absurd (hrest k hmk) (not_lt.mpr hkneg.le)
      rw [Tri.localAngle,dif_neg (not_exists.mpr hv),if_neg hIn,if_neg hOn,
        h r' h1 h2]
      simp
theorem Tri.mem_interior_iff_coord_pos (T : Tri) (p : aa) :
    p ∈ interior T.carrier ↔ ∀ j,0 < T.basis.coord j p:=by
  constructor
  · exact fun hp=>T.interior_coord_pos hp
  · intro ag
    obtain ⟨r,hr,aE⟩:=T.ball_subset_of_pos ag
    exact mem_interior.mpr ⟨Metric.ball p r,aE,Metric.isOpen_ball,Metric.mem_ball_self hr⟩
theorem Tri.localAngle_vertex (T : Tri) (k : Fin 3) :
    T.localAngle (T.pts k)
      = cornerAngle (T.pts (k + 1)) (T.pts k) (T.pts (k + 2)):=by
  classical
  have hv : ∃ j,T.pts k = T.pts j:=⟨k,rfl⟩
  rw [Tri.localAngle,dif_pos hv]
  have hk : hv.choose = k:=T.indep.injective hv.choose_spec.symm
  rw [hk]
end Erdos634.Geometry
end
section
namespace Erdos634.Geometry
def Tri.Congruent (T U : Tri) : Prop:=
  ∃ (f : aa ≃ᵢ aa) (σ : Equiv.Perm (Fin 3)),∀ k,f (T.pts k) = U.pts (σ k)
theorem Tri.det_pos_or_neg (T : Tri) : 0 < T.det \/ T.det < 0:=
  (lt_or_gt_of_ne T.det_ne_zero).symm
structure CongruentDissection (N : ℕ) extends Dissection N where
  model : Tri
  tiles_congruent : ∀ i,(tile i).Congruent model
namespace CongruentDissection
variable {N : ℕ}
end CongruentDissection
end Erdos634.Geometry
end
section
namespace Erdos634.Subdivision
open Erdos634.Geometry
variable (A B C : aa)
theorem Tri.coord_eq_of_combo (T : Tri) (x : aa) (w : Fin 3->ℝ)
    (hsum : w 0 + w 1 + w 2 = 1)
    (hx : x = w 0 • T.pts 0 + w 1 • T.pts 1 + w 2 • T.pts 2) (k : Fin 3) :
    T.basis.coord k x = w k:=by
  have hw : Finset.univ.sum w = 1:=by rw [Fin.sum_univ_three]; exact hsum
  have da : Finset.univ.affineCombination ℝ T.pts w = x:=by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw,Fin.sum_univ_three,hx]
  have ro : (⇑T.basis : Fin 3->aa) = T.pts:=rfl
  have h2:=T.basis.coord_apply_combination_of_mem (i:=k) (Finset.mem_univ k) hw
  rw [ro,da] at h2
  exact h2
end Erdos634.Subdivision
end
section
namespace Erdos634.CertGeom
open Erdos634.Geometry Metric
theorem mem_carrier_of_combo (T : Tri) (x : aa) (w : Fin 3->ℝ)
    (hsum : w 0 + w 1 + w 2 = 1) (hnn : ∀ k,0 ≤ w k)
    (hx : x = w 0 • T.pts 0 + w 1 • T.pts 1 + w 2 • T.pts 2) :
    x ∈ T.carrier:=by
  rw [T.carrier_eq_nonneg_coord]
  intro k
  rw [Erdos634.Subdivision.Tri.coord_eq_of_combo T x w hsum hx k]
  exact hnn k
noncomputable def lineFun (px py qx qy : ℝ) : aa →ᵃ[ℝ] ℝ where
  toFun v:=(qx - px) * (v 1 - py) - (v 0 - px) * (qy - py)
  linear:=
    { toFun:=fun w=>(qx - px) * w 1 - w 0 * (qy - py)
      map_add':=by intro w z; simp only [PiLp.add_apply]; ring
      map_smul':=by intro c w; simp only [PiLp.smul_apply,smul_eq_mul,RingHom.id_apply]; ring }
  map_vadd':=by
    intro v w
    simp only [vadd_eq_add,PiLp.add_apply,LinearMap.coe_mk,AddHom.coe_mk]
    ring
@[simp] theorem lineFun_apply (px py qx qy : ℝ) (v : aa) :
    lineFun px py qx qy v = (qx - px) * (v 1 - py) - (v 0 - px) * (qy - py):=rfl
end Erdos634.CertGeom
end
section
namespace Erdos634.CertCoord
open Erdos634.Geometry
noncomputable def mkPt (x y : ℝ) : aa:=(EuclideanSpace.equiv (Fin 2) ℝ).symm ![x,y]
@[simp] theorem mkPt_zero (x y : ℝ) : mkPt x y 0 = x:=by simp [mkPt,EuclideanSpace.equiv]
@[simp] theorem mkPt_one (x y : ℝ) : mkPt x y 1 = y:=by simp [mkPt,EuclideanSpace.equiv]
def ob (x₀ y₀ x₁ y₁ x₂ y₂ : ℝ) : ℝ:=(x₁ - x₀) * (y₂ - y₀) - (x₂ - x₀) * (y₁ - y₀)
theorem fn {x₀ y₀ x₁ y₁ x₂ y₂ : ℝ} (dh : ob x₀ y₀ x₁ y₁ x₂ y₂ ≠ 0) :
    ¬ Collinear ℝ ({mkPt x₀ y₀,mkPt x₁ y₁,mkPt x₂ y₂} : Set aa):=by
  intro hc
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hc
  obtain ⟨q,v,hv⟩:=hc
  obtain ⟨r₀,h₀⟩:=hv (mkPt x₀ y₀) (by simp)
  obtain ⟨r₁,h₁⟩:=hv (mkPt x₁ y₁) (by simp)
  obtain ⟨r₂,h₂⟩:=hv (mkPt x₂ y₂) (by simp)
  have hx : ∀ (a b : ℝ) (r : ℝ),mkPt a b = r • v +ᵥ q->a = r * v 0 + q 0:=by
    intro a b r h
    have:=congrArg (fun pt : aa=>pt 0) h
    simpa [mkPt,EuclideanSpace.equiv] using this
  have hy : ∀ (a b : ℝ) (r : ℝ),mkPt a b = r • v +ᵥ q->b = r * v 1 + q 1:=by
    intro a b r h
    have:=congrArg (fun pt : aa=>pt 1) h
    simpa [mkPt,EuclideanSpace.equiv] using this
  have e₀:=hx _ _ _ h₀; have f₀:=hy _ _ _ h₀
  have e₁:=hx _ _ _ h₁; have f₁:=hy _ _ _ h₁
  have e₂:=hx _ _ _ h₂; have f₂:=hy _ _ _ h₂
  apply dh
  rw [ob,e₀,e₁,e₂,f₀,f₁,f₂]
  ring
noncomputable def mkTri (x₀ y₀ x₁ y₁ x₂ y₂ : ℝ) (dh : ob x₀ y₀ x₁ y₁ x₂ y₂ ≠ 0) : Tri where
  pts:=![mkPt x₀ y₀,mkPt x₁ y₁,mkPt x₂ y₂]
  indep:=(affineIndependent_iff_not_collinear_of_ne
    (show (0 : Fin 3) ≠ 1 by decide) (show (0 : Fin 3) ≠ 2 by decide)
    (show (1 : Fin 3) ≠ 2 by decide)).mpr (fn dh)
@[simp] theorem mkTri_pts (x₀ y₀ x₁ y₁ x₂ y₂ : ℝ) (dh : ob x₀ y₀ x₁ y₁ x₂ y₂ ≠ 0) :
    (mkTri x₀ y₀ x₁ y₁ x₂ y₂ dh).pts = ![mkPt x₀ y₀,mkPt x₁ y₁,mkPt x₂ y₂]:=rfl
end Erdos634.CertCoord
end
section
namespace Erdos634.DissectionMap
open Erdos634.Geometry
noncomputable def mapTri (e : aa ≃ᵃ[ℝ] aa) (T : Tri) : Tri where
  pts:=e ∘ T.pts
  indep:=T.indep.map' e.toAffineMap e.injective
theorem mapTri_carrier (e : aa ≃ᵃ[ℝ] aa) (T : Tri) :
    (mapTri e T).carrier = e '' T.carrier:=by
  simp only [mapTri,Tri.carrier]
  rw [Set.range_comp]
  exact (AffineMap.image_convexHull (𝕜:=ℝ) e.toAffineMap (Set.range T.pts)).symm
end Erdos634.DissectionMap
end
section
open scoped Classical
namespace Erdos634.Geometry
noncomputable def Tri.angleAt (T : Tri) (k : Fin 3) : ℝ:=
  cornerAngle (T.pts (k + 1)) (T.pts k) (T.pts (k + 2))
noncomputable def Tri.oppLen (T : Tri) (k : Fin 3) : ℝ:=dist (T.pts (k + 1)) (T.pts (k + 2))
end Erdos634.Geometry
end
section
open scoped Classical
namespace Erdos634.Geometry
end Erdos634.Geometry
end
section
namespace Erdos634.PinPlumbing
open Erdos634.Geometry
theorem localAngle_cases (T : Tri) (p : aa) :
    (∃ j : Fin 3,p = T.pts j /\
        T.localAngle p = cornerAngle (T.pts (j + 1)) (T.pts j) (T.pts (j + 2))) \/
    T.localAngle p = 2 * Real.pi \/ T.localAngle p = Real.pi \/ T.localAngle p = 0:=by
  classical
  by_cases h : ∃ j,p = T.pts j
  · left
    exact ⟨h.choose,h.choose_spec,by rw [Tri.localAngle,dif_pos h]⟩
  · by_cases h2 : ∀ j,0 < T.basis.coord j p
    · right; left
      rw [Tri.localAngle,dif_neg h,if_pos h2]
    · by_cases h3 : ∃ k,T.basis.coord k p = 0 /\ ∀ j,j ≠ k->0 < T.basis.coord j p
      · right; right; left
        rw [Tri.localAngle,dif_neg h,if_neg h2,if_pos h3]
      · right; right; right
        rw [Tri.localAngle,dif_neg h,if_neg h2,if_neg h3]
end Erdos634.PinPlumbing
end
section
namespace Erdos634.TilePlacement
open Erdos634.Geometry Finset
theorem kt (T : Tri) (j : Fin 3) :
    Set.range T.pts = {T.pts (j + 1),T.pts j,T.pts (j + 2)}:=by
  have eS : ∀ a b : Fin 3,a = b \/ a = b + 1 \/ a = b + 2:=by decide
  have eS' : ∀ i : Fin 3,i = j \/ i = j + 1 \/ i = j + 2:=fun i=>eS i j
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    rcases eS' i with rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨j + 1,rfl⟩
    · exact ⟨j,rfl⟩
    · exact ⟨j + 2,rfl⟩
theorem iC (T : Tri) (j : Fin 3) :
    dist (T.pts (j + 1)) (T.pts (j + 2))
      < dist (T.pts (j + 1)) (T.pts j) + dist (T.pts j) (T.pts (j + 2)):=by
  rcases lt_or_eq_of_le (dist_triangle (T.pts (j + 1)) (T.pts j) (T.pts (j + 2))) with h | h
  · exact h
  · exfalso
    have hw : Wbtw ℝ (T.pts (j + 1)) (T.pts j) (T.pts (j + 2)):=
      dist_add_dist_eq_iff.mp h.symm
    have oY : Collinear ℝ (Set.range T.pts):=by
      rw [kt T j]; exact hw.collinear
    exact (affineIndependent_iff_not_collinear.mp T.indep) oY
noncomputable def angleAt (T : Tri) (j : Fin 3) : ℝ:=
  cornerAngle (T.pts (j + 1)) (T.pts j) (T.pts (j + 2))
theorem dl (T : Tri) (j : Fin 3) :
    dist (T.pts j) (T.pts (j + 1))
      < dist (T.pts (j + 1)) (T.pts (j + 2)) + dist (T.pts j) (T.pts (j + 2)):=by
  have qO : ∀ x : Fin 3,x + 2 + 1 = x:=by decide
  have qN : ∀ x : Fin 3,x + 2 + 2 = x + 1:=by decide
  have h:=iC T (j + 2)
  rw [qO j,qN j] at h
  have e1 : dist (T.pts j) (T.pts (j + 2)) = dist (T.pts (j + 2)) (T.pts j):=dist_comm _ _
  have e2 : dist (T.pts (j + 1)) (T.pts (j + 2)) = dist (T.pts (j + 2)) (T.pts (j + 1)):=
    dist_comm _ _
  rw [e1,e2]
  have e3 : dist (T.pts (j + 2)) (T.pts (j + 1)) = dist (T.pts (j + 1)) (T.pts (j + 2)):=
    dist_comm _ _
  linarith [h]
end Erdos634.TilePlacement
end
section
namespace Erdos634.SssCongruent
open Erdos634.Geometry RealInnerProductSpace
noncomputable def ev (T : Tri) : Fin 2->aa:=![T.pts 1 - T.pts 0,T.pts 2 - T.pts 0]
theorem jF (T : Tri) : LinearIndependent ℝ (ev T):=by
  rw [ev,LinearIndependent.pair_iff]
  intro s t hst
  have pc:=affineIndependent_iff.mp T.indep Finset.univ ![-s - t,s,t]
  have hw : ∑ i,(![-s - t,s,t] : Fin 3->ℝ) i = 0:=by
    simp [Fin.sum_univ_three]; ring
  have hp : ∑ i,(![-s - t,s,t] : Fin 3->ℝ) i • T.pts i = 0:=by
    simp only [Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,
      Matrix.cons_val_two,Matrix.tail_cons]
    have h : s • (T.pts 1 - T.pts 0) + t • (T.pts 2 - T.pts 0) = 0:=hst
    rw [smul_sub,smul_sub] at h
    rw [sub_smul,neg_smul]
    linear_combination (norm:=module) h
  have hz:=pc hw hp
  have h1:=hz 1 (Finset.mem_univ _)
  have h2:=hz 2 (Finset.mem_univ _)
  simp only [Matrix.cons_val_one,Matrix.head_cons,Matrix.cons_val_two,Matrix.tail_cons] at h1 h2
  exact ⟨h1,h2⟩
noncomputable def evBasis (T : Tri) : Module.Basis (Fin 2) ℝ aa:=
  basisOfLinearIndependentOfCardEqFinrank (jF T) (by simp)
@[simp] theorem evBasis_apply (T : Tri) (i : Fin 2) : evBasis T i = ev T i:=by
  simp [evBasis,coe_basisOfLinearIndependentOfCardEqFinrank]
theorem ft {T U : Tri} (hd : ∀ i j,dist (T.pts i) (T.pts j) = dist (U.pts i) (U.pts j))
    (i j : Fin 2) : ⟪ev T i,ev T j⟫ = ⟪ev U i,ev U j⟫:=by
  have dE : ∀ (V : Tri) (a b : Fin 3),‖V.pts a - V.pts b‖ = dist (V.pts a) (V.pts b):=
    fun V a b=>(dist_eq_norm _ _).symm
  have key : ∀ (V : Tri) (a b : Fin 2),
      ⟪ev V a,ev V b⟫
        = (dist (V.pts a.succ) (V.pts 0) ^ 2 + dist (V.pts b.succ) (V.pts 0) ^ 2
            - dist (V.pts a.succ) (V.pts b.succ) ^ 2) / 2:=by
    intro V a b
    have aE : ev V a - ev V b = V.pts a.succ - V.pts b.succ:=by
      fin_cases a <;> fin_cases b <;> simp [ev] <;> abel
    have oD : ⟪ev V a,ev V b⟫ = (‖ev V a‖ ^ 2 + ‖ev V b‖ ^ 2 - ‖ev V a - ev V b‖ ^ 2) / 2:=by
      rw [@norm_sub_sq_real]; ring
    rw [oD,aE]
    have hea : ev V a = V.pts a.succ - V.pts 0:=by fin_cases a <;> simp [ev]
    have heb : ev V b = V.pts b.succ - V.pts 0:=by fin_cases b <;> simp [ev]
    rw [hea,heb,dE,dE,dE]
  rw [key T,key U,hd,hd,hd]
noncomputable def evMap (T U : Tri) : aa →ₗ[ℝ] aa:=(evBasis T).constr ℝ (ev U)
theorem aO (T U : Tri) (i : Fin 2) : evMap T U (ev T i) = ev U i:=by
  rw [evMap,← evBasis_apply T i,Module.Basis.constr_basis]
theorem gq (T : Tri) (x : aa) :
    x = (evBasis T).repr x 0 • ev T 0 + (evBasis T).repr x 1 • ev T 1:=by
  conv_lhs=>rw [← (evBasis T).sum_repr x]
  rw [Fin.sum_univ_two,evBasis_apply,evBasis_apply]
theorem cF (T U : Tri) (x : aa) :
    evMap T U x = (evBasis T).repr x 0 • ev U 0 + (evBasis T).repr x 1 • ev U 1:=by
  conv_lhs=>rw [gq T x]
  rw [map_add,map_smul,map_smul,aO,aO]
theorem fI {T U : Tri} (hd : ∀ i j,dist (T.pts i) (T.pts j) = dist (U.pts i) (U.pts j))
    (x y : aa) : ⟪evMap T U x,evMap T U y⟫ = ⟪x,y⟫:=by
  conv_lhs=>rw [cF,cF]
  conv_rhs=>rw [gq T x,gq T y]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    ← ft hd]
noncomputable def evEquiv (T U : Tri) : aa ≃ₗ[ℝ] aa:=
  (evBasis T).equiv (evBasis U) (Equiv.refl (Fin 2))
theorem cs (T U : Tri) (x : aa) : evEquiv T U x = evMap T U x:=by
  have hb : ∀ i,(evEquiv T U).toLinearMap (evBasis T i) = evMap T U (evBasis T i):=by
    intro i
    show evEquiv T U (evBasis T i) = evMap T U (evBasis T i)
    rw [evEquiv,Module.Basis.equiv_apply]
    simp only [Equiv.refl_apply,evBasis_apply,aO]
  exact congrFun (congrArg DFunLike.coe ((evBasis T).ext hb)) x
noncomputable def evIso {T U : Tri}
    (hd : ∀ i j,dist (T.pts i) (T.pts j) = dist (U.pts i) (U.pts j)) : aa ≃ₗᵢ[ℝ] aa:=
  (evEquiv T U).isometryOfInner (by
    intro x y
    rw [cs,cs]
    exact fI hd x y)
@[simp] theorem evIso_apply {T U : Tri}
    (hd : ∀ i j,dist (T.pts i) (T.pts j) = dist (U.pts i) (U.pts j)) (x : aa) :
    evIso hd x = evMap T U x:=by
  rw [evIso,LinearEquiv.coe_isometryOfInner,cs]
noncomputable def sssIso {T U : Tri}
    (hd : ∀ i j,dist (T.pts i) (T.pts j) = dist (U.pts i) (U.pts j)) : aa ≃ᵢ aa:=
  ((IsometryEquiv.addRight (-T.pts 0)).trans (evIso hd).toIsometryEquiv).trans
    (IsometryEquiv.addRight (U.pts 0))
theorem bG {T U : Tri}
    (hd : ∀ i j,dist (T.pts i) (T.pts j) = dist (U.pts i) (U.pts j)) (x : aa) :
    sssIso hd x = evMap T U (x + -T.pts 0) + U.pts 0:=by
  show evIso hd (x + -T.pts 0) + U.pts 0 = _
  rw [evIso_apply]
theorem congruent_of_dist {T U : Tri}
    (hd : ∀ i j,dist (T.pts i) (T.pts j) = dist (U.pts i) (U.pts j)) : T.Congruent U:=by
  refine ⟨sssIso hd,Equiv.refl _,?_⟩
  have mo : ∀ y : Fin 3,y = 0 \/ y = 1 \/ y = 2:=by decide
  intro k
  show sssIso hd (T.pts k) = U.pts k
  rcases mo k with rfl | rfl | rfl
  · rw [bG]
    have h0 : T.pts 0 + -T.pts 0 = (0 : aa):=by abel
    rw [h0,map_zero,zero_add]
  · rw [bG]
    have h1 : T.pts 1 + -T.pts 0 = ev T 0:=by simp [ev]; abel
    rw [h1,aO]
    show U.pts 1 - U.pts 0 + U.pts 0 = U.pts 1
    abel
  · rw [bG]
    have h2 : T.pts 2 + -T.pts 0 = ev T 1:=by simp [ev]; abel
    rw [h2,aO]
    show U.pts 2 - U.pts 0 + U.pts 0 = U.pts 2
    abel
end Erdos634.SssCongruent
end
section
namespace Erdos634.MarchFlank
open Erdos634.Geometry Erdos634.TilePlacement
theorem cornerAngle_pos (T : Tri) (j : Fin 3) :
    0 < cornerAngle (T.pts (j + 1)) (T.pts j) (T.pts (j + 2)):=by
  rcases eq_or_lt_of_le (EuclideanGeometry.angle_nonneg
    (T.pts (j + 1)) (T.pts j) (T.pts (j + 2))) with h | h
  · exfalso
    have hz : cornerAngle (T.pts (j + 1)) (T.pts j) (T.pts (j + 2)) = 0:=h.symm
    rw [Erdos634.Geometry.cornerAngle] at hz
    have qh:=EuclideanGeometry.dist_eq_abs_sub_dist_of_angle_eq_zero hz
    have cn:=dl T j
    rcases abs_cases (dist (T.pts (j + 1)) (T.pts j) - dist (T.pts (j + 2)) (T.pts j)) with
      ⟨he,_⟩ | ⟨he,_⟩
    · rw [he,dist_comm (T.pts (j + 1)) (T.pts j),
        dist_comm (T.pts (j + 2)) (T.pts j)] at qh
      linarith
    ·
      have h2:=dl T (j + 2)
      have e1 : ∀ x : Fin 3,x + 2 + 1 = x:=by decide
      have e2 : ∀ x : Fin 3,x + 2 + 2 = x + 1:=by decide
      rw [e1,e2] at h2
      rw [he,dist_comm (T.pts (j + 1)) (T.pts j),
        dist_comm (T.pts (j + 2)) (T.pts j)] at qh
      rw [dist_comm (T.pts (j + 2)) (T.pts j),
        dist_comm (T.pts (j + 2)) (T.pts (j + 1))] at h2
      linarith
  · exact h
theorem kQ : ∀ j k : Fin 3,j ≠ k->∃ m,m ≠ j /\ m ≠ k:=by decide
theorem ia :
    ∀ i j k m : Fin 3,j ≠ k->m ≠ j->m ≠ k->i ≠ m->i = j \/ i = k:=by decide
theorem localAngle_ne_zero_of_mem (T : Tri) {p : aa} (hp : p ∈ T.carrier) :
    T.localAngle p ≠ 0:=by
  classical
  have hnn : ∀ i,0 ≤ T.basis.coord i p:=by
    rw [T.carrier_eq_nonneg_coord] at hp; exact hp
  rw [Tri.localAngle]
  split
  · exact ne_of_gt (cornerAngle_pos T _)
  · rename_i hv
    split
    · positivity
    · rename_i ag
      push_neg at ag
      obtain ⟨k,hk⟩:=ag
      have hk0 : T.basis.coord k p = 0:=le_antisymm hk (hnn k)
      have pz : ∀ j,j ≠ k->0 < T.basis.coord j p:=by
        intro j hj
        rcases lt_or_eq_of_le (hnn j) with h | h
        · exact h
        · exfalso
          have hsum:=T.basis.sum_coord_apply_eq_one (k:=ℝ) p
          obtain ⟨m,hmj,hmk⟩:=kQ j k hj
          have hm1 : T.basis.coord m p = 1:=by
            rw [Fin.sum_univ_three] at hsum
            fin_cases j <;> fin_cases k <;> fin_cases m <;> simp_all <;> linarith
          have hpm : p = T.pts m:=by
            refine T.basis.ext_elem fun i=>?_
            have hci : T.basis.coord i (T.pts m) = if i = m then 1 else 0:=
              AffineBasis.coord_apply T.basis i m
            rw [hci]
            by_cases him : i = m
            · subst him; simp [hm1]
            · have hz : T.basis.coord i p = 0:=by
                rcases ia i j k m hj hmj hmk him with h' | h'
                · rw [h',← h]
                · rw [h',hk0]
              simp [him,hz]
          exact hv ⟨m,hpm⟩
      split
      · exact Real.pi_ne_zero
      · rename_i hedge
        exact absurd ⟨k,hk0,pz⟩ hedge
end Erdos634.MarchFlank
end
section
namespace Erdos634.RouteOneVertexKill
open Erdos634.Geometry
theorem cornerAngle_lt_pi (T : Tri) (j : Fin 3) :
    cornerAngle (T.pts (j + 1)) (T.pts j) (T.pts (j + 2)) < Real.pi:=by
  rw [Erdos634.Geometry.cornerAngle]
  rcases lt_or_eq_of_le (EuclideanGeometry.angle_le_pi
    (T.pts (j + 1)) (T.pts j) (T.pts (j + 2))) with h | h
  · exact h
  · exfalso
    have oY : Collinear ℝ ({T.pts (j + 1),T.pts j,T.pts (j + 2)} : Set aa):=
      EuclideanGeometry.collinear_of_angle_eq_pi h
    have aF : ∀ i j : Fin 3,i = j \/ i = j + 1 \/ i = j + 2:=by decide
    have aE : Set.range T.pts ⊆ ({T.pts (j + 1),T.pts j,T.pts (j + 2)} : Set aa):=by
      rintro _ ⟨i,rfl⟩
      have:=aF i j
      rcases this with rfl | rfl | rfl <;> simp
    have oC : Collinear ℝ (Set.range T.pts):=oY.subset aE
    exact (affineIndependent_iff_not_collinear.mp T.indep) oC
end Erdos634.RouteOneVertexKill
end
section
open Complex
namespace Erdos634.KConj
open Erdos634.Geometry Erdos634.DissectionMap Erdos634.CertCoord
variable {N : ℕ}
noncomputable def vc (T : Tri) (p : aa) : ℝ:=∑ v,if T.pts v = p then T.angleAt v else 0
theorem kn (T : Tri) (v0 : Fin 3) : vc T (T.pts v0) = T.localAngle (T.pts v0):=by
  rw [vc,Tri.localAngle_vertex]
  have : ∀ v,(T.pts v = T.pts v0) ↔ v = v0:=fun v=>T.indep.injective.eq_iff
  simp only [this]
  rw [Finset.sum_ite_eq']; simp; rfl
theorem eI (T : Tri) (p : aa) (h : ∀ v,p ≠ T.pts v) : vc T p = 0:=by
  rw [vc]; exact Finset.sum_eq_zero (fun v _=>if_neg (fun h'=>h v h'.symm))
end Erdos634.KConj
end
section
namespace Erdos634.Draft.LaczFormal.Graph
abbrev V2 : Type:=ℝ × ℝ
def crs (u v : V2) : ℝ:=u.1 * v.2 - u.2 * v.1
def dt (u v : V2) : ℝ:=u.1 * v.1 + u.2 * v.2
def nsq (u : V2) : ℝ:=u.1 ^ 2 + u.2 ^ 2
def aJ (p q : V2) : Prop:=0 < crs p q \/ (crs p q = 0 /\ dt p q < 0)
def ax (p q z : V2) : Prop:=0 ≤ crs p z /\ 0 ≤ crs z q
def aB (p q z : V2) : Prop:=0 < crs p z /\ 0 < crs z q
def Par (u v : V2) : Prop:=crs u v = 0 /\ 0 < dt u v
theorem lF (u : V2) : 0 ≤ nsq u:=by unfold nsq; positivity
theorem bH {u : V2} (h : u ≠ 0) : 0 < nsq u:=by
  unfold nsq
  rcases lt_or_ge 0 (u.1 ^ 2 + u.2 ^ 2) with h1 | h1
  · exact h1
  · exfalso; apply h
    have h1' : u.1 ^ 2 + u.2 ^ 2 = 0:=le_antisymm h1 (by positivity)
    have : u.1 = 0:=by nlinarith [sq_nonneg u.1,sq_nonneg u.2]
    have h2 : u.2 = 0:=by nlinarith [sq_nonneg u.1,sq_nonneg u.2]
    exact Prod.ext this h2
theorem kj (u v : V2) : crs u v ^ 2 + dt u v ^ 2 = nsq u * nsq v:=by
  unfold crs dt nsq; ring
theorem mQ (p q r : V2) : nsq q * crs p r = dt q r * crs p q + crs q r * dt p q:=by
  unfold crs dt nsq; ring
theorem pu (p q r : V2) : nsq q * dt p r = dt p q * dt q r - crs p q * crs q r:=by
  unfold crs dt nsq; ring
theorem aJ.ne_p {p q : V2} (h : aJ p q) : p ≠ 0:=by
  rintro rfl
  unfold aJ crs dt at h
  simp at h
theorem aJ.ne_q {p q : V2} (h : aJ p q) : q ≠ 0:=by
  rintro rfl
  unfold aJ crs dt at h
  simp at h
theorem aH {u v : V2} (hv : v ≠ 0) (h1 : crs u v = 0) (h2 : dt u v = 0) : u = 0:=by
  have:=kj u v
  rw [h1,h2] at this
  have hn : nsq u * nsq v = 0:=by linarith
  rcases mul_eq_zero.mp hn with h | h
  · by_contra hu
    exact absurd h (bH hu).ne'
  · exact absurd h (bH hv).ne'
theorem Par.ne_left {u v : V2} (h : Par u v) : u ≠ 0:=by
  rintro rfl; unfold Par dt at h; simp at h
theorem Par.ne_right {u v : V2} (h : Par u v) : v ≠ 0:=by
  rintro rfl; unfold Par dt at h; simp at h
theorem Par.symm {u v : V2} (h : Par u v) : Par v u:=by
  obtain ⟨h1,h2⟩:=h
  refine ⟨?_,?_⟩
  · unfold crs at h1 ⊢; linarith
  · unfold dt at h2 ⊢; linarith
theorem Par.trans {u v w : V2} (h1 : Par u v) (h2 : Par v w) : Par u w:=by
  have hv : 0 < nsq v:=bH h1.ne_right
  obtain ⟨c1,d1⟩:=h1
  obtain ⟨c2,d2⟩:=h2
  have e1:=mQ u v w
  have e2:=pu u v w
  refine ⟨?_,?_⟩
  · have : nsq v * crs u w = 0:=by rw [e1,c1,c2]; ring
    exact (mul_eq_zero.mp this).resolve_left hv.ne'
  · have : nsq v * dt u w = dt u v * dt v w:=by rw [e2,c1]; ring
    have ag : 0 < nsq v * dt u w:=by rw [this]; exact mul_pos d1 d2
    exact (mul_pos_iff_of_pos_left hv).mp ag
theorem Par.smul {u v : V2} (h : Par u v) : ∃ c : ℝ,0 < c /\ u = (c * v.1,c * v.2):=by
  have hv : 0 < nsq v:=bH h.ne_right
  refine ⟨dt u v / nsq v,div_pos h.2 hv,?_⟩
  have h0 : u.1 * v.2 - u.2 * v.1 = 0:=h.1
  ext
  · show u.1 = (dt u v / nsq v) * v.1
    rw [div_mul_eq_mul_div,eq_div_iff hv.ne']
    unfold dt nsq; linear_combination v.2 * h0
  · show u.2 = (dt u v / nsq v) * v.2
    rw [div_mul_eq_mul_div,eq_div_iff hv.ne']
    unfold dt nsq; linear_combination (-v.1) * h0
theorem mK {u v : V2} {c : ℝ} (hc : 0 < c) (hv : v ≠ 0) (h : u = (c * v.1,c * v.2)) : Par u v:=by
  subst h
  refine ⟨?_,?_⟩
  · unfold crs; ring
  · unfold dt
    have:=bH hv
    unfold nsq at this
    nlinarith [mul_pos hc this]
theorem gk {p q z : V2} {c : ℝ} (hc : 0 < c) (h : aB p q z) :
    aB p q (c * z.1,c * z.2):=by
  unfold aB crs at *
  constructor <;> nlinarith [h.1,h.2]
theorem bS {p q z : V2} {c : ℝ} (hc : 0 < c) :
    aB p q (c * z.1,c * z.2) ↔ aB p q z:=by
  refine ⟨fun h=>?_,gk hc⟩
  have:=gk (inv_pos.mpr hc) h
  have e : ((c⁻¹ * (c * z.1),c⁻¹ * (c * z.2)) : V2) = z:=by
    ext <;> simp <;> field_simp
  simpa [e] using this
theorem aY (A B : ℝ) (hA : 0 < A) : ∃ δ > 0,∀ ε : ℝ,0 < ε->ε < δ->0 < A + ε * B:=by
  refine ⟨A / (|B| + 1),by positivity,fun ε hε hεδ=>?_⟩
  have h1 : ε * (|B| + 1) < A:=by
    have:=(lt_div_iff₀ (by positivity : (0:ℝ) < |B| + 1)).mp hεδ
    linarith
  have h2 : -(ε * |B|) ≤ ε * B:=by
    have:=neg_abs_le B
    nlinarith
  nlinarith [abs_nonneg B]
def bu (q : V2) (ε : ℝ) : V2:=(q.1 - ε * q.2,q.2 + ε * q.1)
def aZ (q : V2) (ε : ℝ) : V2:=(q.1 + ε * q.2,q.2 - ε * q.1)
theorem aU {p q : V2} (hs : aJ p q) :
    ∃ δ > 0,∀ ε : ℝ,0 < ε->ε < δ->aB p q (aZ q ε):=by
  have hq:=bH hs.ne_q
  have e1 : ∀ ε,crs p (aZ q ε) = crs p q - ε * dt p q:=by
    intro ε; unfold crs dt aZ; ring
  have e2 : ∀ ε,crs (aZ q ε) q = ε * nsq q:=by
    intro ε; unfold crs aZ nsq; ring
  rcases hs with h | ⟨h0,hd⟩
  · obtain ⟨δ,hδ,H⟩:=aY (crs p q) (-(dt p q)) h
    refine ⟨δ,hδ,fun ε hε hεδ=>⟨?_,?_⟩⟩
    · rw [e1]; have:=H ε hε hεδ; linarith
    · rw [e2]; positivity
  · refine ⟨1,one_pos,fun ε hε _=>⟨?_,?_⟩⟩
    · rw [e1,h0]; nlinarith
    · rw [e2]; positivity
theorem fp {p q r : V2} (h1 : 0 < crs p r) (h2 : 0 < crs r q) :
    ∃ δ > 0,∀ ε : ℝ,0 < ε->ε < δ->aB p q (aZ r ε):=by
  have e1 : ∀ ε,crs p (aZ r ε) = crs p r + ε * (-(dt p r)):=by
    intro ε; unfold crs dt aZ; ring
  have e2 : ∀ ε,crs (aZ r ε) q = crs r q + ε * dt r q:=by
    intro ε; unfold crs dt aZ; ring
  obtain ⟨d1,hd1,H1⟩:=aY (crs p r) (-(dt p r)) h1
  obtain ⟨d2,hd2,H2⟩:=aY (crs r q) (dt r q) h2
  refine ⟨min d1 d2,lt_min hd1 hd2,fun ε hε hεδ=>⟨?_,?_⟩⟩
  · rw [e1]; exact H1 ε hε (lt_of_lt_of_le hεδ (min_le_left _ _))
  · rw [e2]; exact H2 ε hε (lt_of_lt_of_le hεδ (min_le_right _ _))
theorem gW (A B : ℝ) (h : ∀ N : ℕ,∃ n : ℕ,N < n /\ 0 ≤ A + (1 / ((n : ℝ) + 1)) * B) : 0 ≤ A:=by
  by_contra hA
  push_neg at hA
  obtain ⟨N,hN⟩:=exists_nat_gt (|B| / (-A))
  obtain ⟨n,hnN,hn⟩:=h N
  have hn1 : (N : ℝ) < n:=by exact_mod_cast hnN
  have ag : (0 : ℝ) < n + 1:=by positivity
  have h1 : |B| / (-A) < (n : ℝ) + 1:=by linarith
  have h2 : |B| < ((n : ℝ) + 1) * (-A):=by
    have:=(div_lt_iff₀ (by linarith : (0:ℝ) < -A)).mp h1
    linarith
  have h3 : (1 / ((n : ℝ) + 1)) * B ≤ (1 / ((n : ℝ) + 1)) * |B|:=
    mul_le_mul_of_nonneg_left (le_abs_self B) (by positivity)
  have h4 : (1 / ((n : ℝ) + 1)) * |B| < -A:=by
    rw [one_div,inv_mul_lt_iff₀ ag]; linarith
  linarith
theorem eP {A B ε0 : ℝ} (hA : 0 ≤ A) (h0 : 0 ≤ A + ε0 * B) (hε0 : 0 < ε0) :
    ∀ ε : ℝ,0 < ε->ε ≤ ε0->0 ≤ A + ε * B:=by
  intro ε hε hle
  rcases le_total 0 B with hB | hB
  · nlinarith
  · nlinarith
section Family
variable {ι : Type*} [Fintype ι] (p q : ι->V2)
def jN : Prop:=∀ z : V2,∃ s,ax (p s) (q s) z
def Disjoint' : Prop:=∀ s t,s ≠ t->∀ z,¬ (aB (p s) (q s) z /\ aB (p t) (q t) z)
def ly : Prop:=∀ s,aJ (p s) (q s)
theorem my (gm : jN p q) (r : V2) :
    ∃ t,∃ δ > 0,0 ≤ crs (p t) r /\ 0 ≤ crs r (q t) /\
      ∀ ε : ℝ,0 < ε->ε ≤ δ->ax (p t) (q t) (bu r ε):=by
  classical
  choose s hs using fun n : ℕ=>gm (bu r (1 / ((n : ℝ) + 1)))
  haveI : Nonempty ι:=⟨s 0⟩
  obtain ⟨t,ht⟩:=Finite.exists_infinite_fiber s
  have oP : (s ⁻¹' {t}).Infinite:=Set.infinite_coe_iff.mp ht
  have ay : ∀ N : ℕ,∃ n : ℕ,N < n /\ ax (p t) (q t) (bu r (1 / ((n : ℝ) + 1))):=by
    intro N
    obtain ⟨n,hn,hnN⟩:=oP.exists_gt N
    refine ⟨n,hnN,?_⟩
    have : s n = t:=hn
    rw [← this]; exact hs n
  have f1 : ∀ ε : ℝ,crs (p t) (bu r ε) = crs (p t) r + ε * dt (p t) r:=by
    intro ε; unfold crs dt bu; ring
  have f2 : ∀ ε : ℝ,crs (bu r ε) (q t) = crs r (q t) + ε * (-(dt r (q t))):=by
    intro ε; unfold crs dt bu; ring
  have hA1 : 0 ≤ crs (p t) r:=gW _ (dt (p t) r) (fun N=>by
    obtain ⟨n,hn,h⟩:=ay N
    exact ⟨n,hn,by rw [← f1]; exact h.1⟩)
  have hA2 : 0 ≤ crs r (q t):=gW _ (-(dt r (q t))) (fun N=>by
    obtain ⟨n,hn,h⟩:=ay N
    exact ⟨n,hn,by rw [← f2]; exact h.2⟩)
  obtain ⟨n0,-,h0⟩:=ay 0
  refine ⟨t,1 / ((n0 : ℝ) + 1),by positivity,hA1,hA2,fun ε hε hle=>⟨?_,?_⟩⟩
  · rw [f1]
    have h01 : 0 ≤ crs (p t) r + (1 / ((n0 : ℝ) + 1)) * dt (p t) r:=by rw [← f1]; exact h0.1
    exact eP hA1 h01 (by positivity) ε hε hle
  · rw [f2]
    have h02 : 0 ≤ crs r (q t) + (1 / ((n0 : ℝ) + 1)) * (-(dt r (q t))):=by rw [← f2]; exact h0.2
    exact eP hA2 h02 (by positivity) ε hε hle
theorem kp {ps qs pt qt : V2} (hs : aJ ps qs) (ht : aJ pt qt)
    (cQ : 0 < crs qs qt->∀ z,¬ (aB ps qs z /\ aB pt qt z))
    (A1 : 0 ≤ crs pt qs) (A2 : 0 ≤ crs qs qt) (δ : ℝ) (hδ : 0 < δ)
    (ay : ∀ ε : ℝ,0 < ε->ε ≤ δ->ax pt qt (bu qs ε)) :
    Par pt qs:=by
  have hq : qs ≠ 0:=hs.ne_q
  have hp : pt ≠ 0:=ht.ne_p
  have f1 : ∀ ε : ℝ,crs pt (bu qs ε) = crs pt qs + ε * dt pt qs:=by
    intro ε; unfold crs dt bu; ring
  have f2 : ∀ ε : ℝ,crs (bu qs ε) qt = crs qs qt + ε * (-(dt qs qt)):=by
    intro ε; unfold crs dt bu; ring
  have m1:=(ay δ hδ le_rfl).1
  have m2:=(ay δ hδ le_rfl).2
  rw [f1] at m1
  rw [f2] at m2
  rcases A1.eq_or_lt with hA1 | hA1
  ·
    refine ⟨hA1.symm,?_⟩
    rw [← hA1] at m1
    have hd0 : 0 ≤ dt pt qs:=by nlinarith
    rcases hd0.eq_or_lt with hd | hd
    · exfalso; exact hp (aH hq hA1.symm hd.symm)
    · exact hd
  · exfalso
    rcases A2.eq_or_lt with hA2 | hA2
    · have htq:=ht.ne_q
      have hd : dt qs qt ≤ 0:=by rw [← hA2] at m2; nlinarith
      have e:=mQ pt qs qt
      rw [← hA2] at e
      have hq':=bH hq
      have hqt : crs qt qs = 0:=by unfold crs at hA2 ⊢; linarith
      rcases ht with h | ⟨h0,_⟩
      · have : nsq qs * crs pt qt ≤ 0:=by rw [e]; nlinarith
        nlinarith [mul_pos hq' h]
      · have h3 : dt qs qt * crs pt qs = 0:=by rw [h0,mul_zero] at e; linarith
        have h4 : dt qs qt = 0:=(mul_eq_zero.mp h3).resolve_right hA1.ne'
        have h5 : dt qt qs = 0:=by unfold dt at h4 ⊢; linarith
        exact htq (aH hq hqt h5)
    ·
      have hst:=cQ hA2
      obtain ⟨d1,hd1,H1⟩:=aU hs
      obtain ⟨d2,hd2,H2⟩:=fp hA1 hA2
      set ε:=min d1 d2 / 2 with hε
      have hεpos : 0 < ε:=by have:=lt_min hd1 hd2; positivity
      have hε1 : ε < d1:=by have:=min_le_left d1 d2; linarith [lt_min hd1 hd2]
      have hε2 : ε < d2:=by have:=min_le_right d1 d2; linarith [lt_min hd1 hd2]
      exact hst (aZ qs ε) ⟨H1 ε hεpos hε1,H2 ε hεpos hε2⟩
theorem kR (hok : ly p q) (gm : jN p q) (ez : Disjoint' p q) (s : ι) :
    ∃ t,Par (p t) (q s):=by
  obtain ⟨t,δ,hδ,A1,A2,ay⟩:=my p q gm (q s)
  refine ⟨t,kp (hok s) (hok t) ?_ A1 A2 δ hδ ay⟩
  intro ag z
  have hst : s ≠ t:=by
    rintro rfl
    unfold crs at ag
    linarith
  exact ez s t hst z
theorem jd (hok : ly p q) (ez : Disjoint' p q) {s s' : ι} (hss : s ≠ s') :
    ¬ Par (q s') (q s):=by
  intro al
  obtain ⟨c,hc,hcq⟩:=al.smul
  obtain ⟨d1,hd1,H1⟩:=aU (hok s)
  obtain ⟨d2,hd2,H2⟩:=aU (hok s')
  set ε:=min d1 d2 / 2 with hε
  have hεpos : 0 < ε:=by have:=lt_min hd1 hd2; positivity
  have hε1 : ε < d1:=by have:=min_le_left d1 d2; linarith [lt_min hd1 hd2]
  have hε2 : ε < d2:=by have:=min_le_right d1 d2; linarith [lt_min hd1 hd2]
  have h1:=H1 ε hεpos hε1
  have h2:=H2 ε hεpos hε2
  have hz : aZ (q s') ε = (c * (aZ (q s) ε).1,c * (aZ (q s) ε).2):=by
    rw [hcq]; unfold aZ; ext <;> simp <;> ring
  rw [hz] at h2
  exact ez s s' hss (aZ (q s) ε) ⟨h1,(bS hc).mp h2⟩
theorem mJ (hok : ly p q) (gm : jN p q) (ez : Disjoint' p q) :
    ∃ σ : ι->ι,(∀ s,Par (p (σ s)) (q s)) /\ Function.Bijective σ:=by
  choose σ hσ using kR p q hok gm ez
  refine ⟨σ,hσ,?_⟩
  have hinj : Function.Injective σ:=by
    intro s s' h
    by_contra hne
    apply jd p q hok ez hne
    have h1:=hσ s
    have h2:=hσ s'
    rw [← h] at h2
    exact h2.symm.trans h1
  exact ⟨hinj,Finite.injective_iff_surjective.mp hinj⟩
end Family
noncomputable def wd (p q : V2) : ℝ:=Complex.arg ⟨dt p q,crs p q⟩
theorem cc {p q : V2} (h : aJ p q) : 0 < wd p q:=by
  unfold wd
  rcases h with h | ⟨h0,hd⟩
  · have h1 : 0 ≤ Complex.arg ⟨dt p q,crs p q⟩:=Complex.arg_nonneg_iff.mpr (le_of_lt h)
    rcases h1.eq_or_lt with h2 | h2
    · exfalso
      have:=(Complex.arg_eq_zero_iff).mp h2.symm
      simp at this
      linarith [this.2]
    · exact h2
  · have : Complex.arg ⟨dt p q,crs p q⟩ = Real.pi:=by
      rw [Complex.arg_eq_pi_iff]; exact ⟨hd,h0⟩
    rw [this]; exact Real.pi_pos
theorem iT (m : ℕ) (u v : ℕ->V2) (hu : ∀ j,u j ≠ 0)
    (al : ∀ j,Par (u (j + 1)) (v j)) (hper : u m = u 0) :
    ∃ k : ℤ,∑ j ∈ Finset.range m,wd (u j) (v j) = 2 * Real.pi * k:=by
  classical
  set U : ℕ->ℂ:=fun j=>⟨(u j).1,(u j).2⟩ with hU
  set W : ℕ->ℂ:=fun j=>⟨dt (u j) (v j),crs (u j) (v j)⟩ with hW
  choose c hc hcu using fun j=>(al j).smul
  have rD : ∀ j,U j ≠ 0:=by
    intro j h
    apply hu j
    have h1:=congrArg Complex.re h
    have h2:=congrArg Complex.im h
    simp [hU] at h1 h2
    exact Prod.ext h1 h2
  have em : ∀ j,(starRingEnd ℂ) (U j) * U (j + 1) = (c j : ℂ) * W j:=by
    intro j
    have h1:=congrArg Prod.fst (hcu j)
    have h2:=congrArg Prod.snd (hcu j)
    apply Complex.ext
    · simp [hU,hW,dt]
      rw [h1,h2]; ring
    · simp [hU,hW,crs]
      rw [h1,h2]; ring
  have kC : ∏ j ∈ Finset.range m,(starRingEnd ℂ) (U j) * U (j + 1)
      = ∏ j ∈ Finset.range m,(starRingEnd ℂ) (U j) * U j:=by
    rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib]
    congr 1
    have e1:=Finset.prod_range_succ (fun j=>U j) m
    have e2:=Finset.prod_range_succ' (fun j=>U j) m
    have hUm : U m = U 0:=by simp [hU,hper]
    have : (∏ j ∈ Finset.range m,U (j + 1)) * U 0 = (∏ j ∈ Finset.range m,U j) * U 0:=by
      rw [← e2,← hUm,← e1]
    exact mul_right_cancel₀ (rD 0) this
  have hnn : ∀ j,(starRingEnd ℂ) (U j) * U j = ((‖U j‖ ^ 2 : ℝ) : ℂ):=by
    intro j; rw [Complex.conj_mul']; push_cast; rfl
  simp only [em,hnn] at kC
  rw [Finset.prod_mul_distrib] at kC
  have hW' : ∀ j,((‖W j‖ : ℝ) : ℂ) * Complex.exp ((Complex.arg (W j) : ℂ) * Complex.I) = W j:=fun j=>
    Complex.norm_mul_exp_arg_mul_I (W j)
  have nx : ∏ j ∈ Finset.range m,W j
      = ((∏ j ∈ Finset.range m,‖W j‖ : ℝ) : ℂ) * Complex.exp (((∑ j ∈ Finset.range m,Complex.arg (W j) : ℝ) : ℂ) * Complex.I):=by
    conv_lhs=>rw [Finset.prod_congr rfl (fun j _=>(hW' j).symm)]
    rw [Finset.prod_mul_distrib,← Complex.exp_sum]
    push_cast
    rw [Finset.sum_mul]
  have qn : ∀ j,Complex.arg (W j) = wd (u j) (v j):=fun j=>rfl
  simp only [qn] at nx
  set S : ℝ:=∑ j ∈ Finset.range m,wd (u j) (v j) with hS
  have mf : ((∏ j ∈ Finset.range m,c j : ℝ) : ℂ) * (((∏ j ∈ Finset.range m,‖W j‖ : ℝ) : ℂ) * Complex.exp ((S : ℂ) * Complex.I))
      = ((∏ j ∈ Finset.range m,‖U j‖ ^ 2 : ℝ) : ℂ):=by
    rw [← nx]; push_cast at kC ⊢; exact kC
  have nt : 0 < ∏ j ∈ Finset.range m,c j:=Finset.prod_pos (fun j _=>hc j)
  have mg : 0 < ∏ j ∈ Finset.range m,‖W j‖:=by
    apply Finset.prod_pos
    intro j _
    have : W j ≠ 0:=by
      intro h0
      have h1:=congrArg Complex.re h0
      have h2:=congrArg Complex.im h0
      simp [hW] at h1 h2
      exact hu j (aH (al j).ne_right h2 h1)
    exact norm_pos_iff.mpr this
  set R1 : ℝ:=(∏ j ∈ Finset.range m,c j) * ∏ j ∈ Finset.range m,‖W j‖ with hR1def
  set R2 : ℝ:=∏ j ∈ Finset.range m,‖U j‖ ^ 2 with hR2def
  have hR1 : 0 < R1:=mul_pos nt mg
  have hR2 : 0 ≤ R2:=Finset.prod_nonneg (fun _ _=>by positivity)
  have mf' : (R1 : ℂ) * Complex.exp ((S : ℂ) * Complex.I) = (R2 : ℂ):=by
    rw [← mf,hR1def]; push_cast; ring
  have dE:=congrArg (fun z : ℂ=>‖z‖) mf'
  simp only [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs] at dE
  rw [abs_of_pos hR1,abs_of_nonneg hR2] at dE
  have oR : Complex.exp ((S : ℂ) * Complex.I) = 1:=by
    have h1 : (R1 : ℂ) * Complex.exp ((S : ℂ) * Complex.I) = (R1 : ℂ) * 1:=by
      rw [mf',← dE]; ring
    exact mul_left_cancel₀ (by exact_mod_cast hR1.ne') h1
  obtain ⟨n,hn⟩:=Complex.exp_eq_one_iff.mp oR
  have him:=congrArg Complex.im hn
  simp at him
  exact ⟨n,by linarith⟩
section Cycle
variable {ι : Type*} [Fintype ι] (p q : ι->V2)
theorem mx [Nonempty ι] (hok : ly p q) (gm : jN p q) (ez : Disjoint' p q)
    (hsum : ∑ s,wd (p s) (q s) = 2 * Real.pi) :
    ∃ e : ℕ->ι,(∀ n,Par (p (e (n + 1))) (q (e n))) /\ (∀ n,e (n + Fintype.card ι) = e n) /\
      Set.InjOn e (Set.Iio (Fintype.card ι)) /\ (∀ s,∃ j < Fintype.card ι,e j = s):=by
  classical
  obtain ⟨σ,hσ,hb⟩:=mJ p q hok gm ez
  obtain ⟨s0⟩:=‹Nonempty ι›
  set σe : Equiv.Perm ι:=Equiv.ofBijective σ hb with hσe
  have rh : σ^[orderOf σe] s0 = s0:=by
    have h1 : (σe ^ orderOf σe) s0 = s0:=by rw [pow_orderOf_eq_one]; rfl
    have h2:=congrArg (fun g : ι->ι=>g s0) (Equiv.Perm.iterate_eq_pow σe (orderOf σe))
    exact h2.trans h1
  have mq : Function.IsPeriodicPt σ (orderOf σe) s0:=rh
  have nh : 0 < Function.minimalPeriod σ s0:=
    mq.minimalPeriod_pos (orderOf_pos σe)
  set m:=Function.minimalPeriod σ s0 with hm
  set e : ℕ->ι:=fun j=>σ^[j] s0 with he
  have hem : e m = e 0:=Function.isPeriodicPt_minimalPeriod σ s0
  have em : ∀ n,e (n + 1) = σ (e n):=fun n=>Function.iterate_succ_apply' σ n s0
  have qz : ∀ n,Par (p (e (n + 1))) (q (e n)):=fun n=>by rw [em]; exact hσ _
  have cD : ∀ n,e (n + m) = e n:=fun n=>by
    show σ^[n + m] s0 = σ^[n] s0
    rw [Function.iterate_add_apply]
    exact congrArg (σ^[n]) (Function.isPeriodicPt_minimalPeriod σ s0)
  have hinj : Set.InjOn e (Set.Iio m):=Function.iterate_injOn_Iio_minimalPeriod
  obtain ⟨k,hk⟩:=iT m (fun j=>p (e j)) (fun j=>q (e j)) (fun j=>(hok (e j)).ne_p)
    qz (by show p (e m) = p (e 0); rw [hem])
  have lY : ∀ s,0 < wd (p s) (q s):=fun s=>cc (hok s)
  have lm : 0 < ∑ j ∈ Finset.range m,wd (p (e j)) (q (e j)):=
    Finset.sum_pos (fun j _=>lY _) ⟨0,Finset.mem_range.mpr nh⟩
  rw [hk] at lm
  have hk1 : 1 ≤ k:=by
    by_contra h
    push_neg at h
    have : (k : ℝ) ≤ 0:=by exact_mod_cast (by omega : k ≤ 0)
    nlinarith [Real.pi_pos]
  have hk1' : (1 : ℝ) ≤ k:=by exact_mod_cast hk1
  set O : Fs ι:=(Finset.range m).image e with hO
  have on : Set.InjOn e (↑(Finset.range m) : Set ℕ):=by
    intro a ha b hb' h
    exact hinj (by simpa using ha) (by simpa using hb') h
  have qA : ∑ s ∈ O,wd (p s) (q s) = ∑ j ∈ Finset.range m,wd (p (e j)) (q (e j)):=
    Finset.sum_image on
  have hsd:=Finset.sum_sdiff (f:=fun s=>wd (p s) (q s)) (Finset.subset_univ O)
  have aW : ∀ s,s ∈ O:=by
    intro s
    by_contra hs
    have hsm : s ∈ Finset.univ \ O:=by simp [hs]
    have h1 : wd (p s) (q s) ≤ ∑ x ∈ Finset.univ \ O,wd (p x) (q x):=
      Finset.single_le_sum (f:=fun x=>wd (p x) (q x)) (fun x _=>(lY x).le) hsm
    have h2:=lY s
    rw [qA,hk] at hsd
    nlinarith [Real.pi_pos]
  have cj : Fintype.card ι = m:=by
    have : O = Finset.univ:=Finset.eq_univ_iff_forall.mpr aW
    rw [← Finset.card_univ,← this,hO,Finset.card_image_of_injOn on,Finset.card_range]
  refine ⟨e,qz,?_,?_,?_⟩
  · intro n; rw [cj]; exact cD n
  · rw [cj]; exact hinj
  · intro s
    obtain ⟨j,hj,hjs⟩:=Finset.mem_image.mp (aW s)
    exact ⟨j,by rw [cj]; exact Finset.mem_range.mp hj,hjs⟩
end Cycle
end Erdos634.Draft.LaczFormal.Graph
end
section
namespace Erdos634.Draft.LaczFormal.Graph
open Erdos634.Geometry
def ad (x : aa) : V2:=(x 0,x 1)
theorem bW (u v : aa) : crs (ad u) (ad v) = ae u v:=rfl
theorem oa (u v : aa) : dt (ad u) (ad v) = inner ℝ u v:=by
  rw [Erdos634.Geometry.inner_coords]; rfl
theorem bF {u : aa} (hu : u ≠ 0) : ad u ≠ 0:=by
  intro h
  apply hu
  have h0 : u 0 = 0:=congrArg Prod.fst h
  have h1 : u 1 = 0:=congrArg Prod.snd h
  ext i; fin_cases i <;> simp [h0,h1]
theorem jx (u : aa) : nsq (ad u) = ‖u‖ ^ 2:=by
  rw [Erdos634.Geometry.norm_sq_coords]; rfl
theorem ik {u w : aa} (hu : u ≠ 0) (hw : w ≠ 0) (hc : 0 ≤ ae u w) :
    wd (ad u) (ad w) = InnerProductGeometry.angle u w:=by
  unfold wd
  have hz : (⟨dt (ad u) (ad w),crs (ad u) (ad w)⟩ : ℂ) ≠ 0:=by
    intro h
    have h1:=congrArg Complex.re h
    have h2:=congrArg Complex.im h
    simp at h1 h2
    exact bF hu (aH (bF hw) h2 h1)
  rw [Complex.arg_of_im_nonneg_of_ne_zero (by simpa [bW] using hc) hz]
  unfold InnerProductGeometry.angle
  congr 1
  have hn : ‖(⟨dt (ad u) (ad w),crs (ad u) (ad w)⟩ : ℂ)‖ = ‖u‖ * ‖w‖:=by
    have h1 : ‖(⟨dt (ad u) (ad w),crs (ad u) (ad w)⟩ : ℂ)‖ ^ 2 = (‖u‖ * ‖w‖) ^ 2:=by
      rw [Complex.sq_norm,Complex.normSq_mk,mul_pow,← jx,← jx,← kj]
      ring
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h1
  rw [hn]
  show dt (ad u) (ad w) / (‖u‖ * ‖w‖) = _
  rw [oa]
theorem gX {u w : aa} (hu : u ≠ 0) (hw : w ≠ 0) (hc : ae u w ≤ 0) :
    wd (ad w) (ad u) = InnerProductGeometry.angle u w:=by
  rw [InnerProductGeometry.angle_comm]
  exact ik hw hu (by rw [az]; linarith)
def bk (T : Tri) (V : aa) (p q : V2) : Prop:=
  ∃ r > 0,∀ y : aa,dist y V < r->(y ∈ T.carrier ↔ ax p q (ad (y - V)))
def be (T : Tri) (V : aa) (p q : V2) : Prop:=
  (∃ k : Fin 3,T.pts k = V /\
      ((p = ad (T.pts (k + 1) - V) /\ q = ad (T.pts (k + 2) - V)) \/
       (p = ad (T.pts (k + 2) - V) /\ q = ad (T.pts (k + 1) - V)))) \/
  ((∀ k,T.pts k ≠ V) /\ ∃ m : Fin 3,T.basis.coord m V = 0 /\ (∀ j,j ≠ m->0 < T.basis.coord j V) /\
      q = (-p.1,-p.2) /\ (p = ad (T.pts (m + 2) - T.pts (m + 1)) \/ p = ad (T.pts (m + 1) - T.pts (m + 2))))
theorem gf {u w : aa} (hc : 0 < ae u w) (z : aa) :
    z ∈ aj u w ↔ ax (ad u) (ad w) (ad z):=by
  unfold aj ax
  simp only [Set.mem_setOf_eq,bW]
  constructor
  · rintro ⟨h1,h2⟩
    exact ⟨(mul_nonneg_iff_of_pos_right hc).mp h1,(mul_nonneg_iff_of_pos_right hc).mp h2⟩
  · rintro ⟨h1,h2⟩
    exact ⟨mul_nonneg h1 hc.le,mul_nonneg h2 hc.le⟩
theorem gg {u w : aa} (hc : ae u w < 0) (z : aa) :
    z ∈ aj u w ↔ ax (ad w) (ad u) (ad z):=by
  unfold aj ax
  simp only [Set.mem_setOf_eq,bW]
  have e1 : ae w z = - ae z w:=az w z
  have e2 : ae z u = - ae u z:=az z u
  constructor
  · rintro ⟨h1,h2⟩
    constructor
    · rw [e1]; nlinarith
    · rw [e2]; nlinarith
  · rintro ⟨h1,h2⟩
    rw [e1] at h1; rw [e2] at h2
    constructor <;> nlinarith
theorem eg (T : Tri) (j : Fin 3) :
    ∃ p q : V2,aJ p q /\ bk T (T.pts j) p q /\ wd p q = T.localAngle (T.pts j) /\
      be T (T.pts j) p q:=by
  obtain ⟨r,hr,hEq⟩:=T.inter_ball_eq_vertexCone j
  have hu : T.edgeVec j ≠ 0:=T.edgeVec_ne_zero j
  have hv : T.edgeVec' j ≠ 0:=T.edgeVec'_ne_zero j
  have hD : ae (T.edgeVec j) (T.edgeVec' j) = T.det:=T.cross_edgeVec j
  have dh : T.det ≠ 0:=T.det_ne_zero
  have db : T.localAngle (T.pts j) = InnerProductGeometry.angle (T.edgeVec j) (T.edgeVec' j):=by
    rw [T.localAngle_vertex,T.cornerAngle_eq_angle]
  have ay : ∀ y : aa,dist y (T.pts j) < r->
      (y ∈ T.carrier ↔ y - T.pts j ∈ aj (T.edgeVec j) (T.edgeVec' j)):=by
    intro y hy
    have h : y ∈ T.carrier ∩ Metric.ball (T.pts j) r ↔
        y ∈ {y : aa | y - T.pts j ∈ aj (T.edgeVec j) (T.edgeVec' j)} ∩ Metric.ball (T.pts j) r:=by
      rw [hEq]
    have hb : y ∈ Metric.ball (T.pts j) r:=by simpa [Metric.mem_ball] using hy
    simpa [hb] using h
  rcases lt_or_gt_of_ne dh with bf | ag
  · refine ⟨ad (T.edgeVec' j),ad (T.edgeVec j),Or.inl ?_,⟨r,hr,fun y hy=>?_⟩,?_,Or.inl ⟨j,rfl,Or.inr ⟨rfl,rfl⟩⟩⟩
    · rw [bW,az,hD]; linarith
    · rw [ay y hy,gg (by rw [hD]; exact bf)]
    · rw [db]
      exact gX hu hv (by rw [hD]; exact bf.le)
  · refine ⟨ad (T.edgeVec j),ad (T.edgeVec' j),Or.inl ?_,⟨r,hr,fun y hy=>?_⟩,?_,Or.inl ⟨j,rfl,Or.inl ⟨rfl,rfl⟩⟩⟩
    · rw [bW,hD]; exact ag
    · rw [ay y hy,gf (by rw [hD]; exact ag)]
    · rw [db]
      exact ik hu hv (by rw [hD]; exact ag.le)
theorem ao (p : V2) (z : V2) : ax p (-p.1,-p.2) z ↔ 0 ≤ crs p z:=by
  unfold ax crs
  constructor
  · rintro ⟨h,_⟩; exact h
  · intro h; exact ⟨h,by nlinarith⟩
theorem bU (j : Fin 3) : j + 1 ≠ j + 2:=by revert j; decide
theorem bT (j : Fin 3) : j + 1 ≠ j:=by revert j; decide
theorem cv (j : Fin 3) : j + 2 ≠ j:=by revert j; decide
theorem nZ (m : Fin 3) : (m + 1) + 2 = m:=by revert m; decide
theorem nY (m : Fin 3) : (m + 1) + 1 = m + 2:=by revert m; decide
theorem bg (T : Tri) (m : Fin 3) (V : aa) (h0 : T.basis.coord m V = 0)
    (ag : ∀ j,j ≠ m->0 < T.basis.coord j V) : T.localAngle V = Real.pi:=by
  classical
  have hv : ¬ ∃ j,V = T.pts j:=by
    rintro ⟨j,hj⟩
    have h1 : T.basis.coord (j + 1) V = 0:=by rw [hj]; exact T.basis.coord_apply_ne (bT j)
    have h2 : T.basis.coord (j + 2) V = 0:=by rw [hj]; exact T.basis.coord_apply_ne (cv j)
    by_cases hm1 : j + 1 = m
    · have hm2 : j + 2 ≠ m:=fun h=>bU j (hm1.trans h.symm)
      exact absurd h2 (ag _ hm2).ne'
    · exact absurd h1 (ag _ hm1).ne'
  have hIn : ¬ ∀ j,0 < T.basis.coord j V:=fun h=>absurd h0 (ne_of_gt (h m))
  rw [Tri.localAngle,dif_neg hv,if_neg hIn,if_pos ⟨m,h0,ag⟩]
theorem ca (p : V2) : crs p (-p.1,-p.2) = 0:=by unfold crs; ring
theorem cp {p : V2} (hp : p ≠ 0) : dt p (-p.1,-p.2) < 0:=by
  have:=bH hp
  unfold dt; unfold nsq at this; nlinarith
theorem aN {p : V2} (hp : p ≠ 0) : wd p (-p.1,-p.2) = Real.pi:=by
  unfold wd
  rw [Complex.arg_eq_pi_iff]
  exact ⟨cp hp,ca p⟩
theorem lA {a : V2} (ha : a ≠ 0) : wd (-a.1,-a.2) a = Real.pi:=by
  have hp : ((-a.1,-a.2) : V2) ≠ 0:=by
    intro h; apply ha
    have h1 : -a.1 = 0:=congrArg Prod.fst h
    have h2 : -a.2 = 0:=congrArg Prod.snd h
    exact Prod.ext (show a.1 = 0 by linarith) (show a.2 = 0 by linarith)
  have:=aN hp
  simpa using this
theorem dd (T : Tri) (m : Fin 3) (V : aa) (h0 : T.basis.coord m V = 0)
    (ag : ∀ j,j ≠ m->0 < T.basis.coord j V) :
    ∃ p q : V2,aJ p q /\ bk T V p q /\ wd p q = T.localAngle V /\ be T V p q:=by
  classical
  set e : aa:=T.pts (m + 2) - T.pts (m + 1) with hedef
  have he : e ≠ 0:=by
    rw [hedef,sub_ne_zero]
    intro h
    exact (bU m) (T.indep.injective h).symm
  have dh : T.det ≠ 0:=T.det_ne_zero
  have hcd : ∀ y : aa,T.basis.coord m y * T.det = ae e (y - T.pts (m + 1)):=by
    intro y
    have:=T.coord_mul_det (m + 1) y
    rw [nZ,nY] at this
    exact this
  have rp : ae e (V - T.pts (m + 1)) = 0:=by rw [← hcd V,h0,zero_mul]
  have hcr : ∀ y : aa,ae e (y - V) = T.basis.coord m y * T.det:=by
    intro y
    have : ae e (y - V) = ae e (y - T.pts (m + 1)) - ae e (V - T.pts (m + 1)):=by
      simp only [ae,PiLp.sub_apply]; ring
    rw [this,rp,← hcd y]; ring
  obtain ⟨r,hr,hEq⟩:=T.inter_ball_eq_halfplane m (x:=V) (ag _ (bT m))
    (ag _ (cv m))
  have ay : ∀ y : aa,dist y V < r->(y ∈ T.carrier ↔ 0 ≤ T.basis.coord m y):=by
    intro y hy
    have h : y ∈ T.carrier ∩ Metric.ball V r ↔ y ∈ {y | 0 ≤ T.basis.coord m y} ∩ Metric.ball V r:=by
      rw [hEq]
    have hb : y ∈ Metric.ball V r:=by simpa [Metric.mem_ball] using hy
    simpa [hb] using h
  have db : T.localAngle V = Real.pi:=bg T m V h0 ag
  have hv : ¬ ∃ j,V = T.pts j:=by
    rintro ⟨j,hj⟩
    have h1 : T.basis.coord (j + 1) V = 0:=by rw [hj]; exact T.basis.coord_apply_ne (bT j)
    have h2 : T.basis.coord (j + 2) V = 0:=by rw [hj]; exact T.basis.coord_apply_ne (cv j)
    by_cases hm1 : j + 1 = m
    · have hm2 : j + 2 ≠ m:=fun h=>bU j (hm1.trans h.symm)
      exact absurd h2 (ag _ hm2).ne'
    · exact absurd h1 (ag _ hm1).ne'
  have jU : ∀ k,T.pts k ≠ V:=fun k hk=>hv ⟨k,hk.symm⟩
  have qU : ad e ≠ 0:=bF he
  have ns : ∀ p : V2,crs p (-p.1,-p.2) = 0:=by intro p; unfold crs; ring
  have oT : ∀ p : V2,p ≠ 0->dt p (-p.1,-p.2) < 0:=by
    intro p hp
    have:=bH hp
    unfold dt; unfold nsq at this; nlinarith
  have hwd : ∀ p : V2,p ≠ 0->wd p (-p.1,-p.2) = Real.pi:=by
    intro p hp
    unfold wd
    rw [Complex.arg_eq_pi_iff]
    exact ⟨oT p hp,ns p⟩
  rcases lt_or_gt_of_ne dh with bf | hposd
  · set pp : V2:=ad (T.pts (m + 1) - T.pts (m + 2)) with hppdef
    have nf : T.pts (m + 1) - T.pts (m + 2) = -e:=by rw [hedef,neg_sub]
    have hpp : pp ≠ 0:=by rw [hppdef,nf]; exact bF (neg_ne_zero.mpr he)
    refine ⟨pp,(-pp.1,-pp.2),Or.inr ⟨ns pp,oT pp hpp⟩,⟨r,hr,fun y hy=>?_⟩,?_,
      Or.inr ⟨jU,m,h0,ag,rfl,Or.inr rfl⟩⟩
    · rw [ay y hy,ao,hppdef,bW,nf,cross_neg_left,hcr y]
      constructor
      · intro h; nlinarith [mul_nonneg h (neg_nonneg.mpr bf.le)]
      · intro h; by_contra hc; push_neg at hc; nlinarith [mul_pos_of_neg_of_neg hc bf]
    · rw [db]; exact hwd pp hpp
  · set pp : V2:=ad e with hppdef
    have hpp : pp ≠ 0:=qU
    refine ⟨pp,(-pp.1,-pp.2),Or.inr ⟨ns pp,oT pp hpp⟩,⟨r,hr,fun y hy=>?_⟩,?_,
      Or.inr ⟨jU,m,h0,ag,rfl,Or.inl rfl⟩⟩
    · rw [ay y hy,ao,hppdef,bW,hcr y]
      constructor
      · intro h; nlinarith [mul_nonneg h hposd.le]
      · intro h; by_contra hc; push_neg at hc; nlinarith [mul_neg_of_neg_of_pos hc hposd]
    · rw [db]; exact hwd pp hpp
theorem Tri.localAngle_eq_zero_of_not_mem (T : Tri) {V : aa} (h : V ∉ T.carrier) : T.localAngle V = 0:=by
  classical
  rw [Tri.localAngle]
  split
  · rename_i hv
    have pv : V ∈ Set.range T.pts:=⟨hv.choose,hv.choose_spec.symm⟩
    exact absurd (subset_convexHull ℝ _ pv) h
  · split
    · rename_i aW
      have cT : V ∈ interior T.carrier:=(T.mem_interior_iff_coord_pos _).mpr aW
      exact absurd (interior_subset cT) h
    · split
      · rename_i hedge
        obtain ⟨kk,hkk1,hkk2⟩:=hedge
        have ay : V ∈ T.carrier:=by
          rw [T.carrier_eq_nonneg_coord]
          intro j
          rcases eq_or_ne j kk with rfl | hne
          · exact hkk1.ge
          · exact (hkk2 j hne).le
        exact absurd ay h
      · rfl
theorem kw (T : Tri) {V : aa} (hV : V ∈ T.carrier) (cT : V ∉ interior T.carrier) :
    ∃ p q : V2,aJ p q /\ bk T V p q /\ wd p q = T.localAngle V /\ be T V p q:=by
  classical
  by_cases an : ∃ j,V = T.pts j
  · obtain ⟨j,rfl⟩:=an; exact eg T j
  · push_neg at an
    rcases T.classify (fun k h=>an k h) with ag | ⟨k,hk0,hk⟩ | ⟨k,hkneg⟩
    · exact absurd ((T.mem_interior_iff_coord_pos V).mpr ag) cT
    · exact dd T k V hk0 hk
    · rw [T.carrier_eq_nonneg_coord] at hV; exact absurd (hV k) (not_le.mpr hkneg)
variable {N : ℕ}
theorem bi {p q z : V2} {c : ℝ} (hc : 0 < c) :
    ax p q (c * z.1,c * z.2) ↔ ax p q z:=by
  unfold ax crs
  simp only
  constructor
  · rintro ⟨h1,h2⟩
    constructor
    · by_contra h; push_neg at h; nlinarith [mul_pos hc (neg_pos.mpr h)]
    · by_contra h; push_neg at h; nlinarith [mul_pos hc (neg_pos.mpr h)]
  · rintro ⟨h1,h2⟩
    constructor <;> nlinarith [mul_nonneg hc.le h1,mul_nonneg hc.le h2]
open Erdos634.CertCoord in
noncomputable def ptOf (V : aa) (z : V2) (ε : ℝ) : aa:=V + ε • mkPt z.1 z.2
open Erdos634.CertCoord in
theorem bM (V : aa) (z : V2) (ε : ℝ) : ad (ptOf V z ε - V) = (ε * z.1,ε * z.2):=by
  simp [ad,ptOf]
open Erdos634.CertCoord in
theorem aP (V : aa) (z : V2) {r : ℝ} (hr : 0 < r) :
    ∃ ε > 0,dist (ptOf V z ε) V < r:=by
  refine ⟨r / (2 * (‖mkPt z.1 z.2‖ + 1)),by positivity,?_⟩
  rw [dist_eq_norm]
  have : ptOf V z (r / (2 * (‖mkPt z.1 z.2‖ + 1))) - V = (r / (2 * (‖mkPt z.1 z.2‖ + 1))) • mkPt z.1 z.2:=by
    simp [ptOf]
  rw [this,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  have hn:=norm_nonneg (mkPt z.1 z.2)
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  nlinarith
def AtV (D : Dissection N) (V : aa) : Type:={i : Fin N // V ∈ (D.tile i).carrier}
noncomputable instance (D : Dissection N) (V : aa) : Fintype (AtV D V):=by
  classical unfold AtV; exact Subtype.fintype _
theorem fH {ι : Type*} [Finite ι] (r : ι->ℝ) (hr : ∀ i,0 < r i) : ∃ r0 > 0,∀ i,r0 ≤ r i:=by
  by_cases hne : Nonempty ι
  · obtain ⟨i0,hi0⟩:=Finite.exists_min r
    exact ⟨r i0,hr i0,hi0⟩
  · exact ⟨1,one_pos,fun i=>absurd ⟨i⟩ hne⟩
theorem bN {T : Tri} {V : aa} {p q : V2} {r : ℝ}
    (hr : ∀ y : aa,dist y V < r->(y ∈ T.carrier ↔ ax p q (ad (y - V))))
    {y : aa} (hy : dist y V < r) (hi : aB p q (ad (y - V))) : y ∈ interior T.carrier:=by
  have c0 : Continuous (fun y : aa=>y 0):=by fun_prop
  have c1 : Continuous (fun y : aa=>y 1):=by fun_prop
  have hc1 : Continuous (fun y : aa=>crs p (ad (y - V))):=by
    unfold crs ad; simp only [PiLp.sub_apply]; fun_prop
  have hc2 : Continuous (fun y : aa=>crs (ad (y - V)) q):=by
    unfold crs ad; simp only [PiLp.sub_apply]; fun_prop
  have bE : IsOpen {y : aa | dist y V < r /\ (0 < crs p (ad (y - V)) /\ 0 < crs (ad (y - V)) q)}:=
    (isOpen_lt (continuous_id.dist continuous_const) continuous_const).inter
      ((isOpen_lt continuous_const hc1).inter (isOpen_lt continuous_const hc2))
  refine interior_maximal ?_ bE ⟨hy,hi.1,hi.2⟩
  intro y ⟨hy1,hy2,hy3⟩
  exact (hr y hy1).mpr ⟨hy2.le,hy3.le⟩
end Erdos634.Draft.LaczFormal.Graph
end
section
namespace Erdos634.Draft.LaczFormal.Graph
open Erdos634.Geometry
variable {N : ℕ}
theorem cG (T : Tri) (m : Fin 3) (V : aa) (h0 : T.basis.coord m V = 0)
    (ag : ∀ j,j ≠ m->0 < T.basis.coord j V) : ∀ k,T.pts k ≠ V:=by
  intro k hk
  have h1 : T.basis.coord (k + 1) V = 0:=by rw [← hk]; exact T.basis.coord_apply_ne (bT k)
  have h2 : T.basis.coord (k + 2) V = 0:=by rw [← hk]; exact T.basis.coord_apply_ne (cv k)
  by_cases hm1 : k + 1 = m
  · have hm2 : k + 2 ≠ m:=fun h=>bU k (hm1.trans h.symm)
    exact absurd h2 (ag _ hm2).ne'
  · exact absurd h1 (ag _ hm1).ne'
theorem kf {a : V2} (ha : a ≠ 0) : aJ (-a.1,-a.2) a:=by
  have hp : ((-a.1,-a.2) : V2) ≠ 0:=by
    intro h; apply ha
    have h1 : -a.1 = 0:=congrArg Prod.fst h
    have h2 : -a.2 = 0:=congrArg Prod.snd h
    exact Prod.ext (show a.1 = 0 by linarith) (show a.2 = 0 by linarith)
  right
  have h1:=ca (-a.1,-a.2)
  have h2:=cp hp
  simp only [neg_neg] at h1 h2
  exact ⟨h1,h2⟩
end Erdos634.Draft.LaczFormal.Graph
end
section
open Erdos634.Geometry
namespace Erdos634.Draft.LaczFormal.Graph
variable {N : ℕ}
theorem mM (σ : Equiv.Perm (Fin 3)) (k : Fin 3) :
    (σ (k + 2) + 1 = σ k /\ σ (k + 2) + 2 = σ (k + 1)) \/ (σ (k + 2) + 1 = σ (k + 1) /\ σ (k + 2) + 2 = σ k):=by
  revert σ k; decide
theorem mw (k : Fin 3) : k + 2 + 1 = k:=by revert k; decide
theorem mv (k : Fin 3) : k + 2 + 2 = k + 1:=by revert k; decide
theorem aS (x y : aa) : nsq (ad (x - y)) = dist x y ^ 2:=by
  rw [jx,← dist_eq_norm]
theorem jv (σ : Equiv.Perm (Fin 3)) (k : Fin 3) :
    (σ (k + 1) = σ k + 1 /\ σ (k + 2) = σ k + 2) \/ (σ (k + 1) = σ k + 2 /\ σ (k + 2) = σ k + 1):=by
  revert σ k; decide
end Erdos634.Draft.LaczFormal.Graph
end
section
open Erdos634.Geometry
namespace Erdos634.Draft.LaczFormal.Graph
variable {N : ℕ}
def bJ (kk : Fin 3) (fl : Bool) : Fin 3:=if fl then kk + 2 else kk + 1
def bI (kk : Fin 3) (fl : Bool) : Fin 3:=if fl then kk + 1 else kk + 2
theorem af {T : Tri} {V : aa} {p q : V2} (hspec : be T V p q) (hv : ∃ k,T.pts k = V) :
    ∃ (kk : Fin 3) (fl : Bool),T.pts kk = V /\ p = ad (T.pts (bJ kk fl) - V) /\ q = ad (T.pts (bI kk fl) - V):=by
  rcases hspec with ⟨k,hk,hpq⟩ | ⟨hnv,-⟩
  · rcases hpq with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact ⟨k,false,hk,by simp [bJ,h1],by simp [bI,h2]⟩
    · exact ⟨k,true,hk,by simp [bJ,h1],by simp [bI,h2]⟩
  · obtain ⟨k,hk⟩:=hv
    exact absurd hk (hnv k)
theorem jg (kk : Fin 3) (fl : Bool) : bJ kk fl ≠ kk:=by
  cases fl
  · exact bT kk
  · exact cv kk
theorem jf (kk : Fin 3) (fl : Bool) : bI kk fl ≠ kk:=by
  cases fl
  · exact cv kk
  · exact bT kk
theorem lv (kk : Fin 3) (fl : Bool) : bJ kk fl ≠ bI kk fl:=by
  cases fl
  · exact bU kk
  · exact (bU kk).symm
theorem gO (kk a : Fin 3) (h : a ≠ kk) : a = kk + 1 \/ a = kk + 2:=by
  revert kk a; decide
theorem eE (T : Tri) (V : aa) (kk : Fin 3) (hk : T.pts kk = V) (a b : Fin 3) (ha : a ≠ kk) (hb : b ≠ kk)
    (d : V2) (h1 : Par (ad (T.pts a - V)) d) (h2 : Par (ad (T.pts b - V)) d) : a = b:=by
  by_contra hab
  have hD : ae (T.pts (kk + 1) - T.pts kk) (T.pts (kk + 2) - T.pts kk) = T.det:=T.det_cyclic kk
  have dh : T.det ≠ 0:=T.det_ne_zero
  have al:=h1.trans h2.symm
  have ch:=al.1
  rw [bW] at ch
  subst hk
  rcases gO kk a ha with rfl | rfl <;> rcases gO kk b hb with rfl | rfl
  · exact hab rfl
  · exact dh (hD ▸ ch)
  · rw [az,neg_eq_zero] at ch; exact dh (hD ▸ ch)
  · exact hab rfl
end Erdos634.Draft.LaczFormal.Graph
end
section
namespace Erdos634.Draft.LaczFormal.Graph
open Erdos634.Geometry
variable {N : ℕ}
theorem dN {p q : V2} (h : 0 < crs p q) : wd (-q.1,-q.2) p = Real.pi - wd p q:=by
  unfold wd
  have hz : (⟨dt p q,crs p q⟩ : ℂ) ≠ 0:=by
    intro h0
    have:=congrArg Complex.im h0
    simp at this
    linarith
  have h2 : (⟨dt (-q.1,-q.2) p,crs (-q.1,-q.2) p⟩ : ℂ) = ⟨-dt p q,crs p q⟩:=by
    apply Complex.ext
    · simp [dt]; ring
    · simp [crs]; ring
  rw [h2,Complex.arg_of_im_pos (by simpa using h),Complex.arg_of_im_pos (by simpa using h)]
  have hn : ‖(⟨-dt p q,crs p q⟩ : ℂ)‖ = ‖(⟨dt p q,crs p q⟩ : ℂ)‖:=by
    have e : ‖(⟨-dt p q,crs p q⟩ : ℂ)‖ ^ 2 = ‖(⟨dt p q,crs p q⟩ : ℂ)‖ ^ 2:=by
      rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_mk,Complex.normSq_mk]; ring
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp e
  rw [hn]
  simp only [Complex.re_ofReal_mul]
  rw [show (-dt p q) / ‖(⟨dt p q,crs p q⟩ : ℂ)‖ = -(dt p q / ‖(⟨dt p q,crs p q⟩ : ℂ)‖) by ring,Real.arccos_neg]
theorem ar {T : Tri} {V : aa} {p q : V2} (hok : aJ p q)
    (hspec : be T V p q) (hv : ∃ k,T.pts k = V) : 0 < crs p q:=by
  rcases hspec with ⟨k,hk,hpq⟩ | ⟨hnv,_⟩
  · have hD : ae (T.pts (k + 1) - T.pts k) (T.pts (k + 2) - T.pts k) = T.det:=T.det_cyclic k
    have dh : T.det ≠ 0:=T.det_ne_zero
    subst hk
    rcases hpq with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · subst h1 h2
      rcases hok with h | ⟨h0,_⟩
      · exact h
      · rw [bW,hD] at h0; exact absurd h0 dh
    · subst h1 h2
      rcases hok with h | ⟨h0,_⟩
      · exact h
      · rw [bW,az,hD] at h0
        exact absurd (neg_eq_zero.mp h0) dh
  · obtain ⟨k,hk⟩:=hv
    exact absurd hk (hnv k)
end Erdos634.Draft.LaczFormal.Graph
end
section
open Erdos634.Geometry
namespace Erdos634.Draft.LaczFormal.Graph
variable {N : ℕ}
def ah (T : Tri) (d : V2) (U U' : aa) : Prop:=
  ∃ kk f g : Fin 3,T.pts kk = U /\ T.pts f = U' /\ f ≠ kk /\ g ≠ kk /\ g ≠ f /\
    Par (ad (U' - U)) d /\ 0 < crs d (ad (T.pts g - U))
theorem fP (kk : Fin 3) (fl : Bool) (f : Fin 3) (h : f ≠ kk) : f = bJ kk fl \/ f = bI kk fl:=by
  rcases gO kk f h with h1 | h1 <;> cases fl <;> simp [bJ,bI,h1]
theorem bq {T : Tri} {d : V2} {U U' : aa} (hS : ah T d U U') {p q : V2}
    (kk' : Fin 3) (fl : Bool) (hk' : T.pts kk' = U)
    (hp : p = ad (T.pts (bJ kk' fl) - U)) (hq : q = ad (T.pts (bI kk' fl) - U)) (hok : aJ p q) :
    Par p d:=by
  obtain ⟨kk,f,g,hk,hf,hfk,hgk,hgf,al,hleft⟩:=hS
  have hkk : kk = kk':=T.indep.injective (hk.trans hk'.symm)
  subst hkk
  rcases fP kk fl f hfk with h | h
  · rw [hp,← h,hf]; exact al
  ·
    have hg : g = bJ kk fl:=by
      rcases fP kk fl g hgk with h' | h'
      · exact h'
      · exact absurd (h'.trans h.symm) hgf
    exfalso
    have pJ : Par q d:=by rw [hq,← h,hf]; exact al
    obtain ⟨c,hc,hcq⟩:=pJ.smul
    have hpl : 0 < crs d p:=by rw [hp,← hg]; exact hleft
    have ch : crs p q = -(c * crs d p):=by
      rw [hcq]; unfold crs; ring
    rcases hok with h1 | ⟨h1,_⟩
    · nlinarith [mul_pos hc hpl]
    · nlinarith [mul_pos hc hpl]
theorem bP {T : Tri} {d : V2} {U U' : aa} (hS : ah T d U U') {p q : V2}
    (kk' : Fin 3) (fl : Bool) (hk' : T.pts kk' = U')
    (hp : p = ad (T.pts (bJ kk' fl) - U')) (hq : q = ad (T.pts (bI kk' fl) - U')) (hok : aJ p q) :
    Par q (-d.1,-d.2):=by
  obtain ⟨kk,f,g,hk,hf,hfk,hgk,hgf,al,hleft⟩:=hS
  have hff : f = kk':=T.indep.injective (hf.trans hk'.symm)
  subst hff
  obtain ⟨c,hc,hcw⟩:=al.smul
  have hd0 : d ≠ 0:=al.ne_right
  have ha1 : ad (T.pts kk - T.pts f) = (-(ad (U' - U)).1,-(ad (U' - U)).2):=by
    rw [← hk,← hf]; unfold ad; ext <;> simp
  have ha2 : ad (T.pts g - T.pts f) = ((ad (T.pts g - U)).1 - (ad (U' - U)).1,
      (ad (T.pts g - U)).2 - (ad (U' - U)).2):=by
    rw [← hf]; unfold ad; ext <;> simp [← hk]
    all_goals ring
  have hl2 : 0 < crs d (ad (T.pts g - T.pts f)):=by
    rw [ha2,hcw]
    unfold crs at hleft ⊢
    simp only at hleft ⊢
    nlinarith [hleft]
  rw [← hf] at hp hq
  rcases fP f fl kk hfk.symm with h1 | h1 <;> rcases fP f fl g hgf with h2 | h2
  · exact absurd (h1.trans h2.symm) hgk.symm
  ·
    exfalso
    have hpq : crs p q = -(c * crs d (ad (T.pts g - T.pts f))):=by
      rw [hp,hq,← h1,← h2,ha1,hcw]
      unfold crs
      simp only
      ring
    rcases hok with h | ⟨h,_⟩
    · nlinarith [mul_pos hc hl2]
    · nlinarith [mul_pos hc hl2]
  ·
    rw [hq,← h1,ha1,hcw]
    apply mK hc (by intro h; apply hd0; have h1' : -d.1 = 0:=congrArg Prod.fst h; have h2' : -d.2 = 0:=congrArg Prod.snd h; exact Prod.ext (show d.1 = 0 by linarith) (show d.2 = 0 by linarith))
    ext <;> simp
  · exact absurd (h1.trans h2.symm) hgk.symm
theorem cA {p q : V2} (hs : aJ p q) :
    ∃ δ > 0,∀ ε : ℝ,0 < ε->ε < δ->aB p q (bu p ε):=by
  have hp:=bH hs.ne_p
  have e1 : ∀ ε,crs p (bu p ε) = ε * nsq p:=by
    intro ε; unfold crs bu nsq; ring
  have e2 : ∀ ε,crs (bu p ε) q = crs p q + ε * (-(dt p q)):=by
    intro ε; unfold crs dt bu; ring
  rcases hs with h | ⟨h0,hd⟩
  · obtain ⟨δ,hδ,H⟩:=aY (crs p q) (-(dt p q)) h
    refine ⟨δ,hδ,fun ε hε hεδ=>⟨?_,?_⟩⟩
    · rw [e1]; positivity
    · rw [e2]; exact H ε hε hεδ
  · refine ⟨1,one_pos,fun ε hε _=>⟨?_,?_⟩⟩
    · rw [e1]; positivity
    · rw [e2,h0]; nlinarith
theorem ke {ι : Type*} (p q : ι->V2) (hok : ∀ s,aJ (p s) (q s))
    (ez : ∀ s t,s ≠ t->∀ z,¬ (aB (p s) (q s) z /\ aB (p t) (q t) z)) {s t : ι} (hst : s ≠ t) :
    ¬ Par (p t) (p s):=by
  intro al
  obtain ⟨c,hc,hcq⟩:=al.smul
  obtain ⟨d1,hd1,H1⟩:=cA (hok s)
  obtain ⟨d2,hd2,H2⟩:=cA (hok t)
  set ε:=min d1 d2 / 2 with hε
  have hεpos : 0 < ε:=by have:=lt_min hd1 hd2; positivity
  have hε1 : ε < d1:=by have:=min_le_left d1 d2; linarith [lt_min hd1 hd2]
  have hε2 : ε < d2:=by have:=min_le_right d1 d2; linarith [lt_min hd1 hd2]
  have h1:=H1 ε hεpos hε1
  have h2:=H2 ε hεpos hε2
  have hz : bu (p t) ε = (c * (bu (p s) ε).1,c * (bu (p s) ε).2):=by
    rw [hcq]; unfold bu; ext <;> simp <;> ring
  rw [hz] at h2
  exact ez s t hst (bu (p s) ε) ⟨h1,(bS hc).mp h2⟩
theorem jd' {ι : Type*} (p q : ι->V2) (hok : ∀ s,aJ (p s) (q s))
    (ez : ∀ s t,s ≠ t->∀ z,¬ (aB (p s) (q s) z /\ aB (p t) (q t) z)) {s t : ι} (hst : s ≠ t) :
    ¬ Par (q t) (q s):=by
  intro al
  obtain ⟨c,hc,hcq⟩:=al.smul
  obtain ⟨d1,hd1,H1⟩:=aU (hok s)
  obtain ⟨d2,hd2,H2⟩:=aU (hok t)
  set ε:=min d1 d2 / 2 with hε
  have hεpos : 0 < ε:=by have:=lt_min hd1 hd2; positivity
  have hε1 : ε < d1:=by have:=min_le_left d1 d2; linarith [lt_min hd1 hd2]
  have hε2 : ε < d2:=by have:=min_le_right d1 d2; linarith [lt_min hd1 hd2]
  have h1:=H1 ε hεpos hε1
  have h2:=H2 ε hεpos hε2
  have hz : aZ (q t) ε = (c * (aZ (q s) ε).1,c * (aZ (q s) ε).2):=by
    rw [hcq]; unfold aZ; ext <;> simp <;> ring
  rw [hz] at h2
  exact ez s t hst (aZ (q s) ε) ⟨h1,(bS hc).mp h2⟩
theorem dp {u v : V2} (h : Par u v) : Par (-u.1,-u.2) (-v.1,-v.2):=by
  obtain ⟨h1,h2⟩:=h
  refine ⟨?_,?_⟩
  · unfold crs at h1 ⊢; simp only; linarith
  · unfold dt at h2 ⊢; simp only; linarith
theorem iW (d : V2) (X0 : aa) : Convex ℝ {y : aa | 0 ≤ crs d (ad (y - X0))}:=by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_setOf_eq] at hx hy ⊢
  unfold crs ad at *
  simp only [PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul] at hx hy ⊢
  have : a = 1 - b:=by linarith
  subst this
  nlinarith [mul_nonneg ha hx,mul_nonneg hb hy]
theorem jE (kk f g : Fin 3) (h1 : f ≠ kk) (h2 : g ≠ kk) (h3 : g ≠ f) (j : Fin 3) :
    j = kk \/ j = f \/ j = g:=by
  revert kk f g j; decide
theorem gw {T : Tri} {d : V2} {X0 Y0 : aa} (hS : ah T d X0 Y0) :
    T.carrier ⊆ {y : aa | 0 ≤ crs d (ad (y - X0))}:=by
  obtain ⟨kk,f,g,hk,hf,hfk,hgk,hgf,al,hleft⟩:=hS
  obtain ⟨c,hc,hcw⟩:=al.smul
  have hv : ∀ j,T.pts j ∈ {y : aa | 0 ≤ crs d (ad (y - X0))}:=by
    intro j
    simp only [Set.mem_setOf_eq]
    rcases jE kk f g hfk hgk hgf j with rfl | rfl | rfl
    · rw [hk]; unfold crs ad; simp
    · rw [hf,hcw]; unfold crs; simp only; ring_nf; exact le_refl _
    · exact hleft.le
  exact convexHull_min (by rintro _ ⟨j,rfl⟩; exact hv j) (iW d X0)
theorem mP {T : Tri} {d : V2} {X0 Y0 : aa} (hS : ah T d X0 Y0) {V : aa}
    (hV : crs d (ad (V - X0)) = 0) {pT : V2} (hpT : pT ≠ 0)
    (hloc : bk T V pT (-pT.1,-pT.2)) : Par pT d:=by
  obtain ⟨r,hr,br⟩:=hloc
  have hd0 : d ≠ 0:=by obtain ⟨-,-,-,-,-,-,-,-,al,-⟩:=hS; exact al.ne_right
  have key : ∀ z : V2,0 ≤ crs pT z->0 ≤ crs d z:=by
    intro z hz
    obtain ⟨ε,hε,nr⟩:=aP V z hr
    have h1 : ptOf V z ε ∈ T.carrier:=by
      rw [br _ nr,bM,ao]
      unfold crs at hz ⊢; simp only; nlinarith [mul_nonneg hε.le hz]
    have h2:=gw hS h1
    simp only [Set.mem_setOf_eq] at h2
    have h3 : ad (ptOf V z ε - X0) = ((ad (ptOf V z ε - V)).1 + (ad (V - X0)).1,
        (ad (ptOf V z ε - V)).2 + (ad (V - X0)).2):=by
      unfold ad; ext <;> simp
    rw [h3,bM] at h2
    unfold crs at h2 hV ⊢
    simp only at h2 hV ⊢
    by_contra hcon
    push_neg at hcon
    nlinarith [mul_pos hε (neg_pos.mpr hcon)]
  have a1:=key pT (by unfold crs; ring_nf; exact le_refl _)
  have a2:=key (-pT.1,-pT.2) (by unfold crs; simp only; ring_nf; exact le_refl _)
  have hcr : crs pT d = 0:=by
    unfold crs at a1 a2 ⊢; simp only at a1 a2; linarith
  have a3:=key (-pT.2,pT.1) (by
    have:=bH hpT
    unfold crs nsq at *; simp only; nlinarith)
  refine ⟨hcr,?_⟩
  have hnn : 0 ≤ dt pT d:=by unfold crs dt at *; simp only at a3 ⊢; nlinarith
  rcases hnn.eq_or_lt with h | h
  · exfalso; exact hpT (aH hd0 hcr h.symm)
  · exact h
theorem ei {T : Tri} {d : V2} {U : aa} (kk : Fin 3) (fl : Bool) (hk : T.pts kk = U) {p q : V2}
    (hp : p = ad (T.pts (bJ kk fl) - U)) (hq : q = ad (T.pts (bI kk fl) - U))
    (ch : 0 < crs p q) (al : Par p d) : ah T d U (T.pts (bJ kk fl)):=by
  obtain ⟨c,hc,hcp⟩:=al.smul
  refine ⟨kk,bJ kk fl,bI kk fl,hk,rfl,jg kk fl,jf kk fl,(lv kk fl).symm,?_,?_⟩
  · rw [← hp]; exact al
  · have h1 : crs p q = c * crs d q:=by rw [hcp]; unfold crs; ring
    rw [← hq]
    rw [h1] at ch
    exact (mul_pos_iff_of_pos_left hc).mp ch
theorem bZ {x y : aa} {c : ℝ} (hc : 0 ≤ c) {d : V2} (h : ad (y - x) = (c * d.1,c * d.2)) :
    dist y x = c * Real.sqrt (nsq d):=by
  have h1 : dist y x ^ 2 = (c * Real.sqrt (nsq d)) ^ 2:=by
    rw [← aS,h,mul_pow,Real.sq_sqrt (lF d)]
    unfold nsq; simp only; ring
  exact (pow_left_inj₀ dist_nonneg (mul_nonneg hc (Real.sqrt_nonneg _)) two_ne_zero).mp h1
end Erdos634.Draft.LaczFormal.Graph
end
section
open Erdos634.Geometry
namespace Erdos634.Draft.LaczFormal.Graph
variable {N : ℕ}
structure ExtFan (D : Dissection N) (V : aa) (κ : Type) [Fintype κ] where
  Tgt : Set V2
  R : ℝ
  hR : 0 < R
  hT : ∀ y : aa,dist y V < R->(y ∈ D.target.carrier ↔ ad (y - V) ∈ Tgt)
  hTs : ∀ z ∈ Tgt,∀ t : ℝ,0 < t->((t * z.1,t * z.2) : V2) ∈ Tgt
  hTc : ∀ x ∈ Tgt,∀ y ∈ Tgt,∀ a b : ℝ,0 ≤ a->0 ≤ b->a + b = 1->
    ((a * x.1 + b * y.1,a * x.2 + b * y.2) : V2) ∈ Tgt
  pe : κ->V2
  qe : κ->V2
  hokE : ∀ j,aJ (pe j) (qe j)
  hextT : ∀ j z,aB (pe j) (qe j) z->z ∉ Tgt
  hdisjE : ∀ j j',j ≠ j'->∀ z,¬ (aB (pe j) (qe j) z /\ aB (pe j') (qe j') z)
  p : AtV D V->V2
  q : AtV D V->V2
  e : ℕ->AtV D V ⊕ κ
  hok : ∀ s,aJ (p s) (q s)
  hloc : ∀ s,bk (D.tile s.1) V (p s) (q s)
  hwd : ∀ s,wd (p s) (q s) = (D.tile s.1).localAngle V
  hsum : ∑ s,wd (p s) (q s) + ∑ j,wd (pe j) (qe j) = 2 * Real.pi
  hspec : ∀ s,be (D.tile s.1) V (p s) (q s)
  hP : ∀ n,Par (Sum.elim p pe (e (n + 1))) (Sum.elim q qe (e n))
  hper : ∀ n,e (n + Fintype.card (AtV D V ⊕ κ)) = e n
  hinj : Set.InjOn e (Set.Iio (Fintype.card (AtV D V ⊕ κ)))
  hsurj : ∀ o,∃ j < Fintype.card (AtV D V ⊕ κ),e j = o
theorem cY {p q x y : V2} (hx : ax p q x) (hy : ax p q y) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : ax p q ((a * x.1 + b * y.1,a * x.2 + b * y.2) : V2):=by
  unfold ax crs at *
  obtain ⟨hx1,hx2⟩:=hx
  obtain ⟨hy1,hy2⟩:=hy
  constructor <;> simp only <;> nlinarith [mul_nonneg ha hx1,mul_nonneg hb hy1,mul_nonneg ha hx2,mul_nonneg hb hy2]
namespace ExtFan
variable {D : Dissection N} {V : aa} {κ : Type} [Fintype κ]
end ExtFan
end Erdos634.Draft.LaczFormal.Graph
end
section
namespace Erdos634.RegionDissection
open Erdos634.Geometry
variable {M N : ℕ}
structure RegionDissection (N : ℕ) where
  region : Set aa
  tile : Fin N->Tri
  covers : (⋃ i,(tile i).carrier) = region
  interiors_disjoint :
    Pairwise fun i j=>Disjoint (interior (tile i).carrier) (interior (tile j).carrier)
def _root_.OMACombCase1.Erdos634.Geometry.Dissection.toRegion (D : Dissection N) : RegionDissection N where
  region:=D.target.carrier
  tile:=D.tile
  covers:=D.covers
  interiors_disjoint:=D.interiors_disjoint
namespace RegionDissection
theorem tile_interior_subset (R : RegionDissection N) (i : Fin N) :
    interior (R.tile i).carrier ⊆ interior R.region:=
  interior_mono (by rw [← R.covers]; exact Set.subset_iUnion (fun k=>(R.tile k).carrier) i)
end RegionDissection
def il (R1 : RegionDissection M) (R2 : RegionDissection N)
    (cQ : Disjoint (interior R1.region) (interior R2.region)) :
    RegionDissection (M + N) where
  region:=R1.region ∪ R2.region
  tile:=Fin.append R1.tile R2.tile
  covers:=by
    rw [← R1.covers,← R2.covers]
    ext x
    simp only [Set.mem_iUnion,Set.mem_union]
    constructor
    · rintro ⟨i,hi⟩
      induction i using Fin.addCases with
      | left j => left; exact ⟨j,by rwa [Fin.append_left] at hi⟩
      | right j => right; exact ⟨j,by rwa [Fin.append_right] at hi⟩
    · rintro (⟨j,hj⟩ | ⟨j,hj⟩)
      · exact ⟨Fin.castAdd N j,by rwa [Fin.append_left]⟩
      · exact ⟨Fin.natAdd M j,by rwa [Fin.append_right]⟩
  interiors_disjoint:=by
    intro i j hij
    induction i using Fin.addCases with
    | left i' => 
      induction j using Fin.addCases with
      | left j' => 
        simp only [Fin.append_left]; exact R1.interiors_disjoint (by simpa using hij)
      | right j' => 
        simp only [Fin.append_left,Fin.append_right]
        exact cQ.mono (R1.tile_interior_subset i') (R2.tile_interior_subset j')
    | right i' => 
      induction j using Fin.addCases with
      | left j' => 
        simp only [Fin.append_left,Fin.append_right]
        exact cQ.symm.mono (R2.tile_interior_subset i') (R1.tile_interior_subset j')
      | right j' => 
        simp only [Fin.append_right]; exact R2.interiors_disjoint (by simpa using hij)
@[simp] theorem unionRegion_region (R1 : RegionDissection M) (R2 : RegionDissection N)
    (cQ : Disjoint (interior R1.region) (interior R2.region)) :
    (il R1 R2 cQ).region = R1.region ∪ R2.region:=rfl
structure CongruentRegionDissection (N : ℕ) extends RegionDissection N where
  model : Tri
  tiles_congruent : ∀ i,(tile i).Congruent model
def _root_.OMACombCase1.Erdos634.Geometry.CongruentDissection.toRegion (D : CongruentDissection N) :
    CongruentRegionDissection N where
  toRegionDissection:=D.toDissection.toRegion
  model:=D.model
  tiles_congruent:=D.tiles_congruent
def dW : RegionDissection 0 where
  region:=∅
  tile:=fun i=>absurd i.isLt (by omega)
  covers:=by simp
  interiors_disjoint:=by intro i; exact absurd i.isLt (by omega)
theorem fJ (R : RegionDissection N) :
    Disjoint (interior R.region) (interior dW.region):=by
  simp [dW]
@[simp] theorem unionRegion_empty (R : RegionDissection N) :
    (il R dW (fJ R)).region = R.region:=by
  simp [dW]
variable {N : ℕ}
noncomputable def mapRegionDissection {N : ℕ} (e : aa ≃ᵃ[ℝ] aa) (R : RegionDissection N) :
    RegionDissection N where
  region:=e '' R.region
  tile:=fun i=>Erdos634.DissectionMap.mapTri e (R.tile i)
  covers:=by
    simp only [Erdos634.DissectionMap.mapTri_carrier]
    rw [← Set.image_iUnion,R.covers]
  interiors_disjoint:=by
    intro i j hij
    have h:=R.interiors_disjoint hij
    have gJ : Continuous e:=AffineEquiv.continuous_of_finiteDimensional e
    have gJ' : Continuous e.symm:=AffineEquiv.continuous_of_finiteDimensional e.symm
    let eh : aa ≃ₜ aa:=⟨e.toEquiv,gJ,gJ'⟩
    have kE : ∀ S : Set aa,interior (e '' S) = e '' interior S:=fun S=>(eh.image_interior S).symm
    simp only [Erdos634.DissectionMap.mapTri_carrier,kE]
    exact (Set.disjoint_image_iff e.injective).mpr h
@[simp] theorem mapRegionDissection_region {N : ℕ} (e : aa ≃ᵃ[ℝ] aa) (R : RegionDissection N) :
    (mapRegionDissection e R).region = e '' R.region:=rfl
@[simp] theorem mapRegionDissection_tile {N : ℕ} (e : aa ≃ᵃ[ℝ] aa) (R : RegionDissection N)
    (i : Fin N) :
    (mapRegionDissection e R).tile i = Erdos634.DissectionMap.mapTri e (R.tile i):=rfl
end Erdos634.RegionDissection
end
section
open MeasureTheory Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph
namespace Erdos634.Draft.LaczFormal.RG
variable {N : ℕ}
theorem dK (D : RegionDissection N) {i j : Fin N} (hij : i ≠ j) {V : aa}
    (hi : V ∈ (D.tile i).carrier) : V ∉ interior (D.tile j).carrier:=by
  intro hj
  have hcl : V ∈ closure (interior (D.tile i).carrier):=by
    rw [(D.tile i).convex.closure_interior_eq_closure_of_nonempty_interior (D.tile i).interior_nonempty,
      (D.tile i).isCompact.isClosed.closure_eq]
    exact hi
  obtain ⟨y,hy1,hy2⟩:=mem_closure_iff.mp hcl _ isOpen_interior hj
  exact Set.disjoint_left.mp (D.interiors_disjoint hij) hy2 hy1
theorem ex (D : RegionDissection N) {V : aa} (hv : ∃ i k,(D.tile i).pts k = V)
    (j : Fin N) : V ∉ interior (D.tile j).carrier:=by
  obtain ⟨i,k,hk⟩:=hv
  have ay : V ∈ (D.tile i).carrier:=hk ▸ subset_convexHull ℝ _ ⟨k,rfl⟩
  by_cases hij : i = j
  · subst hij
    intro cT
    have h1:=(D.tile i).mem_interior_iff_coord_pos V |>.mp cT
    have h2 : (D.tile i).basis.coord (k + 1) V = 0:=by
      rw [← hk]; exact (D.tile i).basis.coord_apply_ne (bT k)
    exact absurd h2 (h1 _).ne'
  · exact dK D hij ay
def AtV (D : RegionDissection N) (V : aa) : Type:={i : Fin N // V ∈ (D.tile i).carrier}
noncomputable instance (D : RegionDissection N) (V : aa) : Fintype (AtV D V):=by
  classical unfold AtV; exact Subtype.fintype _
theorem ka (D : RegionDissection N) (V : aa) (p q : AtV D V->V2)
    (hloc : ∀ s : AtV D V,bk (D.tile s.1) V (p s) (q s)) :
    ∃ r > 0,(∀ s : AtV D V,∀ y : aa,dist y V < r->
        (y ∈ (D.tile s.1).carrier ↔ ax (p s) (q s) (ad (y - V)))) /\
      (∀ i : Fin N,V ∉ (D.tile i).carrier->∀ y : aa,dist y V < r->y ∉ (D.tile i).carrier):=by
  classical
  choose rs hrs br using hloc
  have hρ : ∀ i : Fin N,∃ ρ > 0,V ∉ (D.tile i).carrier->
      ∀ y : aa,dist y V < ρ->y ∉ (D.tile i).carrier:=by
    intro i
    by_cases h : V ∈ (D.tile i).carrier
    · exact ⟨1,one_pos,fun h'=>absurd h h'⟩
    · have bE : IsOpen ((D.tile i).carrier)ᶜ:=(D.tile i).isCompact.isClosed.isOpen_compl
      obtain ⟨ρ,hρ,hball⟩:=Metric.isOpen_iff.mp bE V h
      exact ⟨ρ,hρ,fun _ y hy=>hball (by simpa [Metric.mem_ball] using hy)⟩
  choose ρ hρpos hρ' using hρ
  obtain ⟨r1,hr1,lg⟩:=fH rs hrs
  obtain ⟨r2,hr2,lf⟩:=fH ρ hρpos
  exact ⟨min r1 r2,lt_min hr1 hr2,
    fun s y hy=>br s y (lt_of_lt_of_le hy ((min_le_left _ _).trans (lg s))),
    fun i hi y hy=>hρ' i hi y (lt_of_lt_of_le hy ((min_le_right _ _).trans (lf i)))⟩
theorem bb (D : RegionDissection N) (V : aa) (p q : AtV D V->V2)
    (hloc : ∀ s : AtV D V,bk (D.tile s.1) V (p s) (q s)) :
    Disjoint' p q:=by
  intro s t hst z ⟨hzs,hzt⟩
  obtain ⟨rs,hrs,hs⟩:=hloc s
  obtain ⟨rt,hrt,ht⟩:=hloc t
  obtain ⟨ε,hε,hd⟩:=aP V z (lt_min hrs hrt)
  have hds : dist (ptOf V z ε) V < rs:=lt_of_lt_of_le hd (min_le_left _ _)
  have hdt : dist (ptOf V z ε) V < rt:=lt_of_lt_of_le hd (min_le_right _ _)
  rw [← bS hε,← bM V z ε] at hzs hzt
  have h1:=bN hs hds hzs
  have h2:=bN ht hdt hzt
  have hne : s.1 ≠ t.1:=fun h=>hst (Subtype.ext h)
  exact Set.disjoint_left.mp (D.interiors_disjoint hne) h1 h2
theorem kP (D : RegionDissection N) (V : aa) (p q : AtV D V->V2)
    (hloc : ∀ s : AtV D V,bk (D.tile s.1) V (p s) (q s))
    (Tgt : Set V2) (R : ℝ) (hR : 0 < R)
    (hT : ∀ y : aa,dist y V < R->(y ∈ D.region ↔ ad (y - V) ∈ Tgt))
    (hTs : ∀ z ∈ Tgt,∀ t : ℝ,0 < t->((t * z.1,t * z.2) : V2) ∈ Tgt) :
    ∀ z ∈ Tgt,∃ s : AtV D V,ax (p s) (q s) z:=by
  intro z hz
  obtain ⟨r,hr,br,mr⟩:=ka D V p q hloc
  obtain ⟨ε,hε,hd⟩:=aP V z (lt_min hr hR)
  have hd1 : dist (ptOf V z ε) V < r:=lt_of_lt_of_le hd (min_le_left _ _)
  have hd2 : dist (ptOf V z ε) V < R:=lt_of_lt_of_le hd (min_le_right _ _)
  have hy : ptOf V z ε ∈ D.region:=by
    rw [hT _ hd2,bM]; exact hTs z hz ε hε
  rw [← D.covers] at hy
  obtain ⟨i,hi⟩:=Set.mem_iUnion.mp hy
  have hVi : V ∈ (D.tile i).carrier:=by
    by_contra cS
    exact mr i cS _ hd1 hi
  refine ⟨⟨i,hVi⟩,?_⟩
  have:=(br ⟨i,hVi⟩ _ hd1).mp hi
  rw [bM] at this
  exact (bi hε).mp this
theorem ck (D : RegionDissection N) (V : aa) (p q : AtV D V->V2)
    (hwd : ∀ s : AtV D V,wd (p s) (q s) = (D.tile s.1).localAngle V) :
    ∑ s : AtV D V,wd (p s) (q s) = ∑ i,(D.tile i).localAngle V:=by
  classical
  simp only [hwd]
  have h1:=Finset.sum_subtype (Finset.univ.filter fun i : Fin N=>V ∈ (D.tile i).carrier)
    (p:=fun i=>V ∈ (D.tile i).carrier) (F:=(inferInstance : Fintype (AtV D V))) (by simp) (fun i=>(D.tile i).localAngle V)
  have h2 : ∑ s : AtV D V,(D.tile s.1).localAngle V
      = ∑ i ∈ Finset.univ.filter (fun i : Fin N=>V ∈ (D.tile i).carrier),(D.tile i).localAngle V:=h1.symm
  rw [h2]
  apply Finset.sum_filter_of_ne
  intro i _ hne
  by_contra ay
  exact hne (Tri.localAngle_eq_zero_of_not_mem _ ay)
theorem aedisjoint (D : RegionDissection N) {i j : Fin N} (hij : i ≠ j) :
    AEDisjoint volume (D.tile i).carrier (D.tile j).carrier:=by
  have aE : (D.tile i).carrier ∩ (D.tile j).carrier ⊆
      frontier (D.tile i).carrier ∪ frontier (D.tile j).carrier:=by
    rintro x ⟨hxi,hxj⟩
    by_cases h1 : x ∈ interior (D.tile i).carrier
    · by_cases h2 : x ∈ interior (D.tile j).carrier
      · exact absurd h2 (Set.disjoint_left.mp (D.interiors_disjoint hij) h1)
      · exact Or.inr ⟨subset_closure hxj,h2⟩
    · exact Or.inl ⟨subset_closure hxi,h1⟩
  exact measure_mono_null aE (measure_union_null (D.tile i).volume_frontier (D.tile j).volume_frontier)
theorem dZ (D : RegionDissection N) (x : aa) (r : ℝ) :
    volume (D.region ∩ Metric.ball x r) = ∑ i,volume ((D.tile i).carrier ∩ Metric.ball x r):=by
  have h:=measure_biUnion_finset₀ (μ:=volume)
    (s:=(Finset.univ : Fs (Fin N)))
    (f:=fun i=>(D.tile i).carrier ∩ Metric.ball x r)
    (fun i _ j _ hij=>measure_mono_null
      (Set.inter_subset_inter Set.inter_subset_left Set.inter_subset_left) (aedisjoint D hij))
    (fun i _=>((D.tile i).nullMeasurableSet).inter
      Metric.isOpen_ball.measurableSet.nullMeasurableSet)
  have hU : (⋃ i ∈ (Finset.univ : Fs (Fin N)),((D.tile i).carrier ∩ Metric.ball x r))
          = D.region ∩ Metric.ball x r:=by
    simp only [Finset.mem_univ,Set.iUnion_true]
    rw [← Set.iUnion_inter,D.covers]
  rw [hU] at h
  exact h
theorem cO (D : RegionDissection N) (hN : 0 < N) (V : aa) (θ : ℝ) (hθ : 0 ≤ θ) (ρ : ℝ) (hρ : 0 < ρ)
    (hvol : ∀ r,0 < r->r ≤ ρ->volume (D.region ∩ Metric.ball V r) = ENNReal.ofReal (θ / 2 * r ^ 2)) :
    ∑ i,(D.tile i).localAngle V = θ:=by
  classical
  choose ri hri hcontrib using fun i=>(D.tile i).volume_inter_ball_localAngle V
  obtain ⟨r0,hr0,hr0le⟩:=bV hN ri hri
  set r : ℝ:=min ρ r0 with hrdef
  have oh : 0 < r:=lt_min hρ hr0
  have hsum:=dZ D V r
  rw [hvol r oh (min_le_left _ _)] at hsum
  have oA : ∀ i ∈ (Finset.univ : Fs (Fin N)),
      volume ((D.tile i).carrier ∩ Metric.ball V r)
        = ENNReal.ofReal ((D.tile i).localAngle V / 2 * r ^ 2):=fun i _=>
    hcontrib i r oh ((min_le_right _ _).trans (hr0le i))
  rw [Finset.sum_congr rfl oA,
    ← ENNReal.ofReal_sum_of_nonneg (fun i _=>by
      have:=(D.tile i).localAngle_nonneg V
      positivity)] at hsum
  have lb:=(ENNReal.ofReal_eq_ofReal_iff
    (by positivity)
    (Finset.sum_nonneg fun i _=>by
      have:=(D.tile i).localAngle_nonneg V
      positivity)).mp hsum
  have qc : ∑ i,(D.tile i).localAngle V / 2 * r ^ 2
      = (∑ i,(D.tile i).localAngle V) * (r ^ 2 / 2):=by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _=>by ring
  rw [qc] at lb
  have hr2 : (0:ℝ) < r ^ 2 / 2:=by positivity
  have eR : (∑ i,(D.tile i).localAngle V) * (r ^ 2 / 2) = θ * (r ^ 2 / 2):=by
    rw [← lb]; ring
  exact mul_right_cancel₀ hr2.ne' eR
theorem ej (D : RegionDissection N) (hN : 0 < N) {V : aa} (hV : V ∈ interior D.region) :
    ∑ i,(D.tile i).localAngle V = 2 * Real.pi:=by
  obtain ⟨ρ,hρ,hball⟩:=Metric.isOpen_iff.mp isOpen_interior V hV
  refine cO D hN V (2 * Real.pi) (by positivity) ρ hρ (fun r hr hrρ=>?_)
  have : D.region ∩ Metric.ball V r = Metric.ball V r:=by
    apply Set.inter_eq_right.mpr
    intro y hy
    exact interior_subset (hball (Metric.ball_subset_ball hrρ hy))
  rw [this,cy V hr.le]
  congr 1; ring
theorem aL (D : RegionDissection N) (hN : 0 < N) {V : aa} (T : Tri) {ρ : ℝ} (hρ : 0 < ρ)
    (br : ∀ y,dist y V < ρ->(y ∈ D.region ↔ y ∈ T.carrier)) :
    ∑ i,(D.tile i).localAngle V = T.localAngle V:=by
  obtain ⟨rT,hrT,hT⟩:=T.volume_inter_ball_localAngle V
  refine cO D hN V (T.localAngle V) (T.localAngle_nonneg V) (min ρ rT) (lt_min hρ hrT) (fun r hr hrle=>?_)
  have : D.region ∩ Metric.ball V r = T.carrier ∩ Metric.ball V r:=by
    ext y
    simp only [Set.mem_inter_iff,Metric.mem_ball]
    constructor
    · rintro ⟨h1,h2⟩; exact ⟨(br y (lt_of_lt_of_le h2 (hrle.trans (min_le_left _ _)))).mp h1,h2⟩
    · rintro ⟨h1,h2⟩; exact ⟨(br y (lt_of_lt_of_le h2 (hrle.trans (min_le_left _ _)))).mpr h1,h2⟩
  rw [this]
  exact hT r hr (hrle.trans (min_le_right _ _))
end Erdos634.Draft.LaczFormal.RG
end
section
open MeasureTheory Erdos634.Geometry Erdos634.RegionDissection Erdos634.TilePlacement
open scoped ENNReal
namespace Erdos634.Draft.LaczFormal.Thm21
def ai (u w : aa) : ℝ:=u 0 * w 1 - u 1 * w 0
end Erdos634.Draft.LaczFormal.Thm21
end
section
open MeasureTheory Erdos634.Geometry Erdos634.RegionDissection Erdos634.TilePlacement
namespace Erdos634.Draft.LaczFormal.Thm21
structure ConvPoly (M : ℕ) [NeZero M] where
  v : Fin M->aa
  three_le : 3 ≤ M
  left : ∀ i j : Fin M,j ≠ i->j ≠ i + 1->0 < ai (v (i + 1) - v i) (v j - v i)
namespace ConvPoly
variable {M : ℕ} [NeZero M] (P : ConvPoly M)
def carrier : Set aa:={x | ∀ i : Fin M,0 ≤ ai (P.v (i + 1) - P.v i) (x - P.v i)}
noncomputable def angle (i : Fin M) : ℝ:=cornerAngle (P.v (i - 1)) (P.v i) (P.v (i + 1))
end ConvPoly
section Concl
variable {N M : ℕ} [NeZero M]
end Concl
theorem ig (a b c : aa) : ai a (b + c) = ai a b + ai a c:=by unfold ai; simp; ring
theorem ie (r : ℝ) (a b : aa) : ai (r • a) b = r * ai a b:=by unfold ai; simp; ring
theorem cJ (r : ℝ) (a b : aa) : ai a (r • b) = r * ai a b:=by unfold ai; simp; ring
theorem iv (a : aa) : ai a a = 0:=by unfold ai; ring
end Erdos634.Draft.LaczFormal.Thm21
end
section
open MeasureTheory Erdos634.Geometry
namespace Erdos634.Draft.LaczFormal.Thm21
theorem fF {M : ℕ} [NeZero M] : ((2 : Fin M) : ℕ) = 2 % M:=rfl
theorem fG {M : ℕ} [NeZero M] : ((1 : Fin M) : ℕ) = 1 % M:=rfl
theorem gN {M : ℕ} [NeZero M] : ((0 : Fin M) : ℕ) = 0:=rfl
theorem iM' {M : ℕ} [NeZero M] (h : 2 ≤ M) : (1 : Fin M) ≠ 0:=by
  intro h1
  have:=congrArg Fin.val h1
  rw [fG,gN,Nat.mod_eq_of_lt (by omega : 1 < M)] at this
  omega
theorem iL' {M : ℕ} [NeZero M] (h : 3 ≤ M) : (2 : Fin M) ≠ 0:=by
  intro h1
  have:=congrArg Fin.val h1
  rw [fF,gN,Nat.mod_eq_of_lt (by omega : 2 < M)] at this
  omega
theorem jD' {M : ℕ} [NeZero M] (h : 3 ≤ M) : (2 : Fin M) ≠ 1:=by
  intro h1
  have:=congrArg Fin.val h1
  rw [fF,fG,Nat.mod_eq_of_lt (by omega : 1 < M),Nat.mod_eq_of_lt (by omega : 2 < M)] at this
  omega
theorem eM {M : ℕ} [NeZero M] : (1 + 1 : Fin M) = 2:=by
  rw [Fin.ext_iff,Fin.val_add,fG,fF]
  exact (Nat.add_mod 1 1 M).symm
namespace ConvPoly
variable {M : ℕ} [NeZero M] (P : ConvPoly M)
def e (i : Fin M) : aa:=P.v (i + 1) - P.v i
def c (i : Fin M) (x : aa) : ℝ:=ai (P.e i) (x - P.v i)
theorem c_vertex_pos {j m : Fin M} (h1 : m ≠ j) (h2 : m ≠ j + 1) : 0 < P.c j (P.v m):=P.left j m h1 h2
theorem c_self (j : Fin M) : P.c j (P.v j) = 0:=by simp [c,ai]
theorem c_next (j : Fin M) : P.c j (P.v (j + 1)) = 0:=by
  simp [c,e,ai]; ring
theorem c_comb (j : Fin M) (A B : aa) (t : ℝ) : P.c j ((1 - t) • A + t • B) = (1 - t) * P.c j A + t * P.c j B:=by
  unfold c ai; simp; ring
theorem fin_facts (hM : 3 ≤ M) (i : Fin M) : i + 1 ≠ i /\ i + 2 ≠ i /\ i + 2 ≠ i + 1 /\ i + 1 ≠ i - 1 /\ i - 1 + 1 = i /\ i + 1 + 1 = i + 2:=by
  have h1 : (1 : Fin M) ≠ 0:=iM' (by omega)
  have h2 : (2 : Fin M) ≠ 0:=iL' hM
  have h21 : (2 : Fin M) ≠ 1:=jD' hM
  refine ⟨fun h=>h1 (by simpa using h),fun h=>h2 (by simpa using h),fun h=>?_,fun h=>?_,sub_add_cancel i 1,(add_assoc i 1 1).trans (by rw [eM])⟩
  · apply h21
    have : i + 2 = i + 1:=h
    exact add_left_cancel this
  · apply h2
    have : i + 1 = i - 1:=h
    have h3 : (i + 1) - (i - 1) = 1 + 1:=by abel
    rw [eM] at h3
    rw [← h3,this]; simp
end ConvPoly
theorem dI (a b c : aa) (h : ai (b - a) (c - a) ≠ 0) : AffineIndependent ℝ ![a,b,c]:=by
  rw [affineIndependent_iff_not_collinear_of_ne (show (0 : Fin 3) ≠ 1 by decide) (show (0 : Fin 3) ≠ 2 by decide)
    (show (1 : Fin 3) ≠ 2 by decide)]
  intro hc
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hc
  obtain ⟨q,v,hv⟩:=hc
  obtain ⟨ra,ha⟩:=hv a (by simp)
  obtain ⟨rb,hb⟩:=hv b (by simp)
  obtain ⟨rc,hc⟩:=hv c (by simp)
  apply h
  have e1 : b - a = (rb - ra) • v:=by rw [hb,ha]; simp [sub_smul]
  have e2 : c - a = (rc - ra) • v:=by rw [hc,ha]; simp [sub_smul]
  rw [e1,e2,ie,cJ,iv]; ring
noncomputable def triOf (a b c : aa) (h : 0 < ai (b - a) (c - a)) : Tri where
  pts:=![a,b,c]
  indep:=dI a b c h.ne'
theorem cU (u w : aa) : Convex ℝ {z : aa | 0 ≤ ai u (z - w)}:=by
  intro z1 hz1 z2 hz2 a b ha hb hab
  simp only [Set.mem_setOf_eq] at *
  have : ai u (a • z1 + b • z2 - w) = a * ai u (z1 - w) + b * ai u (z2 - w):=by
    have hb' : b = 1 - a:=by linarith
    subst hb'
    unfold ai; simp; ring
  rw [this]; positivity
theorem fZ (a b c : aa) (h : 0 < ai (b - a) (c - a)) (y : aa) :
    y ∈ (triOf a b c h).carrier ↔
      0 ≤ ai (b - a) (y - a) /\ 0 ≤ ai (c - b) (y - b) /\ 0 ≤ ai (a - c) (y - c):=by
  constructor
  · intro hy
    have no : (triOf a b c h).carrier ⊆ {z | 0 ≤ ai (b - a) (z - a)} ∩ {z | 0 ≤ ai (c - b) (z - b)} ∩ {z | 0 ≤ ai (a - c) (z - c)}:=by
      apply convexHull_min
      · rintro _ ⟨k,rfl⟩
        fin_cases k
        · refine ⟨⟨?_,?_⟩,?_⟩ <;> simp [triOf,ai] <;> unfold ai at h <;> simp at h <;> nlinarith
        · refine ⟨⟨?_,?_⟩,?_⟩ <;> simp [triOf,ai] <;> unfold ai at h <;> simp at h <;> nlinarith
        · refine ⟨⟨?_,?_⟩,?_⟩ <;> simp [triOf,ai] <;> unfold ai at h <;> simp at h <;> nlinarith
      · exact ((cU _ _).inter (cU _ _)).inter (cU _ _)
    exact ⟨(no hy).1.1,(no hy).1.2,(no hy).2⟩
  · rintro ⟨k1,k2,k3⟩
    set Ori:=ai (b - a) (c - a) with hOri
    refine Erdos634.CertGeom.mem_carrier_of_combo (triOf a b c h) y
      ![ai (c - b) (y - b) / Ori,ai (a - c) (y - c) / Ori,ai (b - a) (y - a) / Ori] ?_ ?_ ?_
    · show _ / Ori + _ / Ori + _ / Ori = 1
      rw [← add_div,← add_div,div_eq_one_iff_eq h.ne']
      rw [hOri]; unfold ai; simp; ring
    · intro k; fin_cases k
      · exact div_nonneg k2 h.le
      · exact div_nonneg k3 h.le
      · exact div_nonneg k1 h.le
    · show y = _ • a + _ • b + _ • c
      have qB : Ori ≠ 0:=h.ne'
      ext j; fin_cases j
      · show y 0 = _ / Ori * a 0 + _ / Ori * b 0 + _ / Ori * c 0
        rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,← add_div,eq_div_iff qB,hOri]
        unfold ai; simp; ring
      · show y 1 = _ / Ori * a 1 + _ / Ori * b 1 + _ / Ori * c 1
        rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,← add_div,eq_div_iff qB,hOri]
        unfold ai; simp; ring
namespace ConvPoly
variable {M : ℕ} [NeZero M] (P : ConvPoly M)
theorem e_ne_zero (hM : 3 ≤ M) (i : Fin M) : P.e i ≠ 0:=by
  obtain ⟨-,h2,h3,-⟩:=fin_facts hM i
  intro h
  have:=P.c_vertex_pos (j:=i) (m:=i + 2) h2 h3
  unfold c at this
  rw [h] at this
  simp [ai] at this
theorem c_prev_next (hM : 3 ≤ M) (i : Fin M) : P.c (i - 1) (P.v i) = 0:=by
  have:=P.c_next (i - 1)
  rwa [(fin_facts hM i).2.2.2.2.1] at this
theorem edge_param (hM : 3 ≤ M) {i : Fin M} {V : aa} (hV : V ∈ P.carrier) (h0 : P.c i V = 0) :
    ∃ t ∈ Set.Icc (0:ℝ) 1,V = (1 - t) • P.v i + t • P.v (i + 1):=by
  obtain ⟨hf1,hf2,hf3,hf4,hf5,hf6⟩:=fin_facts hM i
  have hE:=P.e_ne_zero hM i
  have hn : P.e i 0 ^ 2 + P.e i 1 ^ 2 ≠ 0:=by
    intro h
    apply hE
    have h0' : P.e i 0 = 0:=by nlinarith [sq_nonneg (P.e i 0),sq_nonneg (P.e i 1)]
    have h1' : P.e i 1 = 0:=by nlinarith [sq_nonneg (P.e i 0),sq_nonneg (P.e i 1)]
    ext j; fin_cases j <;> simp [h0',h1']
  have hcr : P.e i 0 * (V - P.v i) 1 - P.e i 1 * (V - P.v i) 0 = 0:=h0
  set t:=((V - P.v i) 0 * P.e i 0 + (V - P.v i) 1 * P.e i 1) / (P.e i 0 ^ 2 + P.e i 1 ^ 2) with ht
  have hW : V = (1 - t) • P.v i + t • P.v (i + 1):=by
    have hv1 : P.v (i + 1) = P.v i + P.e i:=by unfold e; abel
    rw [hv1]
    ext j; fin_cases j
    · show V 0 = (1 - t) * P.v i 0 + t * (P.v i 0 + P.e i 0)
      have : t * P.e i 0 = (V - P.v i) 0:=by
        rw [ht,div_mul_eq_mul_div,div_eq_iff hn]
        simp only [PiLp.sub_apply] at hcr ⊢
        linear_combination (P.e i 1) * hcr
      simp only [PiLp.sub_apply] at this
      linarith
    · show V 1 = (1 - t) * P.v i 1 + t * (P.v i 1 + P.e i 1)
      have : t * P.e i 1 = (V - P.v i) 1:=by
        rw [ht,div_mul_eq_mul_div,div_eq_iff hn]
        simp only [PiLp.sub_apply] at hcr ⊢
        linear_combination (-(P.e i 0)) * hcr
      simp only [PiLp.sub_apply] at this
      linarith
  refine ⟨t,⟨?_,?_⟩,hW⟩
  · by_contra bf
    replace bf:=not_le.mp bf
    have h1 : 0 ≤ P.c (i - 1) V:=hV (i - 1)
    rw [hW,c_comb,P.c_prev_next hM i] at h1
    have h2:=P.c_vertex_pos (j:=i - 1) (m:=i + 1) hf4 (by rw [hf5]; exact hf1)
    nlinarith
  · by_contra bf
    replace bf:=not_le.mp bf
    have h1 : 0 ≤ P.c (i + 1) V:=hV (i + 1)
    rw [hW,c_comb,P.c_self] at h1
    have h2:=P.c_vertex_pos (j:=i + 1) (m:=i) (Ne.symm hf1) (by rw [hf6]; exact Ne.symm hf2)
    nlinarith
theorem c_edge_pos (hM : 3 ≤ M) (i : Fin M) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) {j : Fin M} (hj : j ≠ i)
    (h1 : j = i + 1->t < 1) (h2 : j = i - 1->0 < t) : 0 < P.c j ((1 - t) • P.v i + t • P.v (i + 1)):=by
  obtain ⟨hf1,hf2,hf3,hf4,hf5,hf6⟩:=fin_facts hM i
  rw [c_comb]
  by_cases hA : j = i + 1
  · subst hA
    have hlt:=h1 rfl
    have h:=P.c_vertex_pos (j:=i + 1) (m:=i) (Ne.symm hf1) (by rw [hf6]; exact Ne.symm hf2)
    rw [P.c_self]
    nlinarith
  by_cases hB : j = i - 1
  · subst hB
    have hlt:=h2 rfl
    have h:=P.c_vertex_pos (j:=i - 1) (m:=i + 1) hf4 (by rw [hf5]; exact hf1)
    rw [P.c_prev_next hM i]
    nlinarith [ht.1]
  have hA1 : P.c j (P.v i) > 0:=P.c_vertex_pos (Ne.symm hj) (fun h=>hB (eq_sub_of_add_eq h.symm))
  have hA2 : P.c j (P.v (i + 1)) > 0:=P.c_vertex_pos (Ne.symm hA) (fun h=>hj (add_right_cancel h).symm)
  by_cases hh : t ≤ 1 / 2
  · nlinarith [mul_nonneg (sub_nonneg.2 hh) hA1.le,mul_nonneg ht.1 hA2.le]
  · have hh':=not_le.mp hh
    nlinarith [mul_nonneg (sub_nonneg.2 ht.2) hA1.le,mul_pos (by linarith : (0:ℝ) < t) hA2]
theorem continuous_c (j : Fin M) : Continuous (P.c j):=by
  unfold c ai; fun_prop
theorem ori_pos (hM : 3 ≤ M) (k : Fin M) : 0 < ai (P.v (k + 1) - P.v k) (P.v (k + 2) - P.v k):=by
  obtain ⟨-,h2,h3,-⟩:=fin_facts hM k
  exact P.c_vertex_pos (j:=k) (m:=k + 2) h2 h3
noncomputable def locTri (hM : 3 ≤ M) (k : Fin M) : Tri:=triOf (P.v k) (P.v (k + 1)) (P.v (k + 2)) (P.ori_pos hM k)
def chord (k : Fin M) (y : aa) : ℝ:=ai (P.v k - P.v (k + 2)) (y - P.v (k + 2))
theorem continuous_chord (k : Fin M) : Continuous (P.chord k):=by
  unfold chord ai; fun_prop
theorem dD (hM : 3 ≤ M) (k : Fin M) (y : aa) :
    y ∈ (P.locTri hM k).carrier ↔ 0 ≤ P.c k y /\ 0 ≤ P.c (k + 1) y /\ 0 ≤ P.chord k y:=by
  have h6:=(fin_facts hM k).2.2.2.2.2
  unfold locTri
  rw [fZ]
  unfold c chord e
  rw [h6]
theorem chord_vertex (hM : 3 ≤ M) (k : Fin M) : P.chord k (P.v (k + 1)) = ai (P.v (k + 1) - P.v k) (P.v (k + 2) - P.v k):=by
  unfold chord ai; simp; ring
theorem chord_self (k : Fin M) : P.chord k (P.v k) = 0:=by
  unfold chord ai; simp; ring
theorem chord_comb (k : Fin M) (A B : aa) (t : ℝ) : P.chord k ((1 - t) • A + t • B) = (1 - t) * P.chord k A + t * P.chord k B:=by
  unfold chord ai; simp; ring
theorem local_equiv (hM : 3 ≤ M) (k : Fin M) {V : aa} (cn : ∀ j,j ≠ k->j ≠ k + 1->0 < P.c j V)
    (hch : 0 < P.chord k V) :
    ∃ ρ > 0,∀ y,dist y V < ρ->(y ∈ P.carrier ↔ y ∈ (P.locTri hM k).carrier):=by
  have hev : ∀ᶠ y in nhds V,(∀ j,j ≠ k->j ≠ k + 1->0 < P.c j y) /\ 0 < P.chord k y:=by
    refine Filter.Eventually.and ?_ ?_
    · refine Filter.eventually_all.2 fun j=>?_
      by_cases h1 : j = k
      · exact Filter.Eventually.of_forall (fun y hy=>absurd h1 hy)
      by_cases h2 : j = k + 1
      · exact Filter.Eventually.of_forall (fun y _ hy=>absurd h2 hy)
      exact ((P.continuous_c j).continuousAt.eventually (lt_mem_nhds (cn j h1 h2))).mono (fun y hy _ _=>hy)
    · exact (P.continuous_chord k).continuousAt.eventually (lt_mem_nhds hch)
  obtain ⟨ρ,hρ,hball⟩:=Metric.eventually_nhds_iff.mp hev
  refine ⟨ρ,hρ,fun y hy=>?_⟩
  obtain ⟨hs,hc⟩:=hball hy
  rw [dD]
  constructor
  · intro hyP
    exact ⟨hyP k,hyP (k + 1),hc.le⟩
  · rintro ⟨h1,h2,-⟩ j
    by_cases hjk : j = k
    · subst hjk; exact h1
    by_cases hjk1 : j = k + 1
    · subst hjk1; exact h2
    exact (hs j hjk hjk1).le
theorem interior_of_pos {V : aa} (h : ∀ j,0 < P.c j V) : V ∈ interior P.carrier:=by
  have bE : IsOpen {y : aa | ∀ j,0 < P.c j y}:=by
    have : {y : aa | ∀ j,0 < P.c j y} = ⋂ j,{y : aa | 0 < P.c j y}:=by ext y; simp
    rw [this]
    exact isOpen_iInter_of_finite fun j=>isOpen_lt continuous_const (P.continuous_c j)
  have aE : {y : aa | ∀ j,0 < P.c j y} ⊆ P.carrier:=fun y hy j=>(hy j).le
  exact interior_maximal aE bE h
theorem vertex_local' (hM : 3 ≤ M) (k : Fin M) :
    ∃ T : Tri,P.v (k + 1) ∈ T.carrier /\ ∃ ρ > 0,∀ y,dist y (P.v (k + 1)) < ρ->(y ∈ P.carrier ↔ y ∈ T.carrier):=by
  obtain ⟨hf1,-⟩:=fin_facts hM k
  have cn : ∀ j,j ≠ k->j ≠ k + 1->0 < P.c j (P.v (k + 1)):=by
    intro j h1 h2
    exact P.c_vertex_pos (Ne.symm h2) (fun h=>h1 (add_right_cancel h).symm)
  have hch : 0 < P.chord k (P.v (k + 1)):=by
    rw [P.chord_vertex hM k]; exact P.ori_pos hM k
  obtain ⟨ρ,hρ,br⟩:=P.local_equiv hM k cn hch
  refine ⟨P.locTri hM k,?_,ρ,hρ,br⟩
  rw [dD]
  exact ⟨(P.c_next k).ge,(P.c_self (k + 1)).ge,hch.le⟩
theorem vertex_local (hM : 3 ≤ M) (m : Fin M) :
    ∃ T : Tri,P.v m ∈ T.carrier /\ ∃ ρ > 0,∀ y,dist y (P.v m) < ρ->(y ∈ P.carrier ↔ y ∈ T.carrier):=by
  have hm : m - 1 + 1 = m:=(fin_facts hM m).2.2.2.2.1
  have:=P.vertex_local' hM (m - 1)
  rwa [hm] at this
theorem open_edge_local (hM : 3 ≤ M) (i : Fin M) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ T : Tri,(1 - t) • P.v i + t • P.v (i + 1) ∈ T.carrier /\ ∃ ρ > 0,∀ y,dist y ((1 - t) • P.v i + t • P.v (i + 1)) < ρ->
      (y ∈ P.carrier ↔ y ∈ T.carrier):=by
  have htI : t ∈ Set.Icc (0:ℝ) 1:=⟨ht0.le,ht1.le⟩
  have cn : ∀ j,j ≠ i->j ≠ i + 1->0 < P.c j ((1 - t) • P.v i + t • P.v (i + 1)):=by
    intro j h1 h2
    exact P.c_edge_pos hM i htI h1 (fun h=>absurd h h2) (fun _=>ht0)
  have hch : 0 < P.chord i ((1 - t) • P.v i + t • P.v (i + 1)):=by
    rw [P.chord_comb,P.chord_self,P.chord_vertex hM i]
    have:=P.ori_pos hM i
    nlinarith
  obtain ⟨ρ,hρ,br⟩:=P.local_equiv hM i cn hch
  refine ⟨P.locTri hM i,?_,ρ,hρ,br⟩
  rw [dD]
  refine ⟨?_,?_,hch.le⟩
  · rw [P.c_comb,P.c_self,P.c_next]; simp
  · exact (P.c_edge_pos hM i htI (fin_facts hM i).1 (fun _=>ht1) (fun _=>ht0)).le
theorem vertex_local_T (hM : 3 ≤ M) (k : Fin M) :
    ∃ ρ > 0,∀ y,dist y (P.v (k + 1)) < ρ->(y ∈ P.carrier ↔ y ∈ (P.locTri hM k).carrier):=by
  have cn : ∀ j,j ≠ k->j ≠ k + 1->0 < P.c j (P.v (k + 1)):=by
    intro j h1 h2
    exact P.c_vertex_pos (Ne.symm h2) (fun h=>h1 (add_right_cancel h).symm)
  have hch : 0 < P.chord k (P.v (k + 1)):=by
    rw [P.chord_vertex hM k]; exact P.ori_pos hM k
  exact P.local_equiv hM k cn hch
theorem open_edge_local_T (hM : 3 ≤ M) (i : Fin M) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ ρ > 0,∀ y,dist y ((1 - t) • P.v i + t • P.v (i + 1)) < ρ->(y ∈ P.carrier ↔ y ∈ (P.locTri hM i).carrier):=by
  have htI : t ∈ Set.Icc (0:ℝ) 1:=⟨ht0.le,ht1.le⟩
  have cn : ∀ j,j ≠ i->j ≠ i + 1->0 < P.c j ((1 - t) • P.v i + t • P.v (i + 1)):=by
    intro j h1 h2
    exact P.c_edge_pos hM i htI h1 (fun h=>absurd h h2) (fun _=>ht0)
  have hch : 0 < P.chord i ((1 - t) • P.v i + t • P.v (i + 1)):=by
    rw [P.chord_comb,P.chord_self,P.chord_vertex hM i]
    have:=P.ori_pos hM i
    nlinarith
  exact P.local_equiv hM i cn hch
theorem polygon_local (hM : 3 ≤ M) {V : aa} (hV : V ∈ P.carrier) :
    V ∈ interior P.carrier \/
      ∃ T : Tri,V ∈ T.carrier /\ ∃ ρ > 0,∀ y,dist y V < ρ->(y ∈ P.carrier ↔ y ∈ T.carrier):=by
  by_cases ag : ∀ j,0 < P.c j V
  · exact Or.inl (P.interior_of_pos ag)
  right
  push Not at ag
  obtain ⟨i,hi⟩:=ag
  have h0 : P.c i V = 0:=le_antisymm hi (hV i)
  obtain ⟨t,⟨ht0,ht1⟩,hVt⟩:=P.edge_param hM hV h0
  rcases ht0.eq_or_lt with h | h
  · subst hVt
    rw [← h] at *
    have:=P.vertex_local hM i
    simpa using this
  rcases ht1.eq_or_lt with h' | h'
  · rw [hVt,h']
    have:=P.vertex_local hM (i + 1)
    simpa using this
  · rw [hVt]; exact P.open_edge_local hM i h h'
end ConvPoly
end Erdos634.Draft.LaczFormal.Thm21
end
section
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21
namespace Erdos634.Draft.LaczFormal.RG
variable {N : ℕ}
structure ExtFan (D : RegionDissection N) (V : aa) (κ : Type) [Fintype κ] where
  Tgt : Set V2
  R : ℝ
  hR : 0 < R
  hT : ∀ y : aa,dist y V < R->(y ∈ D.region ↔ ad (y - V) ∈ Tgt)
  hTs : ∀ z ∈ Tgt,∀ t : ℝ,0 < t->((t * z.1,t * z.2) : V2) ∈ Tgt
  hTc : ∀ x ∈ Tgt,∀ y ∈ Tgt,∀ a b : ℝ,0 ≤ a->0 ≤ b->a + b = 1->
    ((a * x.1 + b * y.1,a * x.2 + b * y.2) : V2) ∈ Tgt
  pe : κ->V2
  qe : κ->V2
  hokE : ∀ j,aJ (pe j) (qe j)
  hextT : ∀ j z,aB (pe j) (qe j) z->z ∉ Tgt
  hdisjE : ∀ j j',j ≠ j'->∀ z,¬ (aB (pe j) (qe j) z /\ aB (pe j') (qe j') z)
  p : AtV D V->V2
  q : AtV D V->V2
  e : ℕ->AtV D V ⊕ κ
  hok : ∀ s,aJ (p s) (q s)
  hloc : ∀ s,bk (D.tile s.1) V (p s) (q s)
  hwd : ∀ s,wd (p s) (q s) = (D.tile s.1).localAngle V
  hsum : ∑ s,wd (p s) (q s) + ∑ j,wd (pe j) (qe j) = 2 * Real.pi
  hspec : ∀ s,be (D.tile s.1) V (p s) (q s)
  hP : ∀ n,Par (Sum.elim p pe (e (n + 1))) (Sum.elim q qe (e n))
  hper : ∀ n,e (n + Fintype.card (AtV D V ⊕ κ)) = e n
  hinj : Set.InjOn e (Set.Iio (Fintype.card (AtV D V ⊕ κ)))
  hsurj : ∀ o,∃ j < Fintype.card (AtV D V ⊕ κ),e j = o
theorem eW (D : RegionDissection N) (V : aa) (an : ∃ i k,(D.tile i).pts k = V)
    (Tgt : Set V2) (R : ℝ) (hR : 0 < R)
    (hT : ∀ y : aa,dist y V < R->(y ∈ D.region ↔ ad (y - V) ∈ Tgt))
    (hTs : ∀ z ∈ Tgt,∀ t : ℝ,0 < t->((t * z.1,t * z.2) : V2) ∈ Tgt)
    {κ : Type} [Fintype κ] (pe qe : κ->V2)
    (hokE : ∀ j,aJ (pe j) (qe j))
    (hcovE : ∀ z : V2,z ∉ Tgt->∃ j,ax (pe j) (qe j) z)
    (hdisjE : ∀ j j',j ≠ j'->∀ z,¬ (aB (pe j) (qe j) z /\ aB (pe j') (qe j') z))
    (hextT : ∀ j z,aB (pe j) (qe j) z->z ∉ Tgt)
    (fz : ∑ i,(D.tile i).localAngle V + ∑ j,wd (pe j) (qe j) = 2 * Real.pi) :
    ∃ (p q : AtV D V->V2) (e : ℕ->AtV D V ⊕ κ),
      (∀ s,aJ (p s) (q s)) /\ (∀ s,bk (D.tile s.1) V (p s) (q s)) /\
      (∀ s,wd (p s) (q s) = (D.tile s.1).localAngle V) /\ (∀ s,be (D.tile s.1) V (p s) (q s)) /\
      (∀ n,Par (Sum.elim p pe (e (n + 1))) (Sum.elim q qe (e n))) /\
      (∀ n,e (n + Fintype.card (AtV D V ⊕ κ)) = e n) /\
      Set.InjOn e (Set.Iio (Fintype.card (AtV D V ⊕ κ))) /\
      (∀ o,∃ j < Fintype.card (AtV D V ⊕ κ),e j = o):=by
  classical
  have hex : ∀ s : AtV D V,∃ pq : V2 × V2,aJ pq.1 pq.2 /\ bk (D.tile s.1) V pq.1 pq.2 /\
      wd pq.1 pq.2 = (D.tile s.1).localAngle V /\ be (D.tile s.1) V pq.1 pq.2:=by
    intro s
    obtain ⟨p,q,h1,h2,h3,h4⟩:=kw (D.tile s.1) s.2 (ex D an s.1)
    exact ⟨(p,q),h1,h2,h3,h4⟩
  choose pq hok hloc hwd hspec using hex
  set p : AtV D V->V2:=fun s=>(pq s).1
  set q : AtV D V->V2:=fun s=>(pq s).2
  obtain ⟨i0,k0,hk0⟩:=an
  haveI : Nonempty (AtV D V):=⟨⟨i0,hk0 ▸ subset_convexHull ℝ _ ⟨k0,rfl⟩⟩⟩
  haveI : Nonempty (AtV D V ⊕ κ):=⟨Sum.inl (Classical.arbitrary _)⟩
  have hok' : ly (Sum.elim p pe) (Sum.elim q qe):=by
    intro o; rcases o with s | j
    · exact hok s
    · exact hokE j
  have gm : jN (Sum.elim p pe) (Sum.elim q qe):=by
    intro z
    by_cases hz : z ∈ Tgt
    · obtain ⟨s,hs⟩:=kP D V p q hloc Tgt R hR hT hTs z hz
      exact ⟨Sum.inl s,hs⟩
    · obtain ⟨j,hj⟩:=hcovE z hz
      exact ⟨Sum.inr j,hj⟩
  have qd : ∀ (t : AtV D V) (j : κ) (z : V2),aB (pe j) (qe j) z->aB (p t) (q t) z->False:=by
    intro t j z hz1 hz2
    obtain ⟨rt,hrt,ht⟩:=hloc t
    obtain ⟨ε,hε,hd⟩:=aP V z (lt_min hrt hR)
    have hds : dist (ptOf V z ε) V < rt:=lt_of_lt_of_le hd (min_le_left _ _)
    have hdR : dist (ptOf V z ε) V < R:=lt_of_lt_of_le hd (min_le_right _ _)
    have hz2':=hz2
    rw [← bS hε,← bM V z ε] at hz2'
    have h1:=bN ht hds hz2'
    have h2 : ptOf V z ε ∈ D.region:=by
      rw [← D.covers]
      exact Set.mem_iUnion.mpr ⟨t.1,interior_subset h1⟩
    have h3:=(hT _ hdR).mp h2
    rw [bM] at h3
    apply hextT j z hz1
    have hεi:=inv_pos.mpr hε
    have:=hTs _ h3 ε⁻¹ hεi
    have e : ((ε⁻¹ * (ε * z.1),ε⁻¹ * (ε * z.2)) : V2) = z:=by
      ext <;> simp <;> field_simp
    simpa [e] using this
  have cQ : Disjoint' (Sum.elim p pe) (Sum.elim q qe):=by
    intro o1 o2 hne z ⟨hz1,hz2⟩
    rcases o1 with s | j <;> rcases o2 with t | j'
    · exact bb D V p q hloc s t (fun h=>hne (by rw [h])) z ⟨hz1,hz2⟩
    · exact qd s j' z hz2 hz1
    · exact qd t j z hz1 hz2
    · exact hdisjE j j' (fun h=>hne (by rw [h])) z ⟨hz1,hz2⟩
  have hsum : ∑ o,wd (Sum.elim p pe o) (Sum.elim q qe o) = 2 * Real.pi:=by
    rw [Fintype.sum_sum_type]
    have e1 : ∑ s : AtV D V,wd (Sum.elim p pe (Sum.inl s)) (Sum.elim q qe (Sum.inl s)) = ∑ s : AtV D V,wd (p s) (q s):=rfl
    have e2 : ∑ j : κ,wd (Sum.elim p pe (Sum.inr j)) (Sum.elim q qe (Sum.inr j)) = ∑ j,wd (pe j) (qe j):=rfl
    rw [e1,e2,ck D V p q hwd]
    linarith
  obtain ⟨e,h1,h2,h3,h4⟩:=mx (Sum.elim p pe) (Sum.elim q qe) hok' gm cQ hsum
  exact ⟨p,q,e,hok,hloc,hwd,hspec,h1,h2,h3,h4⟩
theorem dv (D : RegionDissection N) (V : aa) (an : ∃ i k,(D.tile i).pts k = V)
    (Tgt : Set V2) (R : ℝ) (hR : 0 < R)
    (hT : ∀ y : aa,dist y V < R->(y ∈ D.region ↔ ad (y - V) ∈ Tgt))
    (hTs : ∀ z ∈ Tgt,∀ t : ℝ,0 < t->((t * z.1,t * z.2) : V2) ∈ Tgt)
    (hTc : ∀ x ∈ Tgt,∀ y ∈ Tgt,∀ a b : ℝ,0 ≤ a->0 ≤ b->a + b = 1->
      ((a * x.1 + b * y.1,a * x.2 + b * y.2) : V2) ∈ Tgt)
    {κ : Type} [Fintype κ] (pe qe : κ->V2)
    (hokE : ∀ j,aJ (pe j) (qe j))
    (hcovE : ∀ z : V2,z ∉ Tgt->∃ j,ax (pe j) (qe j) z)
    (hdisjE : ∀ j j',j ≠ j'->∀ z,¬ (aB (pe j) (qe j) z /\ aB (pe j') (qe j') z))
    (hextT : ∀ j z,aB (pe j) (qe j) z->z ∉ Tgt)
    (fz : ∑ i,(D.tile i).localAngle V + ∑ j,wd (pe j) (qe j) = 2 * Real.pi) :
    Nonempty (ExtFan D V κ):=by
  obtain ⟨p,q,e,h1,h2,h3,h4,h5,h6,h7,h8⟩:=
    eW D V an Tgt R hR hT hTs pe qe hokE hcovE hdisjE hextT fz
  have kZ : ∑ s : AtV D V,wd (p s) (q s) + ∑ j,wd (pe j) (qe j) = 2 * Real.pi:=by
    rw [ck D V p q h3]; exact fz
  exact ⟨⟨Tgt,R,hR,hT,hTs,hTc,pe,qe,hokE,hextT,hdisjE,p,q,e,h1,h2,h3,kZ,h4,h5,h6,h7,h8⟩⟩
theorem dv' (D : RegionDissection N) (V : aa) (an : ∃ i k,(D.tile i).pts k = V)
    (Tgt : Set V2) (R : ℝ) (hR : 0 < R)
    (hT : ∀ y : aa,dist y V < R->(y ∈ D.region ↔ ad (y - V) ∈ Tgt))
    (hTs : ∀ z ∈ Tgt,∀ t : ℝ,0 < t->((t * z.1,t * z.2) : V2) ∈ Tgt)
    (hTc : ∀ x ∈ Tgt,∀ y ∈ Tgt,∀ a b : ℝ,0 ≤ a->0 ≤ b->a + b = 1->
      ((a * x.1 + b * y.1,a * x.2 + b * y.2) : V2) ∈ Tgt)
    {κ : Type} [Fintype κ] (pe qe : κ->V2)
    (hokE : ∀ j,aJ (pe j) (qe j))
    (hcovE : ∀ z : V2,z ∉ Tgt->∃ j,ax (pe j) (qe j) z)
    (hdisjE : ∀ j j',j ≠ j'->∀ z,¬ (aB (pe j) (qe j) z /\ aB (pe j') (qe j') z))
    (hextT : ∀ j z,aB (pe j) (qe j) z->z ∉ Tgt)
    (fz : ∑ i,(D.tile i).localAngle V + ∑ j,wd (pe j) (qe j) = 2 * Real.pi) :
    ∃ F : ExtFan D V κ,F.Tgt = Tgt /\ F.pe = pe /\ F.qe = qe:=by
  obtain ⟨p,q,e,h1,h2,h3,h4,h5,h6,h7,h8⟩:=
    eW D V an Tgt R hR hT hTs pe qe hokE hcovE hdisjE hextT fz
  have kZ : ∑ s : AtV D V,wd (p s) (q s) + ∑ j,wd (pe j) (qe j) = 2 * Real.pi:=by
    rw [ck D V p q h3]; exact fz
  exact ⟨⟨Tgt,R,hR,hT,hTs,hTc,pe,qe,hokE,hextT,hdisjE,p,q,e,h1,h2,h3,kZ,h4,h5,h6,h7,h8⟩,rfl,rfl,rfl⟩
theorem co (D : RegionDissection N) (V : aa) (an : ∃ i k,(D.tile i).pts k = V)
    (hV : V ∈ interior D.region) : Nonempty (ExtFan D V Empty):=by
  have hN : 0 < N:=by obtain ⟨i,_⟩:=an; exact Fin.pos i
  obtain ⟨R,hR,hball⟩:=Metric.isOpen_iff.mp isOpen_interior V hV
  refine dv D V an Set.univ R hR ?_ (fun _ _ _ _=>Set.mem_univ _) (fun _ _ _ _ _ _ _ _ _=>Set.mem_univ _)
    (fun e=>e.elim) (fun e=>e.elim) (fun j=>j.elim) (fun z _=>?_) (fun j=>j.elim) (fun j=>j.elim) ?_
  · intro y hy
    simp only [Set.mem_univ,iff_true]
    exact interior_subset (hball (by simpa [Metric.mem_ball] using hy))
  · exact absurd (Set.mem_univ z) ‹_›
  · simp [ej D hN hV]
theorem iO (D : RegionDissection N) (V : aa) (T : Tri) (m : Fin 3) (h0 : T.basis.coord m V = 0)
    (ag : ∀ j,j ≠ m->0 < T.basis.coord j V) {ρ : ℝ} (hρ : 0 < ρ)
    (br : ∀ y,dist y V < ρ->(y ∈ D.region ↔ y ∈ T.carrier)) (an : ∃ i k,(D.tile i).pts k = V) :
    Nonempty (ExtFan D V Unit):=by
  classical
  have hN : 0 < N:=by obtain ⟨i,_⟩:=an; exact Fin.pos i
  obtain ⟨pT,qT,hokT,hlocT,lG,hspecT⟩:=dd T m V h0 ag
  have hqT : qT = (-pT.1,-pT.2):=by
    rcases hspecT with ⟨k,hk,_⟩ | ⟨_,m',_,_,hq,_⟩
    · exact absurd hk (cG T m V h0 ag k)
    · exact hq
  subst hqT
  have hpT : pT ≠ 0:=hokT.ne_p
  obtain ⟨R,hR,hRT⟩:=hlocT
  refine dv D V an {z | ax pT (-pT.1,-pT.2) z} (min ρ R) (lt_min hρ hR)
    (fun y hy=>by rw [br y (lt_of_lt_of_le hy (min_le_left _ _))]; simpa using hRT y (lt_of_lt_of_le hy (min_le_right _ _)))
    (fun z hz t ht=>(bi ht).mpr hz)
    (fun x hx y hy a b ha hb hab=>cY hx hy ha hb hab)
    (fun _ : Unit=>(-pT.1,-pT.2)) (fun _ : Unit=>pT) (fun _=>kf hpT) ?_ ?_ ?_ ?_
  · intro z hz
    simp only [Set.mem_setOf_eq,ao,not_le] at hz
    refine ⟨(),?_,?_⟩
    · show 0 ≤ crs (-pT.1,-pT.2) z; unfold crs at hz ⊢; nlinarith
    · show 0 ≤ crs z pT; unfold crs at hz ⊢; nlinarith
  · intro j j' hne; exact absurd (Subsingleton.elim j j') hne
  · intro j z hz hin
    simp only [Set.mem_setOf_eq,ao] at hin
    have:=hz.1
    unfold crs at this hin; simp only at this hin; nlinarith
  · rw [aL D hN T hρ br,Fintype.sum_unique]
    show T.localAngle V + wd (-pT.1,-pT.2) pT = 2 * Real.pi
    rw [lA hpT,bg T m V h0 ag]; ring
theorem gQ (D : RegionDissection N) (T : Tri) (j : Fin 3) {ρ : ℝ} (hρ : 0 < ρ)
    (br : ∀ y,dist y (T.pts j) < ρ->(y ∈ D.region ↔ y ∈ T.carrier)) (an : ∃ i k,(D.tile i).pts k = T.pts j) :
    Nonempty (ExtFan D (T.pts j) Bool):=by
  classical
  have hN : 0 < N:=by obtain ⟨i,_⟩:=an; exact Fin.pos i
  obtain ⟨pT,qT,hokT,hlocT,lG,hspecT⟩:=eg T j
  have ch : 0 < crs pT qT:=ar hokT hspecT ⟨j,rfl⟩
  have hpT : pT ≠ 0:=hokT.ne_p
  have hqT : qT ≠ 0:=hokT.ne_q
  obtain ⟨R,hR,hRT⟩:=hlocT
  set pe : Bool->V2:=fun b=>if b then (-qT.1,-qT.2) else qT with hpe
  set qe : Bool->V2:=fun b=>if b then pT else (-qT.1,-qT.2) with hqe
  have oF : aJ qT (-qT.1,-qT.2):=Or.inr ⟨ca qT,cp hqT⟩
  have oE : aJ (-qT.1,-qT.2) pT:=by
    left
    have : crs (-qT.1,-qT.2) pT = crs pT qT:=by unfold crs; ring
    rw [this]; exact ch
  refine dv D _ an {z | ax pT qT z} (min ρ R) (lt_min hρ hR)
    (fun y hy=>by rw [br y (lt_of_lt_of_le hy (min_le_left _ _))]; simpa using hRT y (lt_of_lt_of_le hy (min_le_right _ _)))
    (fun z hz t ht=>(bi ht).mpr hz)
    (fun x hx y hy a b ha hb hab=>cY hx hy ha hb hab) pe qe
    (by intro b; cases b <;> simp [hpe,hqe,oF,oE]) ?_ ?_ ?_ ?_
  · intro z hz
    simp only [Set.mem_setOf_eq,ax,not_and_or,not_le] at hz
    by_cases h : 0 ≤ crs qT z
    · exact ⟨false,by
        simp only [hpe,hqe,Bool.false_eq_true,if_false]
        exact (ao qT z).mpr h⟩
    · push Not at h
      refine ⟨true,?_,?_⟩
      · simp only [hpe,hqe,if_true,eq_self_iff_true]
        unfold crs at h hz ⊢
        rcases hz with hz | hz <;> nlinarith
      · simp only [hpe,hqe,if_true,eq_self_iff_true]
        unfold crs at h hz ⊢
        rcases hz with hz | hz <;> nlinarith
  · intro b b' hbb z ⟨hz1,hz2⟩
    cases b <;> cases b' <;> simp only [hpe,hqe,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false,eq_self_iff_true] at hz1 hz2
    · exact hbb rfl
    · obtain ⟨a1,a2⟩:=hz1
      obtain ⟨b1,b2⟩:=hz2
      unfold crs at a1 a2 b1 b2; nlinarith
    · obtain ⟨a1,a2⟩:=hz1
      obtain ⟨b1,b2⟩:=hz2
      unfold crs at a1 a2 b1 b2; nlinarith
    · exact hbb rfl
  · intro b z hz hin
    simp only [Set.mem_setOf_eq,ax] at hin
    cases b <;> simp only [hpe,hqe,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false,eq_self_iff_true] at hz
    · obtain ⟨a1,a2⟩:=hz; obtain ⟨b1,b2⟩:=hin
      unfold crs at a1 a2 b1 b2; nlinarith
    · obtain ⟨a1,a2⟩:=hz; obtain ⟨b1,b2⟩:=hin
      unfold crs at a1 a2 b1 b2; nlinarith
  · rw [aL D hN T hρ br,Fintype.sum_bool]
    simp only [hpe,hqe,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false,eq_self_iff_true]
    rw [aN hqT,dN ch,← lG]
    ring
theorem gp {M : ℕ} [NeZero M] (D : RegionDissection N) (P : ConvPoly M) (cg : D.region = P.carrier)
    (V : aa) (an : ∃ i k,(D.tile i).pts k = V) :
    ∃ (κ : Type) (_ : Fintype κ),Nonempty (ExtFan D V κ):=by
  classical
  have hVP : V ∈ P.carrier:=by
    obtain ⟨i,k,hk⟩:=an
    rw [← cg,← D.covers]
    exact Set.mem_iUnion.mpr ⟨i,hk ▸ subset_convexHull ℝ _ ⟨k,rfl⟩⟩
  rcases P.polygon_local P.three_le hVP with cT | ⟨T,hVT,ρ,hρ,br'⟩
  · exact ⟨Empty,inferInstance,co D V an (cg ▸ cT)⟩
  · have br : ∀ y,dist y V < ρ->(y ∈ D.region ↔ y ∈ T.carrier):=by
      intro y hy; rw [cg]; exact br' y hy
    by_cases bn : ∃ j,V = T.pts j
    · obtain ⟨j,rfl⟩:=bn
      exact ⟨Bool,inferInstance,gQ D T j hρ br an⟩
    · push Not at bn
      rcases T.classify (fun k h=>bn k h) with ag | ⟨k,hk0,hk⟩ | ⟨k,hkneg⟩
      · refine ⟨Empty,inferInstance,co D V an ?_⟩
        have qp : V ∈ interior T.carrier:=(T.mem_interior_iff_coord_pos V).mpr ag
        obtain ⟨r,hr,hball⟩:=Metric.isOpen_iff.mp isOpen_interior V qp
        rw [mem_interior]
        refine ⟨Metric.ball V (min r ρ),fun y hy=>?_,Metric.isOpen_ball,Metric.mem_ball_self (lt_min hr hρ)⟩
        have hy1 : dist y V < r:=lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_left _ _)
        have hy2 : dist y V < ρ:=lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_right _ _)
        exact (br y hy2).mpr (interior_subset (hball (Metric.mem_ball.mpr hy1)))
      · exact ⟨Unit,inferInstance,iO D V T k hk0 hk hρ br an⟩
      · rw [T.carrier_eq_nonneg_coord] at hVT; exact absurd (hVT k) (not_le.mpr hkneg)
class HasFansC (D : RegionDissection N) : Prop where
  fans : ∀ V : aa,(∃ i k,(D.tile i).pts k = V)->∃ (κ : Type) (_ : Fintype κ),Nonempty (ExtFan D V κ)
theorem hasFansC_poly {M : ℕ} [NeZero M] (D : RegionDissection N) (P : ConvPoly M) (cg : D.region = P.carrier) : HasFansC D:=
  ⟨fun V an=>gp D P cg V an⟩
namespace ExtFan
variable {D : RegionDissection N} {V : aa} {κ : Type} [Fintype κ]
theorem Tgt_inv (F : ExtFan D V κ) {z : V2} {c : ℝ} (hc : 0 < c) (h : ((c * z.1,c * z.2) : V2) ∈ F.Tgt) : z ∈ F.Tgt:=by
  have:=F.hTs _ h c⁻¹ (inv_pos.mpr hc)
  have e : ((c⁻¹ * (c * z.1),c⁻¹ * (c * z.2)) : V2) = z:=by
    ext <;> simp <;> field_simp
  simpa [e] using this
theorem tile_cone_sub (F : ExtFan D V κ) (s : AtV D V) {z : V2} (hz : ax (F.p s) (F.q s) z) : z ∈ F.Tgt:=by
  obtain ⟨r,hr,br⟩:=F.hloc s
  obtain ⟨ε,hε,hd⟩:=aP V z (lt_min hr F.hR)
  have hd1 : dist (ptOf V z ε) V < r:=lt_of_lt_of_le hd (min_le_left _ _)
  have hd2 : dist (ptOf V z ε) V < F.R:=lt_of_lt_of_le hd (min_le_right _ _)
  have h1 : ptOf V z ε ∈ (D.tile s.1).carrier:=by
    rw [br _ hd1,bM]; exact (bi hε).mpr hz
  have h2 : ptOf V z ε ∈ D.region:=by
    rw [← D.covers]; exact Set.mem_iUnion.mpr ⟨s.1,h1⟩
  have h3:=(F.hT _ hd2).mp h2
  rw [bM] at h3
  exact F.Tgt_inv hε h3
theorem disj_all (F : ExtFan D V κ) {o1 o2 : AtV D V ⊕ κ} (h : o1 ≠ o2) (z : V2) :
    ¬ (aB (Sum.elim F.p F.pe o1) (Sum.elim F.q F.qe o1) z /\ aB (Sum.elim F.p F.pe o2) (Sum.elim F.q F.qe o2) z):=by
  rintro ⟨h1,h2⟩
  rcases o1 with s | j <;> rcases o2 with t | j'
  · exact bb D V F.p F.q F.hloc s t (fun e=>h (by rw [e])) z ⟨h1,h2⟩
  · exact F.hextT j' z h2 (F.tile_cone_sub s ⟨h1.1.le,h1.2.le⟩)
  · exact F.hextT j z h1 (F.tile_cone_sub t ⟨h2.1.le,h2.2.le⟩)
  · exact F.hdisjE j j' (fun e=>h (by rw [e])) z ⟨h1,h2⟩
theorem ray_left (F : ExtFan D V κ) {d : V2} (a b : AtV D V) (li : 0 < crs (F.p a) (F.q a))
    (hqa : Par (F.q a) (-d.1,-d.2)) (hqb : Par (F.q b) d) :
    ∃ c : AtV D V,0 < crs (F.p c) (F.q c) /\ Par (F.p c) d:=by
  classical
  have hd0 : d ≠ 0:=hqb.ne_right
  obtain ⟨δa,hδa,Ha⟩:=aU (F.hok a)
  set zA:=aZ (F.q a) (δa / 2) with hzA
  have df : aB (F.p a) (F.q a) zA:=Ha _ (by positivity) (by linarith)
  have aG : 0 < crs d zA:=by
    obtain ⟨c',hc',hq'⟩:=hqa.smul
    have h:=df.2
    rw [hq'] at h
    by_contra hX; push Not at hX
    unfold crs at h hX
    try simp only at h hX
    nlinarith [mul_nonneg hc'.le (neg_nonneg.mpr hX)]
  obtain ⟨n,hn,hen⟩:=F.hsurj (Sum.inl b)
  have hPn:=F.hP n
  rw [hen] at hPn
  simp only [Sum.elim_inl] at hPn
  have cZ : Par (Sum.elim F.p F.pe (F.e (n + 1))) d:=hPn.trans hqb
  rcases md : F.e (n + 1) with c | j
  · rw [md] at cZ
    simp only [Sum.elim_inl] at cZ
    refine ⟨c,?_,cZ⟩
    by_contra cS
    push Not at cS
    have hcs : crs (F.p c) (F.q c) = 0 /\ dt (F.p c) (F.q c) < 0:=by
      rcases F.hok c with h | h
      · linarith
      · exact h
    obtain ⟨c1,hc1,hp1⟩:=cZ.smul
    have al : Par (F.q c) (-(F.p c).1,-(F.p c).2):=by
      refine ⟨?_,?_⟩
      · unfold crs at hcs ⊢; simp only; linarith [hcs.1]
      · unfold dt at hcs ⊢; simp only; linarith [hcs.2]
    obtain ⟨l,hl,hq1⟩:=al.smul
    have hzC : aB (F.p c) (F.q c) zA:=by
      constructor
      · rw [hp1]; unfold crs at aG ⊢; try simp only at aG ⊢; nlinarith [mul_pos hc1 aG]
      · rw [hq1,hp1]; unfold crs at aG ⊢; try simp only at aG ⊢; nlinarith [mul_pos (mul_pos hl hc1) aG]
    have hac : a ≠ c:=by rintro rfl; linarith
    exact bb D V F.p F.q F.hloc a c hac zA ⟨df,hzC⟩
  · exfalso
    rw [md] at cZ
    simp only [Sum.elim_inr] at cZ
    obtain ⟨c2,hc2,hqb2⟩:=hqb.smul
    have qS : F.q b ∈ F.Tgt:=F.tile_cone_sub b ⟨(F.hok b).elim (fun h=>h.le) (fun h=>h.1.ge),by
      unfold crs; nlinarith [mul_comm (F.q b).1 (F.q b).2]⟩
    have hdT : d ∈ F.Tgt:=F.Tgt_inv hc2 (by rw [← hqb2]; exact qS)
    have ov : zA ∈ F.Tgt:=F.tile_cone_sub a ⟨df.1.le,df.2.le⟩
    obtain ⟨c3,hc3,hp3⟩:=cZ.smul
    have hok:=F.hokE j
    have key : ∃ μ : ℝ,0 < μ /\ μ < 1 /\ aB (F.pe j) (F.qe j) ((1 - μ) * d.1 + μ * zA.1,(1 - μ) * d.2 + μ * zA.2):=by
      rcases hok with hs | ⟨hs0,hsd⟩
      ·
        have hdq : 0 < crs d (F.qe j):=by
          rw [hp3] at hs
          unfold crs at hs ⊢; try simp only at hs ⊢
          by_contra hX; push Not at hX
          nlinarith [mul_nonneg hc3.le (neg_nonneg.mpr hX)]
        obtain ⟨δ,hδ,H⟩:=aY (crs d (F.qe j)) (crs zA (F.qe j) - crs d (F.qe j)) hdq
        refine ⟨min (δ / 2) (1 / 2),by positivity,by
          have:=min_le_right (δ / 2) (1 / 2 : ℝ); linarith,⟨?_,?_⟩⟩
        · rw [hp3]
          unfold crs at aG ⊢; try simp only at aG ⊢
          have hμ : 0 < min (δ / 2) (1 / 2 : ℝ):=by positivity
          nlinarith [mul_pos (mul_pos hc3 hμ) aG]
        · have:=H (min (δ / 2) (1 / 2)) (by positivity) (by
            have:=min_le_left (δ / 2) (1 / 2 : ℝ); linarith)
          unfold crs at this ⊢; try simp only at this ⊢
          nlinarith [this]
      ·
        have al : Par (F.qe j) (-d.1,-d.2):=by
          rw [hp3] at hs0 hsd
          refine ⟨?_,?_⟩
          · unfold crs at hs0 ⊢; try simp only at hs0 ⊢; nlinarith [hs0,hc3]
          · unfold dt at hsd ⊢; try simp only at hsd ⊢; nlinarith [hsd,hc3]
        obtain ⟨l,hl,hq1⟩:=al.smul
        refine ⟨1 / 2,by norm_num,by norm_num,⟨?_,?_⟩⟩
        · rw [hp3]
          unfold crs at aG ⊢; try simp only at aG ⊢
          nlinarith [mul_pos hc3 aG]
        · rw [hq1]
          unfold crs at aG ⊢; try simp only at aG ⊢
          nlinarith [mul_pos hl aG]
    obtain ⟨μ,hμ0,hμ1,hμin⟩:=key
    have nk : ((1 - μ) * d.1 + μ * zA.1,(1 - μ) * d.2 + μ * zA.2) ∈ F.Tgt:=
      F.hTc d hdT zA ov (1 - μ) μ (by linarith) hμ0.le (by ring)
    exact F.hextT j _ hμin nk
theorem ray_right (F : ExtFan D V κ) {d : V2} (a b : AtV D V) (li : 0 < crs (F.p a) (F.q a))
    (hpa : Par (F.p a) (-d.1,-d.2)) (hpb : Par (F.p b) d) :
    ∃ c : AtV D V,0 < crs (F.p c) (F.q c) /\ Par (F.q c) d:=by
  classical
  have hd0 : d ≠ 0:=hpb.ne_right
  obtain ⟨δa,hδa,Ha⟩:=cA (F.hok a)
  set zA:=bu (F.p a) (δa / 2) with hzA
  have df : aB (F.p a) (F.q a) zA:=Ha _ (by positivity) (by linarith)
  have aM : crs d zA < 0:=by
    obtain ⟨c',hc',hp'⟩:=hpa.smul
    have h:=df.1
    rw [hp'] at h
    by_contra hX; push Not at hX
    unfold crs at h hX
    try simp only at h hX
    nlinarith [mul_nonneg hc'.le hX]
  obtain ⟨n,hn,hen⟩:=F.hsurj (Sum.inl b)
  have gH : 0 < Fintype.card (AtV D V ⊕ κ):=lt_of_le_of_lt (Nat.zero_le _) hn
  have hPn:=F.hP (n + (Fintype.card (AtV D V ⊕ κ) - 1))
  have cD : n + (Fintype.card (AtV D V ⊕ κ) - 1) + 1 = n + Fintype.card (AtV D V ⊕ κ):=by omega
  rw [cD,F.hper n,hen] at hPn
  simp only [Sum.elim_inl] at hPn
  have fv : Par (Sum.elim F.q F.qe (F.e (n + (Fintype.card (AtV D V ⊕ κ) - 1)))) d:=hPn.symm.trans hpb
  rcases mb : F.e (n + (Fintype.card (AtV D V ⊕ κ) - 1)) with c | j
  · rw [mb] at fv
    simp only [Sum.elim_inl] at fv
    refine ⟨c,?_,fv⟩
    by_contra cS
    push Not at cS
    have hcs : crs (F.p c) (F.q c) = 0 /\ dt (F.p c) (F.q c) < 0:=by
      rcases F.hok c with h | h
      · linarith
      · exact h
    obtain ⟨c1,hc1,hq1⟩:=fv.smul
    have al : Par (F.p c) (-(F.q c).1,-(F.q c).2):=by
      refine ⟨?_,?_⟩
      · unfold crs at hcs ⊢; try simp only; linarith [hcs.1]
      · unfold dt at hcs ⊢; try simp only; linarith [hcs.2]
    obtain ⟨l,hl,hp1⟩:=al.smul
    have hzC : aB (F.p c) (F.q c) zA:=by
      constructor
      · rw [hp1,hq1]; unfold crs at aM ⊢; try simp only at aM ⊢; nlinarith [mul_pos (mul_pos hl hc1) (neg_pos.mpr aM)]
      · rw [hq1]; unfold crs at aM ⊢; try simp only at aM ⊢; nlinarith [mul_pos hc1 (neg_pos.mpr aM)]
    have hac : a ≠ c:=by rintro rfl; linarith
    exact bb D V F.p F.q F.hloc a c hac zA ⟨df,hzC⟩
  · exfalso
    rw [mb] at fv
    simp only [Sum.elim_inr] at fv
    obtain ⟨c2,hc2,hpb2⟩:=hpb.smul
    have qV : F.p b ∈ F.Tgt:=F.tile_cone_sub b ⟨by unfold crs; nlinarith [mul_comm (F.p b).1 (F.p b).2],
      (F.hok b).elim (fun h=>h.le) (fun h=>h.1.ge)⟩
    have hdT : d ∈ F.Tgt:=F.Tgt_inv hc2 (by rw [← hpb2]; exact qV)
    have ov : zA ∈ F.Tgt:=F.tile_cone_sub a ⟨df.1.le,df.2.le⟩
    obtain ⟨c3,hc3,hq3⟩:=fv.smul
    have hok:=F.hokE j
    have key : ∃ μ : ℝ,0 < μ /\ μ < 1 /\ aB (F.pe j) (F.qe j) ((1 - μ) * d.1 + μ * zA.1,(1 - μ) * d.2 + μ * zA.2):=by
      rcases hok with hs | ⟨hs0,hsd⟩
      · have hpd : 0 < crs (F.pe j) d:=by
          rw [hq3] at hs
          unfold crs at hs ⊢; try simp only at hs ⊢
          by_contra hX; push Not at hX
          nlinarith [mul_nonneg hc3.le (neg_nonneg.mpr hX)]
        obtain ⟨δ,hδ,H⟩:=aY (crs (F.pe j) d) (crs (F.pe j) zA - crs (F.pe j) d) hpd
        refine ⟨min (δ / 2) (1 / 2),by positivity,by
          have:=min_le_right (δ / 2) (1 / 2 : ℝ); linarith,⟨?_,?_⟩⟩
        · have:=H (min (δ / 2) (1 / 2)) (by positivity) (by
            have:=min_le_left (δ / 2) (1 / 2 : ℝ); linarith)
          unfold crs at this ⊢; try simp only at this ⊢
          nlinarith [this]
        · rw [hq3]
          unfold crs at aM ⊢; try simp only at aM ⊢
          have hμ : 0 < min (δ / 2) (1 / 2 : ℝ):=by positivity
          nlinarith [mul_pos (mul_pos hc3 hμ) (neg_pos.mpr aM)]
      · have al : Par (F.pe j) (-d.1,-d.2):=by
          rw [hq3] at hs0 hsd
          refine ⟨?_,?_⟩
          · unfold crs at hs0 ⊢; try simp only at hs0 ⊢; nlinarith [hs0,hc3]
          · unfold dt at hsd ⊢; try simp only at hsd ⊢; nlinarith [hsd,hc3]
        obtain ⟨l,hl,hp1⟩:=al.smul
        refine ⟨1 / 2,by norm_num,by norm_num,⟨?_,?_⟩⟩
        · rw [hp1]
          unfold crs at aM ⊢; try simp only at aM ⊢
          nlinarith [mul_pos hl (neg_pos.mpr aM)]
        · rw [hq3]
          unfold crs at aM ⊢; try simp only at aM ⊢
          nlinarith [mul_pos hc3 (neg_pos.mpr aM)]
    obtain ⟨μ,hμ0,hμ1,hμin⟩:=key
    have nk : ((1 - μ) * d.1 + μ * zA.1,(1 - μ) * d.2 + μ * zA.2) ∈ F.Tgt:=
      F.hTc d hdT zA ov (1 - μ) μ (by linarith) hμ0.le (by ring)
    exact F.hextT j _ hμin nk
end ExtFan
end Erdos634.Draft.LaczFormal.RG
end
section
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph
namespace Erdos634.Draft.LaczFormal.RG
variable {N : ℕ}
inductive WalkT (D : RegionDissection N) (d : V2) : aa->aa->List (Fin N × aa × aa)->Prop
  | nil (X : aa) : WalkT D d X X []
  | cons {i : Fin N} {X X' Y : aa} {L : List (Fin N × aa × aa)} :
      ah (D.tile i) d X X'->WalkT D d X' Y L->WalkT D d X Y ((i,X,X') :: L)
theorem bv {D : RegionDissection N} {d : V2} {X Y : aa} {L : List (Fin N × aa × aa)}
    (W : WalkT D d X Y L) : ∃ T : ℝ,0 ≤ T /\ ad (Y - X) = (T * d.1,T * d.2) /\ (L ≠ []->0 < T):=by
  induction W with
  | nil X => exact ⟨0,le_rfl,by unfold ad; ext <;> simp,fun h => absurd rfl h⟩
  | @cons i X X' Y L hS W ih => 
    obtain ⟨-,-,-,-,-,-,-,-,al,-⟩:=hS
    obtain ⟨c,hc,hcw⟩:=al.smul
    obtain ⟨T,hT,hTe,-⟩:=ih
    refine ⟨c + T,by positivity,?_,fun _=>by positivity⟩
    have : ad (Y - X) = ((ad (Y - X')).1 + (ad (X' - X)).1,(ad (Y - X')).2 + (ad (X' - X)).2):=by
      unfold ad; ext <;> simp
    rw [this,hTe,hcw]
    ext <;> simp <;> ring
theorem dw {D : RegionDissection N} {d : V2} {X Y : aa} {L : List (Fin N × aa × aa)}
    (W : WalkT D d X Y L) : (L.map fun e=>dist e.2.1 e.2.2).sum = dist X Y:=by
  induction W with
  | nil X => simp
  | @cons i X X' Y L hS W ih => 
    obtain ⟨-,-,-,-,-,-,-,-,al,-⟩:=id hS
    obtain ⟨c,hc,hcw⟩:=al.smul
    obtain ⟨T,hT,hTe,-⟩:=bv W
    have hXY : ad (Y - X) = ((c + T) * d.1,(c + T) * d.2):=by
      have : ad (Y - X) = ((ad (Y - X')).1 + (ad (X' - X)).1,(ad (Y - X')).2 + (ad (X' - X)).2):=by
        unfold ad; ext <;> simp
      rw [this,hTe,hcw]; ext <;> simp <;> ring
    have d1:=bZ hc.le hcw
    have d2:=bZ hT hTe
    have d3:=bZ (by positivity : 0 ≤ c + T) hXY
    simp only [List.map_cons,List.sum_cons]
    rw [ih,dist_comm X X',d1,dist_comm X' Y,d2,dist_comm X Y,d3]
    ring
theorem bw {D : RegionDissection N} {d : V2} {X Y : aa} {L : List (Fin N × aa × aa)}
    (W : WalkT D d X Y L) : ∀ e ∈ L,ah (D.tile e.1) d e.2.1 e.2.2:=by
  induction W with
  | nil X => intro e he; exact absurd he (by simp)
  | @cons i X X' Y L hS W ih => 
    intro e he
    rcases List.mem_cons.mp he with rfl | h
    · exact hS
    · exact ih e h
end Erdos634.Draft.LaczFormal.RG
end
section
open Erdos634.Geometry
namespace Erdos634.Draft.LaczFormal.Graph
variable {N : ℕ}
def av (d : V2) : V2:=(-d.1,-d.2)
theorem fa {T : Tri} {d : V2} {U : aa} (kk : Fin 3) (fl : Bool) (hk : T.pts kk = U) {p q : V2}
    (hp : p = ad (T.pts (bJ kk fl) - U)) (hq : q = ad (T.pts (bI kk fl) - U))
    (ch : 0 < crs p q) (al : Par q d) : ah T (av d) (T.pts (bI kk fl)) U:=by
  obtain ⟨c,hc,hcq⟩:=al.smul
  refine ⟨bI kk fl,kk,bJ kk fl,rfl,hk,(jf kk fl).symm,(lv kk fl),(jg kk fl),?_,?_⟩
  · have : ad (U - T.pts (bI kk fl)) = (-q.1,-q.2):=by
      rw [hq]; unfold ad; ext <;> simp
    rw [this]
    exact dp al
  · have e1 : ad (T.pts (bJ kk fl) - T.pts (bI kk fl)) = (p.1 - q.1,p.2 - q.2):=by
      rw [hp,hq]; unfold ad; ext <;> simp [← hk]
    rw [e1]
    have h1 : crs p q = c * crs p d:=by rw [hcq]; unfold crs; ring
    rw [h1] at ch
    have hpd : 0 < crs p d:=(mul_pos_iff_of_pos_left hc).mp ch
    unfold crs at hpd
    unfold crs av
    try simp only at hpd ⊢
    rw [hcq]
    nlinarith [hpd]
theorem aV {T : Tri} {d : V2} {A B : aa} (hS : ah T d A B) {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    A + σ • (B - A) ∈ T.carrier /\ (∀ k,T.pts k ≠ A + σ • (B - A)) /\ crs d (ad (A + σ • (B - A) - A)) = 0:=by
  obtain ⟨kk,f,g,hk,hf,hfk,hgk,hgf,al,hleft⟩:=hS
  obtain ⟨c,hc,hcw⟩:=al.smul
  have hAB : B ≠ A:=by
    intro h; apply hfk; apply T.indep.injective; rw [hf,hk]; exact h
  have hAm : A ∈ T.carrier:=hk ▸ subset_convexHull ℝ _ ⟨kk,rfl⟩
  have hBm : B ∈ T.carrier:=hf ▸ subset_convexHull ℝ _ ⟨f,rfl⟩
  have hY : ad (A + σ • (B - A) - A) = (σ * (c * d.1),σ * (c * d.2)):=by
    have : ad (A + σ • (B - A) - A) = (σ * (ad (B - A)).1,σ * (ad (B - A)).2):=by
      unfold ad; ext <;> simp
    rw [this,hcw]
  refine ⟨T.convex.add_smul_sub_mem hAm hBm ⟨h0.le,h1.le⟩,?_,?_⟩
  · intro k hkY
    rcases jE kk f g hfk hgk hgf k with rfl | rfl | rfl
    · rw [hk] at hkY
      have : σ • (B - A) = 0:=by simpa using hkY.symm
      rcases smul_eq_zero.mp this with h | h
      · linarith
      · exact hAB (sub_eq_zero.mp h)
    · rw [hf] at hkY
      have h2 : (σ - 1) • (B - A) = 0:=by
        have : A + σ • (B - A) - B = 0:=by rw [← hkY]; simp
        rw [sub_smul,one_smul]
        calc σ • (B - A) - (B - A) = A + σ • (B - A) - B:=by abel
          _ = 0:=this
      rcases smul_eq_zero.mp h2 with h | h
      · linarith
      · exact hAB (sub_eq_zero.mp h)
    · have cP:=hY
      have hg : crs d (ad (T.pts k - A)) > 0:=hleft
      rw [hkY,hY] at hg
      unfold crs at hg; try simp only at hg; nlinarith
  · rw [hY]; unfold crs; ring
theorem ap {P X : aa} {t : ℝ} {d : V2} (h : ad (P - X) = (t * d.1,t * d.2)) :
    P 0 = X 0 + t * d.1 /\ P 1 = X 1 + t * d.2:=by
  have h1:=congrArg Prod.fst h
  have h2:=congrArg Prod.snd h
  simp only [ad] at h1 h2
  simp only [PiLp.sub_apply] at h1 h2
  constructor <;> linarith
theorem fj {P Q : aa} (h0 : P 0 = Q 0) (h1 : P 1 = Q 1) : P = Q:=by
  ext i; fin_cases i
  · exact h0
  · exact h1
theorem bB (d : V2) : ((-(av d).1,-(av d).2) : V2) = d:=by
  unfold av; ext <;> simp
end Erdos634.Draft.LaczFormal.Graph
end
section
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph
namespace Erdos634.Draft.LaczFormal.RG
variable {N : ℕ}
inductive WalkR (D : RegionDissection N) (d : V2) : aa->aa->List (Fin N × aa × aa)->Prop
  | nil (X : aa) : WalkR D d X X []
  | cons {i : Fin N} {X X' Y : aa} {L : List (Fin N × aa × aa)} :
      ah (D.tile i) (av d) X' X->WalkR D d X' Y L->WalkR D d X Y ((i,X,X') :: L)
theorem bx {D : RegionDissection N} {d : V2} {X Y : aa} {L : List (Fin N × aa × aa)}
    (W : WalkR D d X Y L) : ∃ T : ℝ,0 ≤ T /\ ad (Y - X) = (T * d.1,T * d.2) /\ (L ≠ []->0 < T):=by
  induction W with
  | nil X => exact ⟨0,le_rfl,by unfold ad; ext <;> simp,fun h => absurd rfl h⟩
  | @cons i X X' Y L hS W ih => 
    obtain ⟨-,-,-,-,-,-,-,-,al,-⟩:=hS
    obtain ⟨c,hc,hcw⟩:=al.smul
    obtain ⟨T,hT,hTe,-⟩:=ih
    refine ⟨c + T,by positivity,?_,fun _=>by positivity⟩
    have h1 : ad (X' - X) = (c * d.1,c * d.2):=by
      have : ad (X' - X) = (-(ad (X - X')).1,-(ad (X - X')).2):=by
        unfold ad; ext <;> simp
      rw [this,hcw]; unfold av; ext <;> simp
    have : ad (Y - X) = ((ad (Y - X')).1 + (ad (X' - X)).1,(ad (Y - X')).2 + (ad (X' - X)).2):=by
      unfold ad; ext <;> simp
    rw [this,hTe,h1]
    ext <;> simp <;> ring
theorem dO {D : RegionDissection N} {d : V2} {X Y : aa} {L : List (Fin N × aa × aa)}
    (W : WalkT D d X Y L) {T : ℝ} (hT : ad (Y - X) = (T * d.1,T * d.2)) (hd : d ≠ 0) :
    ∀ s : ℝ,0 ≤ s->s < T->∃ e ∈ L,∃ t0 t1 : ℝ,ad (e.2.1 - X) = (t0 * d.1,t0 * d.2) /\
      ad (e.2.2 - X) = (t1 * d.1,t1 * d.2) /\ t0 ≤ s /\ s < t1:=by
  induction W generalizing T with
  | nil X => 
    intro s hs hsT
    exfalso
    have h1 : T * d.1 = 0:=by have:=congrArg Prod.fst hT; simpa [ad] using this.symm
    have h2 : T * d.2 = 0:=by have:=congrArg Prod.snd hT; simpa [ad] using this.symm
    have hT0 : T = 0:=by
      by_contra hne
      exact hd (Prod.ext ((mul_eq_zero.mp h1).resolve_left hne) ((mul_eq_zero.mp h2).resolve_left hne))
    linarith
  | @cons i X X' Y L hS W ih => 
    intro s hs hsT
    obtain ⟨-,-,-,-,-,-,-,-,al,-⟩:=id hS
    obtain ⟨c,hc,hcw⟩:=al.smul
    by_cases hsc : s < c
    · exact ⟨(i,X,X'),List.mem_cons_self ..,0,c,by unfold ad; ext <;> simp,hcw,hs,hsc⟩
    · push_neg at hsc
      have hT' : ad (Y - X') = ((T - c) * d.1,(T - c) * d.2):=by
        have : ad (Y - X') = ((ad (Y - X)).1 - (ad (X' - X)).1,(ad (Y - X)).2 - (ad (X' - X)).2):=by
          unfold ad; ext <;> simp
        rw [this,hT,hcw]; ext <;> simp <;> ring
      obtain ⟨e,he,t0,t1,h0,h1,h2,h3⟩:=ih hT' (s - c) (by linarith) (by linarith)
      refine ⟨e,List.mem_cons_of_mem _ he,t0 + c,t1 + c,?_,?_,by linarith,by linarith⟩
      · have : ad (e.2.1 - X) = ((ad (e.2.1 - X')).1 + (ad (X' - X)).1,(ad (e.2.1 - X')).2 + (ad (X' - X)).2):=by
          unfold ad; ext <;> simp
        rw [this,h0,hcw]; ext <;> simp <;> ring
      · have : ad (e.2.2 - X) = ((ad (e.2.2 - X')).1 + (ad (X' - X)).1,(ad (e.2.2 - X')).2 + (ad (X' - X)).2):=by
          unfold ad; ext <;> simp
        rw [this,h1,hcw]; ext <;> simp <;> ring
theorem dP {D : RegionDissection N} {d : V2} {X Y : aa} {L : List (Fin N × aa × aa)}
    (W : WalkR D d X Y L) {T : ℝ} (hT : ad (Y - X) = (T * d.1,T * d.2)) (hd : d ≠ 0) :
    ∀ s : ℝ,0 ≤ s->s < T->∃ e ∈ L,∃ t0 t1 : ℝ,ad (e.2.1 - X) = (t0 * d.1,t0 * d.2) /\
      ad (e.2.2 - X) = (t1 * d.1,t1 * d.2) /\ t0 ≤ s /\ s < t1:=by
  induction W generalizing T with
  | nil X => 
    intro s hs hsT
    exfalso
    have h1 : T * d.1 = 0:=by have:=congrArg Prod.fst hT; simpa [ad] using this.symm
    have h2 : T * d.2 = 0:=by have:=congrArg Prod.snd hT; simpa [ad] using this.symm
    have hT0 : T = 0:=by
      by_contra hne
      exact hd (Prod.ext ((mul_eq_zero.mp h1).resolve_left hne) ((mul_eq_zero.mp h2).resolve_left hne))
    linarith
  | @cons i X X' Y L hS W ih => 
    intro s hs hsT
    obtain ⟨-,-,-,-,-,-,-,-,al,-⟩:=id hS
    obtain ⟨c,hc,hcw⟩:=al.smul
    have h1 : ad (X' - X) = (c * d.1,c * d.2):=by
      have : ad (X' - X) = (-(ad (X - X')).1,-(ad (X - X')).2):=by
        unfold ad; ext <;> simp
      rw [this,hcw]; unfold av; ext <;> simp
    by_cases hsc : s < c
    · exact ⟨(i,X,X'),List.mem_cons_self ..,0,c,by unfold ad; ext <;> simp,h1,hs,hsc⟩
    · push_neg at hsc
      have hT' : ad (Y - X') = ((T - c) * d.1,(T - c) * d.2):=by
        have : ad (Y - X') = ((ad (Y - X)).1 - (ad (X' - X)).1,(ad (Y - X)).2 - (ad (X' - X)).2):=by
          unfold ad; ext <;> simp
        rw [this,hT,h1]; ext <;> simp <;> ring
      obtain ⟨e,he,t0,t1,h0,h1',h2,h3⟩:=ih hT' (s - c) (by linarith) (by linarith)
      refine ⟨e,List.mem_cons_of_mem _ he,t0 + c,t1 + c,?_,?_,by linarith,by linarith⟩
      · have : ad (e.2.1 - X) = ((ad (e.2.1 - X')).1 + (ad (X' - X)).1,(ad (e.2.1 - X')).2 + (ad (X' - X)).2):=by
          unfold ad; ext <;> simp
        rw [this,h0,h1]; ext <;> simp <;> ring
      · have : ad (e.2.2 - X) = ((ad (e.2.2 - X')).1 + (ad (X' - X)).1,(ad (e.2.2 - X')).2 + (ad (X' - X)).2):=by
          unfold ad; ext <;> simp
        rw [this,h1',h1]; ext <;> simp <;> ring
theorem ji {D : RegionDissection N} {d : V2} {X Y : aa} {L : List (Fin N × aa × aa)}
    (W : WalkT D d X Y L) (hL : L ≠ []) : ∃ i U,(i,U,Y) ∈ L /\ ah (D.tile i) d U Y:=by
  induction W with
  | nil X => exact absurd rfl hL
  | @cons i X X' Y L hS W ih => 
    by_cases hL' : L = []
    · subst hL'
      cases W
      exact ⟨i,X,List.mem_cons_self ..,hS⟩
    · obtain ⟨j,U,ay,hSj⟩:=ih hL'
      exact ⟨j,U,List.mem_cons_of_mem _ ay,hSj⟩
theorem jj {D : RegionDissection N} {d : V2} {X Y : aa} {L : List (Fin N × aa × aa)}
    (W : WalkR D d X Y L) (hL : L ≠ []) : ∃ i U,(i,U,Y) ∈ L /\ ah (D.tile i) (av d) Y U:=by
  induction W with
  | nil X => exact absurd rfl hL
  | @cons i X X' Y L hS W ih => 
    by_cases hL' : L = []
    · subst hL'
      cases W
      exact ⟨i,X,List.mem_cons_self ..,hS⟩
    · obtain ⟨j,U,ay,hSj⟩:=ih hL'
      exact ⟨j,U,List.mem_cons_of_mem _ ay,hSj⟩
theorem ba {D : RegionDissection N} {d : V2} {X Y : aa} {L : List (Fin N × aa × aa)}
    (W : WalkR D d X Y L) : ∀ e ∈ L,ah (D.tile e.1) (av d) e.2.2 e.2.1:=by
  induction W with
  | nil X => intro e he; exact absurd he (by simp)
  | @cons i X X' Y L hS W ih => 
    intro e he
    rcases List.mem_cons.mp he with rfl | h
    · exact hS
    · exact ih e h
theorem bX {D : RegionDissection N} {V : aa} (b : AtV D V) {p q : V2} (hok : aJ p q)
    (hloc : bk (D.tile b.1) V p q) (hspec : be (D.tile b.1) V p q)
    (hnv : ∀ k,(D.tile b.1).pts k ≠ V) {d' : V2} {A B : aa} (hS : ah (D.tile b.1) d' A B)
    (cP : crs d' (ad (V - A)) = 0) : Par p d' /\ q = (-p.1,-p.2):=by
  rcases hspec with ⟨k,hk,-⟩ | ⟨-,m',-,-,hq,-⟩
  · exact absurd hk (hnv k)
  · subst hq
    exact ⟨mP hS cP hok.ne_p hloc,rfl⟩
theorem jY (D : RegionDissection N) [HasFansC D] {d : V2} (hd : d ≠ 0) {X Y1 Y2 : aa}
    {L1 L2 : List (Fin N × aa × aa)} (hL1 : L1 ≠ []) (hL2 : L2 ≠ [])
    (W1 : WalkT D d X Y1 L1) (W2 : WalkR D d X Y2 L2)
    (hno1 : ∀ i U',¬ ah (D.tile i) d Y1 U') (hno2 : ∀ i U',¬ ah (D.tile i) (av d) U' Y2) : Y1 = Y2:=by
  classical
  obtain ⟨T1,hT1,hT1e,hT1p⟩:=bv W1
  obtain ⟨T2,hT2,hT2e,hT2p⟩:=bx W2
  have p1:=hT1p hL1
  have p2:=hT2p hL2
  have c1:=ap hT1e
  have c2:=ap hT2e
  have qq : T1 = T2:=by
    rcases lt_trichotomy T1 T2 with hlt | heq | hgt
    ·
      exfalso
      obtain ⟨e,he,t0,t1,h0,h1,h2,h3⟩:=dP W2 hT2e hd T1 hT1 hlt
      have hSe:=ba W2 e he
      obtain ⟨i1,U1,om,hS1⟩:=ji W1 hL1
      obtain ⟨kkL,fL,gL,hkL,hfL,-⟩:=id hS1
      have an : ∃ j k,(D.tile j).pts k = Y1:=⟨i1,fL,hfL⟩
      obtain ⟨κ,_,⟨F⟩⟩:=HasFansC.fans (D:=D) Y1 an
      have fx : Y1 ∈ (D.tile i1).carrier:=hfL ▸ subset_convexHull ℝ _ ⟨fL,rfl⟩
      set a : AtV D Y1:=⟨i1,fx⟩ with ha
      obtain ⟨kk',fl',hk',hpa,hqa⟩:=af (F.hspec a) ⟨fL,hfL⟩
      have hqa' : Par (F.q a) (-d.1,-d.2):=bP hS1 kk' fl' hk' hpa hqa (F.hok a)
      have li : 0 < crs (F.p a) (F.q a):=ar (F.hok a) (F.hspec a) ⟨kk',hk'⟩
      have nn : t0 < t1:=lt_of_le_of_lt h2 h3
      set σ : ℝ:=(T1 - t0) / (t1 - t0) with hσ
      have hσ0 : 0 ≤ σ:=div_nonneg (by linarith) (by linarith)
      have hσ1 : σ < 1:=by rw [hσ,div_lt_one (by linarith)]; linarith
      have hσm : σ * (t1 - t0) = T1 - t0:=by
        have hne : t1 - t0 ≠ 0:=by linarith
        rw [hσ]; exact div_mul_cancel₀ _ hne
      have hY1 : Y1 = e.2.1 + σ • (e.2.2 - e.2.1):=by
        have d0:=ap h0
        have d1:=ap h1
        apply fj
        · simp only [PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
          rw [c1.1,d0.1,d1.1]; linear_combination (-d.1) * hσm
        · simp only [PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
          rw [c1.2,d0.2,d1.2]; linear_combination (-d.2) * hσm
      have hqb : ∃ b : AtV D Y1,Par (F.q b) d:=by
        obtain ⟨kkS,fS,gS,hkS,hfS,hfkS,hgkS,hgfS,hparS,hleftS⟩:=id hSe
        rcases hσ0.eq_or_lt with h00 | ag
        ·
          have rA : Y1 = e.2.1:=by rw [hY1,← h00]; simp
          subst rA
          have gG : e.2.1 ∈ (D.tile e.1).carrier:=by rw [← hfS]; exact subset_convexHull ℝ _ ⟨fS,rfl⟩
          set b : AtV D e.2.1:=⟨e.1,gG⟩
          obtain ⟨kk2,fl2,hk2,hpb,hqb'⟩:=af (F.hspec b) ⟨fS,hfS⟩
          have:=bP hSe kk2 fl2 hk2 hpb hqb' (F.hok b)
          exact ⟨b,by rw [bB] at this; exact this⟩
        ·
          have hσ1' : 0 < 1 - σ:=by linarith
          have hσ2' : 1 - σ < 1:=by linarith
          obtain ⟨gG,hnv,cP⟩:=aV hSe hσ1' hσ2'
          have hYe : e.2.2 + (1 - σ) • (e.2.1 - e.2.2) = Y1:=by
            rw [hY1]; ext i; simp; ring
          rw [hYe] at gG hnv cP
          set b : AtV D Y1:=⟨e.1,gG⟩
          obtain ⟨al,hq⟩:=bX b (F.hok b) (F.hloc b) (F.hspec b) hnv hSe cP
          refine ⟨b,?_⟩
          rw [hq]
          have:=dp al
          rw [bB] at this
          exact this
      obtain ⟨b,hb⟩:=hqb
      obtain ⟨c,ch,hcp⟩:=F.ray_left a b li hqa' hb
      have kF : ∃ k,(D.tile c.1).pts k = Y1:=by
        rcases F.hspec c with ⟨k,hk,-⟩ | ⟨-,m',-,-,hq,-⟩
        · exact ⟨k,hk⟩
        · exfalso
          rw [hq] at ch
          unfold crs at ch; simp only at ch; nlinarith
      obtain ⟨kk3,fl3,hk3,hp3,hq3⟩:=af (F.hspec c) kF
      exact hno1 c.1 _ (ei kk3 fl3 hk3 hp3 hq3 ch hcp)
    · exact heq
    ·
      exfalso
      obtain ⟨e,he,t0,t1,h0,h1,h2,h3⟩:=dO W1 hT1e hd T2 hT2 hgt
      have hSe:=bw W1 e he
      obtain ⟨i2,U2,ol,hS2⟩:=jj W2 hL2
      obtain ⟨kkR,fR,gR,hkR,hfR,-⟩:=id hS2
      have an : ∃ j k,(D.tile j).pts k = Y2:=⟨i2,kkR,hkR⟩
      obtain ⟨κ,_,⟨F⟩⟩:=HasFansC.fans (D:=D) Y2 an
      have fx : Y2 ∈ (D.tile i2).carrier:=hkR ▸ subset_convexHull ℝ _ ⟨kkR,rfl⟩
      set a : AtV D Y2:=⟨i2,fx⟩ with ha
      obtain ⟨kk',fl',hk',hpa,hqa⟩:=af (F.hspec a) ⟨kkR,hkR⟩
      have hpa' : Par (F.p a) (av d):=bq hS2 kk' fl' hk' hpa hqa (F.hok a)
      have li : 0 < crs (F.p a) (F.q a):=ar (F.hok a) (F.hspec a) ⟨kk',hk'⟩
      have nn : t0 < t1:=lt_of_le_of_lt h2 h3
      set σ : ℝ:=(T2 - t0) / (t1 - t0) with hσ
      have hσ0 : 0 ≤ σ:=div_nonneg (by linarith) (by linarith)
      have hσ1 : σ < 1:=by rw [hσ,div_lt_one (by linarith)]; linarith
      have hσm : σ * (t1 - t0) = T2 - t0:=by
        have hne : t1 - t0 ≠ 0:=by linarith
        rw [hσ]; exact div_mul_cancel₀ _ hne
      have hY2 : Y2 = e.2.1 + σ • (e.2.2 - e.2.1):=by
        have d0:=ap h0
        have d1:=ap h1
        apply fj
        · simp only [PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
          rw [c2.1,d0.1,d1.1]; linear_combination (-d.1) * hσm
        · simp only [PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
          rw [c2.2,d0.2,d1.2]; linear_combination (-d.2) * hσm
      have hpb : ∃ b : AtV D Y2,Par (F.p b) d:=by
        obtain ⟨kkS,fS,gS,hkS,hfS,hfkS,hgkS,hgfS,hparS,hleftS⟩:=id hSe
        rcases hσ0.eq_or_lt with h00 | ag
        · have rz : Y2 = e.2.1:=by rw [hY2,← h00]; simp
          subst rz
          have gG : e.2.1 ∈ (D.tile e.1).carrier:=by rw [← hkS]; exact subset_convexHull ℝ _ ⟨kkS,rfl⟩
          set b : AtV D e.2.1:=⟨e.1,gG⟩
          obtain ⟨kk2,fl2,hk2,hpb,hqb'⟩:=af (F.hspec b) ⟨kkS,hkS⟩
          exact ⟨b,bq hSe kk2 fl2 hk2 hpb hqb' (F.hok b)⟩
        · obtain ⟨gG,hnv,cP⟩:=aV hSe ag hσ1
          rw [← hY2] at gG hnv cP
          set b : AtV D Y2:=⟨e.1,gG⟩
          obtain ⟨al,-⟩:=bX b (F.hok b) (F.hloc b) (F.hspec b) hnv hSe cP
          exact ⟨b,al⟩
      obtain ⟨b,hb⟩:=hpb
      obtain ⟨c,ch,hcq⟩:=F.ray_right a b li hpa' hb
      have kF : ∃ k,(D.tile c.1).pts k = Y2:=by
        rcases F.hspec c with ⟨k,hk,-⟩ | ⟨-,m',-,-,hq,-⟩
        · exact ⟨k,hk⟩
        · exfalso
          rw [hq] at ch
          unfold crs at ch; simp only at ch; nlinarith
      obtain ⟨kk3,fl3,hk3,hp3,hq3⟩:=af (F.hspec c) kF
      exact hno2 c.1 _ (fa kk3 fl3 hk3 hp3 hq3 ch hcq)
  have hY : Y1 = Y2:=by
    apply fj
    · rw [c1.1,c2.1,qq]
    · rw [c1.2,c2.2,qq]
  exact hY
end Erdos634.Draft.LaczFormal.RG
end
section
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph
namespace Erdos634.Draft.LaczFormal.RG
variable {N : ℕ}
noncomputable def slen (D : CongruentRegionDissection N) (t : Fin 3) : ℝ:=dist (D.model.pts (t + 1)) (D.model.pts (t + 2))
theorem iq (D : CongruentRegionDissection N) (idx : Fin N->Equiv.Perm (Fin 3))
    (aF : ∀ i k k',dist ((D.tile i).pts k) ((D.tile i).pts k') = dist (D.model.pts (idx i k)) (D.model.pts (idx i k')))
    (i : Fin N) (k : Fin 3) :
    dist ((D.tile i).pts k) ((D.tile i).pts (k + 1)) = slen D (idx i (k + 2)):=by
  rw [aF]
  unfold slen
  rcases mM (idx i) k with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · rw [h1,h2,dist_comm]
  · rw [h1,h2,dist_comm]
theorem kS (D : CongruentRegionDissection N) (idx : Fin N->Equiv.Perm (Fin 3))
    (aF : ∀ i k k',dist ((D.tile i).pts k) ((D.tile i).pts k') = dist (D.model.pts (idx i k)) (D.model.pts (idx i k')))
    (i : Fin N) (k : Fin 3) :
    dist ((D.tile i).pts k) ((D.tile i).pts (k + 2)) = slen D (idx i (k + 1)):=by
  have:=iq D idx aF i (k + 2)
  rw [mw,mv] at this
  rw [dist_comm]; exact this
theorem exists_idx_both (D : CongruentRegionDissection N) :
    ∃ idx : Fin N->Equiv.Perm (Fin 3),
      (∀ i k k',dist ((D.tile i).pts k) ((D.tile i).pts k') = dist (D.model.pts (idx i k)) (D.model.pts (idx i k'))) /\
      (∀ i v,TilePlacement.angleAt D.model (idx i v) = TilePlacement.angleAt (D.tile i) v):=by
  choose f σ hf using fun i=>D.tiles_congruent i
  refine ⟨σ,fun i k k'=>by rw [← hf i k,← hf i k',(f i).dist_eq],fun i v=>?_⟩
  unfold TilePlacement.angleAt cornerAngle
  have qW : EuclideanGeometry.angle ((D.tile i).pts (v + 1)) ((D.tile i).pts v) ((D.tile i).pts (v + 2))
      = EuclideanGeometry.angle (D.model.pts (σ i (v + 1))) (D.model.pts (σ i v)) (D.model.pts (σ i (v + 2))):=by
    rw [← hf i (v + 1),← hf i v,← hf i (v + 2)]
    have:=(f i).toRealAffineIsometryEquiv.toAffineIsometry.angle_map ((D.tile i).pts (v + 1)) ((D.tile i).pts v) ((D.tile i).pts (v + 2))
    simpa using this.symm
  rw [qW]
  rcases jv (σ i) v with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · rw [h1,h2]
  · rw [h1,h2,EuclideanGeometry.angle_comm]
end Erdos634.Draft.LaczFormal.RG
end
section
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph
namespace Erdos634.Draft.LaczFormal.RG
variable {N : ℕ}
theorem bd (D : CongruentRegionDissection N) (t : Fin 3) : 0 < slen D t:=by
  unfold slen
  apply dist_pos.mpr
  intro h
  exact bU t (D.model.indep.injective h)
end Erdos634.Draft.LaczFormal.RG
end
section
open Erdos634.Geometry
namespace Erdos634.Draft.LaczFormal.Graph
variable {N : ℕ}
def NotComb (a b c : ℝ) : Prop:=∀ r p q : ℕ,0 < r->(r : ℝ) * a ≠ p * b + q * c
theorem lU (a b c : ℝ) (ds : List ℝ) (h : ∀ x ∈ ds,x = a \/ x = b \/ x = c) :
    ∃ na nb nc : ℕ,ds.sum = na * a + nb * b + nc * c /\ ((∃ x ∈ ds,x ≠ a)->1 ≤ nb + nc):=by
  induction ds with
  | nil => exact ⟨0,0,0,by simp,by simp⟩
  | cons x ds ih => 
    obtain ⟨na,nb,nc,hs,hn⟩:=ih (fun y hy=>h y (List.mem_cons_of_mem _ hy))
    rcases h x (List.mem_cons_self ..) with hx | hx | hx
    · refine ⟨na + 1,nb,nc,?_,?_⟩
      · simp only [List.sum_cons]; rw [hs,hx]; push_cast; ring
      · rintro ⟨y,hy,hya⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact absurd hx hya
        · exact hn ⟨y,hy',hya⟩
    · refine ⟨na,nb + 1,nc,?_,?_⟩
      · simp only [List.sum_cons]; rw [hs,hx]; push_cast; ring
      · intro _; omega
    · refine ⟨na,nb,nc + 1,?_,?_⟩
      · simp only [List.sum_cons]; rw [hs,hx]; push_cast; ring
      · intro _; omega
def ij (a : ℝ) (L : List (Fin N × aa × aa)) (H : aa) : Prop:=
  ∃ L' e L'',L = L' ++ e :: L'' /\ L' ≠ [] /\ (∀ x ∈ L',dist x.2.1 x.2.2 = a) /\ dist e.2.1 e.2.2 ≠ a /\ H = e.2.1
theorem fs {α : Type*} (P : α->Prop) (L : List α) (hL : ∀ e ∈ L.head?,P e) (hne : L ≠ [])
    (hex : ∃ e ∈ L,¬ P e) : ∃ L' e L'',L = L' ++ e :: L'' /\ L' ≠ [] /\ (∀ x ∈ L',P x) /\ ¬ P e:=by
  induction L with
  | nil => exact absurd rfl hne
  | cons x L ih => 
    have hx : P x:=hL x (by simp)
    by_cases hL' : ∃ e ∈ L,¬ P e
    · by_cases hLne : L = []
      · subst hLne; simp at hL'
      ·
        by_cases hh : ∀ e ∈ L.head?,P e
        · obtain ⟨L',e,L'',hL,hL'ne,aW,cS⟩:=ih hh hLne hL'
          refine ⟨x :: L',e,L'',?_,by simp,?_,cS⟩
          · rw [hL]; rfl
          · intro y hy
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact hx
            · exact aW y hy'
        · push_neg at hh
          obtain ⟨e,he,cS⟩:=hh
          cases L with
          | nil => simp at hLne
          | cons y L2 => 
            simp only [List.head?_cons,Option.mem_def,Option.some.injEq] at he
            subst he
            exact ⟨[x],_,L2,rfl,by simp,by simpa using hx,cS⟩
    · push_neg at hL'
      obtain ⟨e,he,cS⟩:=hex
      rcases List.mem_cons.mp he with he1 | he'
      · rw [he1] at cS; exact absurd hx cS
      · exact absurd (hL' e he') cS
theorem fm {A B : aa} {d : V2} (h : Par (ad (B - A)) (av d)) : Par (ad (A - B)) d:=by
  have:=dp h
  rw [bB] at this
  have e : ad (A - B) = (-(ad (B - A)).1,-(ad (B - A)).2):=by unfold ad; ext <;> simp
  rw [e]; exact this
end Erdos634.Draft.LaczFormal.Graph
end
section
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph
namespace Erdos634.Draft.LaczFormal.RG
variable {N : ℕ}
theorem eu (D : CongruentRegionDissection N) (idx : Fin N->Equiv.Perm (Fin 3))
    (aF : ∀ i k k',dist ((D.tile i).pts k) ((D.tile i).pts k') = dist (D.model.pts (idx i k)) (D.model.pts (idx i k')))
    {i : Fin N} {d : V2} {U U' : aa} (hS : ah (D.tile i) d U U') :
    dist U U' = slen D 0 \/ dist U U' = slen D 1 \/ dist U U' = slen D 2:=by
  obtain ⟨kk,f,g,hk,hf,hfk,hgk,hgf,-⟩:=hS
  rw [← hk,← hf]
  rcases gO kk f hfk with h | h
  · subst h
    rw [iq D idx aF]
    generalize idx i (kk + 2) = t
    fin_cases t <;> simp
  · subst h
    rw [kS D idx aF]
    generalize idx i (kk + 1) = t
    fin_cases t <;> simp
noncomputable def vtxSet (D : RegionDissection N) : Fs aa:=
  (Finset.univ : Fs (Fin N × Fin 3)).image (fun p=>(D.tile p.1).pts p.2)
theorem cq {D : RegionDissection N} {U : aa} : U ∈ vtxSet D ↔ ∃ j k,(D.tile j).pts k = U:=by
  unfold vtxSet
  constructor
  · intro h
    obtain ⟨⟨j,k⟩,-,hjk⟩:=Finset.mem_image.mp h
    exact ⟨j,k,hjk⟩
  · rintro ⟨j,k,h⟩
    exact Finset.mem_image.mpr ⟨(j,k),Finset.mem_univ _,h⟩
theorem iP (D : RegionDissection N) {d : V2} (hd : d ≠ 0) {X : aa} (hX : ∃ j k,(D.tile j).pts k = X) :
    ∃ Y L,WalkT D d X Y L /\ ∀ i U',¬ ah (D.tile i) d Y U':=by
  classical
  have hnd : 0 < nsq d:=bH hd
  set F : aa->Fs aa:=fun U=>(vtxSet D).filter (fun v=>dt d (ad (v - X)) > dt d (ad (U - X))) with hF
  have key : ∀ n : ℕ,∀ U : aa,(F U).card = n->(∃ j k,(D.tile j).pts k = U)->
      ∃ Y L,WalkT D d U Y L /\ ∀ i U',¬ ah (D.tile i) d Y U':=by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih => 
      intro U cj an
      by_cases em : ∃ i U',ah (D.tile i) d U U'
      · obtain ⟨i,U',hS⟩:=em
        obtain ⟨kk,f,g,hk,hf,-,-,-,al,-⟩:=id hS
        obtain ⟨c,hc,hcw⟩:=al.smul
        have di : ad (U' - X) = ((ad (U' - U)).1 + (ad (U - X)).1,(ad (U' - U)).2 + (ad (U - X)).2):=by
          unfold ad; ext <;> simp
        have hdt : dt d (ad (U' - X)) > dt d (ad (U - X)):=by
          rw [di,hcw]
          unfold dt nsq at *; try simp only; nlinarith [mul_pos hc hnd]
        have an' : ∃ j k,(D.tile j).pts k = U':=⟨i,f,hf⟩
        have aE : F U' ⊂ F U:=by
          refine ⟨?_,?_⟩
          · intro v hv
            simp only [hF,Finset.mem_filter] at hv ⊢
            exact ⟨hv.1,lt_trans hdt hv.2⟩
          · intro aE
            have hU'mem : U' ∈ F U:=by
              simp only [hF,Finset.mem_filter]
              exact ⟨cq.mpr an',hdt⟩
            have:=aE hU'mem
            simp only [hF,Finset.mem_filter] at this
            exact lt_irrefl _ this.2
        have hlt : (F U').card < n:=cj ▸ Finset.card_lt_card aE
        obtain ⟨Y,L,hW,hY⟩:=ih (F U').card hlt U' rfl an'
        exact ⟨Y,(i,U,U') :: L,WalkT.cons hS hW,hY⟩
      · push_neg at em
        exact ⟨U,[],WalkT.nil U,em⟩
  exact key _ X rfl hX
theorem iQ (D : RegionDissection N) {d : V2} (hd : d ≠ 0) {X : aa} (hX : ∃ j k,(D.tile j).pts k = X) :
    ∃ Y L,WalkR D d X Y L /\ ∀ i U',¬ ah (D.tile i) (av d) U' Y:=by
  classical
  have hnd : 0 < nsq d:=bH hd
  set F : aa->Fs aa:=fun U=>(vtxSet D).filter (fun v=>dt d (ad (v - X)) > dt d (ad (U - X))) with hF
  have key : ∀ n : ℕ,∀ U : aa,(F U).card = n->(∃ j k,(D.tile j).pts k = U)->
      ∃ Y L,WalkR D d U Y L /\ ∀ i U',¬ ah (D.tile i) (av d) U' Y:=by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih => 
      intro U cj an
      by_cases em : ∃ i U',ah (D.tile i) (av d) U' U
      · obtain ⟨i,U',hS⟩:=em
        obtain ⟨kk,f,g,hk,hf,-,-,-,al,-⟩:=id hS
        obtain ⟨c,hc,hcw⟩:=al.smul
        have hUU' : ad (U' - U) = (c * d.1,c * d.2):=by
          have : ad (U' - U) = (-(ad (U - U')).1,-(ad (U - U')).2):=by
            unfold ad; ext <;> simp
          rw [this,hcw]; unfold av; ext <;> simp
        have di : ad (U' - X) = ((ad (U' - U)).1 + (ad (U - X)).1,(ad (U' - U)).2 + (ad (U - X)).2):=by
          unfold ad; ext <;> simp
        have hdt : dt d (ad (U' - X)) > dt d (ad (U - X)):=by
          rw [di,hUU']
          unfold dt nsq at *; try simp only; nlinarith [mul_pos hc hnd]
        have an' : ∃ j k,(D.tile j).pts k = U':=⟨i,kk,hk⟩
        have aE : F U' ⊂ F U:=by
          refine ⟨?_,?_⟩
          · intro v hv
            simp only [hF,Finset.mem_filter] at hv ⊢
            exact ⟨hv.1,lt_trans hdt hv.2⟩
          · intro aE
            have hU'mem : U' ∈ F U:=by
              simp only [hF,Finset.mem_filter]
              exact ⟨cq.mpr an',hdt⟩
            have:=aE hU'mem
            simp only [hF,Finset.mem_filter] at this
            exact lt_irrefl _ this.2
        have hlt : (F U').card < n:=cj ▸ Finset.card_lt_card aE
        obtain ⟨Y,L,hW,hY⟩:=ih (F U').card hlt U' rfl an'
        exact ⟨Y,(i,U,U') :: L,WalkR.cons hS hW,hY⟩
      · push_neg at em
        exact ⟨U,[],WalkR.nil U,em⟩
  exact key _ X rfl hX
theorem gd (D : RegionDissection N) [HasFansC D] {d : V2} (hd : d ≠ 0) {X : aa} (hX : ∃ j k,(D.tile j).pts k = X)
    (hl : ∃ i U',ah (D.tile i) d X U') (hr : ∃ i U',ah (D.tile i) (av d) U' X) :
    ∃ Y L1 L2,WalkT D d X Y L1 /\ WalkR D d X Y L2 /\ L1 ≠ [] /\ L2 ≠ [] /\
      (∀ i U',¬ ah (D.tile i) d Y U') /\ (∀ i U',¬ ah (D.tile i) (av d) U' Y):=by
  obtain ⟨Y1,L1,W1,hno1⟩:=iP D hd hX
  obtain ⟨Y2,L2,W2,hno2⟩:=iQ D hd hX
  have hL1 : L1 ≠ []:=by
    rintro rfl
    cases W1
    obtain ⟨i,U',hS⟩:=hl
    exact hno1 i U' hS
  have hL2 : L2 ≠ []:=by
    rintro rfl
    cases W2
    obtain ⟨i,U',hS⟩:=hr
    exact hno2 i U' hS
  have hY : Y1 = Y2:=jY D hd hL1 hL2 W1 W2 hno1 hno2
  subst hY
  exact ⟨Y1,L1,L2,W1,W2,hL1,hL2,hno1,hno2⟩
theorem dx {D : RegionDissection N} {d : V2} {X Y : aa} {L : List (Fin N × aa × aa)}
    (W : WalkR D d X Y L) : (L.map fun e=>dist e.2.1 e.2.2).sum = dist X Y:=by
  induction W with
  | nil X => simp
  | @cons i X X' Y L hS W ih => 
    obtain ⟨-,-,-,-,-,-,-,-,al,-⟩:=id hS
    obtain ⟨c,hc,hcw⟩:=al.smul
    obtain ⟨T,hT,hTe,-⟩:=bx W
    have h1 : ad (X' - X) = (c * d.1,c * d.2):=by
      have : ad (X' - X) = (-(ad (X - X')).1,-(ad (X - X')).2):=by
        unfold ad; ext <;> simp
      rw [this,hcw]; unfold av; ext <;> simp
    have hXY : ad (Y - X) = ((c + T) * d.1,(c + T) * d.2):=by
      have : ad (Y - X) = ((ad (Y - X')).1 + (ad (X' - X)).1,(ad (Y - X')).2 + (ad (X' - X)).2):=by
        unfold ad; ext <;> simp
      rw [this,hTe,h1]; ext <;> simp <;> ring
    have d1:=bZ hc.le h1
    have d2:=bZ hT hTe
    have d3:=bZ (by positivity : 0 ≤ c + T) hXY
    simp only [List.map_cons,List.sum_cons]
    rw [ih,dist_comm X X',d1,dist_comm X' Y,d2,dist_comm X Y,d3]
    ring
theorem nC (D : CongruentRegionDissection N) (idx : Fin N->Equiv.Perm (Fin 3))
    (aF : ∀ i k k',dist ((D.tile i).pts k) ((D.tile i).pts k') = dist (D.model.pts (idx i k)) (D.model.pts (idx i k')))
    (hnc : NotComb (slen D 0) (slen D 1) (slen D 2)) {d : V2} {X Y : aa}
    {L1 L2 : List (Fin N × aa × aa)} (W1 : WalkT D.toRegionDissection d X Y L1) (W2 : WalkR D.toRegionDissection d X Y L2)
    {e1 e2 : Fin N × aa × aa} {L1' L2' : List (Fin N × aa × aa)} (h1 : L1 = e1 :: L1') (h2 : L2 = e2 :: L2')
    (hf2 : dist e2.2.1 e2.2.2 ≠ slen D 0) : ∃ e ∈ L1,dist e.2.1 e.2.2 ≠ slen D 0:=by
  by_contra aW
  push_neg at aW
  have hs1:=dw W1
  have hs2:=dx W2
  have ma : (L1.map fun e=>dist e.2.1 e.2.2).sum = L1.length • slen D 0:=by
    have : (L1.map fun e=>dist e.2.1 e.2.2).sum = (L1.map fun e=>dist e.2.1 e.2.2).length • slen D 0:=by
      apply List.sum_eq_card_nsmul
      intro x hx
      obtain ⟨e',he',rfl⟩:=List.mem_map.mp hx
      exact aW e' he'
    rw [this,List.length_map]
  have pV : ∀ e ∈ L2,dist e.2.1 e.2.2 = slen D 0 \/ dist e.2.1 e.2.2 = slen D 1 \/ dist e.2.1 e.2.2 = slen D 2:=by
    intro e he
    have:=eu D idx aF (ba W2 e he)
    rw [dist_comm] at this
    exact this
  obtain ⟨na,nb,nc,hsum2,hn⟩:=lU (slen D 0) (slen D 1) (slen D 2) (L2.map fun e=>dist e.2.1 e.2.2)
    (by
      intro x hx
      obtain ⟨e',he',rfl⟩:=List.mem_map.mp hx
      exact pV e' he')
  have hnb : 1 ≤ nb + nc:=by
    apply hn
    refine ⟨dist e2.2.1 e2.2.2,?_,hf2⟩
    apply List.mem_map.mpr
    exact ⟨e2,by rw [h2]; exact List.mem_cons_self ..,rfl⟩
  have hEq : (L1.length : ℝ) * slen D 0 = na * slen D 0 + nb * slen D 1 + nc * slen D 2:=by
    have:=hs1.trans hs2.symm
    rw [ma,hsum2] at this
    simpa [nsmul_eq_mul] using this
  have hb:=bd D 1
  have hc:=bd D 2
  have ha:=bd D 0
  have ag : (0 : ℝ) < nb * slen D 1 + nc * slen D 2:=by
    by_cases hnb0 : nb = 0
    · have h1 : 1 ≤ nc:=by omega
      have h2 : (1 : ℝ) ≤ nc:=by exact_mod_cast h1
      subst hnb0
      simp only [Nat.cast_zero,zero_mul,zero_add]
      nlinarith
    · have h2 : (1 : ℝ) ≤ nb:=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hnb0
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) nc) hc.le]
  have hlt : (na : ℝ) < L1.length:=by
    by_contra hge
    push_neg at hge
    nlinarith [mul_le_mul_of_nonneg_right hge ha.le]
  have hlt' : na < L1.length:=by exact_mod_cast hlt
  refine hnc (L1.length - na) nb nc (by omega) ?_
  rw [Nat.cast_sub hlt'.le]
  linear_combination hEq
def bh (D : RegionDissection N) (d : V2) (X : aa) : Prop:=
  (∀ i A B (σ : ℝ),ah (D.tile i) d A B->0 < σ->σ ≤ 1->X ≠ A + σ • (B - A)) /\
  (∀ i A B (σ : ℝ),ah (D.tile i) (av d) A B->0 < σ->σ ≤ 1->X ≠ B + σ • (A - B))
def cN (D : RegionDissection N) (a : ℝ) (X H : aa) : Prop:=
  ∃ (d : V2) (Y : aa) (L1 L2 : List (Fin N × aa × aa)),
    d ≠ 0 /\ bh D d X /\ WalkT D d X Y L1 /\ WalkR D d X Y L2 /\ L1 ≠ [] /\ L2 ≠ [] /\
    (∀ i U',¬ ah (D.tile i) d Y U') /\ (∀ i U',¬ ah (D.tile i) (av d) U' Y) /\
    ((ij a L1 H /\ ∀ e ∈ L2.head?,dist e.2.1 e.2.2 ≠ a) \/
     (ij a L2 H /\ ∀ e ∈ L1.head?,dist e.2.1 e.2.2 ≠ a))
theorem ek (D : RegionDissection N) [HasFansC D] {d : V2} {X : aa} {i i' : Fin N} {U U' : aa}
    (h1 : ah (D.tile i) d X U) (h2 : ah (D.tile i') d X U') : i = i' /\ U = U':=by
  classical
  obtain ⟨kk,f,g,hk,hf,hfk,hgk,hgf,al,hleft⟩:=id h1
  obtain ⟨kk',f',g',hk',hf',hfk',hgk',hgf',al',hleft'⟩:=id h2
  have an : ∃ j k,(D.tile j).pts k = X:=⟨i,kk,hk⟩
  obtain ⟨κ,_,⟨F⟩⟩:=HasFansC.fans (D:=D) X an
  have ay : X ∈ (D.tile i).carrier:=hk ▸ subset_convexHull ℝ _ ⟨kk,rfl⟩
  have ay' : X ∈ (D.tile i').carrier:=hk' ▸ subset_convexHull ℝ _ ⟨kk',rfl⟩
  set s : AtV D X:=⟨i,ay⟩
  set s' : AtV D X:=⟨i',ay'⟩
  obtain ⟨kk2,fl2,hk2,hp2,hq2⟩:=af (F.hspec s) ⟨kk,hk⟩
  obtain ⟨kk3,fl3,hk3,hp3,hq3⟩:=af (F.hspec s') ⟨kk',hk'⟩
  have hps : Par (F.p s) d:=bq h1 kk2 fl2 hk2 hp2 hq2 (F.hok s)
  have hps' : Par (F.p s') d:=bq h2 kk3 fl3 hk3 hp3 hq3 (F.hok s')
  have ez:=bb D X F.p F.q F.hloc
  have hss : s = s':=by
    by_contra hne
    exact ke F.p F.q F.hok ez hne (hps'.trans hps.symm)
  have hii : i = i':=congrArg Subtype.val hss
  subst hii
  refine ⟨rfl,?_⟩
  have hkk : kk = kk':=(D.tile i).indep.injective (hk.trans hk'.symm)
  subst hkk
  have hff : f = f':=by
    apply eE (D.tile i) X kk hk f f' hfk hfk' d
    · rw [← hf] at al; exact al
    · rw [← hf'] at al'; exact al'
  rw [← hf,← hf',hff]
theorem dT (D : RegionDissection N) [HasFansC D] {d : V2} {X : aa} {i i' : Fin N} {U U' : aa}
    (h1 : ah (D.tile i) (av d) U X) (h2 : ah (D.tile i') (av d) U' X) : i = i' /\ U = U':=by
  classical
  obtain ⟨kk,f,g,hk,hf,hfk,hgk,hgf,al,hleft⟩:=id h1
  obtain ⟨kk',f',g',hk',hf',hfk',hgk',hgf',al',hleft'⟩:=id h2
  have an : ∃ j k,(D.tile j).pts k = X:=⟨i,f,hf⟩
  obtain ⟨κ,_,⟨F⟩⟩:=HasFansC.fans (D:=D) X an
  have ay : X ∈ (D.tile i).carrier:=hf ▸ subset_convexHull ℝ _ ⟨f,rfl⟩
  have ay' : X ∈ (D.tile i').carrier:=hf' ▸ subset_convexHull ℝ _ ⟨f',rfl⟩
  set s : AtV D X:=⟨i,ay⟩
  set s' : AtV D X:=⟨i',ay'⟩
  obtain ⟨kk2,fl2,hk2,hp2,hq2⟩:=af (F.hspec s) ⟨f,hf⟩
  obtain ⟨kk3,fl3,hk3,hp3,hq3⟩:=af (F.hspec s') ⟨f',hf'⟩
  have hqs : Par (F.q s) (-(av d).1,-(av d).2):=bP h1 kk2 fl2 hk2 hp2 hq2 (F.hok s)
  have hqs' : Par (F.q s') (-(av d).1,-(av d).2):=bP h2 kk3 fl3 hk3 hp3 hq3 (F.hok s')
  have ez:=bb D X F.p F.q F.hloc
  have hss : s = s':=by
    by_contra hne
    exact jd' F.p F.q F.hok ez hne (hqs'.trans hqs.symm)
  have hii : i = i':=congrArg Subtype.val hss
  subst hii
  refine ⟨rfl,?_⟩
  have hff : f = f':=(D.tile i).indep.injective (hf.trans hf'.symm)
  subst hff
  have hP1 : Par (ad (U - X)) d:=fm al
  have hP2 : Par (ad (U' - X)) d:=fm al'
  have hkk : kk = kk':=by
    apply eE (D.tile i) X f hf kk kk' hfk.symm hfk'.symm d
    · rw [hk]; exact hP1
    · rw [hk']; exact hP2
  rw [← hk,← hk',hkk]
theorem cV (D : CongruentRegionDissection N) [HasFansC D.toRegionDissection] (idx : Fin N->Equiv.Perm (Fin 3))
    (aF : ∀ i k k',dist ((D.tile i).pts k) ((D.tile i).pts k') = dist (D.model.pts (idx i k)) (D.model.pts (idx i k')))
    (hnc : NotComb (slen D 0) (slen D 1) (slen D 2)) {d : V2} (hd : d ≠ 0) {X : aa}
    (hX : ∃ j k,(D.tile j).pts k = X) (hnb : bh D.toRegionDissection d X)
    {i1 : Fin N} {U1 : aa} (hl : ah (D.tile i1) d X U1) (hla : dist X U1 = slen D 0)
    {i2 : Fin N} {U2 : aa} (hr : ah (D.tile i2) (av d) U2 X) (hra : dist U2 X ≠ slen D 0) :
    ∃ H,cN D.toRegionDissection (slen D 0) X H:=by
  obtain ⟨Y,L1,L2,W1,W2,hL1,hL2,hno1,hno2⟩:=gd D.toRegionDissection hd hX ⟨i1,U1,hl⟩ ⟨i2,U2,hr⟩
  obtain ⟨e1,L1',hL1e,hS1,he1X⟩ : ∃ e1 L1',L1 = e1 :: L1' /\ ah (D.tile e1.1) d e1.2.1 e1.2.2 /\ e1.2.1 = X:=by
    cases W1 with
    | nil => exact absurd rfl hL1
    | cons hS W' => exact ⟨_,_,rfl,hS,rfl⟩
  obtain ⟨e2,L2',hL2e,hS2,he2X⟩ : ∃ e2 L2',L2 = e2 :: L2' /\ ah (D.tile e2.1) (av d) e2.2.2 e2.2.1 /\ e2.2.1 = X:=by
    cases W2 with
    | nil => exact absurd rfl hL2
    | cons hS W' => exact ⟨_,_,rfl,hS,rfl⟩
  rw [he1X] at hS1
  rw [he2X] at hS2
  obtain ⟨hi1,hU1⟩:=ek D.toRegionDissection hS1 hl
  obtain ⟨hi2,hU2⟩:=dT D.toRegionDissection hS2 hr
  have hd1 : dist e1.2.1 e1.2.2 = slen D 0:=by rw [he1X,hU1]; exact hla
  have hd2 : dist e2.2.1 e2.2.2 ≠ slen D 0:=by
    rw [he2X,hU2,dist_comm]; exact hra
  obtain ⟨e,he,hne⟩:=nC D idx aF hnc W1 W2 hL1e hL2e hd2
  obtain ⟨L',e0,L'',di,hL'ne,aW,cS⟩:=fs (fun x : Fin N × aa × aa=>dist x.2.1 x.2.2 = slen D 0) L1
    (by rw [hL1e]; intro x hx; simp only [List.head?_cons,Option.mem_def,Option.some.injEq] at hx; rw [← hx]; exact hd1)
    hL1 ⟨e,he,hne⟩
  refine ⟨e0.2.1,d,Y,L1,L2,hd,hnb,W1,W2,hL1,hL2,hno1,hno2,Or.inl ⟨⟨L',e0,L'',di,hL'ne,aW,cS,rfl⟩,?_⟩⟩
  intro x hx
  rw [hL2e] at hx
  simp only [List.head?_cons,Option.mem_def,Option.some.injEq] at hx
  rw [← hx]; exact hd2
end Erdos634.Draft.LaczFormal.RG
end
section
open Erdos634.Geometry
namespace Erdos634.Draft.LaczFormal.Graph
variable {N : ℕ}
theorem lx {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hnc : NotComb a b c) (LA LB : List ℝ)
    (hA : ∀ x ∈ LA,x = a) (hB : ∀ x ∈ LB,x = a \/ x = b \/ x = c) (hsum : LA.sum = LB.sum)
    (hex : ∃ x ∈ LB,x ≠ a) : False:=by
  have hsA : LA.sum = LA.length • a:=List.sum_eq_card_nsmul LA a hA
  obtain ⟨na,nb,nc,hsum2,hn⟩:=lU a b c LB hB
  have hnb : 1 ≤ nb + nc:=hn hex
  have hEq : (LA.length : ℝ) * a = na * a + nb * b + nc * c:=by
    rw [hsA,hsum2] at hsum
    simpa [nsmul_eq_mul] using hsum
  have ag : (0 : ℝ) < nb * b + nc * c:=by
    by_cases hnb0 : nb = 0
    · have h1 : 1 ≤ nc:=by omega
      have h2 : (1 : ℝ) ≤ nc:=by exact_mod_cast h1
      subst hnb0
      simp only [Nat.cast_zero,zero_mul,zero_add]
      nlinarith
    · have h2 : (1 : ℝ) ≤ nb:=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hnb0
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) nc) hc.le]
  have hlt : (na : ℝ) < LA.length:=by
    by_contra hge
    push_neg at hge
    nlinarith [mul_le_mul_of_nonneg_right hge ha.le]
  have hlt' : na < LA.length:=by exact_mod_cast hlt
  refine hnc (LA.length - na) nb nc (by omega) ?_
  rw [Nat.cast_sub hlt'.le]
  linear_combination hEq
theorem jw {v : V2} (hv : v ≠ 0) : Par v v:=by
  refine ⟨by unfold crs; ring,?_⟩
  have:=bH hv
  unfold dt; unfold nsq at this; nlinarith
end Erdos634.Draft.LaczFormal.Graph
end
section
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph
namespace Erdos634.Draft.LaczFormal.RG
variable {N : ℕ}
theorem eU {D : RegionDissection N} {d : V2} {X Y : aa} {L : List (Fin N × aa × aa)}
    (W : WalkT D d X Y L) {P : List (Fin N × aa × aa)} {e : Fin N × aa × aa} {Q : List (Fin N × aa × aa)}
    (h : L = P ++ e :: Q) : WalkT D d X e.2.1 P /\ WalkT D d e.2.1 Y (e :: Q):=by
  induction P generalizing X L with
  | nil => 
    simp only [List.nil_append] at h
    subst h
    cases W with
    | cons hS W' => exact ⟨WalkT.nil _,WalkT.cons hS W'⟩
  | cons x P ih => 
    simp only [List.cons_append] at h
    subst h
    cases W with
    | cons hS W' => 
      obtain ⟨h1,h2⟩:=ih W' rfl
      exact ⟨WalkT.cons hS h1,h2⟩
theorem eV {D : RegionDissection N} {d : V2} {X Y : aa} {L : List (Fin N × aa × aa)}
    (W : WalkR D d X Y L) {P : List (Fin N × aa × aa)} {e : Fin N × aa × aa} {Q : List (Fin N × aa × aa)}
    (h : L = P ++ e :: Q) : WalkR D d X e.2.1 P /\ WalkR D d e.2.1 Y (e :: Q):=by
  induction P generalizing X L with
  | nil => 
    simp only [List.nil_append] at h
    subst h
    cases W with
    | cons hS W' => exact ⟨WalkR.nil _,WalkR.cons hS W'⟩
  | cons x P ih => 
    simp only [List.cons_append] at h
    subst h
    cases W with
    | cons hS W' => 
      obtain ⟨h1,h2⟩:=ih W' rfl
      exact ⟨WalkR.cons hS h1,h2⟩
theorem eG (D : CongruentRegionDissection N) (idx : Fin N->Equiv.Perm (Fin 3))
    (aF : ∀ i k k',dist ((D.tile i).pts k) ((D.tile i).pts k') = dist (D.model.pts (idx i k)) (D.model.pts (idx i k')))
    (hnc : NotComb (slen D 0) (slen D 1) (slen D 2)) {d : V2} {X Y : aa}
    {P1 : List (Fin N × aa × aa)} {P2 : List (Fin N × aa × aa)}
    (W1 : WalkT D.toRegionDissection d X Y P1) (W2 : WalkR D.toRegionDissection d X Y P2)
    (aW : ∀ e ∈ P1,dist e.2.1 e.2.2 = slen D 0) {e2 : Fin N × aa × aa} {P2' : List (Fin N × aa × aa)}
    (h2 : P2 = e2 :: P2') (hf2 : dist e2.2.1 e2.2.2 ≠ slen D 0) : False:=by
  refine lx (bd D 0) (bd D 1) (bd D 2) hnc (P1.map fun e=>dist e.2.1 e.2.2)
    (P2.map fun e=>dist e.2.1 e.2.2) ?_ ?_ ?_ ⟨dist e2.2.1 e2.2.2,?_,hf2⟩
  · intro x hx
    obtain ⟨e,he,rfl⟩:=List.mem_map.mp hx
    exact aW e he
  · intro x hx
    obtain ⟨e,he,rfl⟩:=List.mem_map.mp hx
    have:=eu D idx aF (ba W2 e he)
    rw [dist_comm] at this
    exact this
  · rw [dw W1,dx W2]
  · exact List.mem_map.mpr ⟨e2,by rw [h2]; exact List.mem_cons_self ..,rfl⟩
theorem eG' (D : CongruentRegionDissection N) (idx : Fin N->Equiv.Perm (Fin 3))
    (aF : ∀ i k k',dist ((D.tile i).pts k) ((D.tile i).pts k') = dist (D.model.pts (idx i k)) (D.model.pts (idx i k')))
    (hnc : NotComb (slen D 0) (slen D 1) (slen D 2)) {d : V2} {X Y : aa}
    {P1 : List (Fin N × aa × aa)} {P2 : List (Fin N × aa × aa)}
    (W1 : WalkT D.toRegionDissection d X Y P1) (W2 : WalkR D.toRegionDissection d X Y P2)
    (aW : ∀ e ∈ P2,dist e.2.1 e.2.2 = slen D 0) {e1 : Fin N × aa × aa} {P1' : List (Fin N × aa × aa)}
    (h1 : P1 = e1 :: P1') (hf1 : dist e1.2.1 e1.2.2 ≠ slen D 0) : False:=by
  refine lx (bd D 0) (bd D 1) (bd D 2) hnc (P2.map fun e=>dist e.2.1 e.2.2)
    (P1.map fun e=>dist e.2.1 e.2.2) ?_ ?_ ?_ ⟨dist e1.2.1 e1.2.2,?_,hf1⟩
  · intro x hx
    obtain ⟨e,he,rfl⟩:=List.mem_map.mp hx
    exact aW e he
  · intro x hx
    obtain ⟨e,he,rfl⟩:=List.mem_map.mp hx
    exact eu D idx aF (bw W1 e he)
  · rw [dw W1,dx W2]
  · exact List.mem_map.mpr ⟨e1,by rw [h1]; exact List.mem_cons_self ..,rfl⟩
theorem kH (D : CongruentRegionDissection N) (idx : Fin N->Equiv.Perm (Fin 3))
    (aF : ∀ i k k',dist ((D.tile i).pts k) ((D.tile i).pts k') = dist (D.model.pts (idx i k)) (D.model.pts (idx i k')))
    (hnc : NotComb (slen D 0) (slen D 1) (slen D 2)) {d : V2} (hd : d ≠ 0) {X Y H : aa}
    {L1 L2 : List (Fin N × aa × aa)} (W1 : WalkT D.toRegionDissection d X Y L1) (W2 : WalkR D.toRegionDissection d X Y L2)
    (hRun : ij (slen D 0) L1 H) (hR2 : ∀ e ∈ L2.head?,dist e.2.1 e.2.2 ≠ slen D 0) :
    ∃ (iA : Fin N) (HA : aa) (iB : Fin N) (HB : aa) (iS : Fin N) (V V' : aa) (σ : ℝ),
      ah (D.tile iA) d HA H /\ dist HA H = slen D 0 /\ ah (D.tile iB) d H HB /\ dist H HB ≠ slen D 0 /\
      ah (D.tile iS) (av d) V' V /\ 0 < σ /\ σ < 1 /\ H = V + σ • (V' - V) /\ H ≠ X:=by
  classical
  obtain ⟨L',e0,L'',di,hL'ne,aW,cS,hH⟩:=hRun
  obtain ⟨fw,hsuf⟩:=eU W1 di
  subst hH
  obtain ⟨iA,HA,fx,hSA⟩:=ji fw hL'ne
  have hdA : dist HA e0.2.1 = slen D 0:=aW (iA,HA,e0.2.1) fx
  have me : e0 ∈ L1:=by rw [di]; exact List.mem_append_right _ (List.mem_cons_self ..)
  have hSB:=bw W1 e0 me
  obtain ⟨tH,htH,htHe,htHp⟩:=bv fw
  have jA:=htHp hL'ne
  obtain ⟨T',hT',hT'e,hT'p⟩:=bv hsuf
  have hT'pos:=hT'p (by simp)
  have hXY : ad (Y - X) = ((tH + T') * d.1,(tH + T') * d.2):=by
    have : ad (Y - X) = ((ad (Y - e0.2.1)).1 + (ad (e0.2.1 - X)).1,(ad (Y - e0.2.1)).2 + (ad (e0.2.1 - X)).2):=by
      unfold ad; ext <;> simp
    rw [this,hT'e,htHe]; ext <;> simp <;> ring
  obtain ⟨e,he,t0,t1,h0,h1,h2,h3⟩:=dP W2 hXY hd tH htH (by linarith)
  have hSe:=ba W2 e he
  have hHX : e0.2.1 ≠ X:=by
    intro h
    rw [h] at htHe
    have h1' : tH * d.1 = 0:=by have:=congrArg Prod.fst htHe; simpa [ad] using this.symm
    have h2' : tH * d.2 = 0:=by have:=congrArg Prod.snd htHe; simpa [ad] using this.symm
    exact hd (Prod.ext ((mul_eq_zero.mp h1').resolve_left jA.ne') ((mul_eq_zero.mp h2').resolve_left jA.ne'))
  have ng : t0 ≠ tH:=by
    intro lJ
    have hc0:=ap h0
    have hcH:=ap htHe
    have heH : e.2.1 = e0.2.1:=by
      apply fj
      · rw [hc0.1,hcH.1,lJ]
      · rw [hc0.2,hcH.2,lJ]
    obtain ⟨P,Q,hPQ⟩:=List.append_of_mem he
    obtain ⟨hpreR,-⟩:=eV W2 hPQ
    rw [heH] at hpreR
    have pg : P ≠ []:=by
      rintro rfl
      cases hpreR
      exact hHX rfl
    obtain ⟨p1,P',hP1⟩:=List.exists_cons_of_ne_nil pg
    have gI : dist p1.2.1 p1.2.2 ≠ slen D 0:=by
      apply hR2 p1
      rw [hPQ,hP1]; simp
    exact eG D idx aF hnc fw hpreR aW hP1 gI
  have oK : t0 < tH:=lt_of_le_of_ne h2 ng
  have nn : t0 < t1:=lt_trans oK h3
  set σ : ℝ:=(tH - t0) / (t1 - t0) with hσ
  have hσ0 : 0 < σ:=div_pos (by linarith) (by linarith)
  have hσ1 : σ < 1:=by rw [hσ,div_lt_one (by linarith)]; linarith
  have hσm : σ * (t1 - t0) = tH - t0:=by
    have hne : t1 - t0 ≠ 0:=by linarith
    rw [hσ]; exact div_mul_cancel₀ _ hne
  refine ⟨iA,HA,e0.1,e0.2.2,e.1,e.2.1,e.2.2,σ,hSA,hdA,hSB,cS,hSe,hσ0,hσ1,?_,hHX⟩
  have d0:=ap h0
  have d1:=ap h1
  have cH:=ap htHe
  apply fj
  · simp only [PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
    rw [cH.1,d0.1,d1.1]; linear_combination (-d.1) * hσm
  · simp only [PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
    rw [cH.2,d0.2,d1.2]; linear_combination (-d.2) * hσm
theorem jW (D : CongruentRegionDissection N) (idx : Fin N->Equiv.Perm (Fin 3))
    (aF : ∀ i k k',dist ((D.tile i).pts k) ((D.tile i).pts k') = dist (D.model.pts (idx i k)) (D.model.pts (idx i k')))
    (hnc : NotComb (slen D 0) (slen D 1) (slen D 2)) {d : V2} (hd : d ≠ 0) {X Y H : aa}
    {L1 L2 : List (Fin N × aa × aa)} (W1 : WalkT D.toRegionDissection d X Y L1) (W2 : WalkR D.toRegionDissection d X Y L2)
    (hRun : ij (slen D 0) L2 H) (hL1 : ∀ e ∈ L1.head?,dist e.2.1 e.2.2 ≠ slen D 0) :
    ∃ (iA : Fin N) (HA : aa) (iB : Fin N) (HB : aa) (iS : Fin N) (V V' : aa) (σ : ℝ),
      ah (D.tile iA) (av d) H HA /\ dist HA H = slen D 0 /\ ah (D.tile iB) (av d) HB H /\ dist H HB ≠ slen D 0 /\
      ah (D.tile iS) d V V' /\ 0 < σ /\ σ < 1 /\ H = V + σ • (V' - V) /\ H ≠ X:=by
  classical
  obtain ⟨L',e0,L'',di,hL'ne,aW,cS,hH⟩:=hRun
  obtain ⟨fw,hsuf⟩:=eV W2 di
  subst hH
  obtain ⟨iA,HA,fx,hSA⟩:=jj fw hL'ne
  have hdA : dist HA e0.2.1 = slen D 0:=aW (iA,HA,e0.2.1) fx
  have me : e0 ∈ L2:=by rw [di]; exact List.mem_append_right _ (List.mem_cons_self ..)
  have hSB:=ba W2 e0 me
  obtain ⟨tH,htH,htHe,htHp⟩:=bx fw
  have jA:=htHp hL'ne
  obtain ⟨T',hT',hT'e,hT'p⟩:=bx hsuf
  have hT'pos:=hT'p (by simp)
  have hXY : ad (Y - X) = ((tH + T') * d.1,(tH + T') * d.2):=by
    have : ad (Y - X) = ((ad (Y - e0.2.1)).1 + (ad (e0.2.1 - X)).1,(ad (Y - e0.2.1)).2 + (ad (e0.2.1 - X)).2):=by
      unfold ad; ext <;> simp
    rw [this,hT'e,htHe]; ext <;> simp <;> ring
  obtain ⟨e,he,t0,t1,h0,h1,h2,h3⟩:=dO W1 hXY hd tH htH (by linarith)
  have hSe:=bw W1 e he
  have hHX : e0.2.1 ≠ X:=by
    intro h
    rw [h] at htHe
    have h1' : tH * d.1 = 0:=by have:=congrArg Prod.fst htHe; simpa [ad] using this.symm
    have h2' : tH * d.2 = 0:=by have:=congrArg Prod.snd htHe; simpa [ad] using this.symm
    exact hd (Prod.ext ((mul_eq_zero.mp h1').resolve_left jA.ne') ((mul_eq_zero.mp h2').resolve_left jA.ne'))
  have ng : t0 ≠ tH:=by
    intro lJ
    have hc0:=ap h0
    have hcH:=ap htHe
    have heH : e.2.1 = e0.2.1:=by
      apply fj
      · rw [hc0.1,hcH.1,lJ]
      · rw [hc0.2,hcH.2,lJ]
    obtain ⟨P,Q,hPQ⟩:=List.append_of_mem he
    obtain ⟨hpreT,-⟩:=eU W1 hPQ
    rw [heH] at hpreT
    have pg : P ≠ []:=by
      rintro rfl
      cases hpreT
      exact hHX rfl
    obtain ⟨p1,P',hP1⟩:=List.exists_cons_of_ne_nil pg
    have gI : dist p1.2.1 p1.2.2 ≠ slen D 0:=by
      apply hL1 p1
      rw [hPQ,hP1]; simp
    exact eG' D idx aF hnc hpreT fw aW hP1 gI
  have oK : t0 < tH:=lt_of_le_of_ne h2 ng
  have nn : t0 < t1:=lt_trans oK h3
  set σ : ℝ:=(tH - t0) / (t1 - t0) with hσ
  have hσ0 : 0 < σ:=div_pos (by linarith) (by linarith)
  have hσ1 : σ < 1:=by rw [hσ,div_lt_one (by linarith)]; linarith
  have hσm : σ * (t1 - t0) = tH - t0:=by
    have hne : t1 - t0 ≠ 0:=by linarith
    rw [hσ]; exact div_mul_cancel₀ _ hne
  refine ⟨iA,HA,e0.1,e0.2.2,e.1,e.2.1,e.2.2,σ,hSA,hdA,hSB,cS,hSe,hσ0,hσ1,?_,hHX⟩
  have d0:=ap h0
  have d1:=ap h1
  have cH:=ap htHe
  apply fj
  · simp only [PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
    rw [cH.1,d0.1,d1.1]; linear_combination (-d.1) * hσm
  · simp only [PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
    rw [cH.2,d0.2,d1.2]; linear_combination (-d.2) * hσm
theorem cV' (D : CongruentRegionDissection N) [HasFansC D.toRegionDissection] (idx : Fin N->Equiv.Perm (Fin 3))
    (aF : ∀ i k k',dist ((D.tile i).pts k) ((D.tile i).pts k') = dist (D.model.pts (idx i k)) (D.model.pts (idx i k')))
    (hnc : NotComb (slen D 0) (slen D 1) (slen D 2)) {d : V2} (hd : d ≠ 0) {X : aa}
    (hX : ∃ j k,(D.tile j).pts k = X) (hnb : bh D.toRegionDissection d X)
    {i1 : Fin N} {U1 : aa} (hl : ah (D.tile i1) d X U1) (hla : dist X U1 ≠ slen D 0)
    {i2 : Fin N} {U2 : aa} (hr : ah (D.tile i2) (av d) U2 X) (hra : dist U2 X = slen D 0) :
    ∃ H,cN D.toRegionDissection (slen D 0) X H:=by
  obtain ⟨Y,L1,L2,W1,W2,hL1,hL2,hno1,hno2⟩:=gd D.toRegionDissection hd hX ⟨i1,U1,hl⟩ ⟨i2,U2,hr⟩
  obtain ⟨e1,L1',hL1e,hS1,he1X⟩ : ∃ e1 L1',L1 = e1 :: L1' /\ ah (D.tile e1.1) d e1.2.1 e1.2.2 /\ e1.2.1 = X:=by
    cases W1 with
    | nil => exact absurd rfl hL1
    | cons hS W' => exact ⟨_,_,rfl,hS,rfl⟩
  obtain ⟨e2,L2',hL2e,hS2,he2X⟩ : ∃ e2 L2',L2 = e2 :: L2' /\ ah (D.tile e2.1) (av d) e2.2.2 e2.2.1 /\ e2.2.1 = X:=by
    cases W2 with
    | nil => exact absurd rfl hL2
    | cons hS W' => exact ⟨_,_,rfl,hS,rfl⟩
  rw [he1X] at hS1
  rw [he2X] at hS2
  obtain ⟨hi1,hU1⟩:=ek D.toRegionDissection hS1 hl
  obtain ⟨hi2,hU2⟩:=dT D.toRegionDissection hS2 hr
  have hd1 : dist e1.2.1 e1.2.2 ≠ slen D 0:=by rw [he1X,hU1]; exact hla
  have hd2 : dist e2.2.1 e2.2.2 = slen D 0:=by
    rw [he2X,hU2,dist_comm]; exact hra
  have hex : ∃ e ∈ L2,dist e.2.1 e.2.2 ≠ slen D 0:=by
    by_contra aW
    push_neg at aW
    exact eG' D idx aF hnc W1 W2 aW hL1e hd1
  obtain ⟨L',e0,L'',di,hL'ne,aW,cS⟩:=fs (fun x : Fin N × aa × aa=>dist x.2.1 x.2.2 = slen D 0) L2
    (by rw [hL2e]; intro x hx; simp only [List.head?_cons,Option.mem_def,Option.some.injEq] at hx; rw [← hx]; exact hd2)
    hL2 hex
  refine ⟨e0.2.1,d,Y,L1,L2,hd,hnb,W1,W2,hL1,hL2,hno1,hno2,Or.inr ⟨⟨L',e0,L'',di,hL'ne,aW,cS,rfl⟩,?_⟩⟩
  intro x hx
  rw [hL1e] at hx
  simp only [List.head?_cons,Option.mem_def,Option.some.injEq] at hx
  rw [← hx]; exact hd1
theorem fD (D : CongruentRegionDissection N) [HasFansC D.toRegionDissection] (idx : Fin N->Equiv.Perm (Fin 3))
    (aF : ∀ i k k',dist ((D.tile i).pts k) ((D.tile i).pts k') = dist (D.model.pts (idx i k)) (D.model.pts (idx i k')))
    (hnc : NotComb (slen D 0) (slen D 1) (slen D 2)) {H : aa} {κ : Type} [Fintype κ] (F : ExtFan D.toRegionDissection H κ)
    (x y : AtV D.toRegionDissection H) (hcx : 0 < crs (F.p x) (F.q x)) (hcy : 0 < crs (F.p y) (F.q y))
    (hxy : Par (F.p y) (F.q x)) (hnb : bh D.toRegionDissection (F.q x) H)
    (jy : (nsq (F.q x) = slen D 0 ^ 2 /\ nsq (F.p y) ≠ slen D 0 ^ 2) \/
            (nsq (F.q x) ≠ slen D 0 ^ 2 /\ nsq (F.p y) = slen D 0 ^ 2)) :
    ∃ H',cN D.toRegionDissection (slen D 0) H H':=by
  classical
  have hd : F.q x ≠ 0:=(F.hok x).ne_q
  have oX : ∃ k,(D.tile x.1).pts k = H:=by
    rcases F.hspec x with ⟨k,hk,-⟩ | ⟨-,m',-,-,hq,-⟩
    · exact ⟨k,hk⟩
    · exfalso; rw [hq] at hcx; unfold crs at hcx; try simp only at hcx; nlinarith
  have pN : ∃ k,(D.tile y.1).pts k = H:=by
    rcases F.hspec y with ⟨k,hk,-⟩ | ⟨-,m',-,-,hq,-⟩
    · exact ⟨k,hk⟩
    · exfalso; rw [hq] at hcy; unfold crs at hcy; try simp only at hcy; nlinarith
  obtain ⟨kx,flx,hkx,hpx,hqx⟩:=af (F.hspec x) oX
  obtain ⟨ky,fly,hky,hpy,hqy⟩:=af (F.hspec y) pN
  have mX:=fa (T:=D.tile x.1) (d:=F.q x) kx flx hkx hpx hqx hcx (jw hd)
  have mY:=ei (T:=D.tile y.1) (d:=F.q x) ky fly hky hpy hqy hcy hxy
  have hX : ∃ j k,(D.tile j).pts k = H:=⟨y.1,ky,hky⟩
  have hdL : dist H ((D.tile y.1).pts (bJ ky fly)) ^ 2 = nsq (F.p y):=by
    rw [hpy,aS,dist_comm]
  have hdR : dist ((D.tile x.1).pts (bI kx flx)) H ^ 2 = nsq (F.q x):=by
    rw [hqx,aS]
  rcases jy with ⟨h1,h2⟩ | ⟨h1,h2⟩
  ·
    have hra : dist ((D.tile x.1).pts (bI kx flx)) H = slen D 0:=by
      have:=hdR.trans h1
      exact (pow_left_inj₀ dist_nonneg (bd D 0).le two_ne_zero).mp this
    have hla : dist H ((D.tile y.1).pts (bJ ky fly)) ≠ slen D 0:=by
      intro h; apply h2; rw [← hdL,h]
    exact cV' D idx aF hnc hd hX hnb mY hla mX hra
  · have hla : dist H ((D.tile y.1).pts (bJ ky fly)) = slen D 0:=by
      have:=hdL.trans h2
      exact (pow_left_inj₀ dist_nonneg (bd D 0).le two_ne_zero).mp this
    have hra : dist ((D.tile x.1).pts (bI kx flx)) H ≠ slen D 0:=by
      intro h; apply h1; rw [← hdR,h]
    exact cV D idx aF hnc hd hX hnb mY hla mX hra
end Erdos634.Draft.LaczFormal.RG
end
section
open Erdos634.Geometry
namespace Erdos634.Draft.LaczFormal.Graph
variable {N : ℕ}
namespace ExtFan
variable {D : Dissection N} {V : aa} {κ : Type} [Fintype κ]
end ExtFan
theorem kV {A B : aa} {d : V2} (h : Par (ad (B - A)) d) : Par (ad (A - B)) (av d):=by
  have:=dp h
  have e : ad (A - B) = (-(ad (B - A)).1,-(ad (B - A)).2):=by unfold ad; ext <;> simp
  rw [e]; exact this
theorem ip {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ≠ y) : x ^ 2 ≠ y ^ 2:=by
  intro h2
  exact h ((pow_left_inj₀ hx hy two_ne_zero).mp h2)
theorem lV {T : Tri} {V : aa} {kk' : Fin 3} (fl' : Bool) (hk' : T.pts kk' = V) {W : aa} {w : Fin 3}
    (hw : T.pts w = W) (hwk : w ≠ kk') {v : V2} (hq : Par (ad (T.pts (bI kk' fl') - V)) v)
    (hW : Par (ad (W - V)) v) : T.pts (bI kk' fl') = W:=by
  have:=eE T V kk' hk' (bI kk' fl') w (jf kk' fl') hwk v hq (by rw [hw]; exact hW)
  rw [this,hw]
theorem lW {T : Tri} {V : aa} {kk' : Fin 3} (fl' : Bool) (hk' : T.pts kk' = V) {W : aa} {w : Fin 3}
    (hw : T.pts w = W) (hwk : w ≠ kk') {v : V2} (hq : Par (ad (T.pts (bJ kk' fl') - V)) v)
    (hW : Par (ad (W - V)) v) : T.pts (bJ kk' fl') = W:=by
  have:=eE T V kk' hk' (bJ kk' fl') w (jg kk' fl') hwk v hq (by rw [hw]; exact hW)
  rw [this,hw]
theorem bB' (d : V2) : av (av d) = d:=by unfold av; ext <;> simp
namespace ExtFan
variable {D : Dissection N} {V : aa} {κ : Type} [Fintype κ]
end ExtFan
end Erdos634.Draft.LaczFormal.Graph
end
section
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph
namespace Erdos634.Draft.LaczFormal.RG
variable {N : ℕ}
namespace ExtFan
variable {D : RegionDissection N} {V : aa} {κ : Type} [Fintype κ]
theorem noBack_of_none (F : ExtFan D V κ) {d : V2}
    (hnone : ∀ s : AtV D V,¬ Par (F.p s) (av d) /\ ¬ Par (F.q s) (av d)) : bh D d V:=by
  classical
  constructor
  · intro i A B σ hS h0 h1 hV
    obtain ⟨kk,f,g,hk,hf,hfk,hgk,hgf,al,hleft⟩:=id hS
    by_cases hσ : σ = 1
    ·
      subst hσ
      have hVB : V = B:=by rw [hV]; simp
      have ay : V ∈ (D.tile i).carrier:=by rw [hVB,← hf]; exact subset_convexHull ℝ _ ⟨f,rfl⟩
      set s : AtV D V:=⟨i,ay⟩
      obtain ⟨kk',fl',hk',hp,hq⟩:=af (F.hspec s) ⟨f,by rw [hf,hVB]⟩
      have hS' : ah (D.tile i) d A V:=by rw [hVB]; exact hS
      have:=bP hS' kk' fl' hk' hp hq (F.hok s)
      exact (hnone s).2 this
    · have hσ1 : σ < 1:=lt_of_le_of_ne h1 hσ
      obtain ⟨hmemV,hnv,cP⟩:=aV hS h0 hσ1
      rw [← hV] at hmemV hnv cP
      set s : AtV D V:=⟨i,hmemV⟩
      obtain ⟨al',hq⟩:=bX s (F.hok s) (F.hloc s) (F.hspec s) hnv hS cP
      refine (hnone s).2 ?_
      rw [hq]
      have:=dp al'
      exact this
  · intro i A B σ hS h0 h1 hV
    obtain ⟨kk,f,g,hk,hf,hfk,hgk,hgf,al,hleft⟩:=id hS
    by_cases hσ : σ = 1
    ·
      subst hσ
      have hVA : V = A:=by rw [hV]; simp
      have ay : V ∈ (D.tile i).carrier:=by rw [hVA,← hk]; exact subset_convexHull ℝ _ ⟨kk,rfl⟩
      set s : AtV D V:=⟨i,ay⟩
      obtain ⟨kk',fl',hk',hp,hq⟩:=af (F.hspec s) ⟨kk,by rw [hk,hVA]⟩
      have hS' : ah (D.tile i) (av d) V B:=by rw [hVA]; exact hS
      have:=bq hS' kk' fl' hk' hp hq (F.hok s)
      exact (hnone s).1 this
    · have hσ1 : σ < 1:=lt_of_le_of_ne h1 hσ
      have hV' : V = A + (1 - σ) • (B - A):=by rw [hV]; ext i; simp; ring
      obtain ⟨hmemV,hnv,cP⟩:=aV hS (by linarith : 0 < 1 - σ) (by linarith : 1 - σ < 1)
      rw [← hV'] at hmemV hnv cP
      set s : AtV D V:=⟨i,hmemV⟩
      obtain ⟨al',hq⟩:=bX s (F.hok s) (F.hloc s) (F.hspec s) hnv hS cP
      exact (hnone s).1 al'
theorem tgt_univ_of_straight (F : ExtFan D V κ) (s t : AtV D V)
    (hs : F.q s = (-(F.p s).1,-(F.p s).2)) {z0 : V2} (hz0 : aB (F.p t) (F.q t) z0)
    (hz0' : crs (F.p s) z0 < 0) : ∀ z : V2,z ∈ F.Tgt:=by
  have hHs : ∀ z : V2,0 ≤ crs (F.p s) z->z ∈ F.Tgt:=by
    intro z hz
    apply F.tile_cone_sub s
    rw [hs]
    exact (ao _ _).mpr hz
  have qK : z0 ∈ F.Tgt:=F.tile_cone_sub t ⟨hz0.1.le,hz0.2.le⟩
  intro z
  by_cases hz : 0 ≤ crs (F.p s) z
  · exact hHs z hz
  · push_neg at hz
    set lam : ℝ:=crs (F.p s) z / crs (F.p s) z0 with hlam
    have hlam0 : 0 < lam:=div_pos_of_neg_of_neg hz hz0'
    set r : V2:=(z.1 - lam * z0.1,z.2 - lam * z0.2) with hr
    have hcr : crs (F.p s) r = 0:=by
      have : crs (F.p s) r = crs (F.p s) z - lam * crs (F.p s) z0:=by
        unfold crs; simp only [hr]; ring
      have h2 : lam * crs (F.p s) z0 = crs (F.p s) z:=by rw [hlam]; exact div_mul_cancel₀ _ hz0'.ne
      rw [this,h2]; ring
    have hrT : r ∈ F.Tgt:=hHs r (by rw [hcr])
    have hw:=F.hTc z0 qK r hrT (lam / (lam + 1)) (1 / (lam + 1)) (by positivity) (by positivity) (by field_simp)
    have hz':=F.hTs _ hw (lam + 1) (by positivity)
    have e : ((lam + 1) * (lam / (lam + 1) * z0.1 + 1 / (lam + 1) * r.1),
        (lam + 1) * (lam / (lam + 1) * z0.2 + 1 / (lam + 1) * r.2)) = z:=by
      ext <;> simp only [hr] <;> field_simp <;> ring
    rw [e] at hz'
    exact hz'
theorem isEmpty_of_univ (F : ExtFan D V κ) (h : ∀ z : V2,z ∈ F.Tgt) : IsEmpty κ:=by
  constructor
  intro j
  obtain ⟨δ,hδ,H⟩:=aU (F.hokE j)
  exact F.hextT j _ (H (δ / 2) (by positivity) (by linarith)) (h _)
theorem interior_of_univ (F : ExtFan D V κ) (h : ∀ z : V2,z ∈ F.Tgt) : V ∈ interior D.region:=by
  apply interior_maximal (t:=Metric.ball V F.R)
  · intro y hy
    exact (F.hT y (by simpa [Metric.mem_ball] using hy)).mpr (h _)
  · exact Metric.isOpen_ball
  · exact Metric.mem_ball_self F.hR
theorem head_cyc (F : ExtFan D V κ) {d : V2} (a b s : AtV D V)
    (hca : 0 < crs (F.p a) (F.q a)) (hqa : Par (F.q a) (av d))
    (hcb : 0 < crs (F.p b) (F.q b)) (hpb : Par (F.p b) d)
    (hps : Par (F.p s) (av d)) (hqs : F.q s = (-(F.p s).1,-(F.p s).2)) :
    IsEmpty κ /\ V ∈ interior D.region /\ a ≠ s /\ b ≠ s /\ a ≠ b /\
      ∃ j0 < Fintype.card (AtV D V ⊕ κ),F.e j0 = Sum.inl s /\ F.e (j0 + 1) = Sum.inl b /\
        F.e (j0 + (Fintype.card (AtV D V ⊕ κ) - 1)) = Sum.inl a:=by
  classical
  obtain ⟨δa,hδa,Ha⟩:=aU (F.hok a)
  set zA:=aZ (F.q a) (δa / 2) with hzA
  have df : aB (F.p a) (F.q a) zA:=Ha _ (by positivity) (by linarith)
  have aG : 0 < crs d zA:=by
    obtain ⟨c',hc',hq'⟩:=hqa.smul
    have h:=df.2
    rw [hq'] at h
    by_contra hX; push_neg at hX
    unfold crs at h hX
    unfold av at h
    try simp only at h hX
    nlinarith [mul_nonneg hc'.le (neg_nonneg.mpr hX)]
  have hz0' : crs (F.p s) zA < 0:=by
    obtain ⟨c1,hc1,hp1⟩:=hps.smul
    rw [hp1]
    unfold crs at aG ⊢
    unfold av
    try simp only at aG ⊢
    nlinarith [mul_pos hc1 aG]
  have oe:=F.tgt_univ_of_straight s a hqs df hz0'
  have ak:=F.isEmpty_of_univ oe
  have cT:=F.interior_of_univ oe
  have ez:=bb D V F.p F.q F.hloc
  have hcs : crs (F.p s) (F.q s) = 0:=by rw [hqs]; exact ca _
  have has : a ≠ s:=by rintro rfl; linarith
  have hbs : b ≠ s:=by rintro rfl; linarith
  have hab : a ≠ b:=by
    rintro rfl
    obtain ⟨c1,hc1,hp1⟩:=hpb.smul
    obtain ⟨c2,hc2,hq2⟩:=hqa.smul
    have : crs (F.p a) (F.q a) = 0:=by
      rw [hp1,hq2]; unfold crs av; ring
    linarith
  refine ⟨ak,cT,has,hbs,hab,?_⟩
  obtain ⟨j0,hj0,hej0⟩:=F.hsurj (Sum.inl s)
  have hP0:=F.hP j0
  rw [hej0] at hP0
  simp only [Sum.elim_inl] at hP0
  rw [hqs] at hP0
  have cZ : Par (Sum.elim F.p F.pe (F.e (j0 + 1))) d:=hP0.trans (by
    have:=dp hps
    rw [bB] at this
    exact this)
  have md : F.e (j0 + 1) = Sum.inl b:=by
    rcases hn : F.e (j0 + 1) with c | j
    · rw [hn] at cZ
      simp only [Sum.elim_inl] at cZ
      by_contra hne
      have hcb' : c ≠ b:=by intro h; apply hne; rw [h]
      exact ke F.p F.q F.hok ez (Ne.symm hcb') (cZ.trans hpb.symm)
    · exact (ak.false j).elim
  have gH : 0 < Fintype.card (AtV D V ⊕ κ):=lt_of_le_of_lt (Nat.zero_le _) hj0
  have hP1:=F.hP (j0 + (Fintype.card (AtV D V ⊕ κ) - 1))
  have cD : j0 + (Fintype.card (AtV D V ⊕ κ) - 1) + 1 = j0 + Fintype.card (AtV D V ⊕ κ):=by omega
  rw [cD,F.hper j0,hej0] at hP1
  simp only [Sum.elim_inl] at hP1
  have fv : Par (Sum.elim F.q F.qe (F.e (j0 + (Fintype.card (AtV D V ⊕ κ) - 1)))) (av d):=hP1.symm.trans hps
  have mb : F.e (j0 + (Fintype.card (AtV D V ⊕ κ) - 1)) = Sum.inl a:=by
    rcases hn : F.e (j0 + (Fintype.card (AtV D V ⊕ κ) - 1)) with c | j
    · rw [hn] at fv
      simp only [Sum.elim_inl] at fv
      by_contra hne
      have hca : c ≠ a:=by intro h; apply hne; rw [h]
      exact jd' F.p F.q F.hok ez (Ne.symm hca) (fv.trans hqa.symm)
    · exact (ak.false j).elim
  exact ⟨j0,hj0,hej0,md,mb⟩
end ExtFan
theorem fC (D : CongruentRegionDissection N) (idx : Fin N->Equiv.Perm (Fin 3))
    (aF : ∀ i k k',dist ((D.tile i).pts k) ((D.tile i).pts k') = dist (D.model.pts (idx i k)) (D.model.pts (idx i k')))
    (hnc : NotComb (slen D 0) (slen D 1) (slen D 2)) {d : V2} (hd : d ≠ 0) {X Y H : aa}
    {L1 L2 : List (Fin N × aa × aa)} (W1 : WalkT D.toRegionDissection d X Y L1) (W2 : WalkR D.toRegionDissection d X Y L2)
    (hRun : ij (slen D 0) L1 H) (hR2 : ∀ e ∈ L2.head?,dist e.2.1 e.2.2 ≠ slen D 0)
    {κ : Type} [Fintype κ] (F : ExtFan D.toRegionDissection H κ) :
    ∃ a b s : AtV D.toRegionDissection H,
      0 < crs (F.p a) (F.q a) /\ Par (F.q a) (av d) /\ 0 < crs (F.p b) (F.q b) /\ Par (F.p b) d /\
      Par (F.p s) (av d) /\ F.q s = (-(F.p s).1,-(F.p s).2) /\
      nsq (F.q a) = slen D 0 ^ 2 /\ nsq (F.p b) ≠ slen D 0 ^ 2 /\ H ≠ X:=by
  classical
  obtain ⟨iA,HA,iB,HB,iS,V,V',σ,hSA,hdA,hSB,hdB,hSS,hσ0,hσ1,hHV,hHX⟩:=
    kH D idx aF hnc hd W1 W2 hRun hR2
  have fx : H ∈ (D.tile iA).carrier:=by
    obtain ⟨kk,f,g,hk,hf,-⟩:=id hSA
    rw [← hf]; exact subset_convexHull ℝ _ ⟨f,rfl⟩
  have nl : H ∈ (D.tile iB).carrier:=by
    obtain ⟨kk,f,g,hk,hf,-⟩:=id hSB
    rw [← hk]; exact subset_convexHull ℝ _ ⟨kk,rfl⟩
  obtain ⟨iu,hnvS,hlineS⟩:=aV hSS (σ:=1 - σ) (by linarith) (by linarith)
  have hHS : V' + (1 - σ) • (V - V') = H:=by rw [hHV]; ext i; simp; ring
  rw [hHS] at iu hnvS hlineS
  set a : AtV D.toRegionDissection H:=⟨iA,fx⟩
  set b : AtV D.toRegionDissection H:=⟨iB,nl⟩
  set s : AtV D.toRegionDissection H:=⟨iS,iu⟩
  refine ⟨a,b,s,?_⟩
  obtain ⟨kkA,fA,gA,hkA,hfA,hfkA,hgkA,hgfA,hparA,hleftA⟩:=id hSA
  obtain ⟨kk',fl',hk',hp,hq⟩:=af (F.hspec a) ⟨fA,hfA⟩
  have hqa : Par (F.q a) (av d):=bP hSA kk' fl' hk' hp hq (F.hok a)
  have hca : 0 < crs (F.p a) (F.q a):=ar (F.hok a) (F.hspec a) ⟨kk',hk'⟩
  have oM : kk' = fA:=(D.tile iA).indep.injective (hk'.trans hfA.symm)
  have hnA : nsq (F.q a) = slen D 0 ^ 2:=by
    have hq' : Par (ad ((D.tile iA).pts (bI kk' fl') - H)) (av d):=hq ▸ hqa
    have hHA : Par (ad (HA - H)) (av d):=kV hparA
    have:=lV (T:=D.tile iA) fl' hk' (W:=HA) (w:=kkA) hkA (by rw [oM]; exact hfkA.symm) hq' hHA
    rw [hq,aS,this,hdA]
  obtain ⟨kkB,fB,gB,hkB,hfB,hfkB,hgkB,hgfB,hparB,hleftB⟩:=id hSB
  obtain ⟨kk2,fl2,hk2,hp2,hq2⟩:=af (F.hspec b) ⟨kkB,hkB⟩
  have hpb : Par (F.p b) d:=bq hSB kk2 fl2 hk2 hp2 hq2 (F.hok b)
  have hcb : 0 < crs (F.p b) (F.q b):=ar (F.hok b) (F.hspec b) ⟨kk2,hk2⟩
  have oL : kk2 = kkB:=(D.tile iB).indep.injective (hk2.trans hkB.symm)
  have hnB : nsq (F.p b) ≠ slen D 0 ^ 2:=by
    have hp' : Par (ad ((D.tile iB).pts (bJ kk2 fl2) - H)) d:=hp2 ▸ hpb
    have:=lW (T:=D.tile iB) fl2 hk2 (W:=HB) (w:=fB) hfB (by rw [oL]; exact hfkB) hp' hparB
    rw [hp2,aS,this,dist_comm]
    exact ip dist_nonneg (bd D 0).le hdB
  obtain ⟨hpS,hqS⟩:=bX s (F.hok s) (F.hloc s) (F.hspec s) hnvS hSS hlineS
  exact ⟨hca,hqa,hcb,hpb,hpS,hqS,hnA,hnB,hHX⟩
theorem eT (D : CongruentRegionDissection N) (idx : Fin N->Equiv.Perm (Fin 3))
    (aF : ∀ i k k',dist ((D.tile i).pts k) ((D.tile i).pts k') = dist (D.model.pts (idx i k)) (D.model.pts (idx i k')))
    (hnc : NotComb (slen D 0) (slen D 1) (slen D 2)) {d : V2} (hd : d ≠ 0) {X Y H : aa}
    {L1 L2 : List (Fin N × aa × aa)} (W1 : WalkT D.toRegionDissection d X Y L1) (W2 : WalkR D.toRegionDissection d X Y L2)
    (hRun : ij (slen D 0) L2 H) (hL1 : ∀ e ∈ L1.head?,dist e.2.1 e.2.2 ≠ slen D 0)
    {κ : Type} [Fintype κ] (F : ExtFan D.toRegionDissection H κ) :
    ∃ a b s : AtV D.toRegionDissection H,
      0 < crs (F.p a) (F.q a) /\ Par (F.p a) (av d) /\ 0 < crs (F.p b) (F.q b) /\ Par (F.q b) d /\
      Par (F.p s) d /\ F.q s = (-(F.p s).1,-(F.p s).2) /\
      nsq (F.p a) = slen D 0 ^ 2 /\ nsq (F.q b) ≠ slen D 0 ^ 2 /\ H ≠ X:=by
  classical
  obtain ⟨iA,HA,iB,HB,iS,V,V',σ,hSA,hdA,hSB,hdB,hSS,hσ0,hσ1,hHV,hHX⟩:=
    jW D idx aF hnc hd W1 W2 hRun hL1
  have fx : H ∈ (D.tile iA).carrier:=by
    obtain ⟨kk,f,g,hk,hf,-⟩:=id hSA
    rw [← hk]; exact subset_convexHull ℝ _ ⟨kk,rfl⟩
  have nl : H ∈ (D.tile iB).carrier:=by
    obtain ⟨kk,f,g,hk,hf,-⟩:=id hSB
    rw [← hf]; exact subset_convexHull ℝ _ ⟨f,rfl⟩
  obtain ⟨iu,hnvS,hlineS⟩:=aV hSS hσ0 hσ1
  rw [← hHV] at iu hnvS hlineS
  set a : AtV D.toRegionDissection H:=⟨iA,fx⟩
  set b : AtV D.toRegionDissection H:=⟨iB,nl⟩
  set s : AtV D.toRegionDissection H:=⟨iS,iu⟩
  refine ⟨a,b,s,?_⟩
  obtain ⟨kkA,fA,gA,hkA,hfA,hfkA,hgkA,hgfA,hparA,hleftA⟩:=id hSA
  obtain ⟨kk',fl',hk',hp,hq⟩:=af (F.hspec a) ⟨kkA,hkA⟩
  have hpa : Par (F.p a) (av d):=bq hSA kk' fl' hk' hp hq (F.hok a)
  have hca : 0 < crs (F.p a) (F.q a):=ar (F.hok a) (F.hspec a) ⟨kk',hk'⟩
  have oM : kk' = kkA:=(D.tile iA).indep.injective (hk'.trans hkA.symm)
  have hnA : nsq (F.p a) = slen D 0 ^ 2:=by
    have hp' : Par (ad ((D.tile iA).pts (bJ kk' fl') - H)) (av d):=hp ▸ hpa
    have:=lW (T:=D.tile iA) fl' hk' (W:=HA) (w:=fA) hfA (by rw [oM]; exact hfkA) hp' hparA
    rw [hp,aS,this,hdA]
  obtain ⟨kkB,fB,gB,hkB,hfB,hfkB,hgkB,hgfB,hparB,hleftB⟩:=id hSB
  obtain ⟨kk2,fl2,hk2,hp2,hq2⟩:=af (F.hspec b) ⟨fB,hfB⟩
  have pK : Par (F.q b) (-(av d).1,-(av d).2):=bP hSB kk2 fl2 hk2 hp2 hq2 (F.hok b)
  have hqb : Par (F.q b) d:=by rw [bB] at pK; exact pK
  have hcb : 0 < crs (F.p b) (F.q b):=ar (F.hok b) (F.hspec b) ⟨kk2,hk2⟩
  have oL : kk2 = fB:=(D.tile iB).indep.injective (hk2.trans hfB.symm)
  have hnB : nsq (F.q b) ≠ slen D 0 ^ 2:=by
    have hq' : Par (ad ((D.tile iB).pts (bI kk2 fl2) - H)) d:=hq2 ▸ hqb
    have hHB : Par (ad (HB - H)) d:=fm hparB
    have:=lV (T:=D.tile iB) fl2 hk2 (W:=HB) (w:=kkB) hkB (by rw [oL]; exact Ne.symm hfkB) hq' hHB
    rw [hq2,aS,this,dist_comm]
    exact ip dist_nonneg (bd D 0).le hdB
  obtain ⟨hpS,hqS⟩:=bX s (F.hok s) (F.hloc s) (F.hspec s) hnvS hSS hlineS
  exact ⟨hca,hpa,hcb,hqb,hpS,hqS,hnA,hnB,hHX⟩
def eH (D : CongruentRegionDissection N) {H : aa} {κ : Type} [Fintype κ] (F : ExtFan D.toRegionDissection H κ) (e : V2)
    (u v s : AtV D.toRegionDissection H) : Prop:=
  0 < crs (F.p u) (F.q u) /\ Par (F.q u) (av e) /\ 0 < crs (F.p v) (F.q v) /\ Par (F.p v) e /\
  Par (F.p s) (av e) /\ F.q s = (-(F.p s).1,-(F.p s).2) /\
  ((nsq (F.q u) = slen D 0 ^ 2 /\ nsq (F.p v) ≠ slen D 0 ^ 2) \/ (nsq (F.q u) ≠ slen D 0 ^ 2 /\ nsq (F.p v) = slen D 0 ^ 2))
theorem eH.of_left (D : CongruentRegionDissection N) {H : aa} {κ : Type} [Fintype κ] (F : ExtFan D.toRegionDissection H κ) {d : V2}
    (a b s : AtV D.toRegionDissection H) (h1 : 0 < crs (F.p a) (F.q a)) (h2 : Par (F.q a) (av d)) (h3 : 0 < crs (F.p b) (F.q b))
    (h4 : Par (F.p b) d) (h5 : Par (F.p s) (av d)) (h6 : F.q s = (-(F.p s).1,-(F.p s).2))
    (h7 : nsq (F.q a) = slen D 0 ^ 2) (h8 : nsq (F.p b) ≠ slen D 0 ^ 2) : eH D F d a b s:=
  ⟨h1,h2,h3,h4,h5,h6,Or.inl ⟨h7,h8⟩⟩
theorem eH.of_right (D : CongruentRegionDissection N) {H : aa} {κ : Type} [Fintype κ] (F : ExtFan D.toRegionDissection H κ) {d : V2}
    (a b s : AtV D.toRegionDissection H) (h1 : 0 < crs (F.p a) (F.q a)) (h2 : Par (F.p a) (av d)) (h3 : 0 < crs (F.p b) (F.q b))
    (h4 : Par (F.q b) d) (h5 : Par (F.p s) d) (h6 : F.q s = (-(F.p s).1,-(F.p s).2))
    (h7 : nsq (F.p a) = slen D 0 ^ 2) (h8 : nsq (F.q b) ≠ slen D 0 ^ 2) : eH D F (av d) b a s:=by
  refine ⟨h3,?_,h1,h2,?_,h6,Or.inr ⟨h8,h7⟩⟩
  · rw [bB']; exact h4
  · rw [bB']; exact h5
end Erdos634.Draft.LaczFormal.RG
end
section
open Erdos634.Geometry
namespace Erdos634.Draft.LaczFormal.Graph
variable {N : ℕ}
theorem ah.of_par {T : Tri} {d d' : V2} {A B : aa} (hd : Par d' d) (h : ah T d A B) : ah T d' A B:=by
  obtain ⟨kk,f,g,hk,hf,hfk,hgk,hgf,al,hleft⟩:=h
  obtain ⟨c,hc,hcd⟩:=hd.smul
  refine ⟨kk,f,g,hk,hf,hfk,hgk,hgf,al.trans hd.symm,?_⟩
  rw [hcd]
  unfold crs at hleft ⊢
  try simp only at hleft ⊢
  nlinarith [mul_pos hc hleft]
theorem gb {P Q H : aa} (h : ad (P - H) = ad (Q - H)) : P = Q:=by
  have h1:=congrArg Prod.fst h
  have h2:=congrArg Prod.snd h
  simp only [ad,PiLp.sub_apply] at h1 h2
  apply fj <;> linarith
end Erdos634.Draft.LaczFormal.Graph
end
section
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph
namespace Erdos634.Draft.LaczFormal.RG
variable {N : ℕ}
theorem bh.of_par {D : RegionDissection N} {d d' : V2} {X : aa} (hd : Par d' d) (h : bh D d X) : bh D d' X:=by
  have hn : Par (av d') (av d):=dp hd
  refine ⟨fun i A B σ hS h0 h1=>h.1 i A B σ (ah.of_par hd.symm hS) h0 h1,fun i A B σ hS h0 h1=>?_⟩
  exact h.2 i A B σ (ah.of_par hn.symm hS) h0 h1
theorem ExtFan.corner_of_crs {D : RegionDissection N} {V : aa} {κ : Type} [Fintype κ] (F : ExtFan D V κ) (x : AtV D V)
    (hc : 0 < crs (F.p x) (F.q x)) : ∃ k,(D.tile x.1).pts k = V:=by
  rcases F.hspec x with ⟨k,hk,-⟩ | ⟨-,m',-,-,hq,-⟩
  · exact ⟨k,hk⟩
  · exfalso; rw [hq] at hc; unfold crs at hc; try simp only at hc; nlinarith
end Erdos634.Draft.LaczFormal.RG
end
section
open Erdos634.Geometry
namespace Erdos634.Draft.LaczFormal.Graph
variable {N : ℕ}
theorem js {X A B P : aa} {d : V2} {t0 t1 s : ℝ} (h0 : t0 < s) (h1 : s ≤ t1)
    (hA : ad (A - X) = (t0 * d.1,t0 * d.2)) (hB : ad (B - X) = (t1 * d.1,t1 * d.2))
    (hP : ad (P - X) = (s * d.1,s * d.2)) :
    P = A + ((s - t0) / (t1 - t0)) • (B - A):=by
  have hne : t1 - t0 ≠ 0:=by intro h; linarith
  apply gb (H:=X)
  have a1:=congrArg Prod.fst hA
  have a2:=congrArg Prod.snd hA
  have b1:=congrArg Prod.fst hB
  have b2:=congrArg Prod.snd hB
  simp only [ad,PiLp.sub_apply] at a1 a2 b1 b2 hP ⊢
  rw [hP]
  ext <;> simp only [PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul] <;> field_simp <;> nlinarith [a1,a2,b1,b2]
theorem jh {d d' : V2} (al : Par d' d) {X X' H : aa} {T T' : ℝ} (hT : 0 < T) (hT' : 0 < T')
    (h1 : ad (H - X) = (T * d.1,T * d.2)) (h2 : ad (H - X') = (T' * d'.1,T' * d'.2)) :
    X = X' \/ (0 < T - T' * (Classical.choose al.smul) /\ ad (X' - X) = ((T - T' * (Classical.choose al.smul)) * d.1,(T - T' * (Classical.choose al.smul)) * d.2)) \/
      (0 < T' - T / (Classical.choose al.smul) /\ ad (X - X') = ((T' - T / (Classical.choose al.smul)) * d'.1,(T' - T / (Classical.choose al.smul)) * d'.2)):=by
  obtain ⟨hc,hcd⟩:=Classical.choose_spec al.smul
  set c:=Classical.choose al.smul
  have hd1 : d'.1 = c * d.1:=by rw [hcd]
  have hd2 : d'.2 = c * d.2:=by rw [hcd]
  have e1:=congrArg Prod.fst h1
  have e2:=congrArg Prod.snd h1
  have f1:=congrArg Prod.fst h2
  have f2:=congrArg Prod.snd h2
  simp only [ad,PiLp.sub_apply] at e1 e2 f1 f2
  rcases lt_trichotomy (T - T' * c) 0 with hlt | heq | hgt
  · right; right
    have ag : 0 < T' - T / c:=by
      have : T / c < T':=by rw [div_lt_iff₀ hc]; linarith
      linarith
    refine ⟨ag,?_⟩
    simp only [ad,PiLp.sub_apply]
    have nU : c ≠ 0:=hc.ne'
    ext
    · show X 0 - X' 0 = (T' - T / c) * d'.1
      rw [hd1]; field_simp; nlinarith [e1,f1,hd1]
    · show X 1 - X' 1 = (T' - T / c) * d'.2
      rw [hd2]; field_simp; nlinarith [e2,f2,hd2]
  · left
    have : T = T' * c:=by linarith
    apply gb (H:=H)
    simp only [ad,PiLp.sub_apply]
    rw [hd1] at f1; rw [hd2] at f2
    rw [this] at e1 e2
    ext
    · show X 0 - H 0 = X' 0 - H 0
      nlinarith [e1,f1]
    · show X 1 - H 1 = X' 1 - H 1
      nlinarith [e2,f2]
  · right; left
    refine ⟨hgt,?_⟩
    simp only [ad,PiLp.sub_apply]
    ext
    · show X' 0 - X 0 = (T - T' * c) * d.1
      rw [hd1] at f1; nlinarith [e1,f1]
    · show X' 1 - X 1 = (T - T' * c) * d.2
      rw [hd2] at f2; nlinarith [e2,f2]
theorem mN {u v : V2} (h : Par (av u) (av v)) : Par u v:=by
  have:=dp h
  rwa [bB,bB] at this
end Erdos634.Draft.LaczFormal.Graph
end
section
open Erdos634.Geometry Erdos634.RegionDissection
namespace Erdos634.Draft.LaczFormal.RG
variable {N : ℕ}
noncomputable def cnt (D : CongruentRegionDissection N) (idx : Fin N->Equiv.Perm (Fin 3)) (P : aa) (l : Fin 3) : ℕ:=
  (Finset.univ.filter (fun p : Fin N × Fin 3=>(D.tile p.1).pts p.2 = P /\ idx p.1 p.2 = l)).card
theorem lq (D : CongruentRegionDissection N) (idx : Fin N->Equiv.Perm (Fin 3)) (P : aa)
    (g : Fin 3->ℝ) :
    ∑ i,∑ v,(if (D.tile i).pts v = P then g (idx i v) else 0) = ∑ l,(cnt D idx P l : ℝ) * g l:=by
  have h1 : ∀ l,(cnt D idx P l : ℝ) * g l = ∑ p : Fin N × Fin 3,
      (if (D.tile p.1).pts p.2 = P /\ idx p.1 p.2 = l then g l else 0):=by
    intro l
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,cnt]
  calc ∑ i,∑ v,(if (D.tile i).pts v = P then g (idx i v) else 0)
      = ∑ p : Fin N × Fin 3,(if (D.tile p.1).pts p.2 = P then g (idx p.1 p.2) else 0):=
        by rw [Fintype.sum_prod_type]
    _ = ∑ p : Fin N × Fin 3,∑ l,(if (D.tile p.1).pts p.2 = P /\ idx p.1 p.2 = l then g l else 0):=by
        refine Finset.sum_congr rfl (fun p _=>?_)
        by_cases hp : (D.tile p.1).pts p.2 = P
        · simp only [hp,true_and,if_true]
          rw [Finset.sum_ite_eq]; simp
        · simp [hp]
    _ = ∑ l,∑ p : Fin N × Fin 3,(if (D.tile p.1).pts p.2 = P /\ idx p.1 p.2 = l then g l else 0):=
        Finset.sum_comm
    _ = ∑ l,(cnt D idx P l : ℝ) * g l:=by simp_rw [h1]
end Erdos634.Draft.LaczFormal.RG
end
section
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph
namespace Erdos634.Draft.LaczFormal.RG
variable {N : ℕ}
theorem dO' {D : RegionDissection N} {d : V2} {X Y : aa} {L : List (Fin N × aa × aa)}
    (W : WalkT D d X Y L) {T : ℝ} (hT : ad (Y - X) = (T * d.1,T * d.2)) (hd : d ≠ 0) :
    ∀ s : ℝ,0 < s->s ≤ T->∃ e ∈ L,∃ t0 t1 : ℝ,ad (e.2.1 - X) = (t0 * d.1,t0 * d.2) /\
      ad (e.2.2 - X) = (t1 * d.1,t1 * d.2) /\ t0 < s /\ s ≤ t1:=by
  induction W generalizing T with
  | nil X => 
    intro s hs hsT
    exfalso
    have h1 : T * d.1 = 0:=by have:=congrArg Prod.fst hT; simpa [ad] using this.symm
    have h2 : T * d.2 = 0:=by have:=congrArg Prod.snd hT; simpa [ad] using this.symm
    have hT0 : T = 0:=by
      by_contra hne
      exact hd (Prod.ext ((mul_eq_zero.mp h1).resolve_left hne) ((mul_eq_zero.mp h2).resolve_left hne))
    linarith
  | @cons i X X' Y L hS W ih => 
    intro s hs hsT
    obtain ⟨-,-,-,-,-,-,-,-,al,-⟩:=id hS
    obtain ⟨c,hc,hcw⟩:=al.smul
    by_cases hsc : s ≤ c
    · exact ⟨(i,X,X'),List.mem_cons_self ..,0,c,by unfold ad; ext <;> simp,hcw,hs,hsc⟩
    · push_neg at hsc
      have hT' : ad (Y - X') = ((T - c) * d.1,(T - c) * d.2):=by
        have : ad (Y - X') = ((ad (Y - X)).1 - (ad (X' - X)).1,(ad (Y - X)).2 - (ad (X' - X)).2):=by
          unfold ad; ext <;> simp
        rw [this,hT,hcw]; ext <;> simp <;> ring
      obtain ⟨e,he,t0,t1,h0,h1,h2,h3⟩:=ih hT' (s - c) (by linarith) (by linarith)
      refine ⟨e,List.mem_cons_of_mem _ he,t0 + c,t1 + c,?_,?_,by linarith,by linarith⟩
      · have : ad (e.2.1 - X) = ((ad (e.2.1 - X')).1 + (ad (X' - X)).1,(ad (e.2.1 - X')).2 + (ad (X' - X)).2):=by
          unfold ad; ext <;> simp
        rw [this,h0,hcw]; ext <;> simp <;> ring
      · have : ad (e.2.2 - X) = ((ad (e.2.2 - X')).1 + (ad (X' - X)).1,(ad (e.2.2 - X')).2 + (ad (X' - X)).2):=by
          unfold ad; ext <;> simp
        rw [this,h1,hcw]; ext <;> simp <;> ring
theorem dP' {D : RegionDissection N} {d : V2} {X Y : aa} {L : List (Fin N × aa × aa)}
    (W : WalkR D d X Y L) {T : ℝ} (hT : ad (Y - X) = (T * d.1,T * d.2)) (hd : d ≠ 0) :
    ∀ s : ℝ,0 < s->s ≤ T->∃ e ∈ L,∃ t0 t1 : ℝ,ad (e.2.1 - X) = (t0 * d.1,t0 * d.2) /\
      ad (e.2.2 - X) = (t1 * d.1,t1 * d.2) /\ t0 < s /\ s ≤ t1:=by
  induction W generalizing T with
  | nil X => 
    intro s hs hsT
    exfalso
    have h1 : T * d.1 = 0:=by have:=congrArg Prod.fst hT; simpa [ad] using this.symm
    have h2 : T * d.2 = 0:=by have:=congrArg Prod.snd hT; simpa [ad] using this.symm
    have hT0 : T = 0:=by
      by_contra hne
      exact hd (Prod.ext ((mul_eq_zero.mp h1).resolve_left hne) ((mul_eq_zero.mp h2).resolve_left hne))
    linarith
  | @cons i X X' Y L hS W ih => 
    intro s hs hsT
    obtain ⟨-,-,-,-,-,-,-,-,al,-⟩:=id hS
    obtain ⟨c,hc,hcw⟩:=al.smul
    have h1 : ad (X' - X) = (c * d.1,c * d.2):=by
      have : ad (X' - X) = (-(ad (X - X')).1,-(ad (X - X')).2):=by
        unfold ad; ext <;> simp
      rw [this,hcw]; unfold av; ext <;> simp
    by_cases hsc : s ≤ c
    · exact ⟨(i,X,X'),List.mem_cons_self ..,0,c,by unfold ad; ext <;> simp,h1,hs,hsc⟩
    · push_neg at hsc
      have hT' : ad (Y - X') = ((T - c) * d.1,(T - c) * d.2):=by
        have : ad (Y - X') = ((ad (Y - X)).1 - (ad (X' - X)).1,(ad (Y - X)).2 - (ad (X' - X)).2):=by
          unfold ad; ext <;> simp
        rw [this,hT,h1]; ext <;> simp <;> ring
      obtain ⟨e,he,t0,t1,h0,h1',h2,h3⟩:=ih hT' (s - c) (by linarith) (by linarith)
      refine ⟨e,List.mem_cons_of_mem _ he,t0 + c,t1 + c,?_,?_,by linarith,by linarith⟩
      · have : ad (e.2.1 - X) = ((ad (e.2.1 - X')).1 + (ad (X' - X)).1,(ad (e.2.1 - X')).2 + (ad (X' - X)).2):=by
          unfold ad; ext <;> simp
        rw [this,h0,h1]; ext <;> simp <;> ring
      · have : ad (e.2.2 - X) = ((ad (e.2.2 - X')).1 + (ad (X' - X)).1,(ad (e.2.2 - X')).2 + (ad (X' - X)).2):=by
          unfold ad; ext <;> simp
        rw [this,h1',h1]; ext <;> simp <;> ring
theorem gC {D : RegionDissection N} {d : V2} (hd : d ≠ 0) {X H X' : aa} {L : List (Fin N × aa × aa)}
    (W : WalkT D d X H L) {T s : ℝ} (hT : ad (H - X) = (T * d.1,T * d.2)) (hs0 : 0 < s) (hsT : s ≤ T)
    (hX' : ad (X' - X) = (s * d.1,s * d.2)) (hnb : bh D d X') : False:=by
  obtain ⟨e,he,t0,t1,h0,h1,h2,h3⟩:=dO' W hT hd s hs0 hsT
  have hS:=bw W e he
  have hne : t0 < t1:=lt_of_lt_of_le h2 h3
  have hσ0 : 0 < (s - t0) / (t1 - t0):=div_pos (by linarith) (by linarith)
  have hσ1 : (s - t0) / (t1 - t0) ≤ 1:=by rw [div_le_one (by linarith)]; linarith
  exact hnb.1 e.1 e.2.1 e.2.2 _ hS hσ0 hσ1 (js h2 h3 h0 h1 hX')
theorem gD {D : RegionDissection N} {d : V2} (hd : d ≠ 0) {X H X' : aa} {L : List (Fin N × aa × aa)}
    (W : WalkR D d X H L) {T s : ℝ} (hT : ad (H - X) = (T * d.1,T * d.2)) (hs0 : 0 < s) (hsT : s ≤ T)
    (hX' : ad (X' - X) = (s * d.1,s * d.2)) (hnb : bh D d X') : False:=by
  obtain ⟨e,he,t0,t1,h0,h1,h2,h3⟩:=dP' W hT hd s hs0 hsT
  have hS:=ba W e he
  have hne : t0 < t1:=lt_of_lt_of_le h2 h3
  have hσ0 : 0 < (s - t0) / (t1 - t0):=div_pos (by linarith) (by linarith)
  have hσ1 : (s - t0) / (t1 - t0) ≤ 1:=by rw [div_le_one (by linarith)]; linarith
  exact hnb.2 e.1 e.2.2 e.2.1 _ hS hσ0 hσ1 (js h2 h3 h0 h1 hX')
theorem nF {D : RegionDissection N} {d d' : V2} (hd : d ≠ 0) (al : Par d' d) {X X' H : aa}
    {P P' : List (Fin N × aa × aa)} (W : WalkT D d X H P) (hP : P ≠ []) (W' : WalkT D d' X' H P') (hP' : P' ≠ [])
    (hnb : bh D d X) (hnb' : bh D d' X') : X = X':=by
  obtain ⟨T,-,hT,hTp⟩:=bv W
  obtain ⟨T',-,hT',hTp'⟩:=bv W'
  rcases jh al (hTp hP) (hTp' hP') hT hT' with h | ⟨ag,hX'⟩ | ⟨ag,hX⟩
  · exact h
  · exact (gC hd W hT ag (by
      have:=Classical.choose_spec al.smul
      have : 0 < T' * Classical.choose al.smul:=mul_pos (hTp' hP') this.1
      linarith) hX' (bh.of_par al.symm hnb')).elim
  · exact (gC al.ne_left W' hT' ag (by
      have:=Classical.choose_spec al.smul
      have : 0 < T / Classical.choose al.smul:=div_pos (hTp hP) this.1
      linarith) hX (bh.of_par al hnb)).elim
theorem nG {D : RegionDissection N} {d d' : V2} (hd : d ≠ 0) (al : Par d' d) {X X' H : aa}
    {P P' : List (Fin N × aa × aa)} (W : WalkR D d X H P) (hP : P ≠ []) (W' : WalkR D d' X' H P') (hP' : P' ≠ [])
    (hnb : bh D d X) (hnb' : bh D d' X') : X = X':=by
  obtain ⟨T,-,hT,hTp⟩:=bx W
  obtain ⟨T',-,hT',hTp'⟩:=bx W'
  rcases jh al (hTp hP) (hTp' hP') hT hT' with h | ⟨ag,hX'⟩ | ⟨ag,hX⟩
  · exact h
  · exact (gD hd W hT ag (by
      have:=Classical.choose_spec al.smul
      have : 0 < T' * Classical.choose al.smul:=mul_pos (hTp' hP') this.1
      linarith) hX' (bh.of_par al.symm hnb')).elim
  · exact (gD al.ne_left W' hT' ag (by
      have:=Classical.choose_spec al.smul
      have : 0 < T / Classical.choose al.smul:=div_pos (hTp hP) this.1
      linarith) hX (bh.of_par al hnb)).elim
theorem cl {D : RegionDissection N} {V : aa} {κ : Type} [Fintype κ] (F : ExtFan D V κ) {s1 s2 a : AtV D V}
    (h1 : F.q s1 = (-(F.p s1).1,-(F.p s1).2)) (h2 : F.q s2 = (-(F.p s2).1,-(F.p s2).2))
    (ha : 0 < crs (F.p a) (F.q a)) : s1 = s2:=by
  classical
  by_contra hne
  have rx : a ≠ s1:=by
    rintro rfl; rw [h1] at ha; unfold crs at ha; simp at ha; linarith
  have rv : a ≠ s2:=by
    rintro rfl; rw [h2] at ha; unfold crs at ha; simp at ha; linarith
  have w1 : wd (F.p s1) (F.q s1) = Real.pi:=by rw [h1]; exact aN (F.hok s1).ne_p
  have w2 : wd (F.p s2) (F.q s2) = Real.pi:=by rw [h2]; exact aN (F.hok s2).ne_p
  have hsum:=F.hsum
  have lZ : 0 ≤ ∑ j,wd (F.pe j) (F.qe j):=Finset.sum_nonneg (fun j _=>(cc (F.hokE j)).le)
  have h3 : wd (F.p s1) (F.q s1) + wd (F.p s2) (F.q s2) + wd (F.p a) (F.q a) ≤ ∑ x,wd (F.p x) (F.q x):=by
    have aE : ({s1,s2,a} : Fs (AtV D V)) ⊆ Finset.univ:=Finset.subset_univ _
    have:=Finset.sum_le_sum_of_subset_of_nonneg (f:=fun x=>wd (F.p x) (F.q x)) aE
      (fun x _ _=>(cc (F.hok x)).le)
    rw [Finset.sum_insert (by simp [hne,Ne.symm rx]),Finset.sum_pair (Ne.symm rv)] at this
    linarith
  have:=cc (F.hok a)
  linarith
theorem fX {D : RegionDissection N} {V : aa} {κ : Type} [Fintype κ] (F : ExtFan D V κ) {x y : AtV D V}
    (hx : 0 < crs (F.p x) (F.q x)) (hy : 0 < crs (F.p y) (F.q y)) (al : Par (F.p x) (F.p y)) : x = y:=by
  classical
  by_contra hne
  obtain ⟨δx,hδx,Hx⟩:=cA (F.hok x)
  obtain ⟨δy,hδy,Hy⟩:=cA (F.hok y)
  obtain ⟨c,hc,hcd⟩:=al.smul
  set ε:=min δx δy / 2 with hε
  have hε0 : 0 < ε:=by positivity
  have hεx : ε < δx:=by have:=min_le_left δx δy; linarith
  have hεy : ε < δy:=by have:=min_le_right δx δy; linarith
  have hzx:=Hx ε hε0 hεx
  have hzy:=Hy ε hε0 hεy
  have qJ : bu (F.p x) ε = (c * (bu (F.p y) ε).1,c * (bu (F.p y) ε).2):=by
    unfold bu; rw [hcd]; ext <;> simp <;> ring
  rw [qJ] at hzx
  have hzy':=(gk hc hzy)
  exact F.disj_all (o1:=Sum.inl x) (o2:=Sum.inl y) (fun h=>hne (Sum.inl.inj h)) _ ⟨by simpa using hzx,by simpa using hzy'⟩
theorem dG (D : RegionDissection N) (a : ℝ) {X H : aa} (h : cN D a X H) : ∃ i k,(D.tile i).pts k = H:=by
  obtain ⟨d,Y,L1,L2,hd,hnb,W1,W2,hL1,hL2,-,-,ki⟩:=h
  rcases ki with ⟨⟨L',e,L'',di,-,-,-,hH⟩,-⟩ | ⟨⟨L',e,L'',di,-,-,-,hH⟩,-⟩
  · have ay : e ∈ L1:=by rw [di]; exact List.mem_append_right _ (List.mem_cons_self ..)
    obtain ⟨kk,f,g,hk,-⟩:=bw W1 e ay
    exact ⟨e.1,kk,hH ▸ hk⟩
  · have ay : e ∈ L2:=by rw [di]; exact List.mem_append_right _ (List.mem_cons_self ..)
    obtain ⟨kk,f,g,hk,hf,-⟩:=ba W2 e ay
    exact ⟨e.1,f,hH ▸ hf⟩
def oq (D : CongruentRegionDissection N) {H : aa} {κ : Type} [Fintype κ] (F : ExtFan D.toRegionDissection H κ) (d : V2)
    (a b s : AtV D.toRegionDissection H) : Prop:=
  0 < crs (F.p a) (F.q a) /\ Par (F.q a) (av d) /\ 0 < crs (F.p b) (F.q b) /\ Par (F.p b) d /\
    Par (F.p s) (av d) /\ F.q s = (-(F.p s).1,-(F.p s).2) /\ nsq (F.q a) = slen D 0 ^ 2 /\ nsq (F.p b) ≠ slen D 0 ^ 2
def nD (D : CongruentRegionDissection N) {H : aa} {κ : Type} [Fintype κ] (F : ExtFan D.toRegionDissection H κ) (d : V2)
    (a b s : AtV D.toRegionDissection H) : Prop:=
  0 < crs (F.p a) (F.q a) /\ Par (F.p a) (av d) /\ 0 < crs (F.p b) (F.q b) /\ Par (F.q b) d /\
    Par (F.p s) d /\ F.q s = (-(F.p s).1,-(F.p s).2) /\ nsq (F.p a) = slen D 0 ^ 2 /\ nsq (F.q b) ≠ slen D 0 ^ 2
theorem eA (D : CongruentRegionDissection N) (idx : Fin N->Equiv.Perm (Fin 3))
    (aF : ∀ i k k',dist ((D.tile i).pts k) ((D.tile i).pts k') = dist (D.model.pts (idx i k)) (D.model.pts (idx i k')))
    (hnc : NotComb (slen D 0) (slen D 1) (slen D 2)) {X H : aa} (h : cN D.toRegionDissection (slen D 0) X H)
    {κ : Type} [Fintype κ] (F : ExtFan D.toRegionDissection H κ) :
    ∃ d : V2,d ≠ 0 /\ bh D.toRegionDissection d X /\
      ((∃ P,WalkT D.toRegionDissection d X H P /\ P ≠ [] /\ ∃ a b s,oq D F d a b s) \/
       (∃ P,WalkR D.toRegionDissection d X H P /\ P ≠ [] /\ ∃ a b s,nD D F d a b s)):=by
  obtain ⟨d,Y,L1,L2,hd,hnb,W1,W2,hL1,hL2,-,-,ki⟩:=h
  refine ⟨d,hd,hnb,?_⟩
  rcases ki with ⟨hRun,hR2⟩ | ⟨hRun,hL1'⟩
  · left
    have nz:=hRun
    obtain ⟨L',e,L'',di,hL'ne,-,-,hH⟩:=hRun
    obtain ⟨fw,-⟩:=eU W1 di
    refine ⟨L',hH ▸ fw,hL'ne,?_⟩
    obtain ⟨a,b,s,h1,h2,h3,h4,h5,h6,h7,h8,-⟩:=
      fC D idx aF hnc hd W1 W2 nz hR2 F
    exact ⟨a,b,s,h1,h2,h3,h4,h5,h6,h7,h8⟩
  · right
    have nz:=hRun
    obtain ⟨L',e,L'',di,hL'ne,-,-,hH⟩:=hRun
    obtain ⟨fw,-⟩:=eV W2 di
    refine ⟨L',hH ▸ fw,hL'ne,?_⟩
    obtain ⟨a,b,s,h1,h2,h3,h4,h5,h6,h7,h8,-⟩:=
      eT D idx aF hnc hd W1 W2 nz hL1' F
    exact ⟨a,b,s,h1,h2,h3,h4,h5,h6,h7,h8⟩
theorem dV (D : CongruentRegionDissection N) {H : aa} {κ : Type} [Fintype κ] (F : ExtFan D.toRegionDissection H κ)
    {d d' : V2} {a b s a' b' s' : AtV D.toRegionDissection H} (hl : oq D F d a b s) (hr : nD D F d' a' b' s') : False:=by
  obtain ⟨hca,hqa,hcb,hpb,hps,hqs,hna,hnb⟩:=hl
  obtain ⟨hca',hpa',hcb',hqb',hps',hqs',hna',hnb'⟩:=hr
  have hss : s = s':=cl F hqs hqs' hca
  subst hss
  have h1 : Par d' (av d):=hps'.symm.trans hps
  have h2 : Par (av d') d:=by
    have:=dp h1
    rwa [bB] at this
  have h3 : Par (F.p a') (F.p b):=hpa'.trans (h2.trans hpb.symm)
  have hab : a' = b:=fX F hca' hcb h3
  subst hab
  exact hnb hna'
theorem lo (D : CongruentRegionDissection N) [HasFansC D.toRegionDissection] (idx : Fin N->Equiv.Perm (Fin 3))
    (aF : ∀ i k k',dist ((D.tile i).pts k) ((D.tile i).pts k') = dist (D.model.pts (idx i k)) (D.model.pts (idx i k')))
    (hnc : NotComb (slen D 0) (slen D 1) (slen D 2)) {X X' H : aa}
    (h1 : cN D.toRegionDissection (slen D 0) X H) (h2 : cN D.toRegionDissection (slen D 0) X' H) : X = X':=by
  classical
  obtain ⟨κ,_,⟨F⟩⟩:=HasFansC.fans (D:=D.toRegionDissection) H (dG _ _ h1)
  obtain ⟨d1,hd1,nb1,c1⟩:=eA D idx aF hnc h1 F
  obtain ⟨d2,hd2,nb2,c2⟩:=eA D idx aF hnc h2 F
  rcases c1 with ⟨P,W,hP,a,b,s,hf⟩ | ⟨P,W,hP,a,b,s,hf⟩ <;>
  rcases c2 with ⟨P',W',hP',a',b',s',hf'⟩ | ⟨P',W',hP',a',b',s',hf'⟩
  ·
    have hss : s = s':=cl F hf.2.2.2.2.2.1 hf'.2.2.2.2.2.1 hf.1
    subst hss
    have al : Par d2 d1:=mN (hf'.2.2.2.2.1.symm.trans hf.2.2.2.2.1)
    exact nF hd1 al W hP W' hP' nb1 nb2
  · exact (dV D F hf hf').elim
  · exact (dV D F hf' hf).elim
  ·
    have hss : s = s':=cl F hf.2.2.2.2.2.1 hf'.2.2.2.2.2.1 hf.1
    subst hss
    have al : Par d2 d1:=hf'.2.2.2.2.1.symm.trans hf.2.2.2.2.1
    exact nG hd1 al W hP W' hP' nb1 nb2
end Erdos634.Draft.LaczFormal.RG
end
section
open scoped Classical
open Erdos634.Geometry Erdos634.KConj
namespace Erdos634.Draft.LaczFormal.Graph
variable {N : ℕ}
theorem es {T : Tri} {k : Fin 3} {H : aa} (h : T.pts k = H) : H ∈ T.carrier:=
  h ▸ subset_convexHull ℝ _ ⟨k,rfl⟩
end Erdos634.Draft.LaczFormal.Graph
end
section
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph
namespace Erdos634.Draft.LaczFormal.RG
variable {N : ℕ}
open scoped Classical
open Erdos634.Geometry Erdos634.KConj
noncomputable def Strn (D : RegionDissection N) (H : aa) : Fs (Fin N):=
  Finset.univ.filter (fun i=>H ∈ (D.tile i).carrier /\ ∀ k,(D.tile i).pts k ≠ H)
noncomputable def Corn (D : RegionDissection N) (H : aa) : Fs (Fin N):=
  Finset.univ.filter (fun i=>∃ k,(D.tile i).pts k = H)
theorem mi (D : CongruentRegionDissection N) (idx : Fin N->Equiv.Perm (Fin 3))
    (hidxA : ∀ i v,D.model.angleAt (idx i v) = (D.tile i).angleAt v) (P : aa) :
    ∑ l,(cnt D idx P l : ℝ) * D.model.angleAt l = ∑ i,vc (D.tile i) P:=by
  rw [← lq D idx P D.model.angleAt]
  refine Finset.sum_congr rfl (fun i _=>?_)
  unfold vc
  refine Finset.sum_congr rfl (fun v _=>?_)
  split_ifs
  · exact hidxA i v
  · rfl
theorem kl (D : CongruentRegionDissection N) (idx : Fin N->Equiv.Perm (Fin 3)) (H : aa) :
    (Corn D.toRegionDissection H).card = ∑ l,cnt D idx H l:=by
  classical
  let P : Fs (Fin N × Fin 3):=Finset.univ.filter (fun p=>(D.tile p.1).pts p.2 = H)
  have h1 : (Corn D.toRegionDissection H).card = P.card:=by
    have kE : P.image Prod.fst = Corn D.toRegionDissection H:=by
      ext i
      simp only [Finset.mem_image,P,Corn,Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨⟨j,k⟩,hk,rfl⟩; exact ⟨k,hk⟩
      · rintro ⟨k,hk⟩; exact ⟨(i,k),hk,rfl⟩
    rw [← kE,Finset.card_image_of_injOn]
    rintro ⟨i,k⟩ hp ⟨i',k'⟩ hp' he
    simp only [Finset.coe_filter,Finset.mem_univ,true_and,Set.mem_setOf_eq,P] at hp hp'
    simp only at he
    subst he
    have : k = k':=(D.tile i).indep.injective (hp.trans hp'.symm)
    rw [this]
  have h2 : P.card = ∑ l,cnt D idx H l:=by
    have:=Finset.card_eq_sum_card_fiberwise (s:=P) (t:=Finset.univ) (f:=fun p : Fin N × Fin 3=>idx p.1 p.2)
      (fun _ _=>Finset.mem_univ _)
    rw [this]
    refine Finset.sum_congr rfl (fun l _=>?_)
    unfold cnt
    congr 1
    ext p
    simp [P,and_comm]
  rw [h1,h2]
theorem ls (D : RegionDissection N) (H : aa) :
    Fintype.card (AtV D H) = (Corn D H).card + (Strn D H).card:=by
  classical
  have h0 : Fintype.card (AtV D H) = (Finset.univ.filter (fun i=>H ∈ (D.tile i).carrier)).card:=by
    exact Fintype.card_subtype (fun i=>H ∈ (D.tile i).carrier)
  rw [h0,← Finset.card_filter_add_card_filter_not (s:=Finset.univ.filter (fun i=>H ∈ (D.tile i).carrier))
    (fun i=>∃ k,(D.tile i).pts k = H)]
  congr 2
  · ext i
    simp only [Corn,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨-,h⟩; exact h
    · rintro ⟨k,hk⟩; exact ⟨es hk,k,hk⟩
  · ext i
    simp only [Strn,Finset.mem_filter,Finset.mem_univ,true_and,not_exists]
theorem cr (D : CongruentRegionDissection N) (idx : Fin N->Equiv.Perm (Fin 3))
    (hidxA : ∀ i v,D.model.angleAt (idx i v) = (D.tile i).angleAt v) {H : aa} {κ : Type} [Fintype κ]
    (F : ExtFan D.toRegionDissection H κ) :
    ∑ l,(cnt D idx H l : ℝ) * D.model.angleAt l + Real.pi * (Strn D.toRegionDissection H).card +
      ∑ j,wd (F.pe j) (F.qe j) = 2 * Real.pi:=by
  classical
  have hsum:=F.hsum
  set g : Fin N->ℝ:=fun i=>vc (D.tile i) H + if i ∈ Strn D.toRegionDissection H then Real.pi else 0 with hg
  have per : ∀ x : AtV D.toRegionDissection H,wd (F.p x) (F.q x) = g x.1:=by
    intro x
    rcases F.hspec x with ⟨k,hk,-⟩ | ⟨hnv,m,-,-,hq,-⟩
    · have hloc : (D.tile x.1).localAngle H = vc (D.tile x.1) H:=by
        have e:=kn (D.tile x.1) k
        rw [hk] at e; exact e.symm
      have hnS : x.1 ∉ Strn D.toRegionDissection H:=by
        simp only [Strn,Finset.mem_filter,Finset.mem_univ,true_and,not_and,not_forall,not_not]
        intro _; exact ⟨k,hk⟩
      rw [F.hwd x,hloc,hg]
      simp [hnS]
    · have hvc : vc (D.tile x.1) H = 0:=eI _ _ (fun v h=>hnv v h.symm)
      have hS : x.1 ∈ Strn D.toRegionDissection H:=by
        simp only [Strn,Finset.mem_filter,Finset.mem_univ,true_and]
        exact ⟨x.2,hnv⟩
      have hw : wd (F.p x) (F.q x) = Real.pi:=by rw [hq]; exact aN (F.hok x).ne_p
      rw [hw,hg]
      simp [hvc,hS]
  have h1 : ∑ x : AtV D.toRegionDissection H,wd (F.p x) (F.q x) = ∑ i,g i:=by
    calc ∑ x : AtV D.toRegionDissection H,wd (F.p x) (F.q x) = ∑ x : AtV D.toRegionDissection H,g x.1:=
          Finset.sum_congr rfl (fun x _=>per x)
      _ = ∑ i ∈ Finset.univ.filter (fun i=>H ∈ (D.tile i).carrier),g i:=by
          symm
          exact Finset.sum_subtype (Finset.univ.filter (fun i=>H ∈ (D.tile i).carrier)) (by simp)
            (fun i=>g i)
      _ = ∑ i,g i:=by
          rw [Finset.sum_filter_of_ne]
          intro i _ hne
          by_contra hnm
          apply hne
          have hvc : vc (D.tile i) H = 0:=eI _ _ (fun v h=>hnm (es h.symm))
          have hS : i ∉ Strn D.toRegionDissection H:=fun h=>hnm (by simp [Strn] at h; exact h.1)
          simp [hg,hvc,hS]
  have h2 : ∑ i,g i = ∑ i,vc (D.tile i) H + Real.pi * (Strn D.toRegionDissection H).card:=by
    rw [hg]; simp only
    rw [Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,mul_comm]
  rw [mi D idx hidxA H,← h2,← h1]
  exact hsum
theorem dF (D : CongruentRegionDissection N) (idx : Fin N->Equiv.Perm (Fin 3))
    (hidxA : ∀ i v,D.model.angleAt (idx i v) = (D.tile i).angleAt v) {H : aa} {κ : Type} [Fintype κ]
    (F : ExtFan D.toRegionDissection H κ) (ak : IsEmpty κ) :
    ∑ l,(cnt D idx H l : ℝ) * D.model.angleAt l + Real.pi * (Strn D.toRegionDissection H).card = 2 * Real.pi:=by
  have h:=cr D idx hidxA F
  have hv : ∑ j,wd (F.pe j) (F.qe j) = 0:=by haveI:=ak; simp
  rw [hv,add_zero] at h
  exact h
theorem lh (D : CongruentRegionDissection N) (idx : Fin N->Equiv.Perm (Fin 3))
    (hidxA : ∀ i v,D.model.angleAt (idx i v) = (D.tile i).angleAt v) {H : aa} {κ : Type} [Fintype κ]
    (F : ExtFan D.toRegionDissection H κ) (ak : IsEmpty κ) {s a : AtV D.toRegionDissection H}
    (hs : F.q s = (-(F.p s).1,-(F.p s).2)) (ha : 0 < crs (F.p a) (F.q a)) :
    (Strn D.toRegionDissection H).card = 1 /\ ∑ l,(cnt D idx H l : ℝ) * D.model.angleAt l = Real.pi /\
      Fintype.card (AtV D.toRegionDissection H) = 1 + ∑ l,cnt D idx H l:=by
  classical
  have pG : s.1 ∈ Strn D.toRegionDissection H:=by
    rcases F.hspec s with ⟨k,hk,-⟩ | ⟨hnv,m,-⟩
    · exfalso
      have hc:=ar (F.hok s) (F.hspec s) ⟨k,hk⟩
      rw [hs] at hc; unfold crs at hc; simp at hc; linarith
    · simp only [Strn,Finset.mem_filter,Finset.mem_univ,true_and]; exact ⟨s.2,hnv⟩
  have lQ : (Strn D.toRegionDissection H).card = 1:=by
    rw [Finset.card_eq_one]
    refine ⟨s.1,?_⟩
    ext j
    simp only [Finset.mem_singleton]
    constructor
    · intro hj
      simp only [Strn,Finset.mem_filter,Finset.mem_univ,true_and] at hj
      obtain ⟨hjm,hnv⟩:=hj
      rcases F.hspec ⟨j,hjm⟩ with ⟨k,hk,-⟩ | ⟨-,m,-,-,hq,-⟩
      · exact absurd hk (hnv k)
      · exact congrArg Subtype.val (cl F hq hs ha)
    · rintro rfl; exact pG
  have hsum:=dF D idx hidxA F ak
  rw [lQ] at hsum
  refine ⟨lQ,by push_cast at hsum; linarith,?_⟩
  rw [ls,kl D idx H,lQ]; ring
end Erdos634.Draft.LaczFormal.RG
end
section
open scoped Classical
namespace Erdos634.Draft.LaczFormal.Graph
def cx (u : V2) : ℂ:=⟨u.1,u.2⟩
theorem jH {u : V2} (h : u ≠ 0) : cx u ≠ 0:=by
  intro h0
  apply h
  have h1:=congrArg Complex.re h0
  have h2:=congrArg Complex.im h0
  simp [cx] at h1 h2
  exact Prod.ext h1 h2
theorem mA (u v : ℕ->V2) (hu : ∀ j,u j ≠ 0) (al : ∀ j,Par (u (j + 1)) (v j)) (m : ℕ) :
    ∃ r : ℝ,0 < r /\ cx (u m) = (r : ℂ) * Complex.exp (((∑ j ∈ Finset.range m,wd (u j) (v j) : ℝ) : ℂ) * Complex.I) * cx (u 0):=by
  induction m with
  | zero => exact ⟨1,one_pos,by simp⟩
  | succ m ih => 
    obtain ⟨r,hr,hrm⟩:=ih
    obtain ⟨c,hc,hcv⟩:=(al m).smul
    set W : ℂ:=⟨dt (u m) (v m),crs (u m) (v m)⟩ with hW
    have hUm:=jH (hu m)
    have hnm : ‖cx (u m)‖ ^ 2 = (u m).1 ^ 2 + (u m).2 ^ 2:=by
      rw [Complex.sq_norm,Complex.normSq_apply]; simp [cx]; ring
    have mc : 0 < ‖cx (u m)‖ ^ 2:=pow_pos (norm_pos_iff.mpr hUm) 2
    obtain ⟨Nm,hNm⟩ : ∃ Nm : ℝ,Nm = ‖cx (u m)‖ ^ 2:=⟨_,rfl⟩
    rw [← hNm] at mc hnm
    have em : cx (u (m + 1)) * (Nm : ℂ) = (c : ℂ) * W * cx (u m):=by
      have h1:=congrArg Prod.fst hcv
      have h2:=congrArg Prod.snd hcv
      simp only at h1 h2
      apply Complex.ext
      · simp [Complex.mul_re,Complex.mul_im,cx,hW,dt,crs]
        rw [hnm]; first | ring1 | linear_combination ((u m).1 ^ 2 + (u m).2 ^ 2) * h1
      · simp [Complex.mul_re,Complex.mul_im,cx,hW,dt,crs]
        rw [hnm]; first | ring1 | linear_combination ((u m).1 ^ 2 + (u m).2 ^ 2) * h2
    have rB : W ≠ 0:=by
      intro h0
      have h1:=congrArg Complex.re h0
      have h2:=congrArg Complex.im h0
      simp [hW] at h1 h2
      exact hu m (aH (al m).ne_right h2 h1)
    have mg' : 0 < ‖W‖:=norm_pos_iff.mpr rB
    obtain ⟨nW,hnW⟩ : ∃ x : ℝ,x = ‖W‖:=⟨_,rfl⟩
    have mg : 0 < nW:=by rw [hnW]; exact mg'
    have qo : W = (nW : ℂ) * Complex.exp ((wd (u m) (v m) : ℂ) * Complex.I):=by
      rw [hnW]
      have:=Complex.norm_mul_exp_arg_mul_I W
      exact this.symm
    refine ⟨c * nW * r / Nm,by positivity,?_⟩
    have hNc : (Nm : ℂ) ≠ 0:=by exact_mod_cast mc.ne'
    have e1 : cx (u (m + 1)) = (c : ℂ) * W * cx (u m) / (Nm : ℂ):=by
      rw [← em]; field_simp
    rw [e1,qo,hrm,Finset.sum_range_succ]
    push_cast
    rw [add_mul,Complex.exp_add]
    field_simp
theorem lX (u v : ℕ->V2) (hu : ∀ j,u j ≠ 0) (al : ∀ j,Par (u (j + 1)) (v j)) (m : ℕ)
    (lc : ∃ t : ℝ,0 < t /\ u m = (-(t * (u 0).1),-(t * (u 0).2)))
    (ag : 0 < ∑ j ∈ Finset.range m,wd (u j) (v j)) (hlt : ∑ j ∈ Finset.range m,wd (u j) (v j) < 2 * Real.pi) :
    ∑ j ∈ Finset.range m,wd (u j) (v j) = Real.pi:=by
  obtain ⟨r,hr,hrm⟩:=mA u v hu al m
  obtain ⟨t,ht,hut⟩:=lc
  set S:=∑ j ∈ Finset.range m,wd (u j) (v j) with hS
  have hU0:=jH (hu 0)
  have h1 : (r : ℂ) * Complex.exp ((S : ℂ) * Complex.I) * cx (u 0) = (-(t : ℂ)) * cx (u 0):=by
    rw [← hrm]
    apply Complex.ext <;> simp [cx,hut]
  have h2 : (r : ℂ) * Complex.exp ((S : ℂ) * Complex.I) = -(t : ℂ):=mul_right_cancel₀ hU0 h1
  have hre:=congrArg Complex.re h2
  have him:=congrArg Complex.im h2
  rw [Complex.exp_mul_I] at hre him
  simp [← Complex.ofReal_cos,← Complex.ofReal_sin] at hre him
  have iJ : Real.sin S = 0:=by
    have : r * Real.sin S = 0:=by simpa using him
    exact (mul_eq_zero.mp this).resolve_left hr.ne'
  have lP : Real.cos S = -1:=by
    have h3:=Real.sin_sq_add_cos_sq S
    rw [iJ] at h3
    have hc2 : Real.cos S ^ 2 = 1:=by linarith
    have bf : Real.cos S ≤ 0:=by
      have : r * Real.cos S = -t:=by simpa using hre
      by_contra ag'
      push_neg at ag'
      nlinarith [mul_pos hr ag']
    nlinarith [sq_nonneg (Real.cos S + 1)]
  by_cases hle : S ≤ Real.pi
  · have hm1 : S ∈ Set.Icc 0 Real.pi:=⟨ag.le,hle⟩
    have hm2 : Real.pi ∈ Set.Icc 0 Real.pi:=⟨Real.pi_pos.le,le_rfl⟩
    exact Real.injOn_cos hm1 hm2 (by rw [lP,Real.cos_pi])
  · push_neg at hle
    have hc : Real.cos (2 * Real.pi - S) = -1:=by rw [Real.cos_two_pi_sub]; exact lP
    have hm1 : 2 * Real.pi - S ∈ Set.Icc 0 Real.pi:=⟨by linarith,by linarith⟩
    have hm2 : Real.pi ∈ Set.Icc 0 Real.pi:=⟨Real.pi_pos.le,le_rfl⟩
    have:=Real.injOn_cos hm1 hm2 (by rw [hc,Real.cos_pi])
    linarith
end Erdos634.Draft.LaczFormal.Graph
end
section
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph
namespace Erdos634.Draft.LaczFormal.RG
variable {N : ℕ}
open scoped Classical
open Erdos634.Geometry Erdos634.KConj
section TL
variable {D : RegionDissection N} {X : aa} {κ : Type} [Fintype κ] (F : ExtFan D X κ) (ak : IsEmpty κ)
include F ak
noncomputable def tl (n : ℕ) : AtV D X:=
  Sum.elim id (fun j=>(ak.false j).elim) (F.e n)
theorem kI (n : ℕ) : F.e n = Sum.inl (tl F ak n):=by
  unfold tl
  rcases h : F.e n with x | j
  · simp
  · exact (ak.false j).elim
theorem eo : Fintype.card (AtV D X ⊕ κ) = Fintype.card (AtV D X):=by
  haveI:=ak
  rw [Fintype.card_sum,Fintype.card_eq_zero (α:=κ),add_zero]
theorem jo (n : ℕ) : tl F ak (n + Fintype.card (AtV D X)) = tl F ak n:=by
  have h:=F.hper n
  rw [eo F ak] at h
  have:=kI F ak (n + Fintype.card (AtV D X))
  rw [h,kI F ak n] at this
  exact (Sum.inl.inj this).symm
theorem lD (r q : ℕ) : tl F ak (r + Fintype.card (AtV D X) * q) = tl F ak r:=by
  induction q with
  | zero => simp
  | succ q ih => 
    have : r + Fintype.card (AtV D X) * (q + 1) = (r + Fintype.card (AtV D X) * q) + Fintype.card (AtV D X):=by ring
    rw [this,jo,ih]
theorem mH (n : ℕ) : tl F ak n = tl F ak (n % Fintype.card (AtV D X)):=by
  calc tl F ak n = tl F ak (n % Fintype.card (AtV D X) + Fintype.card (AtV D X) * (n / Fintype.card (AtV D X))):=by
        rw [Nat.mod_add_div]
    _ = tl F ak (n % Fintype.card (AtV D X)):=lD F ak _ _
theorem cM : 0 < Fintype.card (AtV D X):=by
  haveI : Nonempty (AtV D X ⊕ κ):=⟨F.e 0⟩
  have:=Fintype.card_pos (α:=AtV D X ⊕ κ)
  rwa [eo F ak] at this
theorem os {a b : ℕ} (ha : a < Fintype.card (AtV D X)) (hb : b < Fintype.card (AtV D X)) (h : tl F ak a = tl F ak b) : a = b:=by
  have h1:=F.hinj (by simpa [eo F ak] using ha : a ∈ Set.Iio (Fintype.card (AtV D X ⊕ κ)))
    (by simpa [eo F ak] using hb : b ∈ Set.Iio (Fintype.card (AtV D X ⊕ κ)))
    (by rw [kI F ak a,kI F ak b,h])
  exact h1
theorem et {a b : ℕ} (h : tl F ak a = tl F ak b) : a % Fintype.card (AtV D X) = b % Fintype.card (AtV D X):=by
  have ag:=cM F ak
  rw [mH F ak a,mH F ak b] at h
  exact os F ak (Nat.mod_lt _ ag) (Nat.mod_lt _ ag) h
theorem nH (x : AtV D X) : ∃ j < Fintype.card (AtV D X),tl F ak j = x:=by
  obtain ⟨j,hj,hej⟩:=F.hsurj (Sum.inl x)
  rw [eo F ak] at hj
  refine ⟨j,hj,?_⟩
  rw [kI F ak j] at hej
  exact Sum.inl.inj hej
theorem jn (n : ℕ) : Par (F.p (tl F ak (n + 1))) (F.q (tl F ak n)):=by
  have:=F.hP n
  rw [kI F ak (n + 1),kI F ak n] at this
  simpa using this
theorem mI {M : Type*} [AddCommMonoid M] (g : AtV D X->M) (b : ℕ) :
    ∑ s ∈ Finset.range (Fintype.card (AtV D X)),g (tl F ak (b + s)) = ∑ x : AtV D X,g x:=by
  have ag:=cM F ak
  let φ : Fin (Fintype.card (AtV D X))->AtV D X:=fun s=>tl F ak (b + s)
  have hinj : Function.Injective φ:=by
    intro s s' h
    have:=et F ak h
    apply Fin.ext
    have h2 : (b + s) % Fintype.card (AtV D X) = (b + s') % Fintype.card (AtV D X):=this
    have h3 : (s : ℕ) ≡ s' [MOD Fintype.card (AtV D X)]:=Nat.ModEq.add_left_cancel' b h2
    exact Nat.ModEq.eq_of_lt_of_lt h3 s.2 s'.2
  have nv : Function.Bijective φ:=by
    refine ⟨hinj,?_⟩
    exact (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj,by simp⟩ |>.2
  rw [Finset.sum_range (fun s=>g (tl F ak (b + s)))]
  exact Fintype.sum_bijective φ nv _ _ (fun _=>rfl)
theorem ga (c : ℕ) (x : AtV D X) : ∃ s < Fintype.card (AtV D X),tl F ak (c + s) = x:=by
  have ag:=cM F ak
  let φ : Fin (Fintype.card (AtV D X))->AtV D X:=fun s=>tl F ak (c + s)
  have hinj : Function.Injective φ:=by
    intro s s' h
    have:=et F ak h
    apply Fin.ext
    have h2 : (c + s) % Fintype.card (AtV D X) = (c + s') % Fintype.card (AtV D X):=this
    have h3 : (s : ℕ) ≡ s' [MOD Fintype.card (AtV D X)]:=Nat.ModEq.add_left_cancel' c h2
    exact Nat.ModEq.eq_of_lt_of_lt h3 s.2 s'.2
  have nv : Function.Bijective φ:=(Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj,by simp⟩
  obtain ⟨s,hs⟩:=nv.2 x
  exact ⟨s,s.2,hs⟩
theorem or (b i : ℕ) (hi : i < Fintype.card (AtV D X)) :
    tl F ak (b + (i + Fintype.card (AtV D X) - 1) % Fintype.card (AtV D X) + 1) = tl F ak (b + i):=by
  have ag:=cM F ak
  set m:=Fintype.card (AtV D X) with hm
  by_cases h0 : i = 0
  · subst h0
    have hlt : 0 + m - 1 < m:=by omega
    have : (0 + m - 1) % m = m - 1:=by rw [Nat.mod_eq_of_lt hlt]; omega
    rw [this]
    have e : b + (m - 1) + 1 = b + m:=by omega
    rw [e,jo]
    rfl
  · have : (i + m - 1) % m = i - 1:=by
      have e : i + m - 1 = (i - 1) + m:=by omega
      rw [e,Nat.add_mod_right]
      have hlt : i - 1 < m:=by omega
      exact Nat.mod_eq_of_lt hlt
    rw [this]
    have e : b + (i - 1) + 1 = b + i:=by omega
    rw [e]
end TL
end Erdos634.Draft.LaczFormal.RG
end
section
open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph
namespace Erdos634.Draft.LaczFormal.RG
variable {N : ℕ}
section Fan
variable {D : RegionDissection N} {H : aa} {κ : Type} [Fintype κ]
end Fan
section Fan2
variable {D : RegionDissection N} {H : aa} {κ : Type} [Fintype κ]
theorem dC {u w : V2} (hu : u ≠ 0) (hw : w ≠ 0) (h : crs u w = 0) :
    Par w u \/ Par w (-u.1,-u.2):=by
  have hdt : dt u w ≠ 0:=fun h2=>hu (aH hw h h2)
  rcases lt_or_gt_of_ne hdt with hlt | hgt
  · right
    refine ⟨?_,?_⟩
    · unfold crs at h ⊢; linarith
    · unfold dt at hlt ⊢; linarith
  · left
    refine ⟨?_,?_⟩
    · unfold crs at h ⊢; linarith
    · unfold dt at hgt ⊢; linarith
end Fan2
end Erdos634.Draft.LaczFormal.RG
end
section
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph
namespace Erdos634.Draft.LaczFormal.RG
variable {N : ℕ}
theorem gP (D : RegionDissection N) (V : aa) (T : Tri) (m : Fin 3) (h0 : T.basis.coord m V = 0)
    (ag : ∀ j,j ≠ m->0 < T.basis.coord j V) {ρ : ℝ} (hρ : 0 < ρ)
    (br : ∀ y,dist y V < ρ->(y ∈ D.region ↔ y ∈ T.carrier)) (an : ∃ i k,(D.tile i).pts k = V) :
    ∃ (pT : V2) (F : ExtFan D V Unit),pT ≠ 0 /\ F.pe () = (-pT.1,-pT.2) /\ F.qe () = pT /\ F.Tgt = {z | ax pT (-pT.1,-pT.2) z}:=by
  classical
  have hN : 0 < N:=by obtain ⟨i,_⟩:=an; exact Fin.pos i
  obtain ⟨pT,qT,hokT,hlocT,lG,hspecT⟩:=dd T m V h0 ag
  have hqT : qT = (-pT.1,-pT.2):=by
    rcases hspecT with ⟨k,hk,_⟩ | ⟨_,m',_,_,hq,_⟩
    · exact absurd hk (cG T m V h0 ag k)
    · exact hq
  subst hqT
  have hpT : pT ≠ 0:=hokT.ne_p
  obtain ⟨R,hR,hRT⟩:=hlocT
  suffices h : ∃ F : ExtFan D V Unit,F.Tgt = {z | ax pT (-pT.1,-pT.2) z} /\ F.pe = (fun _ : Unit=>(-pT.1,-pT.2)) /\ F.qe = (fun _ : Unit=>pT) by
    obtain ⟨F,h1,h2,h3⟩:=h
    exact ⟨pT,F,hpT,by rw [h2],by rw [h3],h1⟩
  refine dv' D V an {z | ax pT (-pT.1,-pT.2) z} (min ρ R) (lt_min hρ hR)
    (fun y hy=>by rw [br y (lt_of_lt_of_le hy (min_le_left _ _))]; simpa using hRT y (lt_of_lt_of_le hy (min_le_right _ _)))
    (fun z hz t ht=>(bi ht).mpr hz)
    (fun x hx y hy a b ha hb hab=>cY hx hy ha hb hab)
    (fun _ : Unit=>(-pT.1,-pT.2)) (fun _ : Unit=>pT) (fun _=>kf hpT) ?_ ?_ ?_ ?_
  · intro z hz
    simp only [Set.mem_setOf_eq,ao,not_le] at hz
    refine ⟨(),?_,?_⟩
    · show 0 ≤ crs (-pT.1,-pT.2) z; unfold crs at hz ⊢; nlinarith
    · show 0 ≤ crs z pT; unfold crs at hz ⊢; nlinarith
  · intro j j' hne; exact absurd (Subsingleton.elim j j') hne
  · intro j z hz hin
    simp only [Set.mem_setOf_eq,ao] at hin
    have:=hz.1
    unfold crs at this hin; simp only at this hin; nlinarith
  · rw [aL D hN T hρ br,Fintype.sum_unique]
    show T.localAngle V + wd (-pT.1,-pT.2) pT = 2 * Real.pi
    rw [lA hpT,bg T m V h0 ag]; ring
theorem fW (D : RegionDissection N) (T : Tri) (j : Fin 3) {ρ : ℝ} (hρ : 0 < ρ)
    (br : ∀ y,dist y (T.pts j) < ρ->(y ∈ D.region ↔ y ∈ T.carrier)) (an : ∃ i k,(D.tile i).pts k = T.pts j) :
    ∃ (pT qT : V2) (F : ExtFan D (T.pts j) Bool),0 < crs pT qT /\ F.pe true = (-qT.1,-qT.2) /\ F.qe true = pT /\ F.pe false = qT /\ F.qe false = (-qT.1,-qT.2) /\ F.Tgt = {z | ax pT qT z} /\ be T (T.pts j) pT qT:=by
  classical
  have hN : 0 < N:=by obtain ⟨i,_⟩:=an; exact Fin.pos i
  obtain ⟨pT,qT,hokT,hlocT,lG,hspecT⟩:=eg T j
  have ch : 0 < crs pT qT:=ar hokT hspecT ⟨j,rfl⟩
  have hpT : pT ≠ 0:=hokT.ne_p
  have hqT : qT ≠ 0:=hokT.ne_q
  obtain ⟨R,hR,hRT⟩:=hlocT
  set pe : Bool->V2:=fun b=>if b then (-qT.1,-qT.2) else qT with hpe
  set qe : Bool->V2:=fun b=>if b then pT else (-qT.1,-qT.2) with hqe
  have oF : aJ qT (-qT.1,-qT.2):=Or.inr ⟨ca qT,cp hqT⟩
  have oE : aJ (-qT.1,-qT.2) pT:=by
    left
    have : crs (-qT.1,-qT.2) pT = crs pT qT:=by unfold crs; ring
    rw [this]; exact ch
  suffices h : ∃ F : ExtFan D (T.pts j) Bool,F.Tgt = {z | ax pT qT z} /\ F.pe = pe /\ F.qe = qe by
    obtain ⟨F,h1,h2,h3⟩:=h
    exact ⟨pT,qT,F,ch,by rw [h2]; simp [hpe],by rw [h3]; simp [hqe],by rw [h2]; simp [hpe],by rw [h3]; simp [hqe],h1,hspecT⟩
  refine dv' D _ an {z | ax pT qT z} (min ρ R) (lt_min hρ hR)
    (fun y hy=>by rw [br y (lt_of_lt_of_le hy (min_le_left _ _))]; simpa using hRT y (lt_of_lt_of_le hy (min_le_right _ _)))
    (fun z hz t ht=>(bi ht).mpr hz)
    (fun x hx y hy a b ha hb hab=>cY hx hy ha hb hab) pe qe
    (by intro b; cases b <;> simp [hpe,hqe,oF,oE]) ?_ ?_ ?_ ?_
  · intro z hz
    simp only [Set.mem_setOf_eq,ax,not_and_or,not_le] at hz
    by_cases h : 0 ≤ crs qT z
    · exact ⟨false,by
        simp only [hpe,hqe,Bool.false_eq_true,if_false]
        exact (ao qT z).mpr h⟩
    · push Not at h
      refine ⟨true,?_,?_⟩
      · simp only [hpe,hqe,if_true,eq_self_iff_true]
        unfold crs at h hz ⊢
        rcases hz with hz | hz <;> nlinarith
      · simp only [hpe,hqe,if_true,eq_self_iff_true]
        unfold crs at h hz ⊢
        rcases hz with hz | hz <;> nlinarith
  · intro b b' hbb z ⟨hz1,hz2⟩
    cases b <;> cases b' <;> simp only [hpe,hqe,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false,eq_self_iff_true] at hz1 hz2
    · exact hbb rfl
    · obtain ⟨a1,a2⟩:=hz1
      obtain ⟨b1,b2⟩:=hz2
      unfold crs at a1 a2 b1 b2; nlinarith
    · obtain ⟨a1,a2⟩:=hz1
      obtain ⟨b1,b2⟩:=hz2
      unfold crs at a1 a2 b1 b2; nlinarith
    · exact hbb rfl
  · intro b z hz hin
    simp only [Set.mem_setOf_eq,ax] at hin
    cases b <;> simp only [hpe,hqe,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false,eq_self_iff_true] at hz
    · obtain ⟨a1,a2⟩:=hz; obtain ⟨b1,b2⟩:=hin
      unfold crs at a1 a2 b1 b2; nlinarith
    · obtain ⟨a1,a2⟩:=hz; obtain ⟨b1,b2⟩:=hin
      unfold crs at a1 a2 b1 b2; nlinarith
  · rw [aL D hN T hρ br,Fintype.sum_bool]
    simp only [hpe,hqe,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false,eq_self_iff_true]
    rw [aN hqT,dN ch,← lG]
    ring
end Erdos634.Draft.LaczFormal.RG
end
section
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21
namespace Erdos634.Draft.LaczFormal.RG
variable {N M : ℕ} [NeZero M]
theorem gy {a b : V2} (ha : a ≠ 0) (hb : b ≠ 0) (h : ∀ z : V2,0 ≤ crs a z ↔ 0 ≤ crs b z) : Par a b:=by
  have h1 : 0 ≤ crs a b:=(h b).mpr (by unfold crs; ring_nf; exact le_rfl)
  have h2 : 0 ≤ crs a (-b.1,-b.2):=(h _).mpr (by unfold crs; ring_nf; exact le_rfl)
  have h3 : crs b a = 0:=by unfold crs at h1 h2 ⊢; simp only at h2; linarith
  rcases dC hb ha h3 with hp | hp
  · exact hp
  · exfalso
    obtain ⟨c,hc,hca⟩:=hp.smul
    have hn:=bH hb
    unfold nsq at hn
    have hz:=(h (-b.2,b.1)).mpr ?_
    · rw [hca] at hz
      unfold crs at hz
      simp only at hz
      nlinarith [mul_pos hc hn]
    · unfold crs; simp only; nlinarith
open Erdos634.CertCoord in
theorem jZ (u : aa) (z : V2) : crs (ad u) z = ai u (mkPt z.1 z.2):=by
  unfold crs ad ai mkPt
  simp
theorem jt (P : ConvPoly M) (i : Fin M) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ ρ > 0,∀ y,dist y ((1 - t) • P.v i + t • P.v (i + 1)) < ρ->
      (y ∈ P.carrier ↔ 0 ≤ ai (P.e i) (y - ((1 - t) • P.v i + t • P.v (i + 1)))):=by
  set V : aa:=(1 - t) • P.v i + t • P.v (i + 1) with hV
  have htI : t ∈ Set.Icc (0:ℝ) 1:=⟨ht0.le,ht1.le⟩
  have cn : ∀ j,j ≠ i->0 < P.c j V:=fun j hj=>P.c_edge_pos P.three_le i htI hj (fun _=>ht1) (fun _=>ht0)
  have hev : ∀ᶠ y in nhds V,∀ j,j ≠ i->0 < P.c j y:=by
    refine Filter.eventually_all.2 fun j=>?_
    by_cases hj : j = i
    · exact Filter.Eventually.of_forall (fun y hy=>absurd hj hy)
    · exact ((P.continuous_c j).continuousAt.eventually (lt_mem_nhds (cn j hj))).mono (fun y hy _=>hy)
  obtain ⟨ρ,hρ,hball⟩:=Metric.eventually_nhds_iff.mp hev
  refine ⟨ρ,hρ,fun y hy=>?_⟩
  have hci : P.c i y = ai (P.e i) (y - V):=by
    have e1 : y - P.v i = (y - V) + t • P.e i:=by
      unfold ConvPoly.e; rw [hV]; module
    unfold ConvPoly.c
    rw [e1,ig,cJ,iv]; ring
  constructor
  · intro hyP; rw [← hci]; exact hyP i
  · intro h j
    by_cases hj : j = i
    · subst hj; show 0 ≤ P.c j y; rw [hci]; exact h
    · exact (hball hy j hj).le
theorem jX (D : RegionDissection N) (P : ConvPoly M) (cg : D.region = P.carrier) (i : Fin M) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (an : ∃ j k,(D.tile j).pts k = (1 - t) • P.v i + t • P.v (i + 1)) :
    ∃ (pT : V2) (F : ExtFan D ((1 - t) • P.v i + t • P.v (i + 1)) Unit),Par pT (ad (P.e i)) /\ F.pe () = (-pT.1,-pT.2) /\ F.qe () = pT /\
      F.Tgt = {z | ax pT (-pT.1,-pT.2) z}:=by
  set V : aa:=(1 - t) • P.v i + t • P.v (i + 1) with hV
  obtain ⟨ρ,hρ,br⟩:=P.open_edge_local_T P.three_le i ht0 ht1
  have jB : ∀ y,dist y V < ρ->(y ∈ D.region ↔ y ∈ (P.locTri P.three_le i).carrier):=by
    intro y hy; rw [cg]; exact br y hy
  set T:=P.locTri P.three_le i with hT
  have hco : ∀ k,T.basis.coord k V = ![1 - t,t,0] k:=by
    intro k
    refine Erdos634.Subdivision.Tri.coord_eq_of_combo T V ![1 - t,t,0] ?_ ?_ k
    · simp
    · simp [hT,ConvPoly.locTri,triOf,hV]
  have h0 : T.basis.coord 2 V = 0:=by rw [hco]; rfl
  have ag : ∀ j,j ≠ 2->0 < T.basis.coord j V:=by
    intro j hj
    rw [hco]
    fin_cases j
    · show 0 < 1 - t; linarith
    · show 0 < t; exact ht0
    · exact absurd rfl hj
  obtain ⟨pT,F,hpT,hpe,hqe,hTgt⟩:=gP D V T 2 h0 ag hρ jB an
  refine ⟨pT,F,?_,hpe,hqe,hTgt⟩
  obtain ⟨ρ2,hρ2,hnear⟩:=jt P i ht0 ht1
  apply gy hpT (bF (P.e_ne_zero P.three_le i))
  intro z
  obtain ⟨ε,hε,hd⟩:=aP V z (lt_min hρ2 F.hR)
  have hd1 : dist (ptOf V z ε) V < ρ2:=lt_of_lt_of_le hd (min_le_left _ _)
  have hd2 : dist (ptOf V z ε) V < F.R:=lt_of_lt_of_le hd (min_le_right _ _)
  have ha:=F.hT _ hd2
  rw [hTgt,bM,Set.mem_setOf_eq,ao] at ha
  have hb:=hnear _ hd1
  rw [← cg] at hb
  have hyV : ptOf V z ε - V = ε • Erdos634.CertCoord.mkPt z.1 z.2:=by simp [ptOf]
  rw [hyV,cJ,← jZ] at hb
  have hc : crs pT (ε * z.1,ε * z.2) = ε * crs pT z:=by unfold crs; simp only; ring
  rw [hc] at ha
  have:=ha.symm.trans hb
  constructor
  · intro h; exact (mul_nonneg_iff_of_pos_left hε).mp (this.mp ((mul_nonneg_iff_of_pos_left hε).mpr h))
  · intro h; exact (mul_nonneg_iff_of_pos_left hε).mp (this.mpr ((mul_nonneg_iff_of_pos_left hε).mpr h))
theorem iN (D : RegionDissection N) (P : ConvPoly M) (cg : D.region = P.carrier) (k : Fin M)
    (an : ∃ j k',(D.tile j).pts k' = P.v (k + 1)) :
    ∃ (pT qT : V2) (F : ExtFan D (P.v (k + 1)) Bool),Par pT (ad (P.e (k + 1))) /\ Par qT (ad (P.v k - P.v (k + 1))) /\ 0 < crs pT qT /\
      F.pe true = (-qT.1,-qT.2) /\ F.qe true = pT /\ F.pe false = qT /\ F.qe false = (-qT.1,-qT.2) /\ F.Tgt = {z | ax pT qT z}:=by
  obtain ⟨ρ,hρ,br⟩:=P.vertex_local_T P.three_le k
  have jB : ∀ y,dist y ((P.locTri P.three_le k).pts 1) < ρ->(y ∈ D.region ↔ y ∈ (P.locTri P.three_le k).carrier):=by
    intro y hy; rw [cg]; exact br y hy
  obtain ⟨pT,qT,F,ch,h1,h2,h3,h4,h5,hspec⟩:=fW D (P.locTri P.three_le k) 1 hρ jB an
  have oQ:=(ConvPoly.fin_facts P.three_le k)
  have hk2 : k + 1 + 1 = k + 2:=oQ.2.2.2.2.2
  rcases hspec with ⟨k0,hk0,halt⟩ | ⟨hnv,-⟩
  · have qZ : k0 = 1:=(P.locTri P.three_le k).indep.injective hk0
    subst qZ
    have hori:=P.ori_pos P.three_le k
    have e1 : (P.locTri P.three_le k).pts (1 + 1) = P.v (k + 2):=rfl
    have e2 : (P.locTri P.three_le k).pts (1 + 2) = P.v k:=rfl
    have e3 : (P.locTri P.three_le k).pts 1 = P.v (k + 1):=rfl
    rcases halt with ⟨hp,hq⟩ | ⟨hp,hq⟩
    · rw [e1,e3] at hp; rw [e2,e3] at hq
      have hpe : pT = ad (P.e (k + 1)):=by rw [hp]; unfold ConvPoly.e; rw [hk2]
      have hv1 : ad (P.e (k + 1)) ≠ 0:=bF (P.e_ne_zero P.three_le (k + 1))
      refine ⟨pT,qT,F,?_,?_,ch,h1,h2,h3,h4,h5⟩
      · rw [hpe]; exact jw hv1
      · rw [hq]
        have : ad (P.v k - P.v (k + 1)) ≠ 0:=by
          apply bF
          intro h
          apply P.e_ne_zero P.three_le k
          unfold ConvPoly.e
          rw [← neg_sub,h]; simp
        exact jw this
    · exfalso
      rw [e2,e3] at hp; rw [e1,e3] at hq
      rw [hp,hq] at ch
      rw [bW] at ch
      have : ae (P.v k - P.v (k + 1)) (P.v (k + 2) - P.v (k + 1)) = - ai (P.v (k + 1) - P.v k) (P.v (k + 2) - P.v k):=by
        unfold ae ai; simp; ring
      rw [this] at ch
      linarith
  · exact absurd rfl (hnv 1)
end Erdos634.Draft.LaczFormal.RG
end
section
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph
namespace Erdos634.Draft.LaczFormal.RG
variable {N : ℕ}
theorem fQ {p q : V2} (h : 0 < crs p q) : wd p q < Real.pi:=by
  unfold wd
  rw [Complex.arg_lt_pi_iff]
  right
  simpa using h.ne'
theorem iU (D : RegionDissection N) {V : aa} (F : ExtFan D V Bool) {pT qT : V2} (hcr : 0 < crs pT qT)
    (h1 : F.pe true = (-qT.1,-qT.2)) (h2 : F.qe true = pT) (h3 : F.pe false = qT) (h4 : F.qe false = (-qT.1,-qT.2)) :
    ∑ x : AtV D V,wd (F.p x) (F.q x) = wd pT qT:=by
  have hqT : qT ≠ 0:=by
    intro h; rw [h] at hcr; unfold crs at hcr; simp at hcr
  have:=F.hsum
  rw [Fintype.sum_bool,h1,h2,h3,h4,aN hqT,dN hcr] at this
  linarith
end Erdos634.Draft.LaczFormal.RG
end
section
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21
namespace Erdos634.Draft.LaczFormal.RG
variable {N M : ℕ} [NeZero M]
theorem dB (D : RegionDissection N) (P : ConvPoly M) (cg : D.region = P.carrier) (m : Fin M) :
    ∃ i k,(D.tile i).pts k = P.v m:=by
  classical
  set k1:=m - 1 with hk1
  have hm : k1 + 1 = m:=(ConvPoly.fin_facts P.three_le m).2.2.2.2.1
  have hV : P.v m ∈ P.carrier:=by
    intro j
    by_cases hj : j = m
    · subst hj; rw [← P.c_self j]; rfl
    · by_cases hj' : j + 1 = m
      · rw [← hj']; exact (P.c_next j).symm ▸ le_rfl
      · exact (P.c_vertex_pos (Ne.symm hj) (Ne.symm hj')).le
  have gm : P.v m ∈ ⋃ i,(D.tile i).carrier:=by rw [D.covers,cg]; exact hV
  obtain ⟨i0,hi0⟩:=Set.mem_iUnion.mp gm
  have hN : 0 < N:=Fin.pos i0
  obtain ⟨ρ,hρ,br⟩:=P.vertex_local_T P.three_le k1
  have hT1 : (P.locTri P.three_le k1).pts 1 = P.v m:=by rw [← hm]; rfl
  have jB : ∀ y,dist y (P.v m) < ρ->(y ∈ D.region ↔ y ∈ (P.locTri P.three_le k1).carrier):=by
    intro y hy; rw [cg]; exact br y (by rw [hm]; exact hy)
  have hsum:=aL D hN (P.locTri P.three_le k1) hρ jB
  have hT1' : (P.locTri P.three_le k1).localAngle (P.v m) < Real.pi:=by
    rw [← hT1,Tri.localAngle_vertex]
    exact Erdos634.RouteOneVertexKill.cornerAngle_lt_pi _ 1
  have hle : (D.tile i0).localAngle (P.v m) ≤ ∑ i',(D.tile i').localAngle (P.v m):=
    Finset.single_le_sum (f:=fun i'=>(D.tile i').localAngle (P.v m)) (fun i' _=>(D.tile i').localAngle_nonneg _) (Finset.mem_univ i0)
  rw [hsum] at hle
  rcases Erdos634.PinPlumbing.localAngle_cases (D.tile i0) (P.v m) with ⟨j,hj,-⟩ | h2 | h1 | h0
  · exact ⟨i0,j,hj.symm⟩
  · exfalso; have:=Real.pi_pos; linarith
  · exfalso; linarith
  · exact absurd h0 (Erdos634.MarchFlank.localAngle_ne_zero_of_mem _ hi0)
theorem jm (D : RegionDissection N) (P : ConvPoly M) (cg : D.region = P.carrier) (i : Fin M) {U : aa}
    (hU : ∃ j k,(D.tile j).pts k = U) (cP : crs (ad (P.e i)) (ad (U - P.v i)) = 0) :
    ∃ t ∈ Set.Icc (0:ℝ) 1,U = (1 - t) • P.v i + t • P.v (i + 1):=by
  have hUP : U ∈ P.carrier:=by
    obtain ⟨j,k,hjk⟩:=hU
    rw [← cg,← D.covers]
    exact Set.mem_iUnion.mpr ⟨j,hjk ▸ subset_convexHull ℝ _ ⟨k,rfl⟩⟩
  have h0 : P.c i U = 0:=by
    have : P.c i U = crs (ad (P.e i)) (ad (U - P.v i)):=rfl
    rw [this]; exact cP
  exact P.edge_param P.three_le hUP h0
end Erdos634.Draft.LaczFormal.RG
end
section
open scoped Classical
open Erdos634.Geometry Erdos634.TilePlacement
namespace Erdos634.Draft.LaczFormal
end Erdos634.Draft.LaczFormal
end
section
open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph
namespace Erdos634.Draft.LaczFormal.RG
variable {N : ℕ}
theorem gK (D : RegionDissection N) (a : ℝ) {X H : aa} (h : cN D a X H) :
    (∃ i k,(D.tile i).pts k = X) /\ (∃ i k,(D.tile i).pts k = H):=by
  refine ⟨?_,dG D a h⟩
  obtain ⟨d,Y,L1,L2,hd,hnb,W1,W2,hL1,hL2,-⟩:=h
  cases W1 with
  | nil => exact absurd rfl hL1
  | cons hS _ => 
    obtain ⟨kk,f,g,hk,-⟩:=hS
    exact ⟨_,kk,hk⟩
end Erdos634.Draft.LaczFormal.RG
end
section
open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement
namespace Erdos634.Draft.LaczFormal.RG
variable {N : ℕ}
noncomputable def Tri.relabel (M : Tri) (σ : Equiv.Perm (Fin 3)) : Tri where
  pts:=fun k=>M.pts (σ k)
  indep:=M.indep.comp_embedding σ.toEmbedding
noncomputable def relabel (D : CongruentRegionDissection N) (σ : Equiv.Perm (Fin 3)) : CongruentRegionDissection N where
  toRegionDissection:=D.toRegionDissection
  model:=Tri.relabel D.model σ
  tiles_congruent:=by
    intro i
    obtain ⟨f,τ,hf⟩:=D.tiles_congruent i
    exact ⟨f,τ.trans σ.symm,fun k=>by
      show f ((D.tile i).pts k) = D.model.pts (σ (σ.symm (τ k)))
      rw [Equiv.apply_symm_apply]; exact hf k⟩
theorem relabel_slen (D : CongruentRegionDissection N) (σ : Equiv.Perm (Fin 3)) (t : Fin 3) :
    slen (relabel D σ) t = slen D (σ t):=by
  unfold slen
  show dist (D.model.pts (σ (t + 1))) (D.model.pts (σ (t + 2))) = dist (D.model.pts (σ t + 1)) (D.model.pts (σ t + 2))
  rcases jv σ t with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · rw [h1,h2]
  · rw [h1,h2,dist_comm]
theorem relabel_angleAt (D : CongruentRegionDissection N) (σ : Equiv.Perm (Fin 3)) (j : Fin 3) :
    angleAt (relabel D σ).model j = angleAt D.model (σ j):=by
  unfold angleAt cornerAngle
  show EuclideanGeometry.angle (D.model.pts (σ (j + 1))) (D.model.pts (σ j)) (D.model.pts (σ (j + 2))) = _
  rcases jv σ j with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · rw [h1,h2]
  · rw [h1,h2,EuclideanGeometry.angle_comm]
end Erdos634.Draft.LaczFormal.RG
end
section
open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement
namespace Erdos634.Draft.LaczFormal.RG
variable {N : ℕ}
theorem eL' (D : CongruentRegionDissection N) (l : Fin 3) : 0 < D.model.angleAt l:=
  Erdos634.MarchFlank.cornerAngle_pos D.model l
end Erdos634.Draft.LaczFormal.RG
end
section
open scoped Classical
open Erdos634.Geometry Erdos634.KConj
namespace Erdos634.Draft.LaczFormal.Graph
variable {N : ℕ}
section CD
variable (D : CongruentDissection N) (idx : Fin N->Equiv.Perm (Fin 3)) {X : aa} {κ : Type} [Fintype κ]
  (F : ExtFan D.toDissection X κ) (bn : ∀ x : AtV D.toDissection X,0 < crs (F.p x) (F.q x))
include bn
omit bn in
theorem ir {u v : V2} (h1 : Par u v) (h2 : Par u (av v)) : False:=by
  have a:=h1.2
  have b:=h2.2
  unfold dt av at b
  unfold dt at a
  simp only at b
  nlinarith
end CD
end Erdos634.Draft.LaczFormal.Graph
end
section
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph
namespace Erdos634.Draft.LaczFormal.RG
variable {N : ℕ}
open scoped Classical
open Erdos634.Geometry Erdos634.KConj
theorem oc (D : CongruentRegionDissection N) (idx : Fin N->Equiv.Perm (Fin 3)) {X : aa}
    (k : AtV D.toRegionDissection X->Fin 3) (hk : ∀ x,(D.tile x.1).pts (k x) = X) (l : Fin 3) :
    cnt D idx X l = (Finset.univ.filter (fun x : AtV D.toRegionDissection X=>idx x.1 (k x) = l)).card:=by
  classical
  unfold cnt
  symm
  refine Finset.card_bij (fun x _=>(x.1,k x)) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hx ⊢
    exact ⟨hk x,hx⟩
  · intro x _ y _ h
    exact Subtype.ext (congrArg Prod.fst h)
  · rintro ⟨i,k'⟩ hp
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hp
    have ay : X ∈ (D.tile i).carrier:=es hp.1
    refine ⟨⟨i,ay⟩,?_,?_⟩
    · have : k ⟨i,ay⟩ = k':=(D.tile i).indep.injective ((hk ⟨i,ay⟩).trans hp.1.symm)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [this] using hp.2⟩
    · have : k ⟨i,ay⟩ = k':=(D.tile i).indep.injective ((hk ⟨i,ay⟩).trans hp.1.symm)
      simp [this]
section CD
variable (D : CongruentRegionDissection N) (idx : Fin N->Equiv.Perm (Fin 3)) {X : aa} {κ : Type} [Fintype κ]
  (F : ExtFan D.toRegionDissection X κ) (bn : ∀ x : AtV D.toRegionDissection X,0 < crs (F.p x) (F.q x))
include bn
theorem op (x : AtV D.toRegionDissection X) :
    ∃ p : Fin 3 × Bool,(D.tile x.1).pts p.1 = X /\ F.p x = ad ((D.tile x.1).pts (bJ p.1 p.2) - X) /\
      F.q x = ad ((D.tile x.1).pts (bI p.1 p.2) - X):=by
  obtain ⟨k,hk⟩:=F.corner_of_crs x (bn x)
  obtain ⟨kk,fl,h1,h2,h3⟩:=af (F.hspec x) ⟨k,hk⟩
  exact ⟨(kk,fl),h1,h2,h3⟩
noncomputable def cd (x : AtV D.toRegionDissection X) : Fin 3 × Bool:=Classical.choose (op D F bn x)
theorem je (x : AtV D.toRegionDissection X) :
    (D.tile x.1).pts (cd D F bn x).1 = X /\ F.p x = ad ((D.tile x.1).pts (bJ (cd D F bn x).1 (cd D F bn x).2) - X) /\
      F.q x = ad ((D.tile x.1).pts (bI (cd D F bn x).1 (cd D F bn x).2) - X):=
  Classical.choose_spec (op D F bn x)
theorem pn' (hidxA : ∀ i v,D.model.angleAt (idx i v) = (D.tile i).angleAt v) (x : AtV D.toRegionDissection X) :
    wd (F.p x) (F.q x) = D.model.angleAt (idx x.1 (cd D F bn x).1):=by
  obtain ⟨hk,-,-⟩:=je D F bn x
  have h1 : wd (F.p x) (F.q x) = (D.tile x.1).angleAt (cd D F bn x).1:=by
    rw [F.hwd x]
    have e:=Tri.localAngle_vertex (D.tile x.1) (cd D F bn x).1
    rw [hk] at e
    have e2 : (D.tile x.1).angleAt (cd D F bn x).1 =
        cornerAngle ((D.tile x.1).pts ((cd D F bn x).1 + 1)) X ((D.tile x.1).pts ((cd D F bn x).1 + 2)):=by
      unfold Tri.angleAt; rw [hk]
    rw [e2]; exact e
  rw [h1,← hidxA]
theorem kv (ak : IsEmpty κ) (b i : ℕ) (hi : i < Fintype.card (AtV D.toRegionDissection X)) (s : AtV D.toRegionDissection X)
    (hs : Par (F.p s) (av (F.q (tl F ak (b + (i + Fintype.card (AtV D.toRegionDissection X) - 1) % Fintype.card (AtV D.toRegionDissection X)))))) :
    ∃ m' : ℕ,0 < m' /\ m' < Fintype.card (AtV D.toRegionDissection X) /\
      ∑ t ∈ Finset.range m',wd (F.p (tl F ak (b + i + t))) (F.q (tl F ak (b + i + t))) = Real.pi:=by
  classical
  set m:=Fintype.card (AtV D.toRegionDissection X) with hm
  have ag : 0 < m:=cM F ak
  set ρ:=F.q (tl F ak (b + (i + m - 1) % m)) with hρ
  set c:=b + i with hc
  have mt : Par (F.p (tl F ak c)) ρ:=by
    have h:=jn F ak (b + (i + m - 1) % m)
    rw [or F ak b i hi] at h
    exact h
  obtain ⟨m',hm',hsm⟩:=ga F ak c s
  have hm0 : m' ≠ 0:=by
    rintro rfl
    simp only [add_zero] at hsm
    rw [hsm] at mt
    exact ir mt hs
  set u' : ℕ->V2:=fun t=>F.p (tl F ak (c + t)) with hu'
  set v' : ℕ->V2:=fun t=>F.q (tl F ak (c + t)) with hv'
  have hu0 : ∀ t,u' t ≠ 0:=fun t=>(F.hok _).ne_p
  have al : ∀ t,Par (u' (t + 1)) (v' t):=fun t=>jn F ak (c + t)
  have lc : ∃ t : ℝ,0 < t /\ u' m' = (-(t * (u' 0).1),-(t * (u' 0).2)):=by
    have hum : Par (u' m') (av ρ):=by simp only [hu']; rw [hsm]; exact hs
    have hu0' : Par (u' 0) ρ:=by simpa [hu'] using mt
    obtain ⟨a,ha,hau⟩:=hum.smul
    obtain ⟨b',hb',hbu⟩:=hu0'.smul
    refine ⟨a / b',div_pos ha hb',?_⟩
    rw [hau,hbu]
    unfold av
    ext <;> simp <;> field_simp
  have nL : ∑ t ∈ Finset.range m,wd (u' t) (v' t) = 2 * Real.pi:=by
    have h1:=mI F ak (fun x : AtV D.toRegionDissection X=>wd (F.p x) (F.q x)) c
    have h2:=F.hsum
    have hv : ∑ j,wd (F.pe j) (F.qe j) = 0:=by haveI:=ak; simp
    rw [hv,add_zero] at h2
    simpa [hu',hv'] using h1.trans h2
  have lm : 0 < ∑ t ∈ Finset.range m',wd (u' t) (v' t):=by
    apply Finset.sum_pos
    · intro t _; exact cc (F.hok _)
    · exact ⟨0,Finset.mem_range.mpr (Nat.pos_of_ne_zero hm0)⟩
  have pd : ∑ t ∈ Finset.range m',wd (u' t) (v' t) < 2 * Real.pi:=by
    rw [← nL,← Finset.sum_range_add_sum_Ico (fun t=>wd (u' t) (v' t)) (le_of_lt hm')]
    have : 0 < ∑ t ∈ Finset.Ico m' m,wd (u' t) (v' t):=by
      apply Finset.sum_pos
      · intro t _; exact cc (F.hok _)
      · exact ⟨m',Finset.mem_Ico.mpr ⟨le_rfl,hm'⟩⟩
    linarith
  have hπ:=lX u' v' hu0 al m' lc lm pd
  exact ⟨m',Nat.pos_of_ne_zero hm0,hm',by simpa [hu',hv'] using hπ⟩
end CD
end Erdos634.Draft.LaczFormal.RG
end
section
open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement
namespace Erdos634.Draft.LaczFormal.RG
variable {N M : ℕ} [NeZero M]
theorem gx (P : ConvPoly M) (i : Fin M) : Continuous (fun x : aa=>P.c i x):=by
  unfold ConvPoly.c ai
  fun_prop
theorem gE (P : ConvPoly M) {X : aa} (h : ∀ i,0 < P.c i X) : X ∈ interior P.carrier:=by
  rw [mem_interior]
  refine ⟨{x | ∀ i,0 < P.c i x},fun x hx i=>(hx i).le,?_,h⟩
  have : {x : aa | ∀ i,0 < P.c i x} = ⋂ i,{x : aa | 0 < P.c i x}:=by ext x; simp
  rw [this]
  exact isOpen_iInter_of_finite (fun i=>isOpen_lt continuous_const (gx P i))
theorem kU (D : RegionDissection N) (P : ConvPoly M) (cg : D.region = P.carrier) {X : aa}
    (an : ∃ j k,(D.tile j).pts k = X) :
    X ∈ interior D.region \/ (∃ (i : Fin M) (t : ℝ),0 < t /\ t < 1 /\ X = (1 - t) • P.v i + t • P.v (i + 1)) \/
      (∃ k : Fin M,X = P.v (k + 1)):=by
  classical
  have hXP : X ∈ P.carrier:=by
    obtain ⟨j,k,hjk⟩:=an
    rw [← cg,← D.covers]
    exact Set.mem_iUnion.mpr ⟨j,hjk ▸ subset_convexHull ℝ _ ⟨k,rfl⟩⟩
  by_cases aW : ∀ i,0 < P.c i X
  · left; rw [cg]; exact gE P aW
  · right
    push Not at aW
    obtain ⟨i,hi⟩:=aW
    have h0 : P.c i X = 0:=le_antisymm hi (hXP i)
    have cP : crs (ad (P.e i)) (ad (X - P.v i)) = 0:=h0
    obtain ⟨t,ht,hXt⟩:=jm D P cg i an cP
    rcases ht.1.eq_or_lt with h0t | h0t
    · right
      refine ⟨i - 1,?_⟩
      rw [(ConvPoly.fin_facts P.three_le i).2.2.2.2.1,hXt,← h0t]; simp
    · rcases ht.2.eq_or_lt with h1t | h1t
      · right
        refine ⟨i,?_⟩
        rw [hXt,h1t]; simp
      · left; exact ⟨i,t,h0t,h1t,hXt⟩
end Erdos634.Draft.LaczFormal.RG
end
section
open scoped Classical Fin.NatCast Fin.CommRing
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement
namespace Erdos634.Draft.LaczFormal.RG
variable {N M : ℕ} [NeZero M]
end Erdos634.Draft.LaczFormal.RG
end
section
open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement
namespace Erdos634.Draft.LaczFormal.RG
variable {N M : ℕ} [NeZero M]
noncomputable def Asum (D : CongruentRegionDissection N) (idx : Fin N->Equiv.Perm (Fin 3)) (X : aa) : ℝ:=
  ∑ l,(cnt D idx X l : ℝ) * D.model.angleAt l
theorem nE (D : CongruentRegionDissection N) (idx : Fin N->Equiv.Perm (Fin 3)) {X : aa}
    (an : ∃ j k,(D.tile j).pts k = X) : 0 < Asum D idx X:=by
  obtain ⟨j,k,hk⟩:=an
  have hc : 1 ≤ cnt D idx X (idx j k):=by
    unfold cnt
    exact Finset.card_pos.mpr ⟨(j,k),by simp [hk]⟩
  unfold Asum
  refine Finset.sum_pos' (fun l _=>mul_nonneg (Nat.cast_nonneg _) (eL' D l).le) ⟨idx j k,Finset.mem_univ _,?_⟩
  exact mul_pos (by exact_mod_cast hc) (eL' D _)
theorem lr (D : CongruentRegionDissection N) [HasFansC D.toRegionDissection] (P : ConvPoly M) (cg : D.region = P.carrier)
    (idx : Fin N->Equiv.Perm (Fin 3)) (hidxA : ∀ i v,D.model.angleAt (idx i v) = (D.tile i).angleAt v) (k : Fin M)
    (an : ∃ j k',(D.tile j).pts k' = P.v (k + 1)) : Asum D idx (P.v (k + 1)) = P.angle (k + 1):=by
  classical
  have hpi:=Real.pi_pos
  set V:=P.v (k + 1) with hVdef
  obtain ⟨pT,qT,F,hpd,hqd,hcr,h1,h2,h3,h4,h5⟩:=iN D.toRegionDissection P cg k an
  have hqT : qT ≠ 0:=by intro h; rw [h] at hcr; unfold crs at hcr; simp at hcr
  obtain ⟨i0,k0,hk0⟩:=an
  have me : V ∈ (D.tile i0).carrier:=hk0 ▸ subset_convexHull ℝ _ ⟨k0,rfl⟩
  have kZ:=iU D.toRegionDissection F hcr h1 h2 h3 h4
  have hwlt:=fQ hcr
  have lY:=cc (Or.inl hcr : aJ pT qT)
  have oJ : ∀ x : AtV D.toRegionDissection V,∃ k,(D.tile x.1).pts k = V:=by
    intro x
    rcases F.hspec x with ⟨k,hk,-⟩ | ⟨hnv,m',-,-,hq,-⟩
    · exact ⟨k,hk⟩
    · exfalso
      have hw : wd (F.p x) (F.q x) = Real.pi:=by rw [hq]; exact aN (F.hok x).ne_p
      have hle : wd (F.p x) (F.q x) ≤ ∑ y : AtV D.toRegionDissection V,wd (F.p y) (F.q y):=
        Finset.single_le_sum (f:=fun y=>wd (F.p y) (F.q y)) (fun y _=>(cc (F.hok y)).le) (Finset.mem_univ x)
      linarith
  have qr : Strn D.toRegionDissection V = ∅:=by
    ext j
    simp only [Strn,Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false,not_and,not_forall,not_not]
    intro hj
    exact oJ ⟨j,hj⟩
  have db:=cr D idx hidxA F
  have lZ : ∑ j : Bool,wd (F.pe j) (F.qe j) = Real.pi + (Real.pi - wd pT qT):=by
    rw [Fintype.sum_bool,h1,h2,h3,h4,aN hqT,dN hcr]; ring
  rw [qr,lZ] at db
  simp only [Finset.card_empty,Nat.cast_zero,mul_zero,add_zero] at db
  have qF : Asum D idx V = wd pT qT:=by unfold Asum; linarith
  have hθ : P.angle (k + 1) = wd pT qT:=by
    obtain ⟨ρ,hρ,br⟩:=P.vertex_local_T P.three_le k
    have hN : 0 < N:=Fin.pos i0
    have hT1 : (P.locTri P.three_le k).pts 1 = V:=rfl
    have jB : ∀ y,dist y ((P.locTri P.three_le k).pts 1) < ρ->(y ∈ D.region ↔ y ∈ (P.locTri P.three_le k).carrier):=by
      intro y hy; rw [cg]; exact br y hy
    have hs:=aL D.toRegionDissection hN (P.locTri P.three_le k) hρ jB
    have qL:=ck D.toRegionDissection V F.p F.q F.hwd
    have lG : wd pT qT = (P.locTri P.three_le k).localAngle V:=by
      rw [← kZ,qL]; exact hs
    have hloc : (P.locTri P.three_le k).localAngle V = P.angle (k + 1):=by
      have:=Tri.localAngle_vertex (P.locTri P.three_le k) 1
      rw [hT1] at this
      rw [this]
      unfold ConvPoly.angle cornerAngle
      have e1 : k + 1 - 1 = k:=by simp
      have e2 : k + 1 + 1 = k + 2:=(ConvPoly.fin_facts P.three_le k).2.2.2.2.2
      rw [e1,e2,EuclideanGeometry.angle_comm (P.v k)]
      rfl
    rw [← hloc,lG]
  rw [qF,hθ]
theorem mD (D : CongruentRegionDissection N) [HasFansC D.toRegionDissection] (P : ConvPoly M) (cg : D.region = P.carrier)
    (idx : Fin N->Equiv.Perm (Fin 3)) (hidxA : ∀ i v,D.model.angleAt (idx i v) = (D.tile i).angleAt v) {X : aa}
    (an : ∃ j k,(D.tile j).pts k = X) :
    (X ∈ interior D.region /\ (Asum D idx X = 2 * Real.pi \/ Asum D idx X = Real.pi)) \/
    ((X ∉ interior D.region) /\ (Asum D idx X = Real.pi \/ ∃ k : Fin M,X = P.v (k + 1) /\ Asum D idx X = P.angle (k + 1))):=by
  classical
  have hpi:=Real.pi_pos
  have hA:=nE D idx an
  by_cases cT : X ∈ interior D.region
  · left
    refine ⟨cT,?_⟩
    obtain ⟨F⟩:=co D.toRegionDissection X an cT
    have db:=dF D idx hidxA F inferInstance
    have hAe : Asum D idx X + Real.pi * ((Strn D.toRegionDissection X).card : ℝ) = 2 * Real.pi:=db
    rcases Nat.lt_or_ge (Strn D.toRegionDissection X).card 2 with hlt | hge
    · interval_cases hc : (Strn D.toRegionDissection X).card
      · left; simpa using hAe
      · right; simp at hAe; linarith
    · exfalso
      have : (2 : ℝ) ≤ (Strn D.toRegionDissection X).card:=by exact_mod_cast hge
      nlinarith
  · right
    refine ⟨cT,?_⟩
    rcases kU D.toRegionDissection P cg an with h | ⟨i,t,ht0,ht1,hXt⟩ | ⟨k,hXk⟩
    · exact absurd h cT
    · left
      subst hXt
      obtain ⟨pT,F,hpd,hpe,hqe,hTgt⟩:=jX D.toRegionDissection P cg i ht0 ht1 an
      have hpT : pT ≠ 0:=hpd.ne_left
      have db:=cr D idx hidxA F
      have lZ : ∑ j : Unit,wd (F.pe j) (F.qe j) = Real.pi:=by
        rw [Fintype.sum_unique]
        show wd (F.pe ()) (F.qe ()) = Real.pi
        rw [hpe,hqe,lA hpT]
      rw [lZ] at db
      have hAe : Asum D idx ((1 - t) • P.v i + t • P.v (i + 1)) +
          Real.pi * ((Strn D.toRegionDissection ((1 - t) • P.v i + t • P.v (i + 1))).card : ℝ) = Real.pi:=by
        unfold Asum; linarith
      rcases Nat.eq_zero_or_pos (Strn D.toRegionDissection ((1 - t) • P.v i + t • P.v (i + 1))).card with h0 | h0
      · rw [h0] at hAe; simpa using hAe
      · exfalso
        have : (1 : ℝ) ≤ (Strn D.toRegionDissection ((1 - t) • P.v i + t • P.v (i + 1))).card:=by exact_mod_cast h0
        nlinarith
    · right
      refine ⟨k,hXk,?_⟩
      subst hXk
      exact lr D P cg idx hidxA k an
end Erdos634.Draft.LaczFormal.RG
end
section
open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement
namespace Erdos634.Draft.LaczFormal.RG
variable {N M : ℕ} [NeZero M]
theorem fd (D : CongruentRegionDissection N) (idx : Fin N->Equiv.Perm (Fin 3)) (l : Fin 3) :
    ∑ v ∈ vtxSet D.toRegionDissection,cnt D idx v l = N:=by
  classical
  set s : Fs (Fin N × Fin 3):=Finset.univ.filter (fun p=>idx p.1 p.2 = l) with hs
  have cj : s.card = N:=by
    have : s.card = (Finset.univ : Fs (Fin N)).card:=by
      refine Finset.card_bij (fun p _=>p.1) (fun _ _=>Finset.mem_univ _) ?_ ?_
      · intro p hp q hq hpq
        simp only [hs,Finset.mem_filter,Finset.mem_univ,true_and] at hp hq
        have h1 : p.1 = q.1:=hpq
        have h2 : idx p.1 p.2 = idx p.1 q.2:=by rw [hp,h1,hq]
        exact Prod.ext h1 ((idx p.1).injective h2)
      · intro i _
        refine ⟨(i,(idx i).symm l),?_,rfl⟩
        simp [hs]
    rw [this]; simp
  have rj:=Finset.card_eq_sum_card_fiberwise (f:=fun p : Fin N × Fin 3=>(D.tile p.1).pts p.2) (s:=s) (t:=vtxSet D.toRegionDissection)
    (fun p _=>cq.mpr ⟨p.1,p.2,rfl⟩)
  refine Eq.trans ?_ cj
  rw [rj]
  refine Finset.sum_congr rfl fun v _=>?_
  unfold cnt
  congr 1
  ext p
  simp [hs,and_comm]
end Erdos634.Draft.LaczFormal.RG
end
section
open scoped Classical
namespace Erdos634.Geometry
end Erdos634.Geometry
end
section
open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement
namespace Erdos634.Draft.LaczFormal.RG
variable {N : ℕ}
noncomputable def convPoly3 (a b c : aa) (h : 0 < ai (b - a) (c - a)) : ConvPoly 3 where
  v:=![a,b,c]
  three_le:=le_refl _
  left:=by
    intro i j hji hji1
    unfold ai at h ⊢
    simp only [PiLp.sub_apply] at h
    fin_cases i <;> fin_cases j <;> simp at hji hji1 ⊢ <;> nlinarith [h]
theorem dX (a b c : aa) (h : 0 < ai (b - a) (c - a)) : (convPoly3 a b c h).carrier = (triOf a b c h).carrier:=by
  ext y
  rw [fZ]
  unfold ConvPoly.carrier convPoly3
  simp only [Set.mem_setOf_eq]
  constructor
  · intro hh
    exact ⟨by simpa using hh 0,by simpa using hh 1,by simpa using hh 2⟩
  · rintro ⟨h1,h2,h3⟩ i
    fin_cases i
    · simpa using h1
    · simpa using h2
    · simpa using h3
theorem eO (a b c : aa) (h : 0 < ai (b - a) (c - a)) (i : Fin 3) :
    (convPoly3 a b c h).angle i = (triOf a b c h).angleAt i:=by
  unfold ConvPoly.angle Tri.angleAt cornerAngle
  have e : i - 1 = i + 2:=by fin_cases i <;> decide
  rw [e,EuclideanGeometry.angle_comm]
  rfl
end Erdos634.Draft.LaczFormal.RG
end
section
open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement
namespace Erdos634.Draft.LaczFormal.RG
variable {N M : ℕ} [NeZero M]
theorem mn {α : ℝ} (hα : ¬ ∃ r : ℚ,α = (r : ℝ) * Real.pi) (A B : ℤ)
    (h : (A : ℝ) * α = (B : ℝ) * (Real.pi / 3)) : A = 0 /\ B = 0:=by
  have hpi:=Real.pi_pos
  by_cases hA : A = 0
  · subst hA
    refine ⟨rfl,?_⟩
    have : (B : ℝ) * (Real.pi / 3) = 0:=by rw [← h]; simp
    rcases mul_eq_zero.mp this with h1 | h1
    · exact_mod_cast h1
    · exfalso; linarith
  · exfalso
    apply hα
    have hA' : (A : ℝ) ≠ 0:=by exact_mod_cast hA
    refine ⟨(B : ℚ) / (3 * (A : ℚ)),?_⟩
    push_cast
    field_simp
    linarith
end Erdos634.Draft.LaczFormal.RG
end
section
open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement
namespace Erdos634.Draft.LaczFormal.RG
variable {N : ℕ}
theorem exists_convpoly_of_tri (T : Tri) :
    ∃ P : ConvPoly 3,P.carrier = T.carrier /\ ∃ τ : Equiv.Perm (Fin 3),∀ i,P.angle i = T.angleAt (τ i):=by
  have dh : T.det = ai (T.pts 1 - T.pts 0) (T.pts 2 - T.pts 0):=rfl
  rcases T.det_pos_or_neg with ag | bf
  · have h : 0 < ai (T.pts 1 - T.pts 0) (T.pts 2 - T.pts 0):=by rw [← dh]; exact ag
    refine ⟨convPoly3 (T.pts 0) (T.pts 1) (T.pts 2) h,?_,1,fun i=>?_⟩
    · rw [dX]
      show convexHull ℝ (Set.range ![T.pts 0,T.pts 1,T.pts 2]) = convexHull ℝ (Set.range T.pts)
      have : (![T.pts 0,T.pts 1,T.pts 2] : Fin 3->aa) = T.pts:=by
        funext k; fin_cases k <;> rfl
      rw [this]
    · rw [eO]
      fin_cases i <;> rfl
  · have h : 0 < ai (T.pts 2 - T.pts 0) (T.pts 1 - T.pts 0):=by
      have : ai (T.pts 2 - T.pts 0) (T.pts 1 - T.pts 0) = - T.det:=by
        rw [dh]; unfold ai; ring
      rw [this]; linarith
    refine ⟨convPoly3 (T.pts 0) (T.pts 2) (T.pts 1) h,?_,Equiv.swap 1 2,fun i=>?_⟩
    · rw [dX]
      show convexHull ℝ (Set.range ![T.pts 0,T.pts 2,T.pts 1]) = convexHull ℝ (Set.range T.pts)
      congr 1
      ext x
      simp only [Set.mem_range]
      constructor
      · rintro ⟨k,rfl⟩
        fin_cases k
        · exact ⟨0,rfl⟩
        · exact ⟨2,rfl⟩
        · exact ⟨1,rfl⟩
      · rintro ⟨k,rfl⟩
        fin_cases k
        · exact ⟨0,rfl⟩
        · exact ⟨2,rfl⟩
        · exact ⟨1,rfl⟩
    · rw [eO]
      fin_cases i
      · show cornerAngle _ _ _ = cornerAngle _ _ _
        simp [triOf,cornerAngle,Tri.angleAt]
        rw [EuclideanGeometry.angle_comm]
        rfl
      · show cornerAngle _ _ _ = cornerAngle _ _ _
        simp [triOf,cornerAngle]
        rw [EuclideanGeometry.angle_comm]
      · show cornerAngle _ _ _ = cornerAngle _ _ _
        simp [triOf,cornerAngle]
        rw [EuclideanGeometry.angle_comm]
end Erdos634.Draft.LaczFormal.RG
end
section
open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement
namespace Erdos634.Draft.LaczFormal.RG
end Erdos634.Draft.LaczFormal.RG
end
namespace OMA.E634S
open Erdos634.Geometry
abbrev Tr:=Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))
def ofS (s : Tr) : Tri:=⟨s.points,s.independent⟩
theorem fK (s : Tr) : (ofS s).carrier = s.closedInterior:=by
  simp [Tri.carrier,ofS]
noncomputable def basisOf (s : Tr) : AffineBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2)):=
  ⟨s.points,s.independent,
    s.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)⟩
theorem dc (s : Tr) : ⇑(basisOf s) = s.points:=rfl
theorem aD (s : Tr) : interior (ofS s).carrier ⊆ s.interior:=by
  intro x hx
  have hx' : x ∈ interior (convexHull ℝ (Set.range (basisOf s))):=by
    rw [dc]; exact hx
  rw [AffineBasis.interior_convexHull] at hx'
  have ag : ∀ i,0 < (basisOf s).coord i x:=hx'
  have hsum : ∑ i,(basisOf s).coord i x = 1:=(basisOf s).sum_coord_apply_eq_one x
  have mR : Finset.univ.affineCombination ℝ s.points (fun i=>(basisOf s).coord i x) = x:=by
    have:=(basisOf s).affineCombination_coord_eq_self x
    rwa [dc] at this
  rw [← mR,Affine.Simplex.affineCombination_mem_interior_iff hsum]
  intro i
  refine ⟨ag i,?_⟩
  have h0:=ag 0
  have h1:=ag 1
  have h2:=ag 2
  rw [Fin.sum_univ_three] at hsum
  fin_cases i <;> simp <;> linarith
theorem cL {s t : Tr} (h : Congruent s.points t.points) : (ofS s).Congruent (ofS t):=by
  apply Erdos634.SssCongruent.congruent_of_dist
  intro i j
  have:=h i j
  simp only [edist_dist] at this
  exact (ENNReal.ofReal_eq_ofReal_iff dist_nonneg dist_nonneg).mp this
noncomputable def mk {p : ℕ} (T : Tr) (Ts : Fin p->Tr)
    (hc : ∀ i j,Congruent (Ts i).points (Ts j).points)
    (hd : Pairwise (fun i j=>Disjoint (Ts i).interior (Ts j).interior))
    (hu : ⋃ i,(Ts i).closedInterior = T.closedInterior) (t : Fin p) : CongruentDissection p:=
  { target:=ofS T
    tile:=fun i=>ofS (Ts i)
    covers:=by simp only [fK]; exact hu
    interiors_disjoint:=fun i j hij=>
      (hd hij).mono (aD _) (aD _)
    model:=ofS (Ts t)
    tiles_congruent:=fun i=>cL (hc i t) }
theorem target_angleAt {p : ℕ} (T : Tr) (Ts : Fin p->Tr)
    (hc : ∀ i j,Congruent (Ts i).points (Ts j).points)
    (hd : Pairwise (fun i j=>Disjoint (Ts i).interior (Ts j).interior))
    (hu : ⋃ i,(Ts i).closedInterior = T.closedInterior) (t : Fin p) (k : Fin 3) :
    (mk T Ts hc hd hu t).target.angleAt k =
      EuclideanGeometry.angle (T.points (k + 1)) (T.points k) (T.points (k + 2)):=rfl
theorem model_angleAt {p : ℕ} (T : Tr) (Ts : Fin p->Tr)
    (hc : ∀ i j,Congruent (Ts i).points (Ts j).points)
    (hd : Pairwise (fun i j=>Disjoint (Ts i).interior (Ts j).interior))
    (hu : ⋃ i,(Ts i).closedInterior = T.closedInterior) (t : Fin p) (k : Fin 3) :
    (mk T Ts hc hd hu t).model.angleAt k =
      EuclideanGeometry.angle ((Ts t).points (k + 1)) ((Ts t).points k) ((Ts t).points (k + 2)):=rfl
end OMA.E634S
namespace OMA.E634H
theorem vec_comp {f : Fin 3->ℝ} {σ : Equiv.Perm (Fin 3)} {x y z : ℝ} (h : f ∘ σ = ![x,y,z]) :
    f (σ 0) = x /\ f (σ 1) = y /\ f (σ 2) = z:=
  ⟨by simpa using congrFun h 0,by simpa using congrFun h 1,by simpa using congrFun h 2⟩
end OMA.E634H
namespace OMA.E634S
open Erdos634.Geometry
end OMA.E634S
namespace OMA.HalfFan
open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph
  Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal.RG Erdos634.TilePlacement
def bt (f : ℕ->Bool) : ℕ->Bool
  | 0 => false
  | k + 1 => xor (bt f k) (f k)
theorem mB (f g : ℕ->Bool) (k : ℕ) :
    bt (fun j=>xor (f j) (g j)) k = xor (bt f k) (bt g k):=by
  induction k with
  | zero => rfl
  | succ k ih => 
    simp only [bt,ih]
    cases bt f k <;> cases bt g k <;> cases f k <;> cases g k <;> rfl
theorem iZ (A : ℕ->Bool) (k : ℕ) :
    bt (fun j=>xor (A j) (A (j + 1))) k = xor (A 0) (A k):=by
  induction k with
  | zero => simp [bt]
  | succ k ih => 
    simp only [bt,ih]
    cases A 0 <;> cases A k <;> cases A (k + 1) <;> rfl
theorem dY (f : ℕ->Bool) (k : ℕ) (h : bt f k = true) :
    ∃ j < k,f j = true:=by
  induction k with
  | zero => simp [bt] at h
  | succ k ih => 
    simp only [bt] at h
    cases hf : f k
    · rw [hf,Bool.xor_false] at h
      obtain ⟨j,hj,hfj⟩:=ih h
      exact ⟨j,Nat.lt_succ_of_lt hj,hfj⟩
    · exact ⟨k,Nat.lt_succ_self k,hf⟩
theorem dH (f : ℕ->Bool) (k : ℕ) :
    bt f k = decide (((Finset.range k).filter (fun j=>f j = true)).card % 2 = 1):=by
  induction k with
  | zero => simp [bt]
  | succ k ih => 
    rw [bt,ih,Finset.range_add_one,Finset.filter_insert]
    cases hf : f k
    · simp only [Bool.false_eq_true,↓reduceIte,Bool.xor_false]
    · simp only [↓reduceIte,Finset.card_insert_of_notMem (by simp : k ∉ (Finset.range k).filter _)]
      set c:=((Finset.range k).filter (fun j=>f j = true)).card
      have kD : c % 2 = 0 \/ c % 2 = 1:=by omega
      rcases kD with h0 | h1
      · simp [h0,Nat.add_mod]
      · simp [h1,Nat.add_mod]
theorem lu (P Q : ℕ->Bool) {m : ℕ} (hper : P m = P 0)
    (hodd : ((Finset.range m).filter (fun j=>xor (P j) (Q j) = true)).card % 2 = 1) :
    ∃ j < m,xor (Q j) (P (j + 1)) = true:=by
  have h1 : bt (fun j=>xor (P j) (Q j)) m = true:=by
    rw [dH,hodd]; rfl
  have h2 : bt (fun j=>xor (xor (P j) (Q j)) (xor (Q j) (P (j + 1)))) m =
      xor (P 0) (P m):=by
    have rg : (fun j=>xor (xor (P j) (Q j)) (xor (Q j) (P (j + 1)))) =
        (fun j=>xor (P j) (P (j + 1))):=by
      funext j; cases P j <;> cases Q j <;> cases P (j + 1) <;> rfl
    rw [rg]; exact iZ P m
  rw [mB,h1,hper] at h2
  have h3 : bt (fun j=>xor (Q j) (P (j + 1))) m = true:=by
    cases hb : bt (fun j=>xor (Q j) (P (j + 1))) m
    · rw [hb] at h2; cases P 0 <;> simp at h2
    · rfl
  exact dY _ m h3
theorem ix (P Q : ℕ->Bool) : ∀ m : ℕ,0 < m->
    xor (bt (fun j=>xor (P j) (Q j)) m) (bt (fun j=>xor (Q j) (P (j + 1))) (m - 1)) =
      xor (P 0) (Q (m - 1))
  | 0,h => absurd h (Nat.lt_irrefl 0)
  | 1,_ => by simp [bt]
  | k + 2,_ => by
    have ih:=ix P Q (k + 1) (Nat.succ_pos k)
    simp only [Nat.add_sub_cancel] at ih ⊢
    change xor (xor (bt (fun j=>xor (P j) (Q j)) (k + 1)) (xor (P (k + 1)) (Q (k + 1))))
      (xor (bt (fun j=>xor (Q j) (P (j + 1))) k) (xor (Q k) (P (k + 1)))) = xor (P 0) (Q (k + 1))
    set A:=bt (fun j=>xor (P j) (Q j)) (k + 1)
    set B:=bt (fun j=>xor (Q j) (P (j + 1))) k
    have hAB : xor A B = xor (P 0) (Q k):=ih
    cases hA : A <;> cases hB : B <;> cases hP0 : P 0 <;> cases hQk : Q k <;>
      cases hPk1 : P (k + 1) <;> cases hQk1 : Q (k + 1) <;> simp_all
theorem gt (P Q : ℕ->Bool) {m : ℕ} (hm : 0 < m)
    (heven : ((Finset.range m).filter (fun j=>xor (P j) (Q j) = true)).card % 2 = 0)
    (lM : xor (P 0) (Q (m - 1)) = true) :
    ∃ j < m - 1,xor (Q j) (P (j + 1)) = true:=by
  have h1 : bt (fun j=>xor (P j) (Q j)) m = false:=by
    rw [dH,heven]; rfl
  have h2:=ix P Q m hm
  rw [h1,Bool.false_xor,lM] at h2
  exact dY _ (m - 1) h2
theorem en (M : Tri) {u v w : Fin 3} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    dist (M.pts u) (M.pts v) = M.oppLen w:=by
  fin_cases u <;> fin_cases v <;> fin_cases w <;>
    simp [Tri.oppLen] at huv huw hvw ⊢ <;> exact dist_comm _ _
theorem kL (k : Fin 3) (fl : Bool) : bJ k fl ≠ bI k fl:=by
  fin_cases k <;> cases fl <;> decide
theorem ct {N : ℕ} (D : CongruentRegionDissection N) (idx : Fin N->Equiv.Perm (Fin 3))
    (aF : ∀ i k k',dist ((D.tile i).pts k) ((D.tile i).pts k') =
      dist (D.model.pts (idx i k)) (D.model.pts (idx i k')))
    (hab : slen D 0 ≠ slen D 1) (hac : slen D 0 ≠ slen D 2)
    {X : aa} {i : Fin N} {k : Fin 3} {fl : Bool} {p q : V2}
    (hk : (D.tile i).pts k = X)
    (hp : p = ad ((D.tile i).pts (bJ k fl) - X))
    (hq : q = ad ((D.tile i).pts (bI k fl) - X)) :
    xor (decide (nsq p = slen D 0 ^ 2)) (decide (nsq q = slen D 0 ^ 2)) =
      decide (idx i k ≠ 0):=by
  have hi1 : idx i (bJ k fl) ≠ idx i k:=(idx i).injective.ne (jg k fl)
  have hi2 : idx i (bI k fl) ≠ idx i k:=(idx i).injective.ne (jf k fl)
  have hi3 : idx i (bJ k fl) ≠ idx i (bI k fl):=(idx i).injective.ne (kL k fl)
  have hdp' : dist ((D.tile i).pts (bJ k fl)) X = slen D (idx i (bI k fl)):=by
    calc dist ((D.tile i).pts (bJ k fl)) X
        = dist ((D.tile i).pts (bJ k fl)) ((D.tile i).pts k):=by rw [hk]
      _ = dist (D.model.pts (idx i (bJ k fl))) (D.model.pts (idx i k)):=aF _ _ _
      _ = slen D (idx i (bI k fl)):=en D.model hi1 hi3 hi2.symm
  have hdq' : dist ((D.tile i).pts (bI k fl)) X = slen D (idx i (bJ k fl)):=by
    calc dist ((D.tile i).pts (bI k fl)) X
        = dist ((D.tile i).pts (bI k fl)) ((D.tile i).pts k):=by rw [hk]
      _ = dist (D.model.pts (idx i (bI k fl))) (D.model.pts (idx i k)):=aF _ _ _
      _ = slen D (idx i (bJ k fl)):=en D.model hi2 hi3.symm hi1.symm
  have hdp : nsq p = slen D (idx i (bI k fl)) ^ 2:=by rw [hp,aS,hdp']
  have hdq : nsq q = slen D (idx i (bJ k fl)) ^ 2:=by rw [hq,aS,hdq']
  have hsl : ∀ l : Fin 3,slen D l ^ 2 = slen D 0 ^ 2 ↔ l = 0:=by
    intro l
    rw [pow_left_inj₀ (bd D l).le (bd D 0).le two_ne_zero]
    fin_cases l
    · simp
    · exact ⟨fun h=>absurd h.symm hab,fun h=>by cases h⟩
    · exact ⟨fun h=>absurd h.symm hac,fun h=>by cases h⟩
  rw [hdp,hdq]; simp only [hsl]
  generalize idx i k = a0 at hi1 hi2 ⊢
  generalize idx i (bJ k fl) = a1 at hi1 hi3 ⊢
  generalize idx i (bI k fl) = a2 at hi2 hi3 ⊢
  fin_cases a0 <;> fin_cases a1 <;> fin_cases a2 <;> simp at hi1 hi2 hi3 ⊢
theorem iK {N : ℕ} (D : RegionDissection N) {X : aa} {κ : Type} [Fintype κ]
    (F : ExtFan D X κ) (j0 : ℕ) (S : AtV D X ⊕ κ) (hS : F.e j0 = S)
    (hSwd : wd (Sum.elim F.p F.pe S) (Sum.elim F.q F.qe S) = Real.pi)
    {m : ℕ} (hK : Fintype.card (AtV D X ⊕ κ) = m + 1)
    {t : ℕ} (ht : t + 1 < m)
    (x y : AtV D X) (hx : F.e (j0 + 1 + t) = Sum.inl x) (hy : F.e (j0 + 1 + t + 1) = Sum.inl y) :
    bh D (F.q x) X:=by
  have mh : 0 < Fintype.card (AtV D X ⊕ κ):=by omega
  have mZ : ∀ a q : ℕ,F.e (a + Fintype.card (AtV D X ⊕ κ) * q) = F.e a:=by
    intro a q
    induction q with
    | zero => simp
    | succ q ih => 
      have : a + Fintype.card (AtV D X ⊕ κ) * (q + 1) =
          a + Fintype.card (AtV D X ⊕ κ) * q + Fintype.card (AtV D X ⊕ κ):=by ring
      rw [this,F.hper,ih]
  have kD : ∀ n : ℕ,F.e n = F.e (n % Fintype.card (AtV D X ⊕ κ)):=by
    intro n
    conv_lhs=>rw [← Nat.mod_add_div n (Fintype.card (AtV D X ⊕ κ))]
    exact mZ _ _
  have la : ∀ c : ℕ,∀ o : AtV D X ⊕ κ,∃ r < Fintype.card (AtV D X ⊕ κ),F.e (c + r) = o:=by
    intro c o
    obtain ⟨j,hj,hej⟩:=F.hsurj o
    let r:=(j + Fintype.card (AtV D X ⊕ κ) - c % Fintype.card (AtV D X ⊕ κ)) % Fintype.card (AtV D X ⊕ κ)
    refine ⟨r,Nat.mod_lt _ mh,?_⟩
    rw [kD (c + r)]
    have hcm : (c + r) % Fintype.card (AtV D X ⊕ κ) = j:=by
      have h1 : (c + r) % Fintype.card (AtV D X ⊕ κ) =
          (c % Fintype.card (AtV D X ⊕ κ) +
            (j + Fintype.card (AtV D X ⊕ κ) - c % Fintype.card (AtV D X ⊕ κ))) %
            Fintype.card (AtV D X ⊕ κ):=by simp only [r,Nat.add_mod,Nat.mod_mod]
      have h2 : c % Fintype.card (AtV D X ⊕ κ) ≤ j + Fintype.card (AtV D X ⊕ κ):=by
        have:=Nat.mod_lt c mh; omega
      rw [h1,Nat.add_sub_cancel' h2,Nat.add_mod_right,Nat.mod_eq_of_lt hj]
    rw [hcm,hej]
  have mW : ∀ c : ℕ,
      ∑ r ∈ Finset.range (Fintype.card (AtV D X ⊕ κ)),
        wd (Sum.elim F.p F.pe (F.e (c + r))) (Sum.elim F.q F.qe (F.e (c + r))) = 2 * Real.pi:=by
    intro c
    let φ : Fin (Fintype.card (AtV D X ⊕ κ))->AtV D X ⊕ κ:=fun r=>F.e (c + r)
    have hinj : Function.Injective φ:=by
      intro a b hab
      have h1:=kD (c + a); have h2:=kD (c + b)
      have heq:=F.hinj (Nat.mod_lt (c + a) mh) (Nat.mod_lt (c + b) mh) (by rw [← h1,← h2]; exact hab)
      have h3 : (a : ℕ) ≡ b [MOD Fintype.card (AtV D X ⊕ κ)]:=Nat.ModEq.add_left_cancel' c heq
      exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt h3 a.2 b.2)
    have nv : Function.Bijective φ:=
      (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj,by simp⟩
    rw [Finset.sum_range]
    exact (Fintype.sum_bijective φ nv
      (fun r=>wd (Sum.elim F.p F.pe (φ r)) (Sum.elim F.q F.qe (φ r)))
      (fun o=>wd (Sum.elim F.p F.pe o) (Sum.elim F.q F.qe o))
      (fun _=>rfl)).trans (by rw [Fintype.sum_sum_type]; exact F.hsum)
  have ey : ∀ o : AtV D X ⊕ κ,aJ (Sum.elim F.p F.pe o) (Sum.elim F.q F.qe o):=by
    rintro (a | b); exact F.hok a; exact F.hokE b
  have ok : ∀ o : AtV D X ⊕ κ,¬ Par (Sum.elim F.p F.pe o) (av (F.q x)):=by
    intro o hs
    set c:=j0 + 1 + t + 1
    let u' : ℕ->V2:=fun r=>Sum.elim F.p F.pe (F.e (c + r))
    let v' : ℕ->V2:=fun r=>Sum.elim F.q F.qe (F.e (c + r))
    have mt : Par (u' 0) (F.q x):=by
      have hP:=F.hP (j0 + 1 + t); rw [hx] at hP; simpa [u',c] using hP
    obtain ⟨m',hm'lt,hsm'⟩:=la c o
    have hm'0 : m' ≠ 0:=by
      rintro rfl; simp only [add_zero] at hsm'
      exact ir mt (by simp only [u',add_zero,hsm']; exact hs)
    have hu0 : ∀ r,u' r ≠ 0:=fun r=>(ey _).ne_p
    have al : ∀ r,Par (u' (r + 1)) (v' r):=fun r=>by simpa [u',v',Nat.add_assoc] using F.hP (c + r)
    have lc : ∃ t' : ℝ,0 < t' /\ u' m' = (-(t' * (u' 0).1),-(t' * (u' 0).2)):=by
      have hum : Par (u' m') (av (F.q x)):=by simp only [u',hsm']; exact hs
      obtain ⟨a,ha,hau⟩:=hum.smul; obtain ⟨b,hb,hbu⟩:=mt.smul
      refine ⟨a / b,div_pos ha hb,?_⟩
      rw [hau,hbu]; unfold av; ext <;> simp <;> field_simp
    have nL:=mW c
    have lm : 0 < ∑ r ∈ Finset.range m',wd (u' r) (v' r):=
      Finset.sum_pos (fun r _=>cc (ey _)) ⟨0,Finset.mem_range.mpr (Nat.pos_of_ne_zero hm'0)⟩
    have pd : ∑ r ∈ Finset.range m',wd (u' r) (v' r) < 2 * Real.pi:=by
      rw [← nL,← Finset.sum_range_add_sum_Ico (fun r=>wd (u' r) (v' r)) hm'lt.le]
      have : 0 < ∑ r ∈ Finset.Ico m' (Fintype.card (AtV D X ⊕ κ)),wd (u' r) (v' r):=
        Finset.sum_pos (fun r _=>cc (ey _)) ⟨m',Finset.mem_Ico.mpr ⟨le_rfl,hm'lt⟩⟩
      linarith
    have hπ : ∑ r ∈ Finset.range m',wd (u' r) (v' r) = Real.pi:=
      lX u' v' hu0 al m' lc lm pd
    set rs:=m - 1 - t
    have pk : F.e (c + rs) = S:=by
      have heq : c + rs = j0 + Fintype.card (AtV D X ⊕ κ):=by omega
      rw [heq,F.hper,hS]
    have mS : wd (u' rs) (v' rs) = Real.pi:=by simp only [u',v',pk]; exact hSwd
    by_cases hlt : rs < m'
    · have aE : ({0,rs} : Fs ℕ) ⊆ Finset.range m':=by
        intro z hz; simp only [Finset.mem_insert,Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
      have hle:=Finset.sum_le_sum_of_subset_of_nonneg (f:=fun r=>wd (u' r) (v' r)) aE
        (fun r _ _=>(cc (ey (F.e (c + r)))).le)
      rw [Finset.sum_pair (by omega : (0 : ℕ) ≠ rs),mS,hπ] at hle
      linarith [cc (ey (F.e (c + 0)))]
    · push Not at hlt
      have aE : insert m (insert rs (Finset.range m')) ⊆ Finset.range (Fintype.card (AtV D X ⊕ κ)):=by
        intro z hz; simp only [Finset.mem_insert,Finset.mem_range] at hz ⊢
        rcases hz with rfl | rfl | hz <;> omega
      have hle:=Finset.sum_le_sum_of_subset_of_nonneg (f:=fun r=>wd (u' r) (v' r)) aE
        (fun r _ _=>(cc (ey (F.e (c + r)))).le)
      have pQ : m ∉ insert rs (Finset.range m'):=by simp only [Finset.mem_insert,Finset.mem_range,not_or]; omega
      have oI : rs ∉ Finset.range m':=by simp only [Finset.mem_range]; omega
      rw [Finset.sum_insert pQ,Finset.sum_insert oI,mS,hπ,nL] at hle
      linarith [cc (ey (F.e (c + m)))]
  apply F.noBack_of_none
  intro s
  refine ⟨ok (Sum.inl s),fun h=>?_⟩
  obtain ⟨j,-,hej⟩:=F.hsurj (Sum.inl s)
  have hP:=F.hP j; rw [hej] at hP; simp only [Sum.elim_inl] at hP
  exact ok (F.e (j + 1)) (hP.trans h)
theorem ib {N : ℕ} (D : CongruentRegionDissection N) [HasFansC D.toRegionDissection]
    (idx : Fin N->Equiv.Perm (Fin 3))
    (aF : ∀ i k k',dist ((D.tile i).pts k) ((D.tile i).pts k') =
      dist (D.model.pts (idx i k)) (D.model.pts (idx i k')))
    (hidxA : ∀ i v,D.model.angleAt (idx i v) = (D.tile i).angleAt v)
    (hnc : NotComb (slen D 0) (slen D 1) (slen D 2))
    (hab : slen D 0 ≠ slen D 1) (hac : slen D 0 ≠ slen D 2)
    {X H : aa} (hE : cN D.toRegionDissection (slen D 0) X H) :
    H ∈ interior D.region /\ Asum D idx H = Real.pi /\
      ((cnt D idx H 1 + cnt D idx H 2) % 2 = 0->
        ∃ H',cN D.toRegionDissection (slen D 0) H H'):=by
  obtain ⟨κ,_,⟨F⟩⟩:=HasFansC.fans (D:=D.toRegionDissection) H (dG _ _ hE)
  obtain ⟨d,hd,nb,hc⟩:=eA D idx aF hnc hE F
  have key : ∀ {e : V2} {u v s : AtV D.toRegionDissection H},eH D F e u v s->
      H ∈ interior D.region /\ Asum D idx H = Real.pi /\
      ((cnt D idx H 1 + cnt D idx H 2) % 2 = 0->
        ∃ H',cN D.toRegionDissection (slen D 0) H H'):=by
    intro e u v s hcfg
    obtain ⟨hc1,hc2,hc3,hc4,hc5,hc6,hc7⟩:=hcfg
    obtain ⟨ak,cT,hus,hvs,huv,j0,hj0,hes,hev,heu⟩:=F.head_cyc u v s hc1 hc2 hc3 hc4 hc5 hc6
    obtain ⟨hS1,hsum,cj⟩:=lh D idx hidxA F ak hc6 hc1
    refine ⟨cT,hsum,fun heven=>?_⟩
    set K:=Fintype.card (AtV D.toRegionDissection H)
    have rF : Fintype.card (AtV D.toRegionDissection H ⊕ κ) = K:=eo F ak
    have hKge3 : 3 ≤ K:=by
      have aE : ({u,v,s} : Fs (AtV D.toRegionDissection H)) ⊆ Finset.univ:=Finset.subset_univ _
      have hc3' : ({u,v,s} : Fs (AtV D.toRegionDissection H)).card = 3:=by
        rw [Finset.card_insert_of_notMem (by simp [huv,hus]),Finset.card_pair hvs]
      have:=Finset.card_le_card aE; rw [hc3',Finset.card_univ] at this; exact this
    set m:=K - 1
    have hKm : K = m + 1:=by omega
    let tile : ℕ->AtV D.toRegionDissection H:=fun t=>tl F ak (j0 + 1 + t)
    have jc : ∀ t,F.e (j0 + 1 + t) = Sum.inl (tile t):=fun t=>kI F ak _
    have oB : tile 0 = v:=by
      have:=jc 0; rw [add_zero,hev] at this; exact (Sum.inl.inj this).symm
    have lH : tile (m - 1) = u:=by
      have h1 : j0 + 1 + (m - 1) = j0 + (Fintype.card (AtV D.toRegionDissection H ⊕ κ) - 1):=by omega
      have:=jc (m - 1); rw [h1,heu] at this; exact (Sum.inl.inj this).symm
    have og : tl F ak j0 = s:=by
      have:=kI F ak j0; rw [hes] at this; exact (Sum.inl.inj this).symm
    have gl : ∀ t < m,tile t ≠ s:=by
      intro t ht hts; rw [← og] at hts
      have ni : j0 + (1 + t) ≡ j0 + 0 [MOD K]:=by
        change (j0 + (1 + t)) % K = (j0 + 0) % K
        simpa [K,Nat.add_assoc] using et F ak hts
      have kD' : (1 + t) % K = 0 % K:=Nat.ModEq.add_left_cancel' j0 ni
      rw [Nat.mod_eq_of_lt (by omega : 1 + t < K),Nat.zero_mod] at kD'; omega
    have od : wd (F.p s) (F.q s) = Real.pi:=by rw [hc6]; exact aN (F.hok s).ne_p
    have nK : ∑ x : AtV D.toRegionDissection H,wd (F.p x) (F.q x) = 2 * Real.pi:=by
      have h:=F.hsum; have hv : ∑ j : κ,wd (F.pe j) (F.qe j) = 0:=by haveI:=ak; simp
      rw [hv,add_zero] at h; exact h
    have kG' : ∀ x : AtV D.toRegionDissection H,x ≠ s->0 < crs (F.p x) (F.q x):=by
      intro x hxs
      rcases F.hspec x with ⟨k,hk,-⟩ | ⟨-,-,-,-,hq,-⟩
      · exact ar (F.hok x) (F.hspec x) ⟨k,hk⟩
      · exfalso
        have hwx : wd (F.p x) (F.q x) = Real.pi:=by rw [hq]; exact aN (F.hok x).ne_p
        obtain ⟨w,hws,hwx'⟩ : ∃ w : AtV D.toRegionDissection H,w ≠ s /\ w ≠ x:=by
          by_cases hxu : x = u
          · exact ⟨v,hvs,by rw [hxu]; exact huv.symm⟩
          · exact ⟨u,hus,Ne.symm hxu⟩
        have hle:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({s,x,w}))
          (fun y _ _=>(cc (F.hok y)).le)
        rw [Finset.sum_insert (by simp [Ne.symm hxs,Ne.symm hws]),
            Finset.sum_pair (Ne.symm hwx'),od,hwx,nK] at hle
        linarith [cc (F.hok w)]
    have gF : ∀ t (ht : t < m),∃ k fl,(D.tile (tile t).1).pts k = H /\
        F.p (tile t) = ad ((D.tile (tile t).1).pts (bJ k fl) - H) /\
        F.q (tile t) = ad ((D.tile (tile t).1).pts (bI k fl) - H):=by
      intro t ht
      obtain ⟨k0,hk0⟩:=F.corner_of_crs (tile t) (kG' (tile t) (gl t ht))
      exact af (F.hspec (tile t)) ⟨k0,hk0⟩
    have pO : ∀ k,(D.tile s.1).pts k ≠ H:=by
      intro k hk; have:=ar (F.hok s) (F.hspec s) ⟨k,hk⟩
      rw [hc6,ca] at this; linarith
    let P : ℕ->Bool:=fun t=>decide (nsq (F.p (tile t)) = slen D 0 ^ 2)
    let Q : ℕ->Bool:=fun t=>decide (nsq (F.q (tile t)) = slen D 0 ^ 2)
    have jC : ((Finset.range m).filter (fun t=>xor (P t) (Q t) = true)).card =
        cnt D idx H 1 + cnt D idx H 2:=by
      have oZ : cnt D idx H 1 + cnt D idx H 2 =
          (Finset.univ.filter (fun p : Fin N × Fin 3=>(D.tile p.1).pts p.2 = H /\ idx p.1 p.2 ≠ 0)).card:=by
        unfold cnt; rw [← Finset.card_union_of_disjoint]
        · congr 1; ext ⟨i,k⟩
          simp only [Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
          constructor
          · rintro (⟨h1,h2⟩ | ⟨h1,h2⟩) <;> exact ⟨h1,by rw [h2]; decide⟩
          · rintro ⟨h1,h2⟩; generalize idx i k = w at h2 ⊢
            fin_cases w; exact absurd rfl h2; exact Or.inl ⟨h1,rfl⟩; exact Or.inr ⟨h1,rfl⟩
        · rw [Finset.disjoint_left]; intro p hp1 hp2
          simp only [Finset.mem_filter] at hp1 hp2
          exact absurd (hp1.2.2.symm.trans hp2.2.2) (by decide)
      rw [oZ]
      refine Finset.card_bij (fun t ht=>((tile t).1,
          Classical.choose (gF t (Finset.mem_range.mp (Finset.mem_filter.mp ht).1)))) ?_ ?_ ?_
      · intro t ht
        have htm : t < m:=Finset.mem_range.mp (Finset.mem_filter.mp ht).1
        have jy : xor (P t) (Q t) = true:=(Finset.mem_filter.mp ht).2
        obtain ⟨fl,hk,hp,hq⟩:=Classical.choose_spec (gF t htm)
        have hax:=ct D idx aF hab hac hk hp hq
        simp only [P,Q] at jy; rw [hax] at jy
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk,of_decide_eq_true jy⟩
      · intro t1 ht1 t2 ht2 heq
        have h1m : t1 < m:=Finset.mem_range.mp (Finset.mem_filter.mp ht1).1
        have h2m : t2 < m:=Finset.mem_range.mp (Finset.mem_filter.mp ht2).1
        have lJ : tile t1 = tile t2:=Subtype.ext (congrArg Prod.fst heq)
        have ni : j0 + (1 + t1) ≡ j0 + (1 + t2) [MOD K]:=by
          change (j0 + (1 + t1)) % K = (j0 + (1 + t2)) % K
          simpa [K,Nat.add_assoc] using et F ak lJ
        have kD' : (1 + t1) % K = (1 + t2) % K:=Nat.ModEq.add_left_cancel' j0 ni
        rw [Nat.mod_eq_of_lt (by omega : 1 + t1 < K),Nat.mod_eq_of_lt (by omega : 1 + t2 < K)] at kD'
        omega
      · rintro ⟨i,k⟩ hp
        simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hp
        set x : AtV D.toRegionDissection H:=⟨i,es hp.1⟩
        have hxs : x ≠ s:=fun h=>pO k (by rw [← congrArg Subtype.val h]; exact hp.1)
        obtain ⟨r,hrK,hrx⟩:=ga F ak (j0 + 1) x
        have hrm : r < m:=by
          by_contra hge
          have hrm' : r = m:=by omega
          rw [hrm'] at hrx
          have : tl F ak (j0 + 1 + m) = s:=by
            rw [show j0 + 1 + m = j0 + K by omega,jo F ak j0,og]
          exact hxs (hrx.symm.trans this)
        have kA : tile r = x:=hrx
        obtain ⟨fl,hkr,hpr,hqr⟩:=Classical.choose_spec (gF r hrm)
        have pX : Classical.choose (gF r hrm) = k:=by
          have hi : (tile r).1 = i:=congrArg Subtype.val kA
          exact (D.tile i).indep.injective ((by rw [← hi]; exact hkr : (D.tile i).pts _ = H).trans hp.1.symm)
        have hax:=ct D idx aF hab hac hkr hpr hqr
        have jy : xor (P r) (Q r) = true:=by
          simp only [P,Q]; rw [hax]
          have hi : (tile r).1 = i:=congrArg Subtype.val kA
          set kr:=Classical.choose (gF r hrm)
          have nS : idx (tile r).1 kr = idx i k:=by rw [hi,pX]
          rw [nS]; exact decide_eq_true hp.2
        exact ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrm,jy⟩,Prod.ext (congrArg Subtype.val kA) pX⟩
    have lM : xor (P 0) (Q (m - 1)) = true:=by
      simp only [P,Q,oB,lH]
      rcases hc7 with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> simp [h1,h2]
    obtain ⟨t,ht,htxor⟩:=gt P Q (by omega) (by rw [jC]; exact heven) lM
    set x:=tile t; set y:=tile (t + 1)
    have hxy : Par (F.p y) (F.q x):=by simpa [x,y,tile,Nat.add_assoc] using jn F ak (j0 + 1 + t)
    have hnb : bh D.toRegionDissection (F.q x) H:=
      iK D.toRegionDissection F j0 (Sum.inl s) hes (by simpa using od)
        (by rw [rF,hKm]) (by omega) x y (jc t) (by simpa [Nat.add_assoc] using jc (t + 1))
    have jy' : (nsq (F.q x) = slen D 0 ^ 2 /\ nsq (F.p y) ≠ slen D 0 ^ 2) \/
        (nsq (F.q x) ≠ slen D 0 ^ 2 /\ nsq (F.p y) = slen D 0 ^ 2):=by
      dsimp only [P,Q] at htxor
      by_cases hq' : nsq (F.q x) = slen D 0 ^ 2 <;> by_cases hp' : nsq (F.p y) = slen D 0 ^ 2
      · simp [x,y,hq',hp'] at htxor
      · exact Or.inl ⟨hq',hp'⟩
      · exact Or.inr ⟨hq',hp'⟩
      · simp [x,y,hq',hp'] at htxor
    exact fD D idx aF hnc F x y
      (kG' x (gl t (by omega))) (kG' y (gl (t + 1) (by omega)))
      hxy hnb jy'
  rcases hc with ⟨P,W,hP,a,b,s,h1,h2,h3,h4,h5,h6,h7,h8⟩ | ⟨P,W,hP,a,b,s,h1,h2,h3,h4,h5,h6,h7,h8⟩
  · exact key (eH.of_left D F a b s h1 h2 h3 h4 h5 h6 h7 h8)
  · exact key (eH.of_right D F a b s h1 h2 h3 h4 h5 h6 h7 h8)
end OMA.HalfFan
namespace OMA.Leaf1Proof
open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph
  Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal.RG Erdos634.TilePlacement
  OMA.HalfFan
theorem fY {α β γ : ℝ} (hαβ : α + β = 2 * Real.pi / 3) (hγ : γ = Real.pi / 3)
    (hα : ¬ ∃ r : ℚ,α = (r : ℝ) * Real.pi) (c0 c1 c2 m : ℕ)
    (h : (c0 : ℝ) * α + c1 * β + c2 * γ = m * (Real.pi / 3)) :
    c0 = c1 /\ 2 * c0 + c2 = m:=by
  have hβ : β = 2 * Real.pi / 3 - α:=by linarith
  subst hγ; subst hβ
  have heq : (((c0 : ℤ) - c1 : ℤ) : ℝ) * α = (((m : ℤ) - 2 * c1 - c2 : ℤ) : ℝ) * (Real.pi / 3):=by
    push_cast; linear_combination h
  have:=mn hα ((c0 : ℤ) - c1) ((m : ℤ) - 2 * c1 - c2) heq
  omega
theorem kz {N : ℕ} (D : CongruentRegionDissection N) [HasFansC D.toRegionDissection]
    (idx : Fin N->Equiv.Perm (Fin 3))
    (aF : ∀ i k k',dist ((D.tile i).pts k) ((D.tile i).pts k') =
      dist (D.model.pts (idx i k)) (D.model.pts (idx i k')))
    (hidxA : ∀ i v,D.model.angleAt (idx i v) = (D.tile i).angleAt v)
    (hnc : NotComb (slen D 0) (slen D 1) (slen D 2))
    (hab : slen D 0 ≠ slen D 1) (hac : slen D 0 ≠ slen D 2)
    (hαβ : D.model.angleAt 0 + D.model.angleAt 1 = 2 * Real.pi / 3)
    (hγ : D.model.angleAt 2 = Real.pi / 3)
    (hα : ¬ ∃ r : ℚ,D.model.angleAt 0 = (r : ℝ) * Real.pi)
    {X : aa} (an : ∃ j k,(D.tile j).pts k = X) (cT : X ∈ interior D.region)
    (h0 : cnt D idx X 0 = 3) (h1 : cnt D idx X 1 = 3) (h2 : cnt D idx X 2 = 0) :
    ∃ H',cN D.toRegionDissection (slen D 0) X H':=by
  have hpi:=Real.pi_pos
  obtain ⟨F⟩:=co D.toRegionDissection X an cT
  have ak : IsEmpty Empty:=inferInstance
  have db:=dF D idx hidxA F ak
  have rE : (Strn D.toRegionDissection X).card = 0:=by
    by_contra hne
    have h1' : (1 : ℝ) ≤ (Strn D.toRegionDissection X).card:=by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
    rw [Fin.sum_univ_three,h0,h1,h2] at db; push_cast at db; nlinarith [hαβ]
  have bn : ∀ x : AtV D.toRegionDissection X,0 < crs (F.p x) (F.q x):=by
    intro x
    rcases F.hspec x with ⟨k,hk,-⟩ | ⟨hnv,-⟩
    · exact ar (F.hok x) (F.hspec x) ⟨k,hk⟩
    · exfalso
      have : x.1 ∈ Strn D.toRegionDissection X:=by
        simp only [Strn,Finset.mem_filter,Finset.mem_univ,true_and]; exact ⟨x.2,hnv⟩
      have:=Finset.card_pos.mpr ⟨x.1,this⟩; omega
  have cj : Fintype.card (AtV D.toRegionDissection X) = 6:=by
    rw [ls,kl D idx X,rE,Fin.sum_univ_three]; omega
  let P : ℕ->Bool:=fun j=>decide (nsq (F.p (tl F ak j)) = slen D 0 ^ 2)
  let Q : ℕ->Bool:=fun j=>decide (nsq (F.q (tl F ak j)) = slen D 0 ^ 2)
  have qw : P 6 = P 0:=by
    show decide (nsq (F.p (tl F ak 6)) = slen D 0 ^ 2) = decide (nsq (F.p (tl F ak 0)) = slen D 0 ^ 2)
    have ht6 : tl F ak 6 = tl F ak 0:=by
      have:=jo F ak 0; rw [zero_add,cj] at this; exact this
    rw [ht6]
  have jC : ((Finset.range 6).filter (fun j=>xor (P j) (Q j) = true)).card = 3:=by
    have nN : ((Finset.range 6).filter (fun j=>xor (P j) (Q j) = true)).card =
        ∑ j ∈ Finset.range (Fintype.card (AtV D.toRegionDissection X)),
          if idx (tl F ak (0 + j)).1 (cd D F bn (tl F ak (0 + j))).1 ≠ 0 then 1 else 0:=by
      rw [cj,Finset.card_filter]
      refine Finset.sum_congr rfl fun j _=>?_
      obtain ⟨hk,hp,hq⟩:=je D F bn (tl F ak j)
      have hax:=ct D idx aF hab hac hk hp hq
      simp only [zero_add,P,Q,hax]
      by_cases hne : idx (tl F ak j).1 (cd D F bn (tl F ak j)).1 ≠ 0 <;> simp [hne]
    rw [nN,mI F ak (fun x=>if idx x.1 (cd D F bn x).1 ≠ 0 then 1 else 0) 0]
    have fu : (∑ x : AtV D.toRegionDissection X,
        if idx x.1 (cd D F bn x).1 ≠ 0 then 1 else 0) +
        (∑ x : AtV D.toRegionDissection X,
          if idx x.1 (cd D F bn x).1 = 0 then 1 else 0) = 6:=by
      rw [← Finset.sum_add_distrib]
      have : ∀ x : AtV D.toRegionDissection X,
          (if idx x.1 (cd D F bn x).1 ≠ 0 then 1 else 0) +
          (if idx x.1 (cd D F bn x).1 = 0 then 1 else 0) = 1:=by
        intro x; by_cases h : idx x.1 (cd D F bn x).1 = 0 <;> simp [h]
      simp_rw [this,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,cj]
    have hc0 : (∑ x : AtV D.toRegionDissection X,
        if idx x.1 (cd D F bn x).1 = 0 then 1 else 0) = 3:=by
      rw [← Finset.card_filter]
      have:=oc D idx (fun x=>(cd D F bn x).1) (fun x=>(je D F bn x).1) 0
      omega
    omega
  obtain ⟨j,hj6,hjxor⟩:=lu P Q qw (by rw [jC])
  set x:=tl F ak j
  set y:=tl F ak (j + 1)
  have hxy : Par (F.p y) (F.q x):=jn F ak j
  have ld : ∀ z : AtV D.toRegionDissection X,idx z.1 (cd D F bn z).1 ≠ 2:=by
    intro z hz
    obtain ⟨hk,-,-⟩:=je D F bn z
    have hge : 1 ≤ cnt D idx X 2:=by
      unfold cnt; exact Finset.card_pos.mpr ⟨(z.1,(cd D F bn z).1),by simp [hk,hz]⟩
    omega
  have oj : ∀ s' : AtV D.toRegionDissection X,¬ Par (F.p s') (av (F.q x)):=by
    intro s' hs
    have hxe : x = tl F ak ((j + 1) + (0 + Fintype.card (AtV D.toRegionDissection X) - 1) %
        Fintype.card (AtV D.toRegionDissection X)):=by
      rw [cj]
      have h5 : (j + 1) + (0 + 6 - 1) % 6 = j + 6:=by omega
      rw [h5,← cj,jo F ak j]
    rw [hxe] at hs
    obtain ⟨m',hm0,hm',hπ⟩:=kv D F bn ak (j + 1) 0 (by rw [cj]; omega) s' hs
    let f : ℕ->Fin 3:=fun t=>idx (tl F ak (j + 1 + 0 + t)).1 (cd D F bn (tl F ak (j + 1 + 0 + t))).1
    have nM : ∑ t ∈ Finset.range m',wd (F.p (tl F ak (j + 1 + 0 + t)))
        (F.q (tl F ak (j + 1 + 0 + t))) =
        (((Finset.range m').filter (fun t=>f t = 0)).card : ℝ) * D.model.angleAt 0 +
        (((Finset.range m').filter (fun t=>f t = 1)).card : ℝ) * D.model.angleAt 1 +
        ((0 : ℕ) : ℝ) * D.model.angleAt 2:=by
      have h1' : ∑ t ∈ Finset.range m',wd (F.p (tl F ak (j + 1 + 0 + t)))
          (F.q (tl F ak (j + 1 + 0 + t))) = ∑ t ∈ Finset.range m',D.model.angleAt (f t):=
        Finset.sum_congr rfl fun t _=>pn' D idx F bn hidxA _
      rw [h1',← Finset.sum_filter_add_sum_filter_not (Finset.range m') (fun t=>f t = 0)]
      have hA : ∑ t ∈ (Finset.range m').filter (fun t=>f t = 0),D.model.angleAt (f t) =
          (((Finset.range m').filter (fun t=>f t = 0)).card : ℝ) * D.model.angleAt 0:=by
        rw [Finset.sum_congr rfl (fun t ht=>by rw [(Finset.mem_filter.mp ht).2]),
            Finset.sum_const,nsmul_eq_mul]
      have pl : (Finset.range m').filter (fun t=>¬ f t = 0) =
          (Finset.range m').filter (fun t=>f t = 1):=by
        ext t; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨ht,ng⟩; refine ⟨ht,?_⟩
          have h2' : f t ≠ 2:=ld (tl F ak (j + 1 + 0 + t))
          generalize f t = w at ng h2' ⊢; fin_cases w <;> simp_all
        · rintro ⟨ht,h1'⟩; exact ⟨ht,by rw [h1']; decide⟩
      have hB : ∑ t ∈ (Finset.range m').filter (fun t=>¬ f t = 0),D.model.angleAt (f t) =
          (((Finset.range m').filter (fun t=>f t = 1)).card : ℝ) * D.model.angleAt 1:=by
        rw [pl,Finset.sum_congr rfl (fun t ht=>by rw [(Finset.mem_filter.mp ht).2]),
            Finset.sum_const,nsmul_eq_mul]
      rw [hA,hB]; simp
    rw [nM] at hπ
    have:=fY hαβ hγ hα
      ((Finset.range m').filter (fun t=>f t = 0)).card
      ((Finset.range m').filter (fun t=>f t = 1)).card 0 3
      (by rw [hπ]; push_cast; ring)
    omega
  have hnb : bh D.toRegionDissection (F.q x) X:=by
    apply F.noBack_of_none
    intro s
    refine ⟨oj s,fun h=>?_⟩
    obtain ⟨j0,-,hj0⟩:=nH F ak s
    have h1':=jn F ak j0; rw [hj0] at h1'
    exact oj _ (h1'.trans h)
  have jy : (nsq (F.q x) = slen D 0 ^ 2 /\ nsq (F.p y) ≠ slen D 0 ^ 2) \/
      (nsq (F.q x) ≠ slen D 0 ^ 2 /\ nsq (F.p y) = slen D 0 ^ 2):=by
    dsimp only [P,Q] at hjxor
    by_cases hq' : nsq (F.q x) = slen D 0 ^ 2 <;> by_cases hp' : nsq (F.p y) = slen D 0 ^ 2
    · simp [x,y,hq',hp'] at hjxor
    · exact Or.inl ⟨hq',hp'⟩
    · exact Or.inr ⟨hq',hp'⟩
    · simp [x,y,hq',hp'] at hjxor
  exact fD D idx aF hnc F x y (bn x) (bn y) hxy hnb jy
theorem lacz_IVa_core {N : ℕ} (D : CongruentRegionDissection N) [HasFansC D.toRegionDissection]
    (P : ConvPoly 3) (cg : D.region = P.carrier)
    (idx : Fin N->Equiv.Perm (Fin 3))
    (aF : ∀ i k k',dist ((D.tile i).pts k) ((D.tile i).pts k') =
      dist (D.model.pts (idx i k)) (D.model.pts (idx i k')))
    (hidxA : ∀ i v,D.model.angleAt (idx i v) = (D.tile i).angleAt v)
    (hnc : NotComb (slen D 0) (slen D 1) (slen D 2))
    (hαβ : D.model.angleAt 0 + D.model.angleAt 1 = 2 * Real.pi / 3)
    (hγ : D.model.angleAt 2 = Real.pi / 3)
    (hα : ¬ ∃ r : ℚ,D.model.angleAt 0 = (r : ℝ) * Real.pi)
    (nX : ∀ i,P.angle i = Real.pi / 3) : False:=by
  have hpi:=Real.pi_pos
  have hab : slen D 0 ≠ slen D 1:=fun e=>hnc 1 1 0 one_pos (by rw [e]; simp)
  have hac : slen D 0 ≠ slen D 2:=fun e=>hnc 1 0 1 one_pos (by rw [e]; simp)
  set V:=vtxSet D.toRegionDissection
  set E : Fs (aa × aa):=
    (V ×ˢ V).filter (fun e=>cN D.toRegionDissection (slen D 0) e.1 e.2)
  let out : aa->ℕ:=fun v=>(E.filter (fun e=>e.1 = v)).card
  let inn : aa->ℕ:=fun v=>(E.filter (fun e=>e.2 = v)).card
  have ln : ∀ e : aa × aa,e ∈ E ↔ cN D.toRegionDissection (slen D 0) e.1 e.2:=by
    intro e; simp only [E,Finset.mem_filter,Finset.mem_product]
    exact ⟨fun h=>h.2,fun h=>by
      have:=gK D.toRegionDissection (slen D 0) h
      exact ⟨⟨cq.mpr this.1,cq.mpr this.2⟩,h⟩⟩
  have pY : ∀ v,inn v ≤ 1:=by
    intro v; simp only [inn]; rw [Finset.card_le_one]
    intro a ha b hb; simp only [Finset.mem_filter] at ha hb
    have h1:=(ln a).mp ha.1; rw [ha.2] at h1
    have h2:=(ln b).mp hb.1; rw [hb.2] at h2
    exact Prod.ext (lo D idx aF hnc h1 h2) (ha.2.trans hb.2.symm)
  have ru : ∑ v ∈ V,(out v : ℤ) = ∑ v ∈ V,(inn v : ℤ):=by
    have h1:=Finset.card_eq_sum_card_fiberwise (f:=Prod.fst) (s:=E) (t:=V)
      (fun e he=>(Finset.mem_product.mp (Finset.mem_filter.mp he).1).1)
    have h2:=Finset.card_eq_sum_card_fiberwise (f:=Prod.snd) (s:=E) (t:=V)
      (fun e he=>(Finset.mem_product.mp (Finset.mem_filter.mp he).1).2)
    have : ∑ v ∈ V,out v = ∑ v ∈ V,inn v:=by simp only [out,inn]; rw [← h1,← h2]
    exact_mod_cast this
  have hs0 : ∑ v ∈ V,(cnt D idx v 0 : ℤ) = N:=by exact_mod_cast fd D idx 0
  have hs1 : ∑ v ∈ V,(cnt D idx v 1 : ℤ) = N:=by exact_mod_cast fd D idx 1
  have hs2 : ∑ v ∈ V,(cnt D idx v 2 : ℤ) = N:=by exact_mod_cast fd D idx 2
  have gI : ∀ v,inn v = 1->Asum D idx v = Real.pi /\
      ((cnt D idx v 1 + cnt D idx v 2) % 2 = 0->1 ≤ out v):=by
    intro v h1
    obtain ⟨e,he⟩:=Finset.card_pos.mp (by simp only [inn] at h1; omega : 0 < (E.filter (fun e=>e.2 = v)).card)
    simp only [Finset.mem_filter] at he
    have hge:=(ln e).mp he.1; rw [he.2] at hge
    obtain ⟨-,hsum,mr⟩:=ib D idx aF hidxA hnc hab hac hge
    refine ⟨hsum,fun hev=>?_⟩
    obtain ⟨H',hH'⟩:=mr hev
    exact Finset.card_pos.mpr ⟨(v,H'),Finset.mem_filter.mpr ⟨(ln _).mpr hH',rfl⟩⟩
  have kY : ∀ v,∀ m : ℕ,Asum D idx v = m * (Real.pi / 3)->
      cnt D idx v 0 = cnt D idx v 1 /\ 2 * cnt D idx v 0 + cnt D idx v 2 = m:=by
    intro v m hm; unfold Asum at hm; rw [Fin.sum_univ_three] at hm
    exact fY hαβ hγ hα _ _ _ m hm
  have hf : ∀ v ∈ V,0 ≤ 6 * (out v : ℤ) - 6 * (inn v : ℤ) +
      2 * (cnt D idx v 2 : ℤ) - (cnt D idx v 0 : ℤ) - (cnt D idx v 1 : ℤ):=by
    intro v hv
    have an : ∃ j k,(D.tile j).pts k = v:=cq.mp hv
    have hi1:=pY v
    rcases mD D P cg idx hidxA an with ⟨cT,h2π | hπ⟩ | ⟨-,hπ | ⟨k,-,hk⟩⟩
    · have htp:=kY v 6 (by rw [h2π]; push_cast; ring)
      have hi0 : inn v = 0:=by by_contra hne; have:=(gI v (by omega)).1; linarith
      rw [hi0]
      by_cases hc0 : cnt D idx v 0 = 3
      · obtain ⟨H',hH'⟩:=kz D idx aF hidxA hnc hab hac hαβ hγ hα an cT
          hc0 (by omega) (by omega)
        have mr : 1 ≤ out v:=
          Finset.card_pos.mpr ⟨(v,H'),Finset.mem_filter.mpr ⟨(ln _).mpr hH',rfl⟩⟩
        omega
      · omega
    · have htp:=kY v 3 (by rw [hπ]; push_cast; ring)
      rcases Nat.lt_or_ge (inn v) 1 with hlt | hge
      · have hi0 : inn v = 0:=by omega
        rw [hi0]; omega
      · have hi1' : inn v = 1:=by omega
        by_cases hc0 : cnt D idx v 0 = 1
        · have mr:=(gI v hi1').2 (by omega); omega
        · omega
    · have htp:=kY v 3 (by rw [hπ]; push_cast; ring)
      rcases Nat.lt_or_ge (inn v) 1 with hlt | hge
      · have hi0 : inn v = 0:=by omega
        rw [hi0]; omega
      · have hi1' : inn v = 1:=by omega
        by_cases hc0 : cnt D idx v 0 = 1
        · have mr:=(gI v hi1').2 (by omega); omega
        · omega
    · rw [nX] at hk
      have htp:=kY v 1 (by rw [hk]; push_cast; ring)
      have hi0 : inn v = 0:=by by_contra hne; have:=(gI v (by omega)).1; linarith
      rw [hi0]; omega
  have hv0 : ∃ j k,(D.tile j).pts k = P.v (0 + 1):=
    dB D.toRegionDissection P cg (0 + 1)
  have hvV : P.v (0 + 1) ∈ V:=cq.mpr hv0
  have hcA : Asum D idx (P.v (0 + 1)) = Real.pi / 3:=by rw [lr D P cg idx hidxA 0 hv0,nX]
  have htp0:=kY (P.v (0 + 1)) 1 (by rw [hcA]; push_cast; ring)
  have hi0 : inn (P.v (0 + 1)) = 0:=by
    by_contra hne; have:=(gI (P.v (0 + 1)) (by have:=pY (P.v (0 + 1)); omega)).1; linarith
  have hf0 : 2 ≤ 6 * (out (P.v (0 + 1)) : ℤ) - 6 * (inn (P.v (0 + 1)) : ℤ) +
      2 * (cnt D idx (P.v (0 + 1)) 2 : ℤ) - (cnt D idx (P.v (0 + 1)) 0 : ℤ) -
      (cnt D idx (P.v (0 + 1)) 1 : ℤ):=by rw [hi0]; omega
  have pD : ∑ v ∈ V,(6 * (out v : ℤ) - 6 * (inn v : ℤ) +
      2 * (cnt D idx v 2 : ℤ) - (cnt D idx v 0 : ℤ) - (cnt D idx v 1 : ℤ)) = 0:=by
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib,
        Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,
        ru,hs0,hs1,hs2]; ring
  have hle:=Finset.single_le_sum
    (f:=fun v=>6 * (out v : ℤ) - 6 * (inn v : ℤ) +
      2 * (cnt D idx v 2 : ℤ) - (cnt D idx v 0 : ℤ) - (cnt D idx v 1 : ℤ)) hf hvV
  rw [pD] at hle; omega
end OMA.Leaf1Proof
theorem bD : OMA.R_erdos_634_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1:=by
  intro p _ _ T Ts hc hd hu t A B L hA hB hL hEq α a b c hα hT hnc
  open Erdos634.Geometry Erdos634.Draft.LaczFormal.RG in
  let D : CongruentDissection p:=OMA.E634S.mk T Ts hc hd hu t
  obtain ⟨σ,hσB,hσL⟩:=hT
  obtain ⟨h0,h1,h2⟩:=OMA.E634H.vec_comp hσB
  obtain ⟨l0,l1,l2⟩:=OMA.E634H.vec_comp hσL
  obtain ⟨P,hPc,τ,hτ⟩:=Erdos634.Draft.LaczFormal.RG.exists_convpoly_of_tri D.target
  let Dr:=Erdos634.Draft.LaczFormal.RG.relabel D.toRegion σ
  have cg : Dr.region = P.carrier:=by rw [hPc]; rfl
  haveI : Erdos634.Draft.LaczFormal.RG.HasFansC Dr.toRegionDissection:=
    Erdos634.Draft.LaczFormal.RG.hasFansC_poly _ P cg
  obtain ⟨idx,aF,hidxA⟩:=Erdos634.Draft.LaczFormal.RG.exists_idx_both Dr
  have db : ∀ j,Dr.model.angleAt j = D.model.angleAt (σ j):=
    fun j=>Erdos634.Draft.LaczFormal.RG.relabel_angleAt D.toRegion σ j
  have hsl : ∀ j,Erdos634.Draft.LaczFormal.RG.slen Dr j = D.model.oppLen (σ j):=
    fun j=>Erdos634.Draft.LaczFormal.RG.relabel_slen D.toRegion σ j
  have hM0 : Dr.model.angleAt 0 = α:=by rw [db 0,OMA.E634S.model_angleAt,← hB]; exact h0
  have hM1 : Dr.model.angleAt 1 = 2 * Real.pi / 3 - α:=by rw [db 1,OMA.E634S.model_angleAt,← hB]; exact h1
  have hM2 : Dr.model.angleAt 2 = Real.pi / 3:=by rw [db 2,OMA.E634S.model_angleAt,← hB]; exact h2
  have hS0 : Erdos634.Draft.LaczFormal.RG.slen Dr 0 = a:=by rw [hsl 0]; exact (hL (σ 0)).symm.trans l0
  have hS1 : Erdos634.Draft.LaczFormal.RG.slen Dr 1 = b:=by rw [hsl 1]; exact (hL (σ 1)).symm.trans l1
  have hS2 : Erdos634.Draft.LaczFormal.RG.slen Dr 2 = c:=by rw [hsl 2]; exact (hL (σ 2)).symm.trans l2
  have nX : ∀ i,P.angle i = Real.pi / 3:=by
    intro i; rw [hτ i,OMA.E634S.target_angleAt,← hA]; exact hEq (τ i)
  have hnc' : Erdos634.Draft.LaczFormal.Graph.NotComb
      (Erdos634.Draft.LaczFormal.RG.slen Dr 0)
      (Erdos634.Draft.LaczFormal.RG.slen Dr 1)
      (Erdos634.Draft.LaczFormal.RG.slen Dr 2):=by
    rw [hS0,hS1,hS2]
    intro r m n hr; exact hnc r m n hr
  exact OMA.Leaf1Proof.lacz_IVa_core Dr P cg idx aF hidxA hnc'
    (by rw [hM0,hM1]; ring) hM2 (by rw [hM0]; exact hα) nX
end OMACombCase1
namespace OMACombCase2
section
namespace Erdos634.SupportFace
open Finset
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem gh (f : E →ₗ[ℝ] ℝ) (c : ℝ) (s : Fs E)
    (hle : ∀ v ∈ s,f v ≤ c) {x : E} (hx : x ∈ convexHull ℝ (s : Set E)) (hfx : f x = c) :
    x ∈ convexHull ℝ ((s.filter (fun v=>f v = c) : Fs E) : Set E):=by
  classical
  rw [Finset.convexHull_eq] at hx
  obtain ⟨w,hw0,hw1,hcm⟩:=hx
  have da : ∑ v ∈ s,w v • v = x:=by
    rw [← hcm,Finset.centerMass_eq_of_sum_1 _ _ hw1]; rfl
  have rl : ∑ v ∈ s,w v * (c - f v) = 0:=by
    have pZ : ∑ v ∈ s,w v * f v = c:=by
      have : f (∑ v ∈ s,w v • v) = ∑ v ∈ s,w v * f v:=by
        rw [map_sum]; simp [map_smul,smul_eq_mul]
      rw [da] at this; rw [← this,hfx]
    calc ∑ v ∈ s,w v * (c - f v)
        = (∑ v ∈ s,w v) * c - ∑ v ∈ s,w v * f v:=by
          rw [Finset.sum_mul]; rw [← Finset.sum_sub_distrib]; ring_nf
          exact Finset.sum_congr rfl (fun v _=>by ring)
      _ = 0:=by rw [hw1,pZ]; ring
  have mV : ∀ v ∈ s,w v * (c - f v) = 0:=by
    refine (Finset.sum_eq_zero_iff_of_nonneg ?_).mp rl
    intro v hv
    exact mul_nonneg (hw0 v hv) (by linarith [hle v hv])
  have pC : ∀ v ∈ s,w v ≠ 0->f v = c:=by
    intro v hv hne
    rcases mul_eq_zero.mp (mV v hv) with h | h
    · exact absurd h hne
    · linarith
  have cu : ∀ v ∈ s,v ∉ s.filter (fun v=>f v = c)->w v = 0:=by
    intro v hv cS
    by_contra hne
    exact cS (Finset.mem_filter.mpr ⟨hv,pC v hv hne⟩)
  have aE : s.filter (fun v=>f v = c) ⊆ s:=Finset.filter_subset _ _
  have ma : ∑ v ∈ s.filter (fun v=>f v = c),w v = 1:=by
    rw [Finset.sum_subset aE cu]; exact hw1
  rw [Finset.convexHull_eq]
  refine ⟨w,?_,ma,?_⟩
  · intro v hv; exact hw0 v (Finset.mem_filter.mp hv).1
  · rw [Finset.centerMass_eq_of_sum_1 _ _ ma]
    have : ∑ v ∈ s.filter (fun v=>f v = c),w v • id v = ∑ v ∈ s,w v • v:=by
      refine Finset.sum_subset aE ?_
      intro v hv cS; simp [cu v hv cS]
    rw [this]; exact da
theorem contact_eq_face (f : E →ₗ[ℝ] ℝ) (c : ℝ) (s : Fs E)
    (hle : ∀ v ∈ s,f v ≤ c) :
    {x ∈ convexHull ℝ (s : Set E) | f x = c}
      = convexHull ℝ ((s.filter (fun v=>f v = c) : Fs E) : Set E):=by
  classical
  ext x
  constructor
  · rintro ⟨hx,hfx⟩
    exact gh f c s hle hx hfx
  · intro hx
    have aE : ((s.filter (fun v=>f v = c) : Fs E) : Set E) ⊆ (s : Set E):=by
      intro v hv; exact (Finset.mem_filter.mp hv).1
    refine ⟨convexHull_mono aE hx,?_⟩
    have : convexHull ℝ ((s.filter (fun v=>f v = c) : Fs E) : Set E) ⊆ {y | f y = c}:=by
      refine convexHull_min ?_ ?_
      · intro v hv; exact (Finset.mem_filter.mp hv).2
      · intro a ha b hb ta tb hta htb htab
        simp only [Set.mem_setOf_eq] at *
        rw [map_add,map_smul,map_smul,ha,hb,smul_eq_mul,smul_eq_mul]
        linear_combination c * htab
    exact this hx
end Erdos634.SupportFace
end
section
namespace Erdos634.SegmentDense
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable def par (x b : E) (t : ℝ) : E:=(1 - t) • x + t • b
theorem iE {x b : E} {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    par x b t ∈ segment ℝ x b:=by
  rw [segment_eq_image]
  exact ⟨t,ht,rfl⟩
theorem mO {x b : E} (t : ℝ) : ‖par x b t - x‖ = |t| * ‖b - x‖:=by
  have : par x b t - x = t • (b - x):=by
    simp only [par,smul_sub,sub_smul,one_smul]; abel
  rw [this,norm_smul,Real.norm_eq_abs]
theorem mm {x b : E} (hxb : x ≠ b) : Function.Injective (par x b):=by
  intro s t hst
  have h : (s - t) • (b - x) = 0:=by
    have : par x b s - par x b t = (s - t) • (b - x):=by
      simp only [par,smul_sub,sub_smul,one_smul]; abel
    rw [← this,hst,sub_self]
  rcases smul_eq_zero.mp h with h1 | h2
  · linarith [sub_eq_zero.mp (by linarith [h1] : s - t = 0)]
  · exact absurd (sub_eq_zero.mp h2).symm hxb
theorem subset_closure_diff_finite {a b : E} (hab : a ≠ b) {F : Set E} (hF : F.Finite) :
    segment ℝ a b ⊆ closure (segment ℝ a b \ F):=by
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨p,hp,hxp⟩ : ∃ p,p ∈ ({a,b} : Set E) /\ x ≠ p:=by
    by_cases h : x = a
    · exact ⟨b,by simp,by rw [h]; exact hab⟩
    · exact ⟨a,by simp,h⟩
  have pM : p ∈ segment ℝ a b:=by
    rcases hp with h | h
    · rw [h]; exact left_mem_segment ℝ a b
    · rw [h]; exact right_mem_segment ℝ a b
  have qP : segment ℝ x p ⊆ segment ℝ a b:=
    (convex_segment a b).segment_subset hx pM
  have dE : 0 < ‖p - x‖:=by
    rw [norm_pos_iff]
    exact sub_ne_zero.mpr (Ne.symm hxp)
  set δ : ℝ:=min 1 (ε / (2 * ‖p - x‖)) with hδdef
  have hδ : 0 < δ:=lt_min one_pos (by positivity)
  have oP : (Set.Ioo (0:ℝ) δ).Infinite:=Set.Ioo_infinite hδ
  have kE : ((par x p) '' Set.Ioo (0:ℝ) δ).Infinite:=
    oP.image ((mm hxp).injOn)
  obtain ⟨y,hy,hyF⟩:=(kE.diff hF).nonempty
  obtain ⟨t,ht,rfl⟩:=hy
  refine ⟨par x p t,⟨qP (iE ⟨le_of_lt ht.1,le_trans (le_of_lt ht.2) (min_le_left _ _)⟩),hyF⟩,?_⟩
  rw [dist_comm,dist_eq_norm,mO,abs_of_pos ht.1]
  have h1 : t < ε / (2 * ‖p - x‖):=lt_of_lt_of_le ht.2 (min_le_right _ _)
  calc t * ‖p - x‖ < (ε / (2 * ‖p - x‖)) * ‖p - x‖:=by
        exact mul_lt_mul_of_pos_right h1 dE
    _ = ε / 2:=by field_simp
    _ < ε:=by linarith
end Erdos634.SegmentDense
end
section
open scoped ENNReal
namespace Erdos634.Geometry
open MeasureTheory Set
abbrev aa : Type:=EuclideanSpace ℝ (Fin 2)
structure Tri where
  pts : Fin 3->aa
  indep : AffineIndependent ℝ pts
namespace Tri
def carrier (T : Tri) : Set aa:=convexHull ℝ (Set.range T.pts)
theorem convex (T : Tri) : Convex ℝ T.carrier:=convex_convexHull ℝ _
theorem isCompact (T : Tri) : IsCompact T.carrier:=
  (Set.finite_range _).isCompact_convexHull ℝ
theorem measurableSet (T : Tri) : MeasurableSet T.carrier:=T.isCompact.measurableSet
theorem nullMeasurableSet (T : Tri) : NullMeasurableSet T.carrier volume:=
  T.measurableSet.nullMeasurableSet
theorem volume_frontier (T : Tri) : volume (frontier T.carrier) = 0:=
  T.convex.addHaar_frontier volume
theorem affineSpan_eq_top (T : Tri) : affineSpan ℝ T.carrier = ⊤:=by
  have h : affineSpan ℝ T.carrier = affineSpan ℝ (Set.range T.pts):=
    affineSpan_convexHull _
  rw [h]
  exact T.indep.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)
theorem interior_nonempty (T : Tri) : (interior T.carrier).Nonempty:=
  T.convex.interior_nonempty_iff_affineSpan_eq_top.mpr T.affineSpan_eq_top
theorem volume_pos (T : Tri) : 0 < volume T.carrier:=
  (isOpen_interior.measure_pos volume T.interior_nonempty).trans_le
    (measure_mono interior_subset)
end Tri
structure Dissection (N : ℕ) where
  target : Tri
  tile : Fin N->Tri
  covers : (⋃ i,(tile i).carrier) = target.carrier
  interiors_disjoint :
    Pairwise fun i j=>Disjoint (interior (tile i).carrier) (interior (tile j).carrier)
namespace Dissection
variable {N : ℕ}
theorem aedisjoint (D : Dissection N) {i j : Fin N} (hij : i ≠ j) :
    AEDisjoint volume (D.tile i).carrier (D.tile j).carrier:=by
  have aE : (D.tile i).carrier ∩ (D.tile j).carrier ⊆
      frontier (D.tile i).carrier ∪ frontier (D.tile j).carrier:=by
    rintro x ⟨hxi,hxj⟩
    by_cases h1 : x ∈ interior (D.tile i).carrier
    · by_cases h2 : x ∈ interior (D.tile j).carrier
      · exfalso
        have hd : Disjoint (interior (D.tile i).carrier) (interior (D.tile j).carrier):=
          D.interiors_disjoint hij
        exact Set.disjoint_left.mp hd h1 h2
      · exact Or.inr ⟨subset_closure hxj,h2⟩
    · exact Or.inl ⟨subset_closure hxi,h1⟩
  refine measure_mono_null aE ?_
  exact measure_union_null (D.tile i).volume_frontier (D.tile j).volume_frontier
theorem volume_target (D : Dissection N) :
    volume D.target.carrier = ∑ i,volume (D.tile i).carrier:=by
  have h:=measure_biUnion_finset₀ (μ:=volume)
    (s:=(Finset.univ : Fs (Fin N))) (f:=fun i=>(D.tile i).carrier)
    (fun _ _ _ _ hij=>D.aedisjoint hij)
    (fun i _=>(D.tile i).nullMeasurableSet)
  have hU : (⋃ i ∈ (Finset.univ : Fs (Fin N)),(D.tile i).carrier) = D.target.carrier:=by
    rw [← D.covers]; simp
  rw [hU] at h
  exact h
theorem pos (D : Dissection N) : 0 < N:=by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h
    have hz:=D.volume_target
    rw [Finset.univ_eq_empty,Finset.sum_empty] at hz
    exact absurd hz D.target.volume_pos.ne'
  · exact h
end Dissection
noncomputable def cornerAngle (p q r : aa) : ℝ:=
  EuclideanGeometry.angle (V:=aa) p q r
theorem iV (T : Tri) :
    cornerAngle (T.pts 1) (T.pts 0) (T.pts 2)
      + cornerAngle (T.pts 2) (T.pts 1) (T.pts 0)
      + cornerAngle (T.pts 0) (T.pts 2) (T.pts 1) = Real.pi:=by
  have h10 : T.pts 1 ≠ T.pts 0:=by
    intro h
    have : (1 : Fin 3) = 0:=T.indep.injective h
    exact absurd this (by decide)
  have key:=EuclideanGeometry.angle_add_angle_add_angle_eq_pi
    (V:=aa) (p₁:=T.pts 0) (p₂:=T.pts 1) (T.pts 2) h10
  unfold cornerAngle
  rw [EuclideanGeometry.angle_comm (V:=aa) (T.pts 1) (T.pts 0) (T.pts 2),
      EuclideanGeometry.angle_comm (V:=aa) (T.pts 2) (T.pts 1) (T.pts 0),
      EuclideanGeometry.angle_comm (V:=aa) (T.pts 0) (T.pts 2) (T.pts 1)]
  linarith [key]
def kc {N : ℕ} (D : Dissection N) (edgeOf : Fin N->Fin 3->Set aa) : Prop:=
  ∀ i : Fin 3,∃ (part : Fs (Fin N × Fin 3)),
    (⋃ e ∈ part,edgeOf e.1 e.2) = segment ℝ (D.target.pts i) (D.target.pts (i + 1))
def Tri.edge (T : Tri) (i : Fin 3) : Set aa:=segment ℝ (T.pts i) (T.pts (i + 1))
theorem dS (T : Tri) (f : aa →ₗ[ℝ] ℝ) (c : ℝ)
    (hle : ∀ x ∈ T.carrier,f x ≤ c) :
    {x ∈ T.carrier | f x = c}
      = convexHull ℝ (((Finset.univ.image T.pts).filter (fun v=>f v = c) : Fs aa) :
          Set aa):=by
  classical
  have ay : ∀ v ∈ (Finset.univ.image T.pts),f v ≤ c:=by
    intro v hv
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv
    exact hle _ (subset_convexHull ℝ _ ⟨i,rfl⟩)
  have rq : T.carrier = convexHull ℝ ((Finset.univ.image T.pts : Fs aa) : Set aa):=by
    rw [Tri.carrier]; congr 1
    ext x; constructor
    · rintro ⟨i,rfl⟩; exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩)
    · intro hx
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp (Finset.mem_coe.mp hx)
      exact ⟨i,rfl⟩
  rw [rq]
  exact Erdos634.SupportFace.contact_eq_face f c _ ay
theorem eZ (T : Tri) (f : aa →ₗ[ℝ] ℝ) (c : ℝ) (hf : f ≠ 0)
    (aW : ∀ i,f (T.pts i) = c) : False:=by
  have aE : T.carrier ⊆ {x | f x = c}:=by
    rw [Tri.carrier]
    refine convexHull_min ?_ ?_
    · rintro x ⟨i,rfl⟩; exact aW i
    · intro a ha b hb ta tb hta htb htab
      simp only [Set.mem_setOf_eq] at *
      rw [map_add,map_smul,map_smul,ha,hb,smul_eq_mul,smul_eq_mul]
      linear_combination c * htab
  obtain ⟨x,hx⟩:=T.interior_nonempty
  have hxc : f x = c:=aE (interior_subset hx)
  obtain ⟨y,hy⟩ : ∃ y,f y ≠ 0:=by
    by_contra h
    push_neg at h
    exact hf (LinearMap.ext fun z=>by simp [h z])
  obtain ⟨ε,hε,hball⟩:=Metric.isOpen_iff.mp isOpen_interior x hx
  set t : ℝ:=ε / (2 * ‖y‖) with ht
  have hynorm : 0 < ‖y‖:=by
    rcases eq_or_ne y 0 with rfl | hy0
    · simp at hy
    · exact norm_pos_iff.mpr hy0
  have dm : 0 < t:=by positivity
  have nr : dist (x + t • y) x = t * ‖y‖:=by
    rw [dist_eq_norm]
    have hxy : x + t • y - x = t • y:=by abel
    rw [hxy,norm_smul,Real.norm_eq_abs,abs_of_pos dm]
  have nj : x + t • y ∈ Metric.ball x ε:=by
    rw [Metric.mem_ball,nr]
    have np : t * ‖y‖ = ε / 2:=by rw [ht]; field_simp
    rw [np]; linarith
  have : f (x + t • y) = c:=aE (interior_subset (hball nj))
  rw [map_add,map_smul,hxc,smul_eq_mul] at this
  have : t * f y = 0:=by linarith
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h (ne_of_gt dm)
  · exact hy h
theorem bc (D : Dissection N) (j : Fin N) :
    (D.tile j).carrier ⊆ D.target.carrier:=by
  rw [← D.covers]; exact Set.subset_iUnion (fun i=>(D.tile i).carrier) j
theorem Tri.isClosed_edge (T : Tri) (k : Fin 3) : IsClosed (T.edge k):=by
  have hc : IsCompact (T.edge k):=by
    rw [Tri.edge,segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  exact hc.isClosed
theorem Tri.pair_eq_edge (T : Tri) {p q : Fin 3} (hpq : p ≠ q) :
    ∃ k,segment ℝ (T.pts p) (T.pts q) = T.edge k:=by
  simp only [Tri.edge]
  fin_cases p <;> fin_cases q <;> simp_all <;>
    [ exact ⟨0,rfl⟩;
      exact ⟨2,segment_symm ℝ _ _⟩;
      exact ⟨0,segment_symm ℝ _ _⟩;
      exact ⟨1,rfl⟩;
      exact ⟨2,rfl⟩;
      exact ⟨1,segment_symm ℝ _ _⟩ ]
noncomputable def Tri.basis (T : Tri) : AffineBasis (Fin 3) ℝ aa:=
  AffineBasis.mk T.pts T.indep (by
    have:=T.affineSpan_eq_top
    rwa [Tri.carrier,affineSpan_convexHull] at this)
theorem cE (T : Tri) (i : Fin 3) :
    ∃ (f : aa →ₗ[ℝ] ℝ) (c : ℝ),f ≠ 0 /\ (∀ x ∈ T.carrier,f x ≤ c) /\
      f (T.pts i) = c /\ f (T.pts (i + 1)) = c /\ f (T.pts (i + 2)) < c:=by
  classical
  set g : aa →ᵃ[ℝ] ℝ:=T.basis.coord (i + 2) with hg
  have fN : ∀ x,g x = g.linear x + g 0:=by
    intro x; simpa using congrFun (AffineMap.decomp g) x
  have hb : ∀ j,g (T.pts j) = if i + 2 = j then 1 else 0:=by
    intro j; exact AffineBasis.coord_apply T.basis (i + 2) j
  have ms : i + 2 ≠ i:=by fin_cases i <;> decide
  have ld : i + 2 ≠ i + 1:=by fin_cases i <;> decide
  have h0 : g (T.pts i) = 0:=by rw [hb]; simp [ms]
  have h1 : g (T.pts (i + 1)) = 0:=by rw [hb]; simp [ld]
  have h2 : g (T.pts (i + 2)) = 1:=by rw [hb]; simp
  have nP : ∀ j,(0:ℝ) ≤ g (T.pts j):=by
    intro j; rw [hb]; split <;> norm_num
  refine ⟨-g.linear,g 0,?_,?_,?_,?_,?_⟩
  · intro cu
    have pW : g.linear = 0:=by
      have:=congrArg Neg.neg cu; simpa using this
    have ha:=fN (T.pts i)
    have hc:=fN (T.pts (i + 2))
    rw [pW] at ha hc
    simp only [LinearMap.zero_apply,zero_add] at ha hc
    rw [h0] at ha; rw [h2] at hc
    linarith
  · intro x hx
    rw [Tri.carrier] at hx
    show x ∈ {y : aa | (-g.linear) y ≤ g 0}
    refine convexHull_min ?_ ?_ hx
    · rintro y ⟨j,rfl⟩
      simp only [Set.mem_setOf_eq,LinearMap.neg_apply]
      linarith [fN (T.pts j),nP j]
    · intro a ha b hb ta tb hta htb htab
      simp only [Set.mem_setOf_eq,LinearMap.neg_apply] at ha hb ⊢
      rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      have key : -(ta * g.linear a + tb * g.linear b)
               = ta * (-g.linear a) + tb * (-g.linear b):=by ring
      rw [key]
      calc ta * (-g.linear a) + tb * (-g.linear b)
          ≤ ta * g 0 + tb * g 0:=
            add_le_add (mul_le_mul_of_nonneg_left ha hta) (mul_le_mul_of_nonneg_left hb htb)
        _ = g 0:=by rw [← add_mul,htab,one_mul]
  · simp only [LinearMap.neg_apply]; linarith [fN (T.pts i),h0]
  · simp only [LinearMap.neg_apply]; linarith [fN (T.pts (i + 1)),h1]
  · simp only [LinearMap.neg_apply]; linarith [fN (T.pts (i + 2)),h2]
theorem iX (T : Tri) (f : aa →ₗ[ℝ] ℝ) (c : ℝ) (hf : f ≠ 0)
    (hle : ∀ x ∈ T.carrier,f x ≤ c) {x : aa} (hx : x ∈ T.carrier) (hfx : f x = c)
    (hxv : ∀ k,x ≠ T.pts k) :
    ∃ k,{y ∈ T.carrier | f y = c} = T.edge k:=by
  classical
  set V : Fs (Fin 3):=Finset.univ.filter (fun k=>f (T.pts k) = c) with hV
  have kE : (((Finset.univ.image T.pts).filter (fun v=>f v = c) : Fs aa) : Set aa)
            = T.pts '' (V : Set (Fin 3)):=by
    ext v
    constructor
    · intro hv
      rw [Finset.mem_coe,Finset.mem_filter,Finset.mem_image] at hv
      obtain ⟨⟨k,_,hk⟩,hfv⟩:=hv
      refine ⟨k,?_,hk⟩
      rw [Finset.mem_coe,hV,Finset.mem_filter]
      exact ⟨Finset.mem_univ k,by rw [hk]; exact hfv⟩
    · rintro ⟨k,hkV,rfl⟩
      rw [Finset.mem_coe,hV,Finset.mem_filter] at hkV
      rw [Finset.mem_coe,Finset.mem_filter,Finset.mem_image]
      exact ⟨⟨k,Finset.mem_univ k,rfl⟩,hkV.2⟩
  have lj : {y ∈ T.carrier | f y = c} = convexHull ℝ (T.pts '' (V : Set (Fin 3))):=by
    rw [dS T f c hle,kE]
  have hxc : x ∈ convexHull ℝ (T.pts '' (V : Set (Fin 3))):=by
    rw [← lj]; exact ⟨hx,hfx⟩
  have hcard3 : V.card ≤ 3:=by
    have:=Finset.card_le_card (Finset.subset_univ V)
    simpa using this
  interval_cases h : V.card
  ·
    rw [Finset.card_eq_zero] at h
    rw [h] at hxc; simp at hxc
  ·
    obtain ⟨k,hk⟩:=Finset.card_eq_one.mp h
    rw [hk] at hxc
    simp only [Finset.coe_singleton,Set.image_singleton,convexHull_singleton,
      Set.mem_singleton_iff] at hxc
    exact absurd hxc (hxv k)
  ·
    obtain ⟨p,q,hpq,hV2⟩:=Finset.card_eq_two.mp h
    obtain ⟨k,hk⟩:=T.pair_eq_edge hpq
    refine ⟨k,?_⟩
    rw [lj,hV2]
    simp only [Finset.coe_insert,Finset.coe_singleton,Set.image_insert_eq,Set.image_singleton]
    rw [convexHull_pair,hk]
  ·
    exfalso
    have aW : ∀ k,f (T.pts k) = c:=by
      intro k
      have ay : k ∈ V:=by
        have : V = Finset.univ:=Finset.eq_univ_of_card V (by simpa using h)
        rw [this]; exact Finset.mem_univ k
      simpa [hV,Finset.mem_filter] using ay
    exact eZ T f c hf aW
theorem cf (T : Tri) (f : aa →ₗ[ℝ] ℝ) (c : ℝ) {i : Fin 3}
    (hle : ∀ x ∈ T.carrier,f x ≤ c) (hi : f (T.pts i) = c) (hi1 : f (T.pts (i + 1)) = c)
    (hi2 : f (T.pts (i + 2)) < c) :
    {x ∈ T.carrier | f x = c} = segment ℝ (T.pts i) (T.pts (i + 1)):=by
  classical
  set V : Fs (Fin 3):=Finset.univ.filter (fun k=>f (T.pts k) = c) with hV
  have oS : ∀ k : Fin 3,k = i \/ k = i + 1 \/ k = i + 2:=by
    intro k; fin_cases i <;> fin_cases k <;> decide
  have rC : V = {i,i + 1}:=by
    apply Finset.Subset.antisymm
    · intro k hk
      rw [hV,Finset.mem_filter] at hk
      rcases oS k with rfl | rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · exact absurd hk.2 (by linarith)
    · intro k hk
      rw [hV,Finset.mem_filter]
      refine ⟨Finset.mem_univ _,?_⟩
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · exact hi
      · rw [Finset.mem_singleton.mp hk']; exact hi1
  have kE : (((Finset.univ.image T.pts).filter (fun v=>f v = c) : Fs aa) : Set aa)
            = T.pts '' (V : Set (Fin 3)):=by
    ext v
    constructor
    · intro hv
      rw [Finset.mem_coe,Finset.mem_filter,Finset.mem_image] at hv
      obtain ⟨⟨k,_,hk⟩,hfv⟩:=hv
      refine ⟨k,?_,hk⟩
      rw [Finset.mem_coe,hV,Finset.mem_filter]
      exact ⟨Finset.mem_univ k,by rw [hk]; exact hfv⟩
    · rintro ⟨k,hkV,rfl⟩
      rw [Finset.mem_coe,hV,Finset.mem_filter] at hkV
      rw [Finset.mem_coe,Finset.mem_filter,Finset.mem_image]
      exact ⟨⟨k,Finset.mem_univ k,rfl⟩,hkV.2⟩
  rw [dS T f c hle,kE,rC]
  simp only [Finset.coe_insert,Finset.coe_singleton,Set.image_insert_eq,Set.image_singleton]
  rw [convexHull_pair]
theorem gn (D : Dissection N) :
    kc D (fun j k=>(D.tile j).edge k):=by
  classical
  intro i
  obtain ⟨f,c,hf,hle,hi,hi1,hi2⟩:=cE D.target i
  set S : Set aa:=segment ℝ (D.target.pts i) (D.target.pts (i + 1)) with hSdef
  have hS : {x ∈ D.target.carrier | f x = c} = S:=
    cf D.target f c hle hi hi1 hi2
  set part : Fs (Fin N × Fin 3):=
    Finset.univ.filter (fun e : Fin N × Fin 3=>(D.tile e.1).edge e.2 ⊆ S) with hpart
  refine ⟨part,?_⟩
  apply Set.Subset.antisymm
  ·
    intro x hx
    obtain ⟨e,he,hxe⟩:=Set.mem_iUnion₂.mp hx
    have : (D.tile e.1).edge e.2 ⊆ S:=by
      rw [hpart,Finset.mem_filter] at he; exact he.2
    exact this hxe
  ·
    have qD : (Set.range fun (jk : Fin N × Fin 3)=>(D.tile jk.1).pts jk.2).Finite:=
      Set.finite_range _
    have ny : IsClosed (⋃ e ∈ part,(D.tile e.1).edge e.2):=
      Set.Finite.isClosed_biUnion (Finset.finite_toSet part)
        (fun e _=>(D.tile e.1).isClosed_edge e.2)
    have hnd : D.target.pts i ≠ D.target.pts (i + 1):=by
      intro h
      have hij : i = i + 1:=D.target.indep.injective h
      fin_cases i <;> exact absurd hij (by decide)
    have eR : S \ (Set.range fun (jk : Fin N × Fin 3)=>(D.tile jk.1).pts jk.2)
              ⊆ ⋃ e ∈ part,(D.tile e.1).edge e.2:=by
      rintro x ⟨hxS,hxF⟩
      have hxt : x ∈ D.target.carrier /\ f x = c:=by rw [← hS] at hxS; exact hxS
      obtain ⟨j,hxj⟩:=Set.mem_iUnion.mp (by rw [D.covers]; exact hxt.1)
      have qX : ∀ y ∈ (D.tile j).carrier,f y ≤ c:=
        fun y hy=>hle y (bc D j hy)
      have hxv : ∀ k,x ≠ (D.tile j).pts k:=by
        intro k hk; exact hxF ⟨(j,k),hk.symm⟩
      obtain ⟨k,hk⟩:=iX (D.tile j) f c hf qX hxj hxt.2 hxv
      have aE : (D.tile j).edge k ⊆ S:=by
        rw [← hk,← hS]
        rintro y ⟨hy1,hy2⟩
        exact ⟨bc D j hy1,hy2⟩
      refine Set.mem_iUnion₂.mpr ⟨(j,k),?_,?_⟩
      · rw [hpart,Finset.mem_filter]; exact ⟨Finset.mem_univ _,aE⟩
      · rw [← hk]; exact ⟨hxj,hxt.2⟩
    calc S ⊆ closure (S \ (Set.range fun (jk : Fin N × Fin 3)=>(D.tile jk.1).pts jk.2)):=
          Erdos634.SegmentDense.subset_closure_diff_finite hnd qD
      _ ⊆ closure (⋃ e ∈ part,(D.tile e.1).edge e.2):=closure_mono eR
      _ = _:=ny.closure_eq
theorem Tri.hausdorff_edge (T : Tri) (k : Fin 3) :
    (MeasureTheory.Measure.hausdorffMeasure 1) (T.edge k) = edist (T.pts k) (T.pts (k + 1)):=by
  rw [Tri.edge]
  exact MeasureTheory.hausdorffMeasure_segment _ _
theorem Tri.carrier_eq_nonneg_coord (T : Tri) :
    T.carrier = {y | ∀ i,0 ≤ T.basis.coord i y}:=by
  have h : Set.range T.pts = Set.range (T.basis : Fin 3->aa):=rfl
  rw [Tri.carrier,h]
  exact T.basis.convexHull_eq_nonneg_coord
theorem Tri.inter_ball_eq_halfplane (T : Tri) (k : Fin 3) {x : aa}
    (h1 : 0 < T.basis.coord (k + 1) x) (h2 : 0 < T.basis.coord (k + 2) x) :
    ∃ r > 0,T.carrier ∩ Metric.ball x r
           = {y | 0 ≤ T.basis.coord k y} ∩ Metric.ball x r:=by
  have eS : ∀ j i : Fin 3,i = j \/ i = j + 1 \/ i = j + 2:=by decide
  have hc1 : Continuous (T.basis.coord (k + 1)):=AffineMap.continuous_of_finiteDimensional _
  have hc2 : Continuous (T.basis.coord (k + 2)):=AffineMap.continuous_of_finiteDimensional _
  have bE : IsOpen {y | 0 < T.basis.coord (k + 1) y /\ 0 < T.basis.coord (k + 2) y}:=
    (isOpen_lt continuous_const hc1).inter (isOpen_lt continuous_const hc2)
  obtain ⟨r,hr,hball⟩:=Metric.isOpen_iff.mp bE x ⟨h1,h2⟩
  refine ⟨r,hr,?_⟩
  ext y
  simp only [Set.mem_inter_iff,Set.mem_setOf_eq,T.carrier_eq_nonneg_coord]
  constructor
  · rintro ⟨hy,hyb⟩; exact ⟨hy k,hyb⟩
  · rintro ⟨hyk,hyb⟩
    refine ⟨fun i=>?_,hyb⟩
    obtain ⟨hp1,hp2⟩:=hball hyb
    rcases eS k i with rfl | rfl | rfl
    · exact hyk
    · exact hp1.le
    · exact hp2.le
theorem Tri.ball_subset_of_pos (T : Tri) {x : aa}
    (ag : ∀ i,0 < T.basis.coord i x) :
    ∃ r > 0,Metric.ball x r ⊆ T.carrier:=by
  have bE : IsOpen {y : aa | ∀ i,0 < T.basis.coord i y}:=by
    have : {y : aa | ∀ i,0 < T.basis.coord i y} = ⋂ i,{y | 0 < T.basis.coord i y}:=by
      ext y; simp [Set.mem_iInter]
    rw [this]
    exact isOpen_iInter_of_finite fun i=>
      isOpen_lt continuous_const (AffineMap.continuous_of_finiteDimensional _)
  obtain ⟨r,hr,hball⟩:=Metric.isOpen_iff.mp bE x ag
  refine ⟨r,hr,fun y hy=>?_⟩
  rw [T.carrier_eq_nonneg_coord]
  exact fun i=>(hball hy i).le
theorem Tri.ball_disjoint_of_neg (T : Tri) {x : aa} {k : Fin 3}
    (bf : T.basis.coord k x < 0) :
    ∃ r > 0,Metric.ball x r ∩ T.carrier = ∅:=by
  have bE : IsOpen {y : aa | T.basis.coord k y < 0}:=
    isOpen_lt (AffineMap.continuous_of_finiteDimensional _) continuous_const
  obtain ⟨r,hr,hball⟩:=Metric.isOpen_iff.mp bE x bf
  refine ⟨r,hr,Set.eq_empty_iff_forall_notMem.mpr ?_⟩
  rintro y ⟨hy1,hy2⟩
  rw [T.carrier_eq_nonneg_coord] at hy2
  exact absurd (hy2 k) (not_le.mpr (hball hy1))
theorem aR (L : aa →ₗ[ℝ] ℝ) (hL : L ≠ 0) (r : ℝ) :
    2 * volume ({v : aa | 0 ≤ L v} ∩ Metric.ball 0 r) = volume (Metric.ball (0 : aa) r):=by
  classical
  have gJ : Continuous L:=L.continuous_of_finiteDimensional
  set A : Set aa:={v | 0 ≤ L v} ∩ Metric.ball 0 r with hAdef
  set B : Set aa:={v | L v ≤ 0} ∩ Metric.ball 0 r with hBdef
  have lR : MeasurableSet B:=
    ((isClosed_le gJ continuous_const).measurableSet).inter Metric.isOpen_ball.measurableSet
  have hBA : B = (fun v : aa=>(-1 : ℝ) • v) ⁻¹' A:=by
    ext v
    simp only [hAdef,hBdef,Set.mem_preimage,Set.mem_inter_iff,Set.mem_setOf_eq,
      Metric.mem_ball,dist_zero_right,neg_one_smul,map_neg,norm_neg,neg_nonneg]
  have mT : volume B = volume A:=by
    rw [hBA,Measure.addHaar_preimage_smul volume (by norm_num : (-1 : ℝ) ≠ 0)]
    simp
  have jz : A ∪ B = Metric.ball (0 : aa) r:=by
    ext v
    constructor
    · rintro (⟨_,h⟩ | ⟨_,h⟩) <;> exact h
    · intro hv
      rcases le_total (0 : ℝ) (L v) with h | h
      · exact Or.inl ⟨h,hv⟩
      · exact Or.inr ⟨h,hv⟩
  have dg : LinearMap.ker L ≠ ⊤:=fun h=>hL (LinearMap.ker_eq_top.mp h)
  have lN : volume (A ∩ B) = 0:=by
    refine measure_mono_null (fun v hv=>?_) (Measure.addHaar_submodule volume _ dg)
    exact le_antisymm hv.2.1 hv.1.1
  have hie:=measure_union_add_inter (μ:=volume) A lR
  rw [jz,lN,mT,add_zero] at hie
  rw [hie,two_mul]
theorem aK (g : aa →ᵃ[ℝ] ℝ) (hL : g.linear ≠ 0)
    {x : aa} (hx : g x = 0) (r : ℝ) :
    2 * volume ({y : aa | 0 ≤ g y} ∩ Metric.ball x r) = volume (Metric.ball x r):=by
  have hg : ∀ v : aa,g (x + v) = g.linear v:=by
    intro v
    have h:=g.map_vadd x v
    simpa [add_comm,hx] using h
  have fy : (fun v : aa=>x + v) ⁻¹' Metric.ball x r = Metric.ball 0 r:=by
    ext v; simp [Metric.mem_ball,dist_eq_norm,dist_zero_right]
  have fw : (fun v : aa=>x + v) ⁻¹' ({y : aa | 0 ≤ g y} ∩ Metric.ball x r)
            = {v : aa | 0 ≤ g.linear v} ∩ Metric.ball 0 r:=by
    rw [Set.preimage_inter,fy]
    congr 1
    ext v; simp only [Set.mem_preimage,Set.mem_setOf_eq,hg]
  calc 2 * volume ({y : aa | 0 ≤ g y} ∩ Metric.ball x r)
      = 2 * volume ((fun v : aa=>x + v) ⁻¹' ({y : aa | 0 ≤ g y} ∩ Metric.ball x r)):=by
        rw [measure_preimage_add]
    _ = 2 * volume ({v : aa | 0 ≤ g.linear v} ∩ Metric.ball 0 r):=by rw [fw]
    _ = volume (Metric.ball (0 : aa) r):=aR _ hL r
    _ = volume (Metric.ball x r):=by rw [← fy,measure_preimage_add]
theorem Tri.coord_linear_ne_zero (T : Tri) (k : Fin 3) : (T.basis.coord k).linear ≠ 0:=by
  intro h
  have hne : ∀ j : Fin 3,j ≠ j + 1:=by decide
  have e1 : T.basis.coord k (T.pts k) = 1:=T.basis.coord_apply_eq k
  have e2 : T.basis.coord k (T.pts (k + 1)) = 0:=T.basis.coord_apply_ne (hne k)
  have kh : T.basis.coord k (T.pts k) - T.basis.coord k (T.pts (k + 1)) = 0:=by
    have hv:=(T.basis.coord k).linearMap_vsub (T.pts k) (T.pts (k + 1))
    rw [h] at hv
    simpa using hv.symm
  rw [e1,e2] at kh
  norm_num at kh
theorem cm {A B : Set aa} {x : aa} {r : ℝ}
    (h : A ∩ Metric.ball x r = B ∩ Metric.ball x r) {r' : ℝ} (hr' : r' ≤ r) :
    A ∩ Metric.ball x r' = B ∩ Metric.ball x r':=by
  have aE : Metric.ball x r' ⊆ Metric.ball x r:=Metric.ball_subset_ball hr'
  ext y
  simp only [Set.mem_inter_iff]
  constructor
  · rintro ⟨hy,hb⟩; exact ⟨((Set.ext_iff.mp h y).mp ⟨hy,aE hb⟩).1,hb⟩
  · rintro ⟨hy,hb⟩; exact ⟨((Set.ext_iff.mp h y).mpr ⟨hy,aE hb⟩).1,hb⟩
theorem Tri.volume_inter_ball_edge (T : Tri) (k : Fin 3) {x : aa}
    (h0 : T.basis.coord k x = 0)
    (h1 : 0 < T.basis.coord (k + 1) x) (h2 : 0 < T.basis.coord (k + 2) x) :
    ∃ r > 0,∀ r',0 < r'->r' ≤ r->
      2 * volume (T.carrier ∩ Metric.ball x r') = volume (Metric.ball x r'):=by
  obtain ⟨r,hr,hEq⟩:=T.inter_ball_eq_halfplane k h1 h2
  refine ⟨r,hr,fun r' _ hle=>?_⟩
  rw [cm hEq hle]
  exact aK (T.basis.coord k) (T.coord_linear_ne_zero k) h0 r'
theorem Tri.volume_inter_ball_interior (T : Tri) {x : aa}
    (ag : ∀ i,0 < T.basis.coord i x) :
    ∃ r > 0,∀ r',0 < r'->r' ≤ r->
      volume (T.carrier ∩ Metric.ball x r') = volume (Metric.ball x r'):=by
  obtain ⟨r,hr,aE⟩:=T.ball_subset_of_pos ag
  refine ⟨r,hr,fun r' _ hle=>?_⟩
  congr 1
  exact Set.inter_eq_self_of_subset_right
    (fun y hy=>aE (Metric.ball_subset_ball hle hy))
theorem Tri.volume_inter_ball_exterior (T : Tri) {x : aa} {k : Fin 3}
    (bf : T.basis.coord k x < 0) :
    ∃ r > 0,∀ r',0 < r'->r' ≤ r->
      volume (T.carrier ∩ Metric.ball x r') = 0:=by
  obtain ⟨r,hr,ak⟩:=T.ball_disjoint_of_neg bf
  refine ⟨r,hr,fun r' _ hle=>?_⟩
  have : T.carrier ∩ Metric.ball x r' = ∅:=by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro y ⟨hy1,hy2⟩
    have : y ∈ Metric.ball x r ∩ T.carrier:=⟨Metric.ball_subset_ball hle hy2,hy1⟩
    rw [ak] at this
    exact this
  rw [this,measure_empty]
theorem Dissection.volume_ball_eq_sum {N : ℕ} (D : Dissection N) {x : aa} {r : ℝ}
    (hball : Metric.ball x r ⊆ D.target.carrier) :
    volume (Metric.ball x r) = ∑ i,volume ((D.tile i).carrier ∩ Metric.ball x r):=by
  have h:=measure_biUnion_finset₀ (μ:=volume)
    (s:=(Finset.univ : Fs (Fin N)))
    (f:=fun i=>(D.tile i).carrier ∩ Metric.ball x r)
    (fun i _ j _ hij=>measure_mono_null
      (Set.inter_subset_inter Set.inter_subset_left Set.inter_subset_left) (D.aedisjoint hij))
    (fun i _=>((D.tile i).nullMeasurableSet).inter
      Metric.isOpen_ball.measurableSet.nullMeasurableSet)
  have hU : (⋃ i ∈ (Finset.univ : Fs (Fin N)),((D.tile i).carrier ∩ Metric.ball x r))
          = Metric.ball x r:=by
    simp only [Finset.mem_univ,Set.iUnion_true]
    rw [← Set.iUnion_inter,D.covers]
    exact Set.inter_eq_self_of_subset_right hball
  rw [hU] at h
  exact h
theorem iG {V : ℝ≥0∞} (hV0 : V ≠ 0) (hVt : V ≠ ⊤) {k m : ℕ}
    (h : (k : ℝ≥0∞) * V + (m : ℝ≥0∞) * (2 * V) = 2 * V) :
    k + 2 * m = 2:=by
  have ql : ((k + 2 * m : ℕ) : ℝ≥0∞) * V = ((2 : ℕ) : ℝ≥0∞) * V:=by
    push_cast
    rw [← h]; ring
  exact_mod_cast (ENNReal.mul_left_inj hV0 hVt).mp ql
theorem hC {k m : ℕ} (hk : 1 ≤ k) (h : k + 2 * m = 2) : k = 2 /\ m = 0:=by
  omega
theorem Tri.eq_vertex_of_two_coords_zero (T : Tri) {x : aa} {j k : Fin 3} (hjk : j ≠ k)
    (hj : T.basis.coord j x = 0) (hk : T.basis.coord k x = 0) :
    ∃ m,x = T.pts m:=by
  classical
  have key : ∀ u v : Fin 3,u ≠ v->
      ∃ m : Fin 3,m ≠ u /\ m ≠ v /\ ∀ b : Fin 3,b ≠ m->b = u \/ b = v:=by decide
  obtain ⟨m,hmj,hmk,aW⟩:=key j k hjk
  have cu : ∀ b : Fin 3,b ≠ m->T.basis.coord b x = 0:=by
    intro b hb; rcases aW b hb with rfl | rfl
    · exact hj
    · exact hk
  have hm : T.basis.coord m x = 1:=by
    rw [← T.basis.sum_coord_apply_eq_one x]
    exact (Finset.sum_eq_single_of_mem m (Finset.mem_univ m)
      (fun b _ hb=>cu b hb)).symm
  refine ⟨m,T.basis.ext_elem (fun i=>?_)⟩
  by_cases hi : i = m
  · rw [hi,hm]; exact (T.basis.coord_apply_eq m).symm
  · rw [cu i hi]; exact (T.basis.coord_apply_ne hi).symm
theorem Tri.classify (T : Tri) {x : aa} (hx : ∀ k,x ≠ T.pts k) :
    (∀ i,0 < T.basis.coord i x)
  \/ (∃ k,T.basis.coord k x = 0 /\ ∀ j,j ≠ k->0 < T.basis.coord j x)
  \/ (∃ k,T.basis.coord k x < 0):=by
  classical
  by_cases bf : ∃ k,T.basis.coord k x < 0
  · exact Or.inr (Or.inr bf)
  push_neg at bf
  by_cases ag : ∀ i,0 < T.basis.coord i x
  · exact Or.inl ag
  push_neg at ag
  obtain ⟨k,hk⟩:=ag
  have hk0 : T.basis.coord k x = 0:=le_antisymm hk (bf k)
  refine Or.inr (Or.inl ⟨k,hk0,fun j hj=>?_⟩)
  rcases (bf j).lt_or_eq with h | h
  · exact h
  ·
    exact absurd (T.eq_vertex_of_two_coords_zero hj h.symm hk0) (by
      rintro ⟨m,rfl⟩; exact hx m rfl)
theorem bV {N : ℕ} (hN : 0 < N) (f : Fin N->ℝ) (hf : ∀ i,0 < f i) :
    ∃ r > 0,∀ i,r ≤ f i:=by
  have hne : (Finset.univ : Fs (Fin N)).Nonempty:=⟨⟨0,hN⟩,Finset.mem_univ _⟩
  refine ⟨Finset.univ.inf' hne f,?_,fun i=>Finset.inf'_le _ (Finset.mem_univ i)⟩
  rw [gt_iff_lt,Finset.lt_inf'_iff]
  exact fun i _=>hf i
theorem Dissection.local_balance {N : ℕ} (D : Dissection N) {x : aa} {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball x r ⊆ D.target.carrier)
    (E I : Fs (Fin N)) (cQ : Disjoint E I)
    (hE : ∀ i ∈ E,2 * volume ((D.tile i).carrier ∩ Metric.ball x r) = volume (Metric.ball x r))
    (hI : ∀ i ∈ I,volume ((D.tile i).carrier ∩ Metric.ball x r) = volume (Metric.ball x r))
    (hrest : ∀ i ∈ (Finset.univ : Fs (Fin N)),i ∉ E ∪ I->
      volume ((D.tile i).carrier ∩ Metric.ball x r) = 0)
    (hEne : E.Nonempty) :
    E.card = 2 /\ I.card = 0:=by
  classical
  set V : ℝ≥0∞:=volume (Metric.ball x r) with hV
  have hV0 : V ≠ 0:=(Metric.measure_ball_pos volume x hr).ne'
  have hVt : V ≠ ⊤:=measure_ball_lt_top.ne
  have hsum : ∑ i ∈ E ∪ I,volume ((D.tile i).carrier ∩ Metric.ball x r) = V:=by
    rw [Finset.sum_subset (Finset.subset_univ (E ∪ I)) hrest]
    exact (D.volume_ball_eq_sum hball).symm
  have fu : ∑ i ∈ E ∪ I,volume ((D.tile i).carrier ∩ Metric.ball x r)
      = (∑ i ∈ E,volume ((D.tile i).carrier ∩ Metric.ball x r))
        + ∑ i ∈ I,volume ((D.tile i).carrier ∩ Metric.ball x r):=
    Finset.sum_union cQ
  have qE : 2 * ∑ i ∈ E,volume ((D.tile i).carrier ∩ Metric.ball x r) = (E.card : ℝ≥0∞) * V:=by
    rw [Finset.mul_sum,Finset.sum_congr rfl hE,Finset.sum_const,nsmul_eq_mul]
  have qC : ∑ i ∈ I,volume ((D.tile i).carrier ∩ Metric.ball x r) = (I.card : ℝ≥0∞) * V:=by
    rw [Finset.sum_congr rfl hI,Finset.sum_const,nsmul_eq_mul]
  rw [fu] at hsum
  have eR : (E.card : ℝ≥0∞) * V + (I.card : ℝ≥0∞) * (2 * V) = 2 * V:=by
    have h1 : (I.card : ℝ≥0∞) * (2 * V) = 2 * ((I.card : ℝ≥0∞) * V):=by ring
    rw [h1,← qE,← qC,← mul_add,hsum]
  have oW : E.card + 2 * I.card = 2:=iG hV0 hVt eR
  exact hC (Finset.card_pos.mpr hEne) oW
def gu {N : ℕ} (D : Dissection N) (x : aa) (i : Fin N) : Prop:=
  ∃ k,(D.tile i).basis.coord k x = 0 /\ ∀ j,j ≠ k->0 < (D.tile i).basis.coord j x
def lS {N : ℕ} (D : Dissection N) (x : aa) (i : Fin N) : Prop:=
  ∀ j,0 < (D.tile i).basis.coord j x
theorem Dissection.local_contribution {N : ℕ} (D : Dissection N) {x : aa} (i : Fin N)
    (hxv : ∀ k,x ≠ (D.tile i).pts k) :
    ∃ ri > 0,∀ r',0 < r'->r' ≤ ri->
      (gu D x i->
        2 * volume ((D.tile i).carrier ∩ Metric.ball x r') = volume (Metric.ball x r'))
    /\ (lS D x i->
        volume ((D.tile i).carrier ∩ Metric.ball x r') = volume (Metric.ball x r'))
    /\ (¬ gu D x i->¬ lS D x i->
        volume ((D.tile i).carrier ∩ Metric.ball x r') = 0):=by
  classical
  rcases (D.tile i).classify hxv with ag | ⟨k,hk0,gH⟩ | ⟨k,hkneg⟩
  ·
    obtain ⟨r,hr,h⟩:=(D.tile i).volume_inter_ball_interior ag
    refine ⟨r,hr,fun r' h1 h2=>⟨fun hE=>?_,fun _=>h r' h1 h2,fun _ hI=>absurd ag hI⟩⟩
    obtain ⟨m,hm,-⟩:=hE
    exact absurd hm (ne_of_gt (ag m))
  ·
    have hne : ∀ j : Fin 3,j + 1 ≠ j /\ j + 2 ≠ j:=by decide
    obtain ⟨r,hr,h⟩:=(D.tile i).volume_inter_ball_edge k hk0
      (gH _ (hne k).1) (gH _ (hne k).2)
    refine ⟨r,hr,fun r' h1 h2=>⟨fun _=>h r' h1 h2,fun hI=>?_,fun hE _=>?_⟩⟩
    · exact absurd hk0 (ne_of_gt (hI k))
    · exact absurd ⟨k,hk0,gH⟩ hE
  ·
    obtain ⟨r,hr,h⟩:=(D.tile i).volume_inter_ball_exterior hkneg
    refine ⟨r,hr,fun r' h1 h2=>⟨fun hE=>?_,fun hI=>?_,fun _ _=>h r' h1 h2⟩⟩
    · obtain ⟨m,hm,hrest⟩:=hE
      by_cases hmk : k = m
      · rw [hmk] at hkneg; exact absurd hm (ne_of_lt hkneg)
      · exact absurd (hrest k hmk) (not_lt.mpr hkneg.le)
    · exact absurd (hI k) (not_lt.mpr hkneg.le)
open scoped Classical in
theorem Dissection.two_tiles_at_edge_point {N : ℕ} (D : Dissection N) (hN : 0 < N) {x : aa}
    (hxv : ∀ i k,x ≠ (D.tile i).pts k)
    {R : ℝ} (hR : 0 < R) (hRt : Metric.ball x R ⊆ D.target.carrier)
    (hEne : (Finset.univ.filter (fun i=>gu D x i)).Nonempty) :
    (Finset.univ.filter (fun i=>gu D x i)).card = 2
      /\ (Finset.univ.filter (fun i=>lS D x i)).card = 0:=by
  classical
  choose ri hri hcontrib using fun i=>D.local_contribution i (hxv i)
  obtain ⟨r0,hr0,hr0le⟩:=bV hN ri hri
  refine D.local_balance (x:=x) (r:=min R r0) (lt_min hR hr0) ?_ _ _ ?_ ?_ ?_ ?_ hEne
  · exact (Metric.ball_subset_ball (min_le_left _ _)).trans hRt
  ·
    rw [Finset.disjoint_left]
    intro i hiE hiI
    obtain ⟨m,hm,-⟩:=(Finset.mem_filter.mp hiE).2
    exact absurd hm (ne_of_gt ((Finset.mem_filter.mp hiI).2 m))
  · exact fun i hi=>(hcontrib i _ (lt_min hR hr0)
      ((min_le_right R r0).trans (hr0le i))).1 (Finset.mem_filter.mp hi).2
  · exact fun i hi=>(hcontrib i _ (lt_min hR hr0)
      ((min_le_right R r0).trans (hr0le i))).2.1 (Finset.mem_filter.mp hi).2
  · intro i _ hi
    rw [Finset.mem_union,not_or] at hi
    exact (hcontrib i _ (lt_min hR hr0) ((min_le_right R r0).trans (hr0le i))).2.2
      (fun h=>hi.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩))
      (fun h=>hi.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩))
noncomputable def Tri.det (T : Tri) : ℝ:=
  (T.pts 1 - T.pts 0) 0 * (T.pts 2 - T.pts 0) 1 - (T.pts 1 - T.pts 0) 1 * (T.pts 2 - T.pts 0) 0
noncomputable def Tri.leftDir (T : Tri) (k : Fin 3) : aa:=
  if 0 < T.det then T.pts (k + 1) - T.pts k else T.pts k - T.pts (k + 1)
theorem Tri.leftDir_ne_zero (T : Tri) (k : Fin 3) : T.leftDir k ≠ 0:=by
  have cZ : ∀ j : Fin 3,j ≠ j + 1:=by decide
  have hne : T.pts k ≠ T.pts (k + 1):=fun h=>cZ k (T.indep.injective h)
  unfold Tri.leftDir
  split
  · exact sub_ne_zero.mpr (Ne.symm hne)
  · exact sub_ne_zero.mpr hne
def ae (u v : aa) : ℝ:=u 0 * v 1 - u 1 * v 0
@[simp] theorem cross_neg_left (u v : aa) : ae (-u) v = - ae u v:=by
  simp only [ae]; simp; ring
@[simp] theorem cross_self (u : aa) : ae u u = 0:=by simp only [ae]; ring
@[simp] theorem cross_zero_right (u : aa) : ae u 0 = 0:=by simp only [ae]; simp
theorem bj (u v w : aa) : ae u (v + w) = ae u v + ae u w:=by
  simp only [ae]; simp; ring
theorem am (t : ℝ) (u v : aa) : ae u (t • v) = t * ae u v:=by
  simp only [ae]; simp; ring
theorem dj {n : ℕ} (u : aa) (g : Fin n->aa) :
    ae u (∑ i,g i) = ∑ i,ae u (g i):=by
  classical
  induction n with
  | zero => simp
  | succ m ih => 
      rw [Fin.sum_univ_castSucc,bj,ih,Fin.sum_univ_castSucc]
theorem Tri.det_cyclic (T : Tri) (k : Fin 3) :
    ae (T.pts (k + 1) - T.pts k) (T.pts (k + 2) - T.pts k) = T.det:=by
  fin_cases k <;> simp [ae,Tri.det] <;> ring
theorem Tri.coord_mul_det (T : Tri) (k : Fin 3) (y : aa) :
    T.basis.coord (k + 2) y * T.det = ae (T.pts (k + 1) - T.pts k) (y - T.pts k):=by
  have hsum : ∑ i,T.basis.coord i y = 1:=T.basis.sum_coord_apply_eq_one y
  have hy : ∑ i,T.basis.coord i y • T.pts i = y:=T.basis.linear_combination_coord_eq_self y
  have di : y - T.pts k = ∑ i,T.basis.coord i y • (T.pts i - T.pts k):=by
    simp only [smul_sub,Finset.sum_sub_distrib,hy,← Finset.sum_smul,hsum,one_smul]
  rw [di,dj]
  have hk : ae (T.pts (k + 1) - T.pts k) (T.pts k - T.pts k) = 0:=by simp
  have hk1 : ae (T.pts (k + 1) - T.pts k) (T.pts (k + 1) - T.pts k) = 0:=cross_self _
  have hk2:=T.det_cyclic k
  have eS : ∀ j : Fin 3,j = k \/ j = k + 1 \/ j = k + 2:=by
    have : ∀ u v : Fin 3,v = u \/ v = u + 1 \/ v = u + 2:=by decide
    exact fun j=>this k j
  rw [Finset.sum_eq_single (k + 2)]
  · rw [am,hk2]
  · intro j _ hj
    rcases eS j with rfl | rfl | rfl
    · rw [am,hk,mul_zero]
    · rw [am,hk1,mul_zero]
    · exact absurd rfl hj
  · intro h; exact absurd (Finset.mem_univ _) h
theorem Tri.leftDir_eq_or (T : Tri) (k : Fin 3) :
    T.leftDir k = T.pts (k + 1) - T.pts k \/ T.leftDir k = -(T.pts (k + 1) - T.pts k):=by
  unfold Tri.leftDir; split
  · exact Or.inl rfl
  · right; abel
theorem Tri.det_ne_zero (T : Tri) : T.det ≠ 0:=by
  intro h
  have aW : ∀ w : aa,ae (T.pts 1 - T.pts 0) w = 0:=by
    intro w
    have hid:=T.coord_mul_det 0 (T.pts 0 + w)
    simp only [h,mul_zero,add_sub_cancel_left] at hid
    exact hid.symm
  have h0 : (T.pts 1 - T.pts 0) 0 = 0:=by
    have hw:=aW (EuclideanSpace.single 1 (1 : ℝ))
    simpa [ae] using hw
  have h1 : (T.pts 1 - T.pts 0) 1 = 0:=by
    have hw:=aW (EuclideanSpace.single 0 (1 : ℝ))
    simp [ae] at hw
    simp only [PiLp.sub_apply]
    linarith
  have cu : T.pts 1 - T.pts 0 = 0:=by
    ext i; fin_cases i
    · simpa using h0
    · simpa using h1
  have hne : (0 : Fin 3) ≠ 1:=by decide
  exact hne (T.indep.injective (sub_eq_zero.mp cu).symm)
theorem Tri.interior_left_of_leftDir (T : Tri) (k : Fin 3) {y : aa}
    (hy : ∀ i,0 < T.basis.coord i y) :
    0 < ae (T.leftDir k) (y - T.pts k):=by
  have dh : T.det ≠ 0:=T.det_ne_zero
  have hid:=T.coord_mul_det k y
  have hc : 0 < T.basis.coord (k + 2) y:=hy _
  unfold Tri.leftDir
  split
  · rename_i ag
    rw [← hid]; exact mul_pos hc ag
  · rename_i mc
    have bf : T.det < 0:=lt_of_le_of_ne (not_lt.mp mc) dh
    have qa : T.pts k - T.pts (k + 1) = -(T.pts (k + 1) - T.pts k):=(neg_sub _ _).symm
    rw [qa,cross_neg_left,← hid]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg hc bf)
def Dir : Type:={v : aa // ‖v‖ = 1}
def Dir.neg (d : Dir) : Dir:=⟨-d.1,by rw [norm_neg]; exact d.2⟩
theorem Dir.neg_involutive : Function.Involutive Dir.neg:=by
  intro d; apply Subtype.ext; simp [Dir.neg]
noncomputable def Tri.leftUnit (T : Tri) (k : Fin 3) : Dir:=
  ⟨‖T.leftDir k‖⁻¹ • T.leftDir k,by
    rw [norm_smul,norm_inv,norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (T.leftDir_ne_zero k))⟩
theorem cz (f g : aa →ₗ[ℝ] ℝ) (hf : f ≠ 0)
    (h : ∀ v,f v = 0->g v = 0) : ∃ c : ℝ,∀ w,g w = c * f w:=by
  obtain ⟨v,hv⟩ : ∃ v,f v ≠ 0:=by
    by_contra hcon
    push_neg at hcon
    exact hf (LinearMap.ext fun w=>by simpa using hcon w)
  refine ⟨g v / f v,fun w=>?_⟩
  have dg : f (w - (f w / f v) • v) = 0:=by
    simp [map_sub,map_smul,smul_eq_mul]
    field_simp
    ring
  have:=h _ dg
  simp only [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at this
  rw [this]
  field_simp
theorem aQ (L₁ L₂ : aa →ₗ[ℝ] ℝ) (h₁ : L₁ ≠ 0) (h₂ : L₂ ≠ 0)
    (cQ : ∀ v,¬(0 < L₁ v /\ 0 < L₂ v)) :
    ∃ c : ℝ,c < 0 /\ ∀ v,L₂ v = c * L₁ v:=by
  obtain ⟨u,hu⟩ : ∃ u,0 < L₁ u:=by
    obtain ⟨w,hw⟩ : ∃ w,L₁ w ≠ 0:=by
      by_contra hc; push_neg at hc
      exact h₁ (LinearMap.ext fun w=>by simpa using hc w)
    rcases lt_or_gt_of_ne hw with bf | ag
    · exact ⟨-w,by simpa using bf⟩
    · exact ⟨w,ag⟩
  have dg : ∀ v,L₁ v = 0->L₂ v = 0:=by
    intro v hv
    by_contra hne
    obtain ⟨v',hv1,hv2⟩ : ∃ v',L₁ v' = 0 /\ 0 < L₂ v':=by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨-v,by simpa using hv,by simpa using hlt⟩
      · exact ⟨v,hv,hgt⟩
    by_cases ag : 0 ≤ L₂ u
    · refine cQ (u + v') ⟨?_,?_⟩
      · rw [map_add,hv1,add_zero]; exact hu
      · rw [map_add]; linarith
    · have pR : L₂ u < 0:=not_le.mp ag
      have qf : 0 < L₂ v' / (-2 * L₂ u):=div_pos hv2 (by linarith)
      refine cQ ((L₂ v' / (-2 * L₂ u)) • u + v') ⟨?_,?_⟩
      · rw [map_add,map_smul,hv1,smul_eq_mul,add_zero]
        exact mul_pos qf hu
      · rw [map_add,map_smul,smul_eq_mul]
        have pA : L₂ u ≠ 0:=ne_of_lt pR
        have qm : L₂ v' / (-2 * L₂ u) * L₂ u = -(L₂ v') / 2:=by
          field_simp
        rw [qm]; linarith
  obtain ⟨c,hc⟩:=cz L₁ L₂ h₁ dg
  have nU : c ≠ 0:=by
    intro h; subst h
    exact h₂ (LinearMap.ext fun v=>by simpa using hc v)
  refine ⟨c,?_,hc⟩
  rcases lt_or_gt_of_ne nU with hlt | hgt
  · exact hlt
  · exact absurd ⟨hu,by rw [hc u]; exact mul_pos hgt hu⟩ (cQ u)
theorem Tri.mem_interior_of_cross_pos (T : Tri) {x : aa} {m : Fin 3}
    (hm : T.basis.coord m x = 0) (hother : ∀ j,j ≠ m->0 < T.basis.coord j x)
    {v : aa} (hv : 0 < ae (T.leftDir (m + 1)) v) :
    ∃ ε₀ : ℝ,0 < ε₀ /\ ∀ ε : ℝ,0 < ε->ε < ε₀->x + ε • v ∈ interior T.carrier:=by
  have aF : (m + 1) + 2 = m:=by fin_cases m <;> rfl
  set w : aa:=T.pts ((m + 1) + 1) - T.pts (m + 1) with hw
  have ic : ∀ ε : ℝ,T.basis.coord m (x + ε • v) * T.det = ε * ae w v:=by
    intro ε
    have h1:=T.coord_mul_det (m + 1) (x + ε • v)
    have h2:=T.coord_mul_det (m + 1) x
    rw [aF] at h1 h2
    rw [hm,zero_mul] at h2
    have fu : x + ε • v - T.pts (m + 1) = (x - T.pts (m + 1)) + ε • v:=by abel
    rw [fu,bj,am,← hw,← h2,zero_add] at h1
    exact h1
  have jU : v ≠ 0:=by rintro rfl; simp at hv
  have kX : 0 < ‖v‖:=norm_pos_iff.mpr jU
  have nh : ∀ ε : ℝ,0 < ε->0 < T.basis.coord m (x + ε • v):=by
    intro ε hε
    have dh:=T.det_ne_zero
    rcases lt_or_gt_of_ne dh with bf | ag
    · have hlv : T.leftDir (m + 1) = -w:=by
        unfold Tri.leftDir; rw [if_neg (not_lt.mpr bf.le),hw]; abel
      rw [hlv,cross_neg_left] at hv
      have hcw : ae w v < 0:=by linarith
      have:=ic ε
      nlinarith [mul_pos hε (neg_pos.mpr hcw)]
    · have hlv : T.leftDir (m + 1) = w:=by
        unfold Tri.leftDir; rw [if_pos ag,hw]
      rw [hlv] at hv
      have:=ic ε
      nlinarith [mul_pos hε hv]
  have bE : IsOpen {y : aa | ∀ j,j ≠ m->0 < T.basis.coord j y}:=by
    have heq : {y : aa | ∀ j,j ≠ m->0 < T.basis.coord j y}
        = ⋂ j : Fin 3,{y : aa | j ≠ m->0 < T.basis.coord j y}:=by
      ext y; simp [Set.mem_iInter]
    rw [heq]
    refine isOpen_iInter_of_finite fun j=>?_
    by_cases hj : j = m
    · have : {y : aa | j ≠ m->0 < T.basis.coord j y} = Set.univ:=by ext y; simp [hj]
      rw [this]; exact isOpen_univ
    · have : {y : aa | j ≠ m->0 < T.basis.coord j y} = {y | 0 < T.basis.coord j y}:=by
        ext y; simp [hj]
      rw [this]
      exact isOpen_lt continuous_const (AffineMap.continuous_of_finiteDimensional _)
  obtain ⟨r,hr,hball⟩:=Metric.isOpen_iff.mp bE x hother
  refine ⟨r / ‖v‖,div_pos hr kX,fun ε hε hlt=>?_⟩
  have hin : x + ε • v ∈ Metric.ball x r:=by
    rw [Metric.mem_ball,dist_eq_norm]
    have aE : x + ε • v - x = ε • v:=by abel
    rw [aE,norm_smul,Real.norm_eq_abs,abs_of_pos hε]
    calc ε * ‖v‖ < (r / ‖v‖) * ‖v‖:=by
          exact mul_lt_mul_of_pos_right hlt kX
      _ = r:=div_mul_cancel₀ r (ne_of_gt kX)
  have nV : ∀ j,0 < T.basis.coord j (x + ε • v):=by
    intro j
    by_cases hj : j = m
    · rw [hj]; exact nh ε hε
    · exact hball hin j hj
  obtain ⟨ρ,hρ,hρsub⟩:=T.ball_subset_of_pos nV
  exact mem_interior.mpr ⟨Metric.ball (x + ε • v) ρ,hρsub,Metric.isOpen_ball,
    Metric.mem_ball_self hρ⟩
theorem Dissection.cross_disjoint_of_onEdge {N : ℕ} (D : Dissection N)
    {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂) {x : aa} {m₁ m₂ : Fin 3}
    (hm₁ : (D.tile i₁).basis.coord m₁ x = 0)
    (ho₁ : ∀ j,j ≠ m₁->0 < (D.tile i₁).basis.coord j x)
    (hm₂ : (D.tile i₂).basis.coord m₂ x = 0)
    (ho₂ : ∀ j,j ≠ m₂->0 < (D.tile i₂).basis.coord j x)
    (v : aa) :
    ¬(0 < ae ((D.tile i₁).leftDir (m₁ + 1)) v
      /\ 0 < ae ((D.tile i₂).leftDir (m₂ + 1)) v):=by
  rintro ⟨hv₁,hv₂⟩
  obtain ⟨ε₁,hε₁,h₁⟩:=(D.tile i₁).mem_interior_of_cross_pos hm₁ ho₁ hv₁
  obtain ⟨ε₂,hε₂,h₂⟩:=(D.tile i₂).mem_interior_of_cross_pos hm₂ ho₂ hv₂
  set ε:=min ε₁ ε₂ / 2 with hεdef
  have hεpos : 0 < ε:=by
    rw [hεdef]; exact half_pos (lt_min hε₁ hε₂)
  have hlt₁ : ε < ε₁:=by
    rw [hεdef]; have:=min_le_left ε₁ ε₂; linarith
  have hlt₂ : ε < ε₂:=by
    rw [hεdef]; have:=min_le_right ε₁ ε₂; linarith
  exact Set.disjoint_left.mp (D.interiors_disjoint hne)
    (h₁ ε hεpos hlt₁) (h₂ ε hεpos hlt₂)
noncomputable def crossL (u : aa) : aa →ₗ[ℝ] ℝ where
  toFun:=ae u
  map_add':=bj u
  map_smul':=fun t v=>am t u v
@[simp] theorem crossL_apply (u v : aa) : crossL u v = ae u v:=rfl
theorem bs {u : aa} (h : ∀ v,ae u v = 0) : u = 0:=by
  have h0 : u 0 = 0:=by
    have:=h (EuclideanSpace.single 1 (1 : ℝ)); simpa [ae] using this
  have h1 : u 1 = 0:=by
    have:=h (EuclideanSpace.single 0 (1 : ℝ))
    simp [ae] at this
    linarith
  ext i; fin_cases i
  · simpa using h0
  · simpa using h1
theorem cI {u : aa} (hu : u ≠ 0) : crossL u ≠ 0:=by
  intro h
  exact hu (bs fun v=>by
    have:=LinearMap.congr_fun h v; simpa using this)
theorem Dissection.leftDir_antiparallel {N : ℕ} (D : Dissection N)
    {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂) {x : aa} {m₁ m₂ : Fin 3}
    (hm₁ : (D.tile i₁).basis.coord m₁ x = 0)
    (ho₁ : ∀ j,j ≠ m₁->0 < (D.tile i₁).basis.coord j x)
    (hm₂ : (D.tile i₂).basis.coord m₂ x = 0)
    (ho₂ : ∀ j,j ≠ m₂->0 < (D.tile i₂).basis.coord j x) :
    ∃ c : ℝ,c < 0 /\ (D.tile i₂).leftDir (m₂ + 1) = c • (D.tile i₁).leftDir (m₁ + 1):=by
  obtain ⟨c,hcneg,hc⟩:=aQ
    (crossL ((D.tile i₁).leftDir (m₁ + 1))) (crossL ((D.tile i₂).leftDir (m₂ + 1)))
    (cI ((D.tile i₁).leftDir_ne_zero _))
    (cI ((D.tile i₂).leftDir_ne_zero _))
    (fun v=>by
      simpa using D.cross_disjoint_of_onEdge hne hm₁ ho₁ hm₂ ho₂ v)
  refine ⟨c,hcneg,?_⟩
  have cu : ∀ v,ae ((D.tile i₂).leftDir (m₂ + 1) - c • (D.tile i₁).leftDir (m₁ + 1)) v = 0:=by
    intro v
    have h1 : ae ((D.tile i₂).leftDir (m₂ + 1)) v = c * ae ((D.tile i₁).leftDir (m₁ + 1)) v:=by
      simpa using hc v
    simp only [ae,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
    simp only [ae] at h1
    linarith [h1]
  exact sub_eq_zero.mp (bs cu)
theorem dM {α : Type*} {s : Fs α} (h : s.card = 2) (a : α) :
    ∃ b ∈ s,b ≠ a:=
  Finset.exists_mem_ne (by omega) a
theorem Dissection.second_tile_at_edge_point {N : ℕ} (D : Dissection N) (hN : 0 < N) {x : aa}
    (hxv : ∀ i k,x ≠ (D.tile i).pts k)
    {R : ℝ} (hR : 0 < R) (hRt : Metric.ball x R ⊆ D.target.carrier)
    {i₀ : Fin N} (hi₀ : gu D x i₀) :
    ∃ i₁,i₁ ≠ i₀ /\ gu D x i₁:=by
  classical
  have ay : i₀ ∈ Finset.univ.filter (fun i=>gu D x i):=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi₀⟩
  have cj:=(D.two_tiles_at_edge_point hN hxv hR hRt ⟨i₀,ay⟩).1
  obtain ⟨i₁,hi₁mem,hne⟩:=dM cj i₀
  exact ⟨i₁,hne,(Finset.mem_filter.mp hi₁mem).2⟩
noncomputable def Dissection.dirSet {N : ℕ} (D : Dissection N) (d : Dir) : Set aa:=
  (⋃ i : Fin N,⋃ k : Fin 3,⋃ (_ : (D.tile i).leftUnit k = d),(D.tile i).edge k)
    ∩ interior D.target.carrier
theorem Dissection.mem_dirSet {N : ℕ} (D : Dissection N) (d : Dir) {x : aa}
    (hx : x ∈ D.dirSet d) :
    ∃ i k,(D.tile i).leftUnit k = d /\ x ∈ (D.tile i).edge k:=by
  obtain ⟨hu,-⟩:=hx
  simp only [Set.mem_iUnion] at hu
  obtain ⟨i,k,hik,ay⟩:=hu
  exact ⟨i,k,hik,ay⟩
theorem Tri.edge_subset_carrier (T : Tri) (k : Fin 3) : T.edge k ⊆ T.carrier:=by
  refine (convex_convexHull ℝ _).segment_subset ?_ ?_ <;>
    exact subset_convexHull ℝ _ ⟨_,rfl⟩
theorem Tri.coord_eq_zero_of_mem_edge (T : Tri) (k : Fin 3) {x : aa} (hx : x ∈ T.edge k) :
    T.basis.coord (k + 2) x = 0:=by
  have ms : (k + 2) ≠ k:=by fin_cases k <;> decide
  have ld : (k + 2) ≠ (k + 1):=by fin_cases k <;> decide
  have qi : Convex ℝ ((T.basis.coord (k + 2)) ⁻¹' {(0 : ℝ)}):=
    (convex_singleton (0 : ℝ)).affine_preimage _
  have hb : ∀ i : Fin 3,T.pts i = (T.basis : Fin 3->aa) i:=fun _=>rfl
  refine qi.segment_subset ?_ ?_ hx
  · simp only [Set.mem_preimage,Set.mem_singleton_iff,hb,AffineBasis.coord_apply]
    simp [ms]
  · simp only [Set.mem_preimage,Set.mem_singleton_iff,hb,AffineBasis.coord_apply]
    simp [ld]
theorem Tri.onEdge_data (T : Tri) {k : Fin 3} {x : aa} (hx : x ∈ T.edge k)
    (hxv : ∀ m,x ≠ T.pts m) :
    T.basis.coord (k + 2) x = 0 /\ ∀ j,j ≠ k + 2->0 < T.basis.coord j x:=by
  refine ⟨T.coord_eq_zero_of_mem_edge k hx,fun j hj=>?_⟩
  have hnn : 0 ≤ T.basis.coord j x:=by
    have:=T.edge_subset_carrier k hx
    rw [T.carrier_eq_nonneg_coord] at this; exact this j
  refine lt_of_le_of_ne hnn (Ne.symm fun cu=>?_)
  obtain ⟨m,hm⟩:=T.eq_vertex_of_two_coords_zero hj cu (T.coord_eq_zero_of_mem_edge k hx)
  exact hxv m hm
theorem Tri.mem_edge_of_coord_zero (T : Tri) {m : Fin 3} {x : aa}
    (hm : T.basis.coord m x = 0) (ho : ∀ j,j ≠ m->0 < T.basis.coord j x) :
    x ∈ T.edge (m + 1):=by
  have hsum:=T.basis.sum_coord_apply_eq_one x
  have da:=T.basis.linear_combination_coord_eq_self x
  have h1 : (m + 1) ≠ m:=by fin_cases m <;> decide
  have h2 : (m + 2) ≠ m:=by fin_cases m <;> decide
  refine ⟨T.basis.coord (m + 1) x,T.basis.coord (m + 1 + 1) x,
    (ho _ h1).le,?_,?_,?_⟩
  · have : (m + 1 + 1) = m + 2:=by fin_cases m <;> rfl
    rw [this]; exact (ho _ h2).le
  · have lI : ∀ c : Fin 3->ℝ,∑ i,c i = c m + c (m + 1) + c (m + 1 + 1):=by
      intro c; fin_cases m <;> simp [Fin.sum_univ_three] <;> ring
    rw [lI] at hsum; rw [hm,zero_add] at hsum; exact hsum
  · have lI : ∀ c : Fin 3->aa,∑ i,c i = c m + c (m + 1) + c (m + 1 + 1):=by
      intro c; fin_cases m <;> simp [Fin.sum_univ_three] <;> abel
    rw [lI] at da
    have hb : ∀ i,T.basis i = T.pts i:=fun _=>rfl
    simpa [hm,zero_smul,hb] using da
theorem gZ {u v : aa} {c : ℝ} (hc : c < 0) (hu : u ≠ 0) (hv : v = c • u) :
    ‖v‖⁻¹ • v = -(‖u‖⁻¹ • u):=by
  have hun : (0 : ℝ) < ‖u‖:=norm_pos_iff.mpr hu
  have nU : c ≠ 0:=ne_of_lt hc
  have pA : ‖u‖ ≠ 0:=ne_of_gt hun
  subst hv
  have hnv : ‖c • u‖ = -c * ‖u‖:=by
    rw [norm_smul,Real.norm_eq_abs,abs_of_neg hc]
  rw [hnv,smul_smul,← neg_smul]
  congr 1
  field_simp
theorem Dissection.leftUnit_neg {N : ℕ} (D : Dissection N)
    {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂) {x : aa} {m₁ m₂ : Fin 3}
    (hm₁ : (D.tile i₁).basis.coord m₁ x = 0)
    (ho₁ : ∀ j,j ≠ m₁->0 < (D.tile i₁).basis.coord j x)
    (hm₂ : (D.tile i₂).basis.coord m₂ x = 0)
    (ho₂ : ∀ j,j ≠ m₂->0 < (D.tile i₂).basis.coord j x) :
    (D.tile i₂).leftUnit (m₂ + 1) = Dir.neg ((D.tile i₁).leftUnit (m₁ + 1)):=by
  obtain ⟨c,hcneg,hc⟩:=D.leftDir_antiparallel hne hm₁ ho₁ hm₂ ho₂
  apply Subtype.ext
  simpa [Tri.leftUnit,Dir.neg] using
    gZ hcneg ((D.tile i₁).leftDir_ne_zero (m₁ + 1)) hc
def Dissection.vertexSet {N : ℕ} (D : Dissection N) : Set aa:=
  ⋃ i : Fin N,⋃ k : Fin 3,{(D.tile i).pts k}
theorem Dissection.vertexSet_finite {N : ℕ} (D : Dissection N) : D.vertexSet.Finite:=
  Set.finite_iUnion fun _=>Set.finite_iUnion fun _=>Set.finite_singleton _
theorem Dissection.notMem_vertexSet {N : ℕ} (D : Dissection N) {x : aa}
    (hx : x ∉ D.vertexSet) : ∀ i k,x ≠ (D.tile i).pts k:=by
  intro i k h
  exact hx (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨k,by simp [h]⟩⟩)
theorem Dissection.dirSet_sub {N : ℕ} (D : Dissection N) (hN : 0 < N) (d : Dir) :
    D.dirSet d \ D.vertexSet ⊆ D.dirSet (Dir.neg d) \ D.vertexSet:=by
  rintro x ⟨hxd,hxv⟩
  refine ⟨?_,hxv⟩
  have kW : x ∈ interior D.target.carrier:=hxd.2
  obtain ⟨i₀,k₀,hk₀,ay⟩:=D.mem_dirSet d hxd
  have hnv:=D.notMem_vertexSet hxv
  obtain ⟨hz₀,hp₀⟩:=(D.tile i₀).onEdge_data ay (hnv i₀)
  obtain ⟨R,hR,hRt⟩:=Metric.isOpen_iff.mp isOpen_interior x kW
  have hRt' : Metric.ball x R ⊆ D.target.carrier:=hRt.trans interior_subset
  obtain ⟨i₁,hne,hi₁⟩:=D.second_tile_at_edge_point hN hnv hR hRt' ⟨k₀ + 2,hz₀,hp₀⟩
  obtain ⟨m₁,hz₁,hp₁⟩:=hi₁
  have eR:=D.leftUnit_neg (Ne.symm hne) hz₀ hp₀ hz₁ hp₁
  have cD : (k₀ + 2 + 1 : Fin 3) = k₀:=by fin_cases k₀ <;> rfl
  rw [cD,hk₀] at eR
  refine ⟨?_,kW⟩
  exact Set.mem_iUnion.mpr ⟨i₁,Set.mem_iUnion.mpr ⟨m₁ + 1,Set.mem_iUnion.mpr
    ⟨eR,(D.tile i₁).mem_edge_of_coord_zero hz₁ hp₁⟩⟩⟩
end Erdos634.Geometry
end
section
namespace Erdos634.Geometry
def Tri.Congruent (T U : Tri) : Prop:=
  ∃ (f : aa ≃ᵢ aa) (σ : Equiv.Perm (Fin 3)),∀ k,f (T.pts k) = U.pts (σ k)
theorem Tri.Congruent.dist_eq {T U : Tri} (h : T.Congruent U) :
    ∃ σ : Equiv.Perm (Fin 3),∀ i j,dist (T.pts i) (T.pts j) = dist (U.pts (σ i)) (U.pts (σ j)):=by
  obtain ⟨f,σ,hf⟩:=h
  exact ⟨σ,fun i j=>by rw [← hf i,← hf j,f.dist_eq]⟩
theorem Tri.det_pos_or_neg (T : Tri) : 0 < T.det \/ T.det < 0:=
  (lt_or_gt_of_ne T.det_ne_zero).symm
structure CongruentDissection (N : ℕ) extends Dissection N where
  model : Tri
  tiles_congruent : ∀ i,(tile i).Congruent model
namespace CongruentDissection
end CongruentDissection
end Erdos634.Geometry
end
section
namespace Erdos634.CongruentArea
open Erdos634.Geometry MeasureTheory
open scoped ENNReal
end Erdos634.CongruentArea
end
section
namespace Erdos634.AreaDet
open Erdos634.Geometry MeasureTheory
noncomputable def pb : Module.Basis (Fin 2) ℝ aa:=(EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
noncomputable def edgeMap (T : Tri) : aa →ₗ[ℝ] aa:=
  pb.constr ℝ (fun i : Fin 2=>T.pts i.succ - T.pts 0)
noncomputable def detTri (T : Tri) : ℝ:=LinearMap.det (edgeMap T)
noncomputable def stdCarrier : Set aa:=
  convexHull ℝ (Set.range ![(0 : aa),pb 0,pb 1])
noncomputable def placeMap (T : Tri) : aa →ᵃ[ℝ] aa:=
  (AffineEquiv.constVAdd ℝ aa (T.pts 0)).toAffineMap.comp (edgeMap T).toAffineMap
theorem cB (T : Tri) (x : aa) : placeMap T x = T.pts 0 + edgeMap T x:=by
  rfl
theorem ee (T : Tri) (i : Fin 2) : edgeMap T (pb i) = T.pts i.succ - T.pts 0:=by
  simp [edgeMap,Module.Basis.constr_basis]
theorem ju (T : Tri) :
    (placeMap T) '' (Set.range ![(0 : aa),pb 0,pb 1]) = Set.range T.pts:=by
  have mo : ∀ y : Fin 3,y = 0 \/ y = 1 \/ y = 2:=by decide
  have hv : ∀ i : Fin 3,placeMap T (![(0 : aa),pb 0,pb 1] i) = T.pts i:=by
    intro i
    rcases mo i with rfl | rfl | rfl
    · show placeMap T 0 = T.pts 0
      simp [cB]
    · show placeMap T (pb 0) = T.pts 1
      rw [cB,ee]
      show T.pts 0 + (T.pts 1 - T.pts 0) = T.pts 1
      abel
    · show placeMap T (pb 1) = T.pts 2
      rw [cB,ee]
      show T.pts 0 + (T.pts 2 - T.pts 0) = T.pts 2
      abel
  rw [← Set.range_comp]
  exact congrArg Set.range (funext hv)
theorem fU (T : Tri) : (placeMap T) '' stdCarrier = T.carrier:=by
  rw [stdCarrier,AffineMap.image_convexHull,ju,Erdos634.Geometry.Tri.carrier]
theorem volume_eq_det_mul (T : Tri) :
    volume T.carrier = ENNReal.ofReal |detTri T| * volume stdCarrier:=by
  rw [← fU T]
  have lk : (placeMap T) '' stdCarrier
      = (fun h=>T.pts 0 + h) '' (edgeMap T '' stdCarrier):=by
    rw [← Set.image_comp]
    exact congrArg (· '' stdCarrier) (funext fun x=>cB T x)
  have fw : (fun h : aa=>T.pts 0 + h) '' (edgeMap T '' stdCarrier)
      = (fun h : aa=>(-T.pts 0) + h) ⁻¹' (edgeMap T '' stdCarrier):=by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩; simpa using hx
    · intro hy; exact ⟨(-T.pts 0) + y,hy,by abel⟩
  rw [lk,fw,measure_preimage_add,Measure.addHaar_image_linearMap]
  rfl
theorem nJ (v : aa) (i : Fin 2) : pb.repr v i = v i:=by
  simp [pb]
theorem detTri_eq (T : Tri) :
    detTri T = (T.pts 1 - T.pts 0) 0 * (T.pts 2 - T.pts 0) 1
             - (T.pts 2 - T.pts 0) 0 * (T.pts 1 - T.pts 0) 1:=by
  rw [detTri,← LinearMap.det_toMatrix pb,Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,ee,nJ]
end Erdos634.AreaDet
end
section
namespace Erdos634.Geometry
open MeasureTheory Set
theorem dk (u a b : aa) : ae u (a - b) = ae u a - ae u b:=by
  simp only [ae,PiLp.sub_apply]; ring
theorem dr {n u v : aa} (hn : n ≠ 0)
    (hu : ae n u = 0) (hv : ae n v = 0) : ae u v = 0:=by
  have lk : n 0 ≠ 0 \/ n 1 ≠ 0:=by
    by_contra hc
    push_neg at hc
    exact hn (by ext i; fin_cases i <;> simp [hc.1,hc.2])
  simp only [ae] at hu hv ⊢
  rcases lk with h | h
  · have key : n 0 * (u 0 * v 1 - u 1 * v 0) = 0:=by
      linear_combination u 0 * hv - v 0 * hu
    rcases mul_eq_zero.mp key with h' | h'
    · exact absurd h' h
    · exact h'
  · have key : n 1 * (u 0 * v 1 - u 1 * v 0) = 0:=by
      linear_combination u 1 * hv - v 1 * hu
    rcases mul_eq_zero.mp key with h' | h'
    · exact absurd h' h
    · exact h'
theorem ku (y : aa) :
    y = EuclideanSpace.single (0 : Fin 2) (y 0) + EuclideanSpace.single (1 : Fin 2) (y 1):=by
  ext i
  fin_cases i <;> simp
theorem ff (i : Fin 2) (a : ℝ) :
    EuclideanSpace.single i a = a • EuclideanSpace.single i (1 : ℝ):=by
  ext j
  by_cases h : j = i <;> simp [h]
noncomputable def rotVec (f : aa →ₗ[ℝ] ℝ) : aa:=
  EuclideanSpace.single (0 : Fin 2) (f (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
    + EuclideanSpace.single (1 : Fin 2) (-(f (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))))
theorem fi (f : aa →ₗ[ℝ] ℝ) (y : aa) : f y = ae (rotVec f) y:=by
  have h0 : EuclideanSpace.single (0 : Fin 2) (y 0)
      = y 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ):=ff 0 (y 0)
  have h1 : EuclideanSpace.single (1 : Fin 2) (y 1)
      = y 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ):=ff 1 (y 1)
  have hf : f y = y 0 * f (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      + y 1 * f (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)):=by
    conv_lhs=>rw [ku y,h0,h1]
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  have lO : ae (rotVec f) y
      = f (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) * y 1
        + f (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) * y 0:=by
    simp only [ae,rotVec,PiLp.add_apply]
    simp
  rw [hf,lO]; ring
theorem jr {f : aa →ₗ[ℝ] ℝ} (hf : f ≠ 0) : rotVec f ≠ 0:=by
  intro h
  apply hf
  apply LinearMap.ext
  intro y
  rw [fi f y,h]
  simp [ae]
theorem dq {x v : aa} (hv : v ≠ 0) {r : ℝ} (hr : 0 < r) :
    x + (r / (2 * ‖v‖)) • v ∈ Metric.ball x r /\ 0 < r / (2 * ‖v‖):=by
  have kX : 0 < ‖v‖:=norm_pos_iff.mpr hv
  have dm : 0 < r / (2 * ‖v‖):=by positivity
  refine ⟨?_,dm⟩
  rw [Metric.mem_ball,dist_eq_norm]
  have hxy : x + (r / (2 * ‖v‖)) • v - x = (r / (2 * ‖v‖)) • v:=by abel
  rw [hxy,norm_smul,Real.norm_eq_abs,abs_of_pos dm]
  have mU : r / (2 * ‖v‖) * ‖v‖ = r / 2:=by field_simp
  rw [mU]; linarith
theorem Tri.interior_coord_pos (T : Tri) {y : aa} (hy : y ∈ interior T.carrier) :
    ∀ j,0 < T.basis.coord j y:=by
  intro j
  have hnn : 0 ≤ T.basis.coord j y:=by
    have ay:=interior_subset hy
    rw [T.carrier_eq_nonneg_coord] at ay
    exact ay j
  rcases hnn.lt_or_eq with h | h
  · exact h
  · exfalso
    obtain ⟨r,hr,hball⟩:=Metric.isOpen_iff.mp isOpen_interior y hy
    obtain ⟨w,hw⟩ : ∃ w,(T.basis.coord j).linear w ≠ 0:=by
      by_contra hc
      push_neg at hc
      exact T.coord_linear_ne_zero j (LinearMap.ext fun w=>by simpa using hc w)
    obtain ⟨v,hv⟩ : ∃ v,(T.basis.coord j).linear v < 0:=by
      rcases lt_or_gt_of_ne hw with h' | h'
      · exact ⟨w,h'⟩
      · exact ⟨-w,by rw [map_neg]; linarith⟩
    have jU : v ≠ 0:=by
      rintro rfl
      rw [map_zero] at hv
      exact absurd hv (lt_irrefl 0)
    obtain ⟨ay,dm⟩:=dq (x:=y) jU hr
    have hin : y + (r / (2 * ‖v‖)) • v ∈ T.carrier:=interior_subset (hball ay)
    rw [T.carrier_eq_nonneg_coord] at hin
    have ic : T.basis.coord j (y + (r / (2 * ‖v‖)) • v)
        = (T.basis.coord j).linear ((r / (2 * ‖v‖)) • v) + T.basis.coord j y:=by
      have h1:=(T.basis.coord j).map_vadd y ((r / (2 * ‖v‖)) • v)
      simp only [vadd_eq_add] at h1
      rw [add_comm ((r / (2 * ‖v‖)) • v) y] at h1
      exact h1
    have bf : T.basis.coord j (y + (r / (2 * ‖v‖)) • v) < 0:=by
      rw [ic,map_smul,smul_eq_mul,h.symm,add_zero]
      exact mul_neg_of_pos_of_neg dm hv
    exact absurd (hin j) (not_le.mpr bf)
theorem Tri.interior_lt_of_le (T : Tri) (f : aa →ₗ[ℝ] ℝ) (c : ℝ) (hf : f ≠ 0)
    (hle : ∀ y ∈ T.carrier,f y ≤ c) {y : aa} (hy : y ∈ interior T.carrier) : f y < c:=by
  rcases (hle y (interior_subset hy)).lt_or_eq with h | h
  · exact h
  · exfalso
    obtain ⟨r,hr,hball⟩:=Metric.isOpen_iff.mp isOpen_interior y hy
    obtain ⟨w,hw⟩ : ∃ w,f w ≠ 0:=by
      by_contra hc
      push_neg at hc
      exact hf (LinearMap.ext fun z=>by simpa using hc z)
    obtain ⟨v,hv⟩ : ∃ v,0 < f v:=by
      rcases lt_or_gt_of_ne hw with h' | h'
      · exact ⟨-w,by rw [map_neg]; linarith⟩
      · exact ⟨w,h'⟩
    have jU : v ≠ 0:=by
      rintro rfl
      rw [map_zero] at hv
      exact absurd hv (lt_irrefl 0)
    obtain ⟨ay,dm⟩:=dq (x:=y) jU hr
    have hin : f (y + (r / (2 * ‖v‖)) • v) ≤ c:=hle _ (interior_subset (hball ay))
    rw [map_add,map_smul,smul_eq_mul,h] at hin
    nlinarith [mul_pos dm hv]
theorem Tri.onEdge_param (T : Tri) {k : Fin 3} {x : aa} (hx : x ∈ T.edge k)
    (h1 : x ≠ T.pts k) (h2 : x ≠ T.pts (k + 1)) :
    T.basis.coord (k + 2) x = 0 /\ ∀ j,j ≠ k + 2->0 < T.basis.coord j x:=by
  have hz:=T.coord_eq_zero_of_mem_edge k hx
  rw [Tri.edge] at hx
  obtain ⟨a,b,ha,hb,hab,da⟩:=hx
  have hca : T.basis.coord k x = a:=by
    rw [← da,Convex.combo_affine_apply hab,smul_eq_mul,smul_eq_mul]
    have e1 : T.basis.coord k (T.pts k) = 1:=T.basis.coord_apply_eq k
    have e2 : T.basis.coord k (T.pts (k + 1)) = 0:=
      T.basis.coord_apply_ne (by fin_cases k <;> decide)
    rw [e1,e2]; ring
  have hcb : T.basis.coord (k + 1) x = b:=by
    rw [← da,Convex.combo_affine_apply hab,smul_eq_mul,smul_eq_mul]
    have e1 : T.basis.coord (k + 1) (T.pts k) = 0:=
      T.basis.coord_apply_ne (by fin_cases k <;> decide)
    have e2 : T.basis.coord (k + 1) (T.pts (k + 1)) = 1:=T.basis.coord_apply_eq (k + 1)
    rw [e1,e2]; ring
  have nw : 0 < a:=by
    rcases ha.lt_or_eq with h | h
    · exact h
    · exfalso
      apply h2
      have hb1 : b = 1:=by linarith
      rw [← da,← h,hb1]
      simp
  have nu : 0 < b:=by
    rcases hb.lt_or_eq with h | h
    · exact h
    · exfalso
      apply h1
      have ha1 : a = 1:=by linarith
      rw [← da,← h,ha1]
      simp
  refine ⟨hz,fun j hj=>?_⟩
  have pa : j = k \/ j = k + 1:=by
    have aW : ∀ j k : Fin 3,j ≠ k + 2->j = k \/ j = k + 1:=by decide
    exact aW j k hj
  rcases pa with rfl | rfl
  · rw [hca]; exact nw
  · rw [hcb]; exact nu
theorem au {A B p q : aa} (hpq : p ≠ q)
    (hp : p ∈ segment ℝ A B) (hq : q ∈ segment ℝ A B) :
    ((1:ℝ)/2) • p + ((1:ℝ)/2) • q ∈ segment ℝ A B
      /\ ((1:ℝ)/2) • p + ((1:ℝ)/2) • q ≠ A /\ ((1:ℝ)/2) • p + ((1:ℝ)/2) • q ≠ B:=by
  have ay : ((1:ℝ)/2) • p + ((1:ℝ)/2) • q ∈ segment ℝ A B:=
    (convex_segment A B) hp hq (by norm_num) (by norm_num) (by norm_num)
  have hAB : A ≠ B:=by
    rintro rfl
    rw [segment_same] at hp hq
    rw [Set.mem_singleton_iff] at hp hq
    exact hpq (hp.trans hq.symm)
  rw [segment_eq_image' ℝ A B] at hp hq
  obtain ⟨s,hs,rfl⟩:=hp
  obtain ⟨t,ht,rfl⟩:=hq
  have pU : ((1:ℝ)/2) • (A + s • (B - A)) + ((1:ℝ)/2) • (A + t • (B - A))
      = A + ((s + t)/2) • (B - A):=by module
  refine ⟨ay,?_,?_⟩
  · intro hcon
    rw [pU] at hcon
    have eR : ((s + t)/2) • (B - A) = 0:=by
      have h1:=congrArg (fun y=>y - A) hcon
      simpa using h1
    rcases smul_eq_zero.mp eR with h | h
    · have hs0 : s = 0:=by
        have:=hs.1; have:=ht.1
        have h2 : s + t = 0:=by linarith
        linarith
      have ht0 : t = 0:=by
        have:=hs.1
        have h2 : s + t = 0:=by linarith
        linarith
      exact hpq (by rw [hs0,ht0])
    · exact hAB (sub_eq_zero.mp h).symm
  · intro hcon
    rw [pU] at hcon
    have hB : A + (1:ℝ) • (B - A) = B:=by module
    rw [← hB] at hcon
    have h2 : ((s + t)/2) • (B - A) = (1:ℝ) • (B - A):=by
      have h1:=congrArg (fun y=>y - A) hcon
      simpa using h1
    have h3 : ((s + t)/2 - 1) • (B - A) = 0:=by
      rw [sub_smul,h2,sub_self]
    rcases smul_eq_zero.mp h3 with h | h
    · have hs1 : s = 1:=by
        have:=hs.2; have:=ht.2
        have h4 : s + t = 2:=by linarith
        linarith
      have ht1 : t = 1:=by
        have:=hs.2
        have h4 : s + t = 2:=by linarith
        linarith
      exact hpq (by rw [hs1,ht1])
    · exact hAB (sub_eq_zero.mp h).symm
theorem Tri.edge_endpoints_on_line (T : Tri) (f : aa →ₗ[ℝ] ℝ) (c : ℝ)
    {x : aa} {m : Fin 3}
    (hm : T.basis.coord m x = 0) (ho : ∀ j,j ≠ m->0 < T.basis.coord j x)
    (hfx : f x = c) (lg : f (T.pts (m + 1)) ≤ c) (lf : f (T.pts (m + 2)) ≤ c) :
    f (T.pts (m + 1)) = c /\ f (T.pts (m + 2)) = c:=by
  have hxe:=T.mem_edge_of_coord_zero hm ho
  have aF : (m + 1) + 1 = m + 2:=by fin_cases m <;> rfl
  rw [Tri.edge,aF] at hxe
  obtain ⟨a,b,ha,hb,hab,da⟩:=hxe
  have hfxc : a * f (T.pts (m + 1)) + b * f (T.pts (m + 2)) = c:=by
    rw [← hfx,← da,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  have hca : T.basis.coord (m + 1) x = a:=by
    rw [← da,Convex.combo_affine_apply hab,smul_eq_mul,smul_eq_mul]
    have e1 : T.basis.coord (m + 1) (T.pts (m + 1)) = 1:=T.basis.coord_apply_eq (m + 1)
    have e2 : T.basis.coord (m + 1) (T.pts (m + 2)) = 0:=
      T.basis.coord_apply_ne (by fin_cases m <;> decide)
    rw [e1,e2]; ring
  have hcb : T.basis.coord (m + 2) x = b:=by
    rw [← da,Convex.combo_affine_apply hab,smul_eq_mul,smul_eq_mul]
    have e1 : T.basis.coord (m + 2) (T.pts (m + 1)) = 0:=
      T.basis.coord_apply_ne (by fin_cases m <;> decide)
    have e2 : T.basis.coord (m + 2) (T.pts (m + 2)) = 1:=T.basis.coord_apply_eq (m + 2)
    rw [e1,e2]; ring
  have nw : 0 < a:=by
    rw [← hca]; exact ho _ (by fin_cases m <;> decide)
  have nu : 0 < b:=by
    rw [← hcb]; exact ho _ (by fin_cases m <;> decide)
  have habc : a * c + b * c = c:=by rw [← add_mul,hab,one_mul]
  constructor
  · by_contra hne
    have hlt : f (T.pts (m + 1)) < c:=lt_of_le_of_ne lg hne
    have h1 : a * f (T.pts (m + 1)) < a * c:=mul_lt_mul_of_pos_left hlt nw
    have h2 : b * f (T.pts (m + 2)) ≤ b * c:=mul_le_mul_of_nonneg_left lf hb
    linarith
  · by_contra hne
    have hlt : f (T.pts (m + 2)) < c:=lt_of_le_of_ne lf hne
    have h1 : a * f (T.pts (m + 1)) ≤ a * c:=mul_le_mul_of_nonneg_left lg ha
    have h2 : b * f (T.pts (m + 2)) < b * c:=mul_lt_mul_of_pos_left hlt nu
    linarith
theorem Tri.edge_inward (T : Tri) (f : aa →ₗ[ℝ] ℝ) (c : ℝ) (hf : f ≠ 0)
    (hle : ∀ y ∈ T.carrier,f y ≤ c) {x : aa} {m : Fin 3}
    (hm : T.basis.coord m x = 0) (ho : ∀ j,j ≠ m->0 < T.basis.coord j x)
    (hfx : f x = c) {v : aa} (hv : f v < 0) :
    0 < ae (T.leftDir (m + 1)) v:=by
  have ay : ∀ i,T.pts i ∈ T.carrier:=fun i=>subset_convexHull ℝ _ ⟨i,rfl⟩
  obtain ⟨hP,hQ⟩:=T.edge_endpoints_on_line f c hm ho hfx
    (hle _ (ay _)) (hle _ (ay _))
  have aF : (m + 1) + 1 = m + 2:=by fin_cases m <;> rfl
  have qb : f (T.leftDir (m + 1)) = 0:=by
    rcases T.leftDir_eq_or (m + 1) with h | h
    · rw [h,aF,map_sub,hP,hQ,sub_self]
    · rw [h,aF,map_neg,map_sub,hP,hQ,sub_self,neg_zero]
  have dg : ∀ w,f w = 0->crossL (T.leftDir (m + 1)) w = 0:=by
    intro w hw
    have hn:=jr hf
    have h1 : ae (rotVec f) (T.leftDir (m + 1)) = 0:=by
      rw [← fi]; exact qb
    have h2 : ae (rotVec f) w = 0:=by rw [← fi]; exact hw
    rw [crossL_apply]
    exact dr hn h1 h2
  obtain ⟨c₀,hc₀⟩:=cz f (crossL (T.leftDir (m + 1))) hf dg
  obtain ⟨y₀,hy₀⟩:=T.interior_nonempty
  have hy₀pos:=T.interior_coord_pos hy₀
  have nt : 0 < ae (T.leftDir (m + 1)) (y₀ - T.pts (m + 1)):=
    T.interior_left_of_leftDir (m + 1) hy₀pos
  have hylt : f y₀ < c:=T.interior_lt_of_le f c hf hle hy₀
  have mU : ae (T.leftDir (m + 1)) (y₀ - T.pts (m + 1)) = c₀ * (f y₀ - c):=by
    have h1:=hc₀ (y₀ - T.pts (m + 1))
    rw [crossL_apply] at h1
    rw [h1,map_sub,hP]
  have hc₀neg : c₀ < 0:=by
    by_contra hcon
    push_neg at hcon
    have h1 : 0 < c₀ * (f y₀ - c):=mU ▸ nt
    nlinarith
  have h2:=hc₀ v
  rw [crossL_apply] at h2
  rw [h2]
  exact mul_pos_of_neg_of_neg hc₀neg hv
theorem Dissection.no_second_tile_same_side {N : ℕ} (D : Dissection N)
    {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂) (f : aa →ₗ[ℝ] ℝ) (c : ℝ) (hf : f ≠ 0)
    (hle₁ : ∀ y ∈ (D.tile i₁).carrier,f y ≤ c) (hle₂ : ∀ y ∈ (D.tile i₂).carrier,f y ≤ c)
    {x : aa} (hfx : f x = c) {m₁ m₂ : Fin 3}
    (hm₁ : (D.tile i₁).basis.coord m₁ x = 0)
    (ho₁ : ∀ j,j ≠ m₁->0 < (D.tile i₁).basis.coord j x)
    (hm₂ : (D.tile i₂).basis.coord m₂ x = 0)
    (ho₂ : ∀ j,j ≠ m₂->0 < (D.tile i₂).basis.coord j x) : False:=by
  obtain ⟨w,hw⟩ : ∃ w,f w ≠ 0:=by
    by_contra hc
    push_neg at hc
    exact hf (LinearMap.ext fun z=>by simpa using hc z)
  obtain ⟨v,hv⟩ : ∃ v,f v < 0:=by
    rcases lt_or_gt_of_ne hw with h' | h'
    · exact ⟨w,h'⟩
    · exact ⟨-w,by rw [map_neg]; linarith⟩
  exact D.cross_disjoint_of_onEdge hne hm₁ ho₁ hm₂ ho₂ v
    ⟨(D.tile i₁).edge_inward f c hf hle₁ hm₁ ho₁ hfx hv,
     (D.tile i₂).edge_inward f c hf hle₂ hm₂ ho₂ hfx hv⟩
theorem Dissection.two_edge_data_clash {N : ℕ} (D : Dissection N)
    (f : aa →ₗ[ℝ] ℝ) (c : ℝ) (hf : f ≠ 0) {j₁ j₂ : Fin N} {k₁ k₂ : Fin 3}
    (hne : (j₁,k₁) ≠ (j₂,k₂))
    (hle₁ : ∀ y ∈ (D.tile j₁).carrier,f y ≤ c) (hle₂ : ∀ y ∈ (D.tile j₂).carrier,f y ≤ c)
    {x : aa} (hfx : f x = c)
    (hz₁ : (D.tile j₁).basis.coord (k₁ + 2) x = 0)
    (hp₁ : ∀ j,j ≠ k₁ + 2->0 < (D.tile j₁).basis.coord j x)
    (hz₂ : (D.tile j₂).basis.coord (k₂ + 2) x = 0)
    (hp₂ : ∀ j,j ≠ k₂ + 2->0 < (D.tile j₂).basis.coord j x) : False:=by
  by_cases hsame : j₁ = j₂
  · subst hsame
    have hk : k₁ ≠ k₂:=fun h=>hne (by rw [h])
    have hk2 : k₁ + 2 ≠ k₂ + 2:=fun h=>hk (add_right_cancel h)
    exact absurd hz₁ (ne_of_gt (hp₂ _ hk2))
  · exact D.no_second_tile_same_side hsame f c hf hle₁ hle₂ hfx hz₁ hp₁ hz₂ hp₂
theorem Dissection.sameside_edges_subsingleton {N : ℕ} (D : Dissection N)
    (f : aa →ₗ[ℝ] ℝ) (c : ℝ) (hf : f ≠ 0)
    {e₁ e₂ : Fin N × Fin 3} (hne : e₁ ≠ e₂)
    (hle₁ : ∀ y ∈ (D.tile e₁.1).carrier,f y ≤ c)
    (hle₂ : ∀ y ∈ (D.tile e₂.1).carrier,f y ≤ c)
    (hE₁ : ∀ y ∈ (D.tile e₁.1).edge e₁.2,f y = c)
    (hE₂ : ∀ y ∈ (D.tile e₂.1).edge e₂.2,f y = c) :
    ((D.tile e₁.1).edge e₁.2 ∩ (D.tile e₂.1).edge e₂.2).Subsingleton:=by
  intro p hp q hq
  by_contra hpq
  obtain ⟨hm1,hn1A,hn1B⟩:=au hpq hp.1 hq.1
  obtain ⟨hm2,hn2A,hn2B⟩:=au hpq hp.2 hq.2
  obtain ⟨hz₁,hp₁⟩:=(D.tile e₁.1).onEdge_param hm1 hn1A hn1B
  obtain ⟨hz₂,hp₂⟩:=(D.tile e₂.1).onEdge_param hm2 hn2A hn2B
  have hne' : (e₁.1,e₁.2) ≠ (e₂.1,e₂.2):=by simpa using hne
  exact D.two_edge_data_clash f c hf hne' hle₁ hle₂ (hE₁ _ hm1) hz₁ hp₁ hz₂ hp₂
theorem bQ {ι : Type*} (part : Fs ι)
    (E : ι->Set aa) (S : Set aa) (F : Set aa) (hF : F.Finite)
    (nm : ∀ e ∈ part,MeasurableSet (E e))
    (cQ : ∀ e₁ ∈ part,∀ e₂ ∈ part,e₁ ≠ e₂->(E e₁ ∩ E e₂).Subsingleton)
    (aE : ∀ e ∈ part,E e ⊆ S)
    (gm : S \ F ⊆ ⋃ e ∈ part,E e) :
    ∑ e ∈ part,(MeasureTheory.Measure.hausdorffMeasure 1 : Measure aa) (E e)
      = (MeasureTheory.Measure.hausdorffMeasure 1 : Measure aa) S:=by
  classical
  haveI : MeasureTheory.NullSingletonClass
      (MeasureTheory.Measure.hausdorffMeasure 1 : Measure aa):=
    MeasureTheory.Measure.nullSingletonClass_hausdorff aa (by norm_num)
  set μ:=(MeasureTheory.Measure.hausdorffMeasure 1 : Measure aa) with hμ
  have ry:=MeasureTheory.measure_biUnion_finset₀ (μ:=μ) (s:=part) (f:=E)
    (fun e₁ h₁ e₂ h₂ hne=>((cQ e₁ h₁ e₂ h₂ hne).finite.measure_zero μ))
    (fun e he=>(nm e he).nullMeasurableSet)
  have lg : μ (⋃ e ∈ part,E e) ≤ μ S:=measure_mono (Set.iUnion₂_subset aE)
  have pj : μ F = 0:=hF.measure_zero μ
  have lf : μ S ≤ μ (⋃ e ∈ part,E e):=by
    calc μ S ≤ μ ((⋃ e ∈ part,E e) ∪ F):=by
          refine measure_mono fun x hx=>?_
          by_cases hxF : x ∈ F
          · exact Or.inr hxF
          · exact Or.inl (gm ⟨hx,hxF⟩)
      _ ≤ μ (⋃ e ∈ part,E e) + μ F:=measure_union_le _ _
      _ = μ (⋃ e ∈ part,E e):=by rw [pj,add_zero]
  rw [← ry]
  exact le_antisymm lg lf
end Erdos634.Geometry
end
section
namespace Erdos634.Geometry
open EuclideanGeometry
theorem kM {p q r p' q' r' : aa}
    (hpq : dist p q = dist p' q') (hqr : dist q r = dist q' r') (hpr : dist p r = dist p' r')
    (hp : p ≠ q) (hr : r ≠ q) :
    EuclideanGeometry.angle (V:=aa) p q r = EuclideanGeometry.angle (V:=aa) p' q' r':=by
  have hd1 : (0:ℝ) < dist p q:=dist_pos.mpr hp
  have hd2 : (0:ℝ) < dist r q:=dist_pos.mpr hr
  have qI:=EuclideanGeometry.law_cos (V:=aa) p q r
  have pr:=EuclideanGeometry.law_cos (V:=aa) p' q' r'
  have hqr'' : dist r q = dist r' q':=by rw [dist_comm r q,dist_comm r' q']; exact hqr
  have lP : Real.cos (EuclideanGeometry.angle (V:=aa) p q r)
      = Real.cos (EuclideanGeometry.angle (V:=aa) p' q' r'):=by
    rw [← hpq,← hqr'',← hpr] at pr
    have h2d : (0:ℝ) < 2 * dist p q * dist r q:=by positivity
    have nQ : 2 * dist p q * dist r q * Real.cos (EuclideanGeometry.angle (V:=aa) p q r)
        = 2 * dist p q * dist r q * Real.cos (EuclideanGeometry.angle (V:=aa) p' q' r'):=by
      nlinarith [qI,pr]
    exact mul_left_cancel₀ (ne_of_gt h2d) nQ
  have om : EuclideanGeometry.angle (V:=aa) p q r ∈ Set.Icc 0 Real.pi:=
    ⟨EuclideanGeometry.angle_nonneg _ _ _,EuclideanGeometry.angle_le_pi _ _ _⟩
  have ol : EuclideanGeometry.angle (V:=aa) p' q' r' ∈ Set.Icc 0 Real.pi:=
    ⟨EuclideanGeometry.angle_nonneg _ _ _,EuclideanGeometry.angle_le_pi _ _ _⟩
  exact Real.injOn_cos om ol lP
theorem go (a k : Fin 3) (h : a ≠ k) : a = k + 1 \/ a = k + 2:=by
  fin_cases a <;> fin_cases k <;> simp_all <;> decide
end Erdos634.Geometry
end
section
namespace Erdos634.BaseSelection
open Erdos634.Geometry
end Erdos634.BaseSelection
end
section
open scoped Classical
namespace Erdos634.Geometry
open MeasureTheory Set
variable {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
noncomputable def Tri.flux (T : Tri) (f : Dir->E) : E:=
  ∑ k : Fin 3,dist (T.pts k) (T.pts (k + 1)) • f (T.leftUnit k)
theorem Dir.neg_ne_self (d : Dir) : Dir.neg d ≠ d:=by
  intro h
  have h1 : -d.1 = d.1:=congrArg Subtype.val h
  have h2 : (2:ℝ) • d.1 = 0:=by
    rw [two_smul]
    nth_rewrite 1 [← h1]
    exact neg_add_cancel _
  have h3 : d.1 = 0:=by
    rcases smul_eq_zero.mp h2 with h | h
    · norm_num at h
    · exact h
  have h4:=d.2
  rw [h3,norm_zero] at h4
  norm_num at h4
namespace Dissection
noncomputable def eLen (D : Dissection N) (e : Fin N × Fin 3) : ℝ:=
  dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1))
noncomputable def eDir (D : Dissection N) (e : Fin N × Fin 3) : Dir:=(D.tile e.1).leftUnit e.2
def eSet (D : Dissection N) (e : Fin N × Fin 3) : Set aa:=(D.tile e.1).edge e.2
noncomputable def sideEdges (D : Dissection N) (j : Fin 3) : Fs (Fin N × Fin 3):=
  Finset.univ.filter fun e=>D.eSet e ⊆ D.target.edge j
noncomputable def intEdges (D : Dissection N) : Fs (Fin N × Fin 3):=
  Finset.univ.filter fun e=>∀ j,¬ D.eSet e ⊆ D.target.edge j
theorem flux_sum_eq (D : Dissection N) (f : Dir->E) :
    ∑ i,(D.tile i).flux f = ∑ e : Fin N × Fin 3,D.eLen e • f (D.eDir e):=by
  rw [Fintype.sum_prod_type]
  rfl
end Dissection
theorem Tri.notMem_interior_of_mem_edge (T : Tri) {j : Fin 3} {x : aa}
    (hx : x ∈ T.edge j) : x ∉ interior T.carrier:=by
  intro cT
  have h0:=T.coord_eq_zero_of_mem_edge j hx
  have ag:=T.interior_coord_pos cT (j + 2)
  rw [h0] at ag
  exact lt_irrefl _ ag
theorem Tri.coord_zero_mem_segment' (T : Tri) (k : Fin 3) (x : aa)
    (h0 : T.basis.coord k x = 0) (hnn : ∀ j,0 ≤ T.basis.coord j x) :
    x ∈ segment ℝ (T.pts (k+1)) (T.pts (k+2)):=by
  have hx : x = (T.basis.coord 0 x) • T.pts 0 + (T.basis.coord 1 x) • T.pts 1
        + (T.basis.coord 2 x) • T.pts 2:=by
    have h:=T.basis.affineCombination_coord_eq_self (k:=ℝ) x
    rw [Finset.affineCombination_eq_linear_combination] at h
    · rw [Fin.sum_univ_three] at h; exact h.symm
    · exact T.basis.sum_coord_apply_eq_one x
  have hsum : T.basis.coord 0 x + T.basis.coord 1 x + T.basis.coord 2 x = 1:=by
    have:=T.basis.sum_coord_apply_eq_one (k:=ℝ) x
    rwa [Fin.sum_univ_three] at this
  have hk : k = 0 \/ k = 1 \/ k = 2:=by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl
  · refine ⟨T.basis.coord 1 x,T.basis.coord 2 x,hnn 1,hnn 2,by linarith [h0,hsum],?_⟩
    simp only [show ((0:Fin 3)+1) = 1 from rfl,show ((0:Fin 3)+2) = 2 from rfl]
    conv_rhs=>rw [hx]
    rw [h0]; module
  · refine ⟨T.basis.coord 2 x,T.basis.coord 0 x,hnn 2,hnn 0,by linarith [h0,hsum],?_⟩
    simp only [show ((1:Fin 3)+1) = 2 from rfl,show ((1:Fin 3)+2) = 0 from rfl]
    conv_rhs=>rw [hx]
    rw [h0]; module
  · refine ⟨T.basis.coord 0 x,T.basis.coord 1 x,hnn 0,hnn 1,by linarith [h0,hsum],?_⟩
    simp only [show ((2:Fin 3)+1) = 0 from rfl,show ((2:Fin 3)+2) = 1 from rfl]
    conv_rhs=>rw [hx]
    rw [h0]; module
theorem Tri.mem_edge_of_coord_zero_nonneg (T : Tri) {m : Fin 3} {x : aa}
    (h0 : T.basis.coord m x = 0) (hnn : ∀ j,0 ≤ T.basis.coord j x) :
    x ∈ T.edge (m + 1):=by
  have h:=T.coord_zero_mem_segment' m x h0 hnn
  have aF : m + 1 + 1 = m + 2:=by fin_cases m <;> rfl
  rw [Tri.edge,aF]
  exact h
theorem Dissection.edge_interior_or_side (D : Dissection N) (e : Fin N × Fin 3) {x : aa}
    (hx : x ∈ D.eSet e) (hx1 : x ≠ (D.tile e.1).pts e.2) (hx2 : x ≠ (D.tile e.1).pts (e.2 + 1)) :
    x ∈ interior D.target.carrier \/ ∃ j,D.eSet e ⊆ D.target.edge j:=by
  by_cases cT : x ∈ interior D.target.carrier
  · exact Or.inl cT
  right
  have nd : ∀ y ∈ (D.tile e.1).carrier,∀ i,0 ≤ D.target.basis.coord i y:=by
    intro y hy i
    have:=bc D e.1 hy
    rw [D.target.carrier_eq_nonneg_coord] at this
    exact this i
  have haT : (D.tile e.1).pts e.2 ∈ (D.tile e.1).carrier:=subset_convexHull ℝ _ ⟨e.2,rfl⟩
  have hbT : (D.tile e.1).pts (e.2 + 1) ∈ (D.tile e.1).carrier:=
    subset_convexHull ℝ _ ⟨e.2 + 1,rfl⟩
  have hxT : x ∈ (D.tile e.1).carrier:=(D.tile e.1).edge_subset_carrier e.2 hx
  obtain ⟨m,hm⟩ : ∃ m,D.target.basis.coord m x = 0:=by
    by_contra hcon
    push Not at hcon
    apply cT
    have ag : ∀ i,0 < D.target.basis.coord i x:=fun i=>
      lt_of_le_of_ne (nd x hxT i) (Ne.symm (hcon i))
    obtain ⟨r,hr,aE⟩:=D.target.ball_subset_of_pos ag
    exact mem_interior.mpr ⟨Metric.ball x r,aE,Metric.isOpen_ball,Metric.mem_ball_self hr⟩
  have hx' : x ∈ segment ℝ ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)):=hx
  obtain ⟨s,t,hs,ht,hst,hxst⟩:=hx'
  have pF : 0 < s:=by
    rcases hs.lt_or_eq with h | h
    · exact h
    · exfalso; apply hx2
      have ht1 : t = 1:=by linarith
      rw [← hxst,← h,ht1,zero_smul,one_smul,zero_add]
  have dm : 0 < t:=by
    rcases ht.lt_or_eq with h | h
    · exact h
    · exfalso; apply hx1
      have hs1 : s = 1:=by linarith
      rw [← hxst,← h,hs1,zero_smul,one_smul,add_zero]
  have da : D.target.basis.coord m x
      = s * D.target.basis.coord m ((D.tile e.1).pts e.2)
        + t * D.target.basis.coord m ((D.tile e.1).pts (e.2 + 1)):=by
    rw [← hxst,Convex.combo_affine_apply hst,smul_eq_mul,smul_eq_mul]
  have hga:=nd _ haT m
  have hgb:=nd _ hbT m
  have h1 : 0 ≤ s * D.target.basis.coord m ((D.tile e.1).pts e.2):=mul_nonneg hs hga
  have h2 : 0 ≤ t * D.target.basis.coord m ((D.tile e.1).pts (e.2 + 1)):=mul_nonneg ht hgb
  have h3 : s * D.target.basis.coord m ((D.tile e.1).pts e.2) = 0:=by linarith
  have h4 : t * D.target.basis.coord m ((D.tile e.1).pts (e.2 + 1)) = 0:=by linarith
  have hza:=(mul_eq_zero.mp h3).resolve_left pF.ne'
  have hzb:=(mul_eq_zero.mp h4).resolve_left dm.ne'
  have haE:=D.target.mem_edge_of_coord_zero_nonneg hza (nd _ haT)
  have hbE:=D.target.mem_edge_of_coord_zero_nonneg hzb (nd _ hbT)
  exact ⟨m + 1,(convex_segment _ _).segment_subset haE hbE⟩
theorem Dissection.mem_interior_of_mem_intEdges (D : Dissection N) {e : Fin N × Fin 3}
    (he : e ∈ D.intEdges) {x : aa} (hx : x ∈ D.eSet e)
    (hx1 : x ≠ (D.tile e.1).pts e.2) (hx2 : x ≠ (D.tile e.1).pts (e.2 + 1)) :
    x ∈ interior D.target.carrier:=by
  rcases D.edge_interior_or_side e hx hx1 hx2 with h | ⟨j,hj⟩
  · exact h
  · unfold Dissection.intEdges at he
    exact absurd hj ((Finset.mem_filter.mp he).2 j)
theorem Dissection.mem_intEdges_of_interior (D : Dissection N) {e : Fin N × Fin 3} {x : aa}
    (hx : x ∈ D.eSet e) (hxi : x ∈ interior D.target.carrier) : e ∈ D.intEdges:=by
  unfold Dissection.intEdges
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ _,fun j hj=>D.target.notMem_interior_of_mem_edge (hj hx) hxi⟩
theorem Tri.edge_inter_edge_subsingleton (T : Tri) {j j' : Fin 3} (h : j ≠ j') :
    (T.edge j ∩ T.edge j').Subsingleton:=by
  have h2 : j + 2 ≠ j' + 2:=fun h'=>h (add_right_cancel h')
  have key : ∀ y ∈ T.edge j ∩ T.edge j',∃ m,y = T.pts m /\ m ≠ j + 2 /\ m ≠ j' + 2:=by
    rintro y ⟨hy,hy'⟩
    have hz:=T.coord_eq_zero_of_mem_edge j hy
    have hz':=T.coord_eq_zero_of_mem_edge j' hy'
    obtain ⟨m,rfl⟩:=T.eq_vertex_of_two_coords_zero h2 hz hz'
    have e1 : T.basis.coord m (T.pts m) = 1:=T.basis.coord_apply_eq m
    refine ⟨m,rfl,?_,?_⟩
    · intro hm; rw [← hm,e1] at hz; exact one_ne_zero hz
    · intro hm; rw [← hm,e1] at hz'; exact one_ne_zero hz'
  intro y hy z hz
  obtain ⟨m,rfl,hm1,hm2⟩:=key y hy
  obtain ⟨m',rfl,hm1',hm2'⟩:=key z hz
  have aW : ∀ a b c d : Fin 3,a ≠ b->c ≠ a->c ≠ b->d ≠ a->d ≠ b->c = d:=by decide
  rw [aW _ _ _ _ h2 hm1 hm2 hm1' hm2']
theorem Dissection.sideEdges_disjoint (D : Dissection N) {j j' : Fin 3} (h : j ≠ j') :
    Disjoint (D.sideEdges j) (D.sideEdges j'):=by
  rw [Finset.disjoint_left]
  intro e he he'
  unfold Dissection.sideEdges at he he'
  have hj:=(Finset.mem_filter.mp he).2
  have hj':=(Finset.mem_filter.mp he').2
  have ha : (D.tile e.1).pts e.2 ∈ D.eSet e:=left_mem_segment ℝ _ _
  have hb : (D.tile e.1).pts (e.2 + 1) ∈ D.eSet e:=right_mem_segment ℝ _ _
  have cZ : ∀ i : Fin 3,i ≠ i + 1:=by decide
  have hne : (D.tile e.1).pts e.2 ≠ (D.tile e.1).pts (e.2 + 1):=fun hh=>
    cZ e.2 ((D.tile e.1).indep.injective hh)
  exact hne (D.target.edge_inter_edge_subsingleton h ⟨hj ha,hj' ha⟩ ⟨hj hb,hj' hb⟩)
omit [Module ℝ E] in
theorem Dissection.sum_split (D : Dissection N) (g : Fin N × Fin 3->E) :
    ∑ e,g e = ∑ e ∈ D.intEdges,g e + ∑ j : Fin 3,∑ e ∈ D.sideEdges j,g e:=by
  have cQ : Set.PairwiseDisjoint (↑(Finset.univ : Fs (Fin 3))) D.sideEdges:=
    fun j _ j' _ hjj'=>D.sideEdges_disjoint hjj'
  rw [← Finset.sum_biUnion cQ]
  have jz : D.intEdges ∪ (Finset.univ : Fs (Fin 3)).biUnion D.sideEdges
      = Finset.univ:=by
    ext e
    simp only [Finset.mem_union,Finset.mem_biUnion,Finset.mem_univ,true_and,iff_true,
      Dissection.intEdges,Dissection.sideEdges,Finset.mem_filter]
    by_cases h : ∀ j,¬ D.eSet e ⊆ D.target.edge j
    · exact Or.inl h
    · push Not at h; exact Or.inr h
  have qg : Disjoint D.intEdges ((Finset.univ : Fs (Fin 3)).biUnion D.sideEdges):=by
    rw [Finset.disjoint_left]
    intro e he he'
    simp only [Finset.mem_biUnion,Finset.mem_univ,true_and,Dissection.sideEdges,
      Finset.mem_filter] at he'
    simp only [Dissection.intEdges,Finset.mem_filter,Finset.mem_univ,true_and] at he
    obtain ⟨j,hj⟩:=he'
    exact he j hj
  rw [← Finset.sum_union qg,jz]
theorem Dissection.sameDir_subsingleton (D : Dissection N) {e₁ e₂ : Fin N × Fin 3}
    (hne : e₁ ≠ e₂) (hdir : D.eDir e₁ = D.eDir e₂) :
    (D.eSet e₁ ∩ D.eSet e₂).Subsingleton:=by
  intro p hp q hq
  by_contra hpq
  obtain ⟨hm1,hn1A,hn1B⟩:=au hpq hp.1 hq.1
  obtain ⟨hm2,hn2A,hn2B⟩:=au hpq hp.2 hq.2
  obtain ⟨hz₁,hp₁⟩:=(D.tile e₁.1).onEdge_param (k:=e₁.2) hm1 hn1A hn1B
  obtain ⟨hz₂,hp₂⟩:=(D.tile e₂.1).onEdge_param (k:=e₂.2) hm2 hn2A hn2B
  have cD : ∀ k : Fin 3,k + 2 + 1 = k:=by decide
  by_cases hsame : e₁.1 = e₂.1
  · have hk : e₁.2 ≠ e₂.2:=fun h=>hne (Prod.ext hsame h)
    have hk2 : e₁.2 + 2 ≠ e₂.2 + 2:=fun h=>hk (add_right_cancel h)
    rw [hsame] at hz₁
    exact absurd hz₁ (ne_of_gt (hp₂ _ hk2))
  · have eR:=D.leftUnit_neg hsame hz₁ hp₁ hz₂ hp₂
    simp only [cD] at eR
    exact Dir.neg_ne_self _ (eR.symm.trans hdir.symm)
end Erdos634.Geometry
end
section
open scoped Classical
namespace Erdos634.Geometry
noncomputable def toC : aa ≃ₗᵢ[ℝ] ℂ:=Complex.orthonormalBasisOneI.repr.symm
theorem kd (v : aa) : toC v = (v 0 : ℂ) + (v 1 : ℂ) * Complex.I:=
  Complex.orthonormalBasisOneI_repr_symm_apply v
theorem mF (v : aa) : (toC v).re = v 0:=by simp [kd]
theorem mG (v : aa) : (toC v).im = v 1:=by simp [kd]
theorem fb {v : aa} (hv : v ≠ 0) : toC v ≠ 0:=by
  intro h
  apply hv
  exact toC.injective (h.trans (map_zero toC).symm)
theorem lC (u v : aa) :
    (toC v / toC u).im = ae u v / Complex.normSq (toC u):=by
  rw [Complex.div_im,mF,mF,mG,mG]
  unfold ae
  ring
theorem lw {u v : aa} (hu : u ≠ 0) (hv : v ≠ 0) (hc : 0 < ae u v) :
    ((Complex.arg (toC v) : ℝ) : Real.Angle)
      = (Complex.arg (toC u) : Real.Angle)
        + ((InnerProductGeometry.angle u v : ℝ) : Real.Angle):=by
  have hu':=fb hu
  have hv':=fb hv
  have him : 0 ≤ (toC v / toC u).im:=by
    rw [lC]
    exact div_nonneg hc.le (Complex.normSq_nonneg _)
  have h1 : InnerProductGeometry.angle (toC u) (toC v) = InnerProductGeometry.angle u v:=
    toC.toLinearIsometry.angle_map u v
  have db : InnerProductGeometry.angle u v = Complex.arg (toC v / toC u):=by
    rw [← h1,InnerProductGeometry.angle_comm,Complex.angle_eq_abs_arg hv' hu',
      abs_of_nonneg (Complex.arg_nonneg_iff.mpr him)]
  rw [db,Complex.arg_div_coe_angle hv' hu']
  abel
noncomputable def Dir.angle (d : Dir) : Real.Angle:=(Complex.arg (toC d.1) : Real.Angle)
theorem Dir.ne_zero (d : Dir) : d.1 ≠ 0:=by
  intro h
  have h2:=d.2
  rw [h,norm_zero] at h2
  norm_num at h2
theorem Dir.angle_neg (d : Dir) :
    (Dir.neg d).angle = d.angle + ((Real.pi : ℝ) : Real.Angle):=by
  unfold Dir.angle
  have h : toC (Dir.neg d).1 = - toC d.1:=map_neg toC d.1
  rw [h,Complex.arg_neg_coe_angle (fb d.ne_zero)]
theorem Tri.leftUnit_angle (T : Tri) (k : Fin 3) :
    (T.leftUnit k).angle = (Complex.arg (toC (T.leftDir k)) : Real.Angle):=by
  unfold Dir.angle
  show ((Complex.arg (toC (‖T.leftDir k‖⁻¹ • T.leftDir k)) : ℝ) : Real.Angle) = _
  rw [map_smul,Complex.real_smul,
    Complex.arg_real_mul _ (inv_pos.mpr (norm_pos_iff.mpr (T.leftDir_ne_zero k)))]
noncomputable def Tri.angleAt (T : Tri) (k : Fin 3) : ℝ:=
  cornerAngle (T.pts (k + 1)) (T.pts k) (T.pts (k + 2))
noncomputable def Tri.oppLen (T : Tri) (k : Fin 3) : ℝ:=dist (T.pts (k + 1)) (T.pts (k + 2))
theorem Tri.angleAt_sum (T : Tri) : T.angleAt 0 + T.angleAt 1 + T.angleAt 2 = Real.pi:=by
  have h:=iV T
  unfold Tri.angleAt
  simp only [show (0:Fin 3) + 1 = 1 from rfl,show (0:Fin 3) + 2 = 2 from rfl,
    show (1:Fin 3) + 1 = 2 from rfl,show (1:Fin 3) + 2 = 0 from rfl,
    show (2:Fin 3) + 1 = 0 from rfl,show (2:Fin 3) + 2 = 1 from rfl]
  exact h
theorem Tri.pi_sub_angleAt (T : Tri) (k : Fin 3) :
    Real.pi - T.angleAt (k + 1)
      = InnerProductGeometry.angle (T.pts (k + 1) - T.pts k) (T.pts (k + 2) - T.pts (k + 1)):=by
  have h1 : k + 1 + 1 = k + 2:=by fin_cases k <;> rfl
  have h2 : k + 1 + 2 = k:=by fin_cases k <;> rfl
  unfold Tri.angleAt cornerAngle EuclideanGeometry.angle
  rw [h1,h2]
  simp only [vsub_eq_sub]
  rw [InnerProductGeometry.angle_comm,
    show T.pts k - T.pts (k + 1) = -(T.pts (k + 1) - T.pts k) by abel,
    InnerProductGeometry.angle_neg_left]
  ring
theorem Tri.cross_consecutive (T : Tri) (k : Fin 3) :
    ae (T.pts (k + 1) - T.pts k) (T.pts (k + 2) - T.pts (k + 1)) = T.det:=by
  have h:=T.det_cyclic k
  have e : T.pts (k + 2) - T.pts (k + 1) = (T.pts (k + 2) - T.pts k) - (T.pts (k + 1) - T.pts k):=by
    abel
  rw [e,dk,h,cross_self,sub_zero]
theorem Tri.leftUnit_turn_of_pos (T : Tri) (hT : 0 < T.det) (k : Fin 3) :
    (T.leftUnit (k + 1)).angle
      = (T.leftUnit k).angle + ((Real.pi - T.angleAt (k + 1) : ℝ) : Real.Angle):=by
  have h1 : k + 1 + 1 = k + 2:=by fin_cases k <;> rfl
  have hk : T.leftDir k = T.pts (k + 1) - T.pts k:=by unfold Tri.leftDir; rw [if_pos hT]
  have hk1 : T.leftDir (k + 1) = T.pts (k + 2) - T.pts (k + 1):=by
    unfold Tri.leftDir; rw [if_pos hT,h1]
  rw [Tri.leftUnit_angle,Tri.leftUnit_angle,T.pi_sub_angleAt k,hk,hk1]
  refine lw ?_ ?_ ?_
  · rw [← hk]; exact T.leftDir_ne_zero k
  · rw [← hk1]; exact T.leftDir_ne_zero (k + 1)
  · rw [T.cross_consecutive k]; exact hT
theorem Tri.leftUnit_turn_of_neg (T : Tri) (hT : T.det < 0) (k : Fin 3) :
    (T.leftUnit k).angle
      = (T.leftUnit (k + 1)).angle + ((Real.pi - T.angleAt (k + 1) : ℝ) : Real.Angle):=by
  have h1 : k + 1 + 1 = k + 2:=by fin_cases k <;> rfl
  have hn : ¬ 0 < T.det:=not_lt.mpr hT.le
  have hk : T.leftDir k = -(T.pts (k + 1) - T.pts k):=by
    unfold Tri.leftDir; rw [if_neg hn]; abel
  have hk1 : T.leftDir (k + 1) = -(T.pts (k + 2) - T.pts (k + 1)):=by
    unfold Tri.leftDir; rw [if_neg hn,h1]; abel
  have db : InnerProductGeometry.angle (T.pts (k + 1) - T.pts k) (T.pts (k + 2) - T.pts (k + 1))
      = InnerProductGeometry.angle (-(T.pts (k + 2) - T.pts (k + 1))) (-(T.pts (k + 1) - T.pts k)):=by
    rw [InnerProductGeometry.angle_neg_neg,InnerProductGeometry.angle_comm]
  rw [Tri.leftUnit_angle,Tri.leftUnit_angle,T.pi_sub_angleAt k,hk,hk1,db]
  refine lw ?_ ?_ ?_
  · rw [← hk1]; exact T.leftDir_ne_zero (k + 1)
  · rw [← hk]; exact T.leftDir_ne_zero k
  · have hc:=T.cross_consecutive k
    simp only [ae,PiLp.neg_apply] at hc ⊢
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
  ψ_pi : ψ ⟨((Real.pi : ℝ) : Real.Angle),pi_mem⟩ = -1
  anchor : Real.Angle
namespace GridChar
variable {R : Type*} [CommRing R] (G : GridChar R)
noncomputable def chi (θ : Real.Angle) : R:=if h : θ ∈ G.L then G.ψ ⟨θ,h⟩ else 0
theorem chi_of_mem {θ : Real.Angle} (h : θ ∈ G.L) : G.chi θ = G.ψ ⟨θ,h⟩:=dif_pos h
theorem chi_add {l l' : Real.Angle} (hl : l ∈ G.L) (hl' : l' ∈ G.L) :
    G.chi (l + l') = G.chi l * G.chi l':=by
  rw [G.chi_of_mem (G.L.add_mem hl hl'),G.chi_of_mem hl,G.chi_of_mem hl']
  exact AddChar.map_add_eq_mul G.ψ ⟨l,hl⟩ ⟨l',hl'⟩
theorem chi_zero : G.chi 0 = 1:=by
  rw [G.chi_of_mem G.L.zero_mem]
  exact AddChar.map_zero_eq_one G.ψ
theorem chi_pi : G.chi ((Real.pi : ℝ) : Real.Angle) = -1:=by
  rw [G.chi_of_mem G.pi_mem]
  exact G.ψ_pi
noncomputable def rep (θ : Real.Angle) : Real.Angle:=
  if θ - G.anchor ∈ G.L then G.anchor else (QuotientAddGroup.mk θ : Real.Angle ⧸ G.L).out
theorem sub_rep_mem (θ : Real.Angle) : θ - G.rep θ ∈ G.L:=by
  unfold rep
  split_ifs with h
  · exact h
  · obtain ⟨l,hl⟩:=QuotientAddGroup.mk_out_eq_mul G.L θ
    rw [hl,show θ - (θ + (l : Real.Angle)) = -(l : Real.Angle) by abel]
    exact G.L.neg_mem l.2
theorem rep_add (θ : Real.Angle) {l : Real.Angle} (hl : l ∈ G.L) : G.rep (θ + l) = G.rep θ:=by
  unfold rep
  have br : (θ + l - G.anchor ∈ G.L) ↔ (θ - G.anchor ∈ G.L):=by
    rw [show θ + l - G.anchor = (θ - G.anchor) + l by abel]
    exact G.L.add_mem_cancel_right hl
  have hmk : (QuotientAddGroup.mk (θ + l) : Real.Angle ⧸ G.L) = QuotientAddGroup.mk θ:=
    QuotientAddGroup.mk_add_of_mem θ hl
  by_cases h : θ - G.anchor ∈ G.L
  · rw [if_pos (br.mpr h),if_pos h]
  · rw [if_neg (fun h'=>h (br.mp h')),if_neg h,hmk]
noncomputable def val (θ : Real.Angle) : R:=G.chi (θ - G.rep θ)
theorem val_add (θ : Real.Angle) {l : Real.Angle} (hl : l ∈ G.L) :
    G.val (θ + l) = G.chi l * G.val θ:=by
  unfold val
  rw [G.rep_add θ hl,show θ + l - G.rep θ = (θ - G.rep θ) + l by abel,
    G.chi_add (G.sub_rep_mem θ) hl,mul_comm]
theorem val_anchor : G.val G.anchor = 1:=by
  have h : G.rep G.anchor = G.anchor:=by
    unfold rep
    rw [if_pos (by rw [sub_self]; exact G.L.zero_mem)]
  unfold val
  rw [h,sub_self,G.chi_zero]
noncomputable def weight (d : Dir) : R:=G.val d.angle
theorem weight_odd (d : Dir) : G.weight (Dir.neg d) = - G.weight d:=by
  unfold weight
  rw [Dir.angle_neg,G.val_add _ G.pi_mem,G.chi_pi,neg_one_mul]
theorem val_sq (hsq : ∀ l ∈ G.L,G.chi l * G.chi l = 1) (θ : Real.Angle) :
    G.val θ * G.val θ = 1:=
  hsq _ (G.sub_rep_mem θ)
end GridChar
def jq {A : Type*} [AddCommGroup A] (χ : A →+ Zm 2) : AddChar A ℝ where
  toFun x:=if χ x = 0 then 1 else -1
  map_zero_eq_one':=by simp
  map_add_eq_mul':=by
    intro a b
    simp only [map_add]
    have ki : ∀ u : Zm 2,u = 0 \/ u = 1:=by decide
    have h11 : (1 : Zm 2) + 1 = 0:=by decide
    have h10 : (1 : Zm 2) ≠ 0:=by decide
    rcases ki (χ a) with h1 | h1 <;> rcases ki (χ b) with h2 | h2 <;>
      simp [h1,h2,h11,h10]
theorem fg {A : Type*} [AddCommGroup A] (χ : A →+ Zm 2) (x : A) :
    jq χ x = if χ x = 0 then 1 else -1:=rfl
noncomputable def rangePre {A : Type*} [AddCommGroup A] (φ : A →+ Real.Angle) (x : φ.range) : A:=
  Classical.choose (AddMonoidHom.mem_range.mp x.2)
theorem ci {A : Type*} [AddCommGroup A] (φ : A →+ Real.Angle) (x : φ.range) :
    φ (rangePre φ x) = x:=
  Classical.choose_spec (AddMonoidHom.mem_range.mp x.2)
noncomputable def rangeChar {A : Type*} [AddCommGroup A] (φ : A →+ Real.Angle)
    (χ : A →+ Zm 2) (dg : ∀ a,φ a = 0->χ a = 0) : φ.range →+ Zm 2 where
  toFun x:=χ (rangePre φ x)
  map_zero':=by
    have h:=ci φ 0
    exact dg _ (by rw [h]; rfl)
  map_add':=by
    intro x y
    have hx:=ci φ x
    have hy:=ci φ y
    have hxy:=ci φ (x + y)
    have h0 : φ (rangePre φ (x + y) - rangePre φ x - rangePre φ y) = 0:=by
      rw [map_sub,map_sub,hxy,hx,hy,AddSubgroup.coe_add]
      abel
    have h1:=dg _ h0
    rw [map_sub,map_sub] at h1
    linear_combination h1
theorem eK {A : Type*} [AddCommGroup A] (φ : A →+ Real.Angle)
    (χ : A →+ Zm 2) (dg : ∀ a,φ a = 0->χ a = 0) (a : A) :
    rangeChar φ χ dg ⟨φ a,AddMonoidHom.mem_range.mpr ⟨a,rfl⟩⟩ = χ a:=by
  show χ (rangePre φ ⟨φ a,_⟩) = χ a
  have hs:=ci φ ⟨φ a,AddMonoidHom.mem_range.mpr ⟨a,rfl⟩⟩
  have h0 : φ (rangePre φ ⟨φ a,AddMonoidHom.mem_range.mpr ⟨a,rfl⟩⟩ - a) = 0:=by
    rw [map_sub,hs]; exact sub_self _
  have h1:=dg _ h0
  rw [map_sub] at h1
  linear_combination h1
noncomputable def GridChar.ofHom {A : Type*} [AddCommGroup A] (φ : A →+ Real.Angle)
    (χ : A →+ Zm 2) (dg : ∀ a,φ a = 0->χ a = 0) (a₀ : A)
    (hπ : φ a₀ = ((Real.pi : ℝ) : Real.Angle)) (hχ : χ a₀ = 1) (anchor : Real.Angle) :
    GridChar ℝ where
  L:=φ.range
  pi_mem:=AddMonoidHom.mem_range.mpr ⟨a₀,hπ⟩
  ψ:=jq (rangeChar φ χ dg)
  ψ_pi:=by
    have h:=eK φ χ dg a₀
    have e : (⟨((Real.pi : ℝ) : Real.Angle),AddMonoidHom.mem_range.mpr ⟨a₀,hπ⟩⟩ : φ.range)
        = ⟨φ a₀,AddMonoidHom.mem_range.mpr ⟨a₀,rfl⟩⟩:=Subtype.ext hπ.symm
    rw [e,fg,h,hχ]
    simp
  anchor:=anchor
theorem GridChar.ofHom_chi {A : Type*} [AddCommGroup A] (φ : A →+ Real.Angle)
    (χ : A →+ Zm 2) (dg : ∀ a,φ a = 0->χ a = 0) (a₀ : A)
    (hπ : φ a₀ = ((Real.pi : ℝ) : Real.Angle)) (hχ : χ a₀ = 1) (anchor : Real.Angle) (a : A) :
    (GridChar.ofHom φ χ dg a₀ hπ hχ anchor).chi (φ a) = if χ a = 0 then 1 else -1:=by
  rw [GridChar.chi_of_mem _ (AddMonoidHom.mem_range.mpr ⟨a,rfl⟩)]
  show jq (rangeChar φ χ dg) ⟨φ a,_⟩ = _
  rw [fg,eK]
theorem GridChar.ofHom_sq {A : Type*} [AddCommGroup A] (φ : A →+ Real.Angle)
    (χ : A →+ Zm 2) (dg : ∀ a,φ a = 0->χ a = 0) (a₀ : A)
    (hπ : φ a₀ = ((Real.pi : ℝ) : Real.Angle)) (hχ : χ a₀ = 1) (anchor : Real.Angle) :
    ∀ l ∈ (GridChar.ofHom φ χ dg a₀ hπ hχ anchor).L,
      (GridChar.ofHom φ χ dg a₀ hπ hχ anchor).chi l
        * (GridChar.ofHom φ χ dg a₀ hπ hχ anchor).chi l = 1:=by
  intro l hl
  obtain ⟨a,rfl⟩:=AddMonoidHom.mem_range.mp hl
  rw [GridChar.ofHom_chi]
  split_ifs <;> norm_num
end Erdos634.Geometry
end
section
open scoped Classical
namespace Erdos634.Geometry
open MeasureTheory Set
variable {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
noncomputable def Dissection.overlap (D : Dissection N) (e e' : Fin N × Fin 3) : ℝ:=
  ((Measure.hausdorffMeasure 1 : Measure aa) (D.eSet e ∩ D.eSet e')).toReal
theorem Dissection.overlap_comm (D : Dissection N) (e e' : Fin N × Fin 3) :
    D.overlap e e' = D.overlap e' e:=by
  unfold Dissection.overlap
  rw [Set.inter_comm]
theorem Dissection.opposite_cover (D : Dissection N) {e : Fin N × Fin 3} (he : e ∈ D.intEdges) :
    ∑ e' ∈ D.intEdges.filter (fun e'=>D.eDir e' = Dir.neg (D.eDir e)),
        (Measure.hausdorffMeasure 1 : Measure aa) (D.eSet e' ∩ D.eSet e)
      = (Measure.hausdorffMeasure 1 : Measure aa) (D.eSet e):=by
  refine bQ _ (fun e'=>D.eSet e' ∩ D.eSet e) (D.eSet e) D.vertexSet
    D.vertexSet_finite ?_ ?_ ?_ ?_
  · intro e' _
    exact (((D.tile e'.1).isClosed_edge e'.2).inter
      ((D.tile e.1).isClosed_edge e.2)).measurableSet
  · intro e₁ h₁ e₂ h₂ hne
    have hd₁:=(Finset.mem_filter.mp h₁).2
    have hd₂:=(Finset.mem_filter.mp h₂).2
    exact (D.sameDir_subsingleton hne (hd₁.trans hd₂.symm)).anti
      (fun y hy=>⟨hy.1.1,hy.2.1⟩)
  · intro e' _
    exact Set.inter_subset_right
  · rintro x ⟨hx,hxv⟩
    have hnv:=D.notMem_vertexSet hxv
    have kW : x ∈ interior D.target.carrier:=
      D.mem_interior_of_mem_intEdges he hx (hnv _ _) (hnv _ _)
    have hxd : x ∈ D.dirSet (D.eDir e):=by
      unfold Dissection.dirSet
      exact ⟨Set.mem_iUnion.mpr ⟨e.1,Set.mem_iUnion.mpr ⟨e.2,Set.mem_iUnion.mpr ⟨rfl,hx⟩⟩⟩,
        kW⟩
    have hxd':=(D.dirSet_sub D.pos (D.eDir e) ⟨hxd,hxv⟩).1
    obtain ⟨i,k,hik,hxik⟩:=D.mem_dirSet _ hxd'
    refine Set.mem_iUnion₂.mpr ⟨(i,k),?_,hxik,hx⟩
    rw [Finset.mem_filter]
    exact ⟨D.mem_intEdges_of_interior (e:=(i,k)) hxik kW,hik⟩
theorem Dissection.opposite_cover_real (D : Dissection N) {e : Fin N × Fin 3}
    (he : e ∈ D.intEdges) :
    ∑ e' ∈ D.intEdges,(if D.eDir e' = Dir.neg (D.eDir e) then D.overlap e' e else 0)
      = D.eLen e:=by
  rw [← Finset.sum_filter]
  have eS : ∀ e' ∈ D.intEdges.filter (fun e'=>D.eDir e' = Dir.neg (D.eDir e)),
      (Measure.hausdorffMeasure 1 : Measure aa) (D.eSet e' ∩ D.eSet e) ≠ ⊤:=by
    intro e' _
    refine ne_top_of_le_ne_top ?_ (measure_mono Set.inter_subset_right)
    rw [show D.eSet e = (D.tile e.1).edge e.2 from rfl,Tri.hausdorff_edge]
    exact edist_ne_top _ _
  unfold Dissection.overlap
  rw [← ENNReal.toReal_sum eS,D.opposite_cover he,
    show D.eSet e = (D.tile e.1).edge e.2 from rfl,Tri.hausdorff_edge,edist_dist,
    ENNReal.toReal_ofReal dist_nonneg]
  rfl
theorem Dissection.interior_flux_zero (D : Dissection N) (f : Dir->E)
    (hodd : ∀ d,f (Dir.neg d) = - f d) :
    ∑ e ∈ D.intEdges,D.eLen e • f (D.eDir e) = 0:=by
  set I:=D.intEdges with hI
  let A : Fin N × Fin 3->Fin N × Fin 3->ℝ:=fun e e'=>
    if D.eDir e' = Dir.neg (D.eDir e) then D.overlap e' e else 0
  set X:=∑ e ∈ I,D.eLen e • f (D.eDir e) with hX
  have h1 : X = ∑ e ∈ I,∑ e' ∈ I,A e e' • f (D.eDir e):=by
    refine Finset.sum_congr rfl fun e he=>?_
    rw [← Finset.sum_smul]
    congr 1
    exact (D.opposite_cover_real he).symm
  have mV : ∀ e e',A e e' • f (D.eDir e) = -(A e' e • f (D.eDir e')):=by
    intro e e'
    by_cases h : D.eDir e' = Dir.neg (D.eDir e)
    · have h' : D.eDir e = Dir.neg (D.eDir e'):=by rw [h,Dir.neg_involutive (D.eDir e)]
      have hA : A e e' = D.overlap e' e:=if_pos h
      have hA' : A e' e = D.overlap e e':=if_pos h'
      rw [hA,hA',h',hodd,D.overlap_comm e' e,smul_neg]
    · have h' : ¬ D.eDir e = Dir.neg (D.eDir e'):=fun h''=>
        h (by rw [h'',Dir.neg_involutive (D.eDir e')])
      have hA : A e e' = 0:=if_neg h
      have hA' : A e' e = 0:=if_neg h'
      rw [hA,hA',zero_smul,zero_smul,neg_zero]
  have h2 : X = -X:=by
    calc X = ∑ e ∈ I,∑ e' ∈ I,A e e' • f (D.eDir e):=h1
      _ = ∑ e' ∈ I,∑ e ∈ I,A e e' • f (D.eDir e):=Finset.sum_comm
      _ = ∑ e' ∈ I,∑ e ∈ I,-(A e' e • f (D.eDir e')):=
          Finset.sum_congr rfl fun e' _=>Finset.sum_congr rfl fun e _=>mV e e'
      _ = -∑ e' ∈ I,∑ e ∈ I,A e' e • f (D.eDir e'):=by
          simp only [Finset.sum_neg_distrib]
      _ = -X:=by rw [h1]
  have h3 : (2:ℝ) • X = 0:=by
    rw [two_smul]
    nth_rewrite 1 [h2]
    exact neg_add_cancel X
  calc X = (2:ℝ)⁻¹ • ((2:ℝ) • X):=by
        rw [smul_smul,inv_mul_cancel₀ (two_ne_zero),one_smul]
    _ = 0:=by rw [h3,smul_zero]
end Erdos634.Geometry
end
section
open scoped Classical
namespace Erdos634.Geometry
open MeasureTheory Set
variable {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
theorem gY {u v : aa} {c : ℝ} (hc : 0 < c) (hu : u ≠ 0) (hv : v = c • u) :
    ‖v‖⁻¹ • v = ‖u‖⁻¹ • u:=by
  have hun : (0 : ℝ) < ‖u‖:=norm_pos_iff.mpr hu
  have nU : c ≠ 0:=ne_of_gt hc
  have pA : ‖u‖ ≠ 0:=ne_of_gt hun
  subst hv
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hc,smul_smul]
  congr 1
  field_simp
theorem Dissection.eDir_of_side (D : Dissection N) {e : Fin N × Fin 3} {j : Fin 3}
    (h : D.eSet e ⊆ D.target.edge j) : D.eDir e = D.target.leftUnit j:=by
  have cZ : ∀ i : Fin 3,i ≠ i + 1:=by decide
  have cD : ∀ i : Fin 3,i + 2 + 1 = i:=by decide
  have hab : (D.tile e.1).pts e.2 ≠ (D.tile e.1).pts (e.2 + 1):=fun hh=>
    cZ e.2 ((D.tile e.1).indep.injective hh)
  have ha : (D.tile e.1).pts e.2 ∈ (D.tile e.1).edge e.2:=left_mem_segment ℝ _ _
  have hb : (D.tile e.1).pts (e.2 + 1) ∈ (D.tile e.1).edge e.2:=right_mem_segment ℝ _ _
  obtain ⟨hxT,hxa,hxb⟩:=au hab ha hb
  obtain ⟨hzT,hpT⟩:=(D.tile e.1).onEdge_param (k:=e.2) hxT hxa hxb
  have haS : (D.tile e.1).pts e.2 ∈ D.target.edge j:=h ha
  have hbS : (D.tile e.1).pts (e.2 + 1) ∈ D.target.edge j:=h hb
  obtain ⟨hxS,hxA,hxB⟩:=au hab haS hbS
  obtain ⟨hzS,hpS⟩:=D.target.onEdge_param (k:=j) hxS hxA hxB
  obtain ⟨g,c,hg,hle,hj,hj1,hj2⟩:=cE D.target j
  have hgx : g (((1:ℝ)/2) • (D.tile e.1).pts e.2 + ((1:ℝ)/2) • (D.tile e.1).pts (e.2 + 1))
      = c:=by
    have hS:=cf D.target g c hle hj hj1 hj2
    have ay : ((1:ℝ)/2) • (D.tile e.1).pts e.2 + ((1:ℝ)/2) • (D.tile e.1).pts (e.2 + 1)
        ∈ {y ∈ D.target.carrier | g y = c}:=by
      rw [hS]; exact hxS
    exact ay.2
  have nR : ∀ y ∈ (D.tile e.1).carrier,g y ≤ c:=fun y hy=>
    hle y (bc D e.1 hy)
  have rd : ∀ v,g v < 0->0 < ae ((D.tile e.1).leftDir e.2) v:=by
    intro v hv
    have:=(D.tile e.1).edge_inward g c hg nR hzT hpT hgx hv
    rwa [cD] at this
  have rf : ∀ v,g v < 0->0 < ae (D.target.leftDir j) v:=by
    intro v hv
    have:=D.target.edge_inward g c hg hle hzS hpS hgx hv
    rwa [cD] at this
  have kg : ∀ w v : aa,ae w (-v) = - ae w v:=by
    intro w v; simp only [ae,PiLp.neg_apply]; ring
  have oU : ∀ v,¬ (0 < crossL ((D.tile e.1).leftDir e.2) v /\ 0 < g v):=by
    rintro v ⟨h1,h2⟩
    have h3:=rd (-v) (by rw [map_neg]; linarith)
    rw [crossL_apply] at h1
    rw [kg] at h3
    linarith
  have oV : ∀ v,¬ (0 < crossL (D.target.leftDir j) v /\ 0 < g v):=by
    rintro v ⟨h1,h2⟩
    have h3:=rf (-v) (by rw [map_neg]; linarith)
    rw [crossL_apply] at h1
    rw [kg] at h3
    linarith
  obtain ⟨c₁,hc₁,hgT⟩:=aQ (crossL ((D.tile e.1).leftDir e.2)) g
    (cI ((D.tile e.1).leftDir_ne_zero e.2)) hg oU
  obtain ⟨c₂,hc₂,hgS⟩:=aQ (crossL (D.target.leftDir j)) g
    (cI (D.target.leftDir_ne_zero j)) hg oV
  have hc₂ne : c₂ ≠ 0:=ne_of_lt hc₂
  have pL : D.target.leftDir j = (c₁ / c₂) • (D.tile e.1).leftDir e.2:=by
    have cu : ∀ v,ae (D.target.leftDir j - (c₁ / c₂) • (D.tile e.1).leftDir e.2) v = 0:=by
      intro v
      have e1:=hgT v
      have e2:=hgS v
      rw [crossL_apply] at e1 e2
      have pI : ae (D.target.leftDir j) v = (c₁ / c₂) * ae ((D.tile e.1).leftDir e.2) v:=by
        rw [div_mul_eq_mul_div,eq_div_iff hc₂ne]
        linear_combination e1 - e2
      simp only [ae,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul] at pI ⊢
      linear_combination pI
    exact sub_eq_zero.mp (bs cu)
  have ag : 0 < c₁ / c₂:=div_pos_of_neg_of_neg hc₁ hc₂
  have pw:=gY ag ((D.tile e.1).leftDir_ne_zero e.2) pL
  apply Subtype.ext
  show ‖(D.tile e.1).leftDir e.2‖⁻¹ • (D.tile e.1).leftDir e.2
    = ‖D.target.leftDir j‖⁻¹ • D.target.leftDir j
  exact pw.symm
theorem Dissection.side_len_sum (D : Dissection N) (j : Fin 3) :
    ∑ e ∈ D.sideEdges j,D.eLen e = dist (D.target.pts j) (D.target.pts (j + 1)):=by
  obtain ⟨g,c,hg,hle,hj,hj1,hj2⟩:=cE D.target j
  have hS : {x ∈ D.target.carrier | g x = c} = D.target.edge j:=
    cf D.target g c hle hj hj1 hj2
  have iu : ∀ e ∈ D.sideEdges j,D.eSet e ⊆ D.target.edge j:=fun e he=>by
    unfold Dissection.sideEdges at he
    exact (Finset.mem_filter.mp he).2
  have hon : ∀ e ∈ D.sideEdges j,∀ y ∈ (D.tile e.1).edge e.2,g y = c:=by
    intro e he y hy
    have hy' : y ∈ {x ∈ D.target.carrier | g x = c}:=by rw [hS]; exact iu e he hy
    exact hy'.2
  have nR : ∀ e : Fin N × Fin 3,∀ y ∈ (D.tile e.1).carrier,g y ≤ c:=
    fun e y hy=>hle y (bc D e.1 hy)
  have gm : D.target.edge j \ ∅ ⊆ ⋃ e ∈ D.sideEdges j,D.eSet e:=by
    rintro y ⟨hy,-⟩
    obtain ⟨part,hpart⟩:=gn D j
    have hy':=(Set.ext_iff.mp hpart y).mpr hy
    obtain ⟨e,he,hye⟩:=Set.mem_iUnion₂.mp hy'
    refine Set.mem_iUnion₂.mpr ⟨e,?_,hye⟩
    unfold Dissection.sideEdges
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _,fun z hz=>?_⟩
    exact (Set.ext_iff.mp hpart z).mp (Set.mem_iUnion₂.mpr ⟨e,he,hz⟩)
  have hsum:=bQ (D.sideEdges j) D.eSet (D.target.edge j) ∅
    Set.finite_empty
    (fun e _=>((D.tile e.1).isClosed_edge e.2).measurableSet)
    (fun e₁ h₁ e₂ h₂ hne=>D.sameside_edges_subsingleton g c hg hne (nR e₁) (nR e₂)
      (hon e₁ h₁) (hon e₂ h₂))
    iu gm
  have eS : ∀ e ∈ D.sideEdges j,
      (Measure.hausdorffMeasure 1 : Measure aa) (D.eSet e) ≠ ⊤:=by
    intro e _
    rw [show D.eSet e = (D.tile e.1).edge e.2 from rfl,Tri.hausdorff_edge]
    exact edist_ne_top _ _
  have lb:=congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_sum eS,Tri.hausdorff_edge,edist_dist,
    ENNReal.toReal_ofReal dist_nonneg] at lb
  rw [← lb]
  refine Finset.sum_congr rfl fun e _=>?_
  rw [show D.eSet e = (D.tile e.1).edge e.2 from rfl,Tri.hausdorff_edge,edist_dist,
    ENNReal.toReal_ofReal dist_nonneg]
  rfl
theorem Dissection.side_flux (D : Dissection N) (f : Dir->E) :
    ∑ j : Fin 3,∑ e ∈ D.sideEdges j,D.eLen e • f (D.eDir e) = D.target.flux f:=by
  unfold Tri.flux
  refine Finset.sum_congr rfl fun j _=>?_
  have h1 : ∑ e ∈ D.sideEdges j,D.eLen e • f (D.eDir e)
      = ∑ e ∈ D.sideEdges j,D.eLen e • f (D.target.leftUnit j):=by
    refine Finset.sum_congr rfl fun e he=>?_
    unfold Dissection.sideEdges at he
    rw [D.eDir_of_side (Finset.mem_filter.mp he).2]
  rw [h1,← Finset.sum_smul,D.side_len_sum j]
end Erdos634.Geometry
end
section
open scoped Classical
namespace Erdos634.Geometry
variable {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
theorem Dissection.flux_cancel (D : Dissection N) (f : Dir->E)
    (hodd : ∀ d,f (Dir.neg d) = - f d) :
    ∑ i,(D.tile i).flux f = D.target.flux f:=by
  rw [D.flux_sum_eq,D.sum_split,D.interior_flux_zero f hodd,zero_add,D.side_flux]
theorem CongruentDissection.flux_cancel (D : CongruentDissection N) (f : Dir->E)
    (hodd : ∀ d,f (Dir.neg d) = - f d) :
    ∑ i,(D.tile i).flux f = D.target.flux f:=
  D.toDissection.flux_cancel f hodd
end Erdos634.Geometry
end
section
namespace Erdos634.InvariantCore
open Finset
theorem integrality_parity (N : ℕ) (sgn : Fin N->ℤ) (hs : ∀ i,sgn i = 1 \/ sgn i = -1) :
    (2 : ℤ) ∣ (∑ i,sgn i) - (N : ℤ):=by
  have hsum : ∑ i : Fin N,(sgn i - 1) = (∑ i,sgn i) - (N : ℤ):=by
    rw [Finset.sum_sub_distrib]; simp
  rw [← hsum]
  refine Finset.dvd_sum ?_
  intro i _
  rcases hs i with h | h <;> rw [h] <;> decide
end Erdos634.InvariantCore
end
section
open scoped Classical
namespace Erdos634.Geometry
variable {N : ℕ}
theorem Tri.pi_sub_angleAt_mem (G : GridChar ℝ) (T : Tri)
    (h : ∀ k,((T.angleAt k : ℝ) : Real.Angle) ∈ G.L) (k : Fin 3) :
    ((Real.pi - T.angleAt k : ℝ) : Real.Angle) ∈ G.L:=by
  rw [Real.Angle.coe_sub]
  exact G.L.sub_mem G.pi_mem (h k)
theorem Tri.flux_grid_of_pos (G : GridChar ℝ) (T : Tri) (hT : 0 < T.det)
    (h : ∀ k,((T.angleAt k : ℝ) : Real.Angle) ∈ G.L) :
    T.flux G.weight = G.weight (T.leftUnit 0) *
      (T.oppLen 2 + G.chi ((Real.pi - T.angleAt 1 : ℝ) : Real.Angle) * T.oppLen 0
        + G.chi ((Real.pi - T.angleAt 1 : ℝ) : Real.Angle)
          * G.chi ((Real.pi - T.angleAt 2 : ℝ) : Real.Angle) * T.oppLen 1):=by
  have t1:=T.leftUnit_turn_of_pos hT 0
  have t2:=T.leftUnit_turn_of_pos hT 1
  simp only [show (0:Fin 3) + 1 = 1 from rfl,show (1:Fin 3) + 1 = 2 from rfl] at t1 t2
  have w1 : G.weight (T.leftUnit 1)
      = G.chi ((Real.pi - T.angleAt 1 : ℝ) : Real.Angle) * G.weight (T.leftUnit 0):=by
    unfold GridChar.weight
    rw [t1,G.val_add _ (T.pi_sub_angleAt_mem G h 1)]
  have w2 : G.weight (T.leftUnit 2)
      = G.chi ((Real.pi - T.angleAt 2 : ℝ) : Real.Angle) * G.weight (T.leftUnit 1):=by
    unfold GridChar.weight
    rw [t2,G.val_add _ (T.pi_sub_angleAt_mem G h 2)]
  unfold Tri.flux Tri.oppLen
  rw [Fin.sum_univ_three]
  simp only [show (0:Fin 3) + 1 = 1 from rfl,show (1:Fin 3) + 1 = 2 from rfl,
    show (2:Fin 3) + 1 = 0 from rfl,show (0:Fin 3) + 2 = 2 from rfl,
    show (1:Fin 3) + 2 = 0 from rfl,show (2:Fin 3) + 2 = 1 from rfl,smul_eq_mul]
  rw [w2,w1]
  ring
theorem Tri.flux_grid_of_neg (G : GridChar ℝ) (T : Tri) (hT : T.det < 0)
    (h : ∀ k,((T.angleAt k : ℝ) : Real.Angle) ∈ G.L) :
    T.flux G.weight = G.weight (T.leftUnit 2) *
      (T.oppLen 1 + G.chi ((Real.pi - T.angleAt 2 : ℝ) : Real.Angle) * T.oppLen 0
        + G.chi ((Real.pi - T.angleAt 2 : ℝ) : Real.Angle)
          * G.chi ((Real.pi - T.angleAt 1 : ℝ) : Real.Angle) * T.oppLen 2):=by
  have t0:=T.leftUnit_turn_of_neg hT 0
  have t1:=T.leftUnit_turn_of_neg hT 1
  simp only [show (0:Fin 3) + 1 = 1 from rfl,show (1:Fin 3) + 1 = 2 from rfl] at t0 t1
  have w1 : G.weight (T.leftUnit 1)
      = G.chi ((Real.pi - T.angleAt 2 : ℝ) : Real.Angle) * G.weight (T.leftUnit 2):=by
    unfold GridChar.weight
    rw [t1,G.val_add _ (T.pi_sub_angleAt_mem G h 2)]
  have w0 : G.weight (T.leftUnit 0)
      = G.chi ((Real.pi - T.angleAt 1 : ℝ) : Real.Angle) * G.weight (T.leftUnit 1):=by
    unfold GridChar.weight
    rw [t0,G.val_add _ (T.pi_sub_angleAt_mem G h 1)]
  unfold Tri.flux Tri.oppLen
  rw [Fin.sum_univ_three]
  simp only [show (0:Fin 3) + 1 = 1 from rfl,show (1:Fin 3) + 1 = 2 from rfl,
    show (2:Fin 3) + 1 = 0 from rfl,show (0:Fin 3) + 2 = 2 from rfl,
    show (1:Fin 3) + 2 = 0 from rfl,show (2:Fin 3) + 2 = 1 from rfl,smul_eq_mul]
  rw [w0,w1]
  ring
noncomputable def GridChar.tileValue (G : GridChar ℝ) (T : Tri) : ℝ:=
  ∑ k : Fin 3,G.chi ((Real.pi - T.angleAt k : ℝ) : Real.Angle) * T.oppLen k
theorem Tri.chi_prod (G : GridChar ℝ) (T : Tri)
    (h : ∀ k,((T.angleAt k : ℝ) : Real.Angle) ∈ G.L) :
    G.chi ((Real.pi - T.angleAt 0 : ℝ) : Real.Angle)
      * G.chi ((Real.pi - T.angleAt 1 : ℝ) : Real.Angle)
      * G.chi ((Real.pi - T.angleAt 2 : ℝ) : Real.Angle) = 1:=by
  have m0:=T.pi_sub_angleAt_mem G h 0
  have m1:=T.pi_sub_angleAt_mem G h 1
  have m2:=T.pi_sub_angleAt_mem G h 2
  rw [← G.chi_add m0 m1,← G.chi_add (G.L.add_mem m0 m1) m2,← Real.Angle.coe_add,
    ← Real.Angle.coe_add]
  have hs : (Real.pi - T.angleAt 0) + (Real.pi - T.angleAt 1) + (Real.pi - T.angleAt 2)
      = 2 * Real.pi:=by linarith [T.angleAt_sum]
  rw [hs,Real.Angle.coe_two_pi,G.chi_zero]
theorem Tri.flux_grid_pm (G : GridChar ℝ) (hsq : ∀ l ∈ G.L,G.chi l * G.chi l = 1) (T : Tri)
    (h : ∀ k,((T.angleAt k : ℝ) : Real.Angle) ∈ G.L) :
    T.flux G.weight = G.tileValue T \/ T.flux G.weight = - G.tileValue T:=by
  have hc0:=hsq _ (T.pi_sub_angleAt_mem G h 0)
  have hc1:=hsq _ (T.pi_sub_angleAt_mem G h 1)
  have hc2:=hsq _ (T.pi_sub_angleAt_mem G h 2)
  have it:=T.chi_prod G h
  have hK : G.tileValue T
      = G.chi ((Real.pi - T.angleAt 0 : ℝ) : Real.Angle) * T.oppLen 0
        + G.chi ((Real.pi - T.angleAt 1 : ℝ) : Real.Angle) * T.oppLen 1
        + G.chi ((Real.pi - T.angleAt 2 : ℝ) : Real.Angle) * T.oppLen 2:=by
    unfold GridChar.tileValue
    rw [Fin.sum_univ_three]
  set c0:=G.chi ((Real.pi - T.angleAt 0 : ℝ) : Real.Angle) with hc0def
  set c1:=G.chi ((Real.pi - T.angleAt 1 : ℝ) : Real.Angle) with hc1def
  set c2:=G.chi ((Real.pi - T.angleAt 2 : ℝ) : Real.Angle) with hc2def
  rcases T.det_pos_or_neg with hT | hT
  · rw [T.flux_grid_of_pos G hT h,hK]
    set w:=G.weight (T.leftUnit 0) with hwdef
    have hw : w * w = 1:=G.val_sq hsq _
    have e1 : c0 * c2 = c1:=by linear_combination c1 * it - (c0 * c2) * hc1
    have key : w * (T.oppLen 2 + c1 * T.oppLen 0 + c1 * c2 * T.oppLen 1)
        = (w * c2) * (c0 * T.oppLen 0 + c1 * T.oppLen 1 + c2 * T.oppLen 2):=by
      linear_combination (-(w * T.oppLen 0)) * e1 - (w * T.oppLen 2) * hc2
    have hs : (w * c2) * (w * c2) = 1:=by linear_combination c2 * c2 * hw + hc2
    rw [key]
    rcases mul_self_eq_one_iff.mp hs with h1 | h1
    · left; rw [h1,one_mul]
    · right; rw [h1,neg_one_mul]
  · rw [T.flux_grid_of_neg G hT h,hK]
    set w:=G.weight (T.leftUnit 2) with hwdef
    have hw : w * w = 1:=G.val_sq hsq _
    have e2 : c0 * c1 = c2:=by linear_combination c2 * it - (c0 * c1) * hc2
    have key : w * (T.oppLen 1 + c2 * T.oppLen 0 + c2 * c1 * T.oppLen 2)
        = (w * c1) * (c0 * T.oppLen 0 + c1 * T.oppLen 1 + c2 * T.oppLen 2):=by
      linear_combination (-(w * T.oppLen 0)) * e2 - (w * T.oppLen 1) * hc1
    have hs : (w * c1) * (w * c1) = 1:=by linear_combination c1 * c1 * hw + hc1
    rw [key]
    rcases mul_self_eq_one_iff.mp hs with h1 | h1
    · left; rw [h1,one_mul]
    · right; rw [h1,neg_one_mul]
theorem Tri.Congruent.exists_perm {T U : Tri} (h : T.Congruent U) :
    ∃ σ : Equiv.Perm (Fin 3),∀ k,T.angleAt k = U.angleAt (σ k) /\ T.oppLen k = U.oppLen (σ k):=by
  obtain ⟨σ,hd⟩:=h.dist_eq
  refine ⟨σ,fun k=>?_⟩
  have ms : k + 1 ≠ k:=by fin_cases k <;> decide
  have ld : k + 2 ≠ k:=by fin_cases k <;> decide
  have pS : k + 1 ≠ k + 2:=by fin_cases k <;> decide
  have hT1 : T.pts (k + 1) ≠ T.pts k:=fun hh=>ms (T.indep.injective hh)
  have hT2 : T.pts (k + 2) ≠ T.pts k:=fun hh=>ld (T.indep.injective hh)
  have hs1 : σ (k + 1) ≠ σ k:=fun hh=>ms (σ.injective hh)
  have hs2 : σ (k + 2) ≠ σ k:=fun hh=>ld (σ.injective hh)
  have pH : σ (k + 1) ≠ σ (k + 2):=fun hh=>pS (σ.injective hh)
  have db : T.angleAt k = cornerAngle (U.pts (σ (k + 1))) (U.pts (σ k)) (U.pts (σ (k + 2))):=by
    unfold Tri.angleAt cornerAngle
    exact kM (hd (k + 1) k) (hd k (k + 2)) (hd (k + 1) (k + 2)) hT1 hT2
  have lc : T.oppLen k = dist (U.pts (σ (k + 1))) (U.pts (σ (k + 2))):=hd (k + 1) (k + 2)
  have hsum : σ k + 1 ≠ σ k + 2:=by
    intro hh
    have:=add_left_cancel hh
    exact absurd this (by decide)
  rcases go _ _ hs1 with ha | ha
  · rcases go _ _ hs2 with hb | hb
    · exact absurd (ha.trans hb.symm) pH
    · refine ⟨?_,?_⟩
      · rw [db,ha,hb]; rfl
      · rw [lc,ha,hb]; rfl
  · rcases go _ _ hs2 with hb | hb
    · refine ⟨?_,?_⟩
      · rw [db,ha,hb]
        unfold Tri.angleAt cornerAngle
        exact EuclideanGeometry.angle_comm _ _ _
      · rw [lc,ha,hb,dist_comm]; rfl
    · exact absurd (ha.trans hb.symm) pH
theorem GridChar.tileValue_congr (G : GridChar ℝ) {T U : Tri} (h : T.Congruent U) :
    G.tileValue T = G.tileValue U:=by
  obtain ⟨σ,hσ⟩:=h.exists_perm
  unfold GridChar.tileValue
  rw [← Equiv.sum_comp σ
    (fun j=>G.chi ((Real.pi - U.angleAt j : ℝ) : Real.Angle) * U.oppLen j)]
  refine Finset.sum_congr rfl fun k _=>?_
  rw [(hσ k).1,(hσ k).2]
theorem CongruentDissection.target_flux_signs (D : CongruentDissection N) (G : GridChar ℝ)
    (hsq : ∀ l ∈ G.L,G.chi l * G.chi l = 1)
    (h : ∀ k,((D.model.angleAt k : ℝ) : Real.Angle) ∈ G.L) :
    ∃ S : ℤ,(2 : ℤ) ∣ S - N /\ |S| ≤ N /\
      D.target.flux G.weight = (S : ℝ) * G.tileValue D.model:=by
  set K:=G.tileValue D.model with hKdef
  have pB : ∀ i,(D.tile i).flux G.weight = K \/ (D.tile i).flux G.weight = -K:=by
    intro i
    obtain ⟨σ,hσ⟩:=(D.tiles_congruent i).exists_perm
    have hi : ∀ k,(((D.tile i).angleAt k : ℝ) : Real.Angle) ∈ G.L:=fun k=>by
      rw [(hσ k).1]; exact h _
    rw [hKdef,← G.tileValue_congr (D.tiles_congruent i)]
    exact (D.tile i).flux_grid_pm G hsq hi
  let ε : Fin N->ℤ:=fun i=>if (D.tile i).flux G.weight = K then 1 else -1
  have hε : ∀ i,ε i = 1 \/ ε i = -1:=by
    intro i
    by_cases hi : (D.tile i).flux G.weight = K
    · left; exact if_pos hi
    · right; exact if_neg hi
  have hεval : ∀ i,(D.tile i).flux G.weight = (ε i : ℝ) * K:=by
    intro i
    by_cases hi : (D.tile i).flux G.weight = K
    · rw [show ε i = 1 from if_pos hi]; push_cast; rw [one_mul,hi]
    · rw [show ε i = -1 from if_neg hi]; push_cast
      rcases pB i with h1 | h1
      · exact absurd h1 hi
      · rw [h1,neg_one_mul]
  refine ⟨∑ i,ε i,InvariantCore.integrality_parity N ε hε,?_,?_⟩
  · calc |∑ i,ε i| ≤ ∑ i,|ε i|:=Finset.abs_sum_le_sum_abs _ _
      _ = ∑ _i : Fin N,(1 : ℤ):=by
          refine Finset.sum_congr rfl fun i _=>?_
          rcases hε i with h1 | h1 <;> rw [h1] <;> rfl
      _ = N:=by simp
  · rw [← D.flux_cancel G.weight G.weight_odd]
    rw [Finset.sum_congr rfl fun i _=>hεval i,← Finset.sum_mul]
    push_cast
    rfl
end Erdos634.Geometry
end
section
open scoped Classical
namespace Erdos634.Geometry
variable {N : ℕ}
namespace GridChar
variable (G : GridChar ℝ)
theorem chi_pi_sub (hsq : ∀ l ∈ G.L,G.chi l * G.chi l = 1) {θ : ℝ}
    (h : ((θ : ℝ) : Real.Angle) ∈ G.L) :
    G.chi ((Real.pi - θ : ℝ) : Real.Angle) = - G.chi ((θ : ℝ) : Real.Angle):=by
  have bf : ((-θ : ℝ) : Real.Angle) ∈ G.L:=by
    rw [Real.Angle.coe_neg]; exact G.L.neg_mem h
  have e : ((Real.pi - θ : ℝ) : Real.Angle)
      = ((Real.pi : ℝ) : Real.Angle) + ((-θ : ℝ) : Real.Angle):=by
    rw [← Real.Angle.coe_add,sub_eq_add_neg]
  have h0 : G.chi ((θ : ℝ) : Real.Angle) * G.chi ((-θ : ℝ) : Real.Angle) = 1:=by
    rw [← G.chi_add h bf,← Real.Angle.coe_add,add_neg_cancel,Real.Angle.coe_zero,G.chi_zero]
  have hs:=hsq _ h
  have qM : G.chi ((-θ : ℝ) : Real.Angle) = G.chi ((θ : ℝ) : Real.Angle):=by
    linear_combination (G.chi ((θ : ℝ) : Real.Angle)) * h0
      - (G.chi ((-θ : ℝ) : Real.Angle)) * hs
  rw [e,G.chi_add G.pi_mem bf,G.chi_pi,qM]
  ring
noncomputable def paperK (T : Tri) : ℝ:=
  - ∑ k : Fin 3,G.chi ((T.angleAt k : ℝ) : Real.Angle) * T.oppLen k
theorem tileValue_eq_paperK (hsq : ∀ l ∈ G.L,G.chi l * G.chi l = 1) (T : Tri)
    (h : ∀ k,((T.angleAt k : ℝ) : Real.Angle) ∈ G.L) : G.tileValue T = G.paperK T:=by
  unfold tileValue paperK
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _=>?_
  rw [G.chi_pi_sub hsq (h k)]
  ring
noncomputable def edgeSign (T : Tri) (k : Fin 3) : ℝ:=
  G.chi ((Real.pi - T.angleAt (k + 2) : ℝ) : Real.Angle) * G.weight (T.leftUnit k)
theorem edgeSign_eq_paper (hsq : ∀ l ∈ G.L,G.chi l * G.chi l = 1) (T : Tri)
    (h : ∀ k,((T.angleAt k : ℝ) : Real.Angle) ∈ G.L) (k : Fin 3) :
    G.edgeSign T k = - G.chi ((T.angleAt (k + 2) : ℝ) : Real.Angle) * G.weight (T.leftUnit k):=by
  unfold edgeSign
  rw [G.chi_pi_sub hsq (h (k + 2))]
end GridChar
theorem Tri.weight_succ_of_pos (G : GridChar ℝ) (T : Tri) (hT : 0 < T.det)
    (h : ∀ k,((T.angleAt k : ℝ) : Real.Angle) ∈ G.L) (k : Fin 3) :
    G.weight (T.leftUnit (k + 1))
      = G.chi ((Real.pi - T.angleAt (k + 1) : ℝ) : Real.Angle) * G.weight (T.leftUnit k):=by
  unfold GridChar.weight
  rw [T.leftUnit_turn_of_pos hT k,G.val_add _ (T.pi_sub_angleAt_mem G h (k + 1))]
theorem Tri.weight_succ_of_neg (G : GridChar ℝ) (T : Tri) (hT : T.det < 0)
    (h : ∀ k,((T.angleAt k : ℝ) : Real.Angle) ∈ G.L) (k : Fin 3) :
    G.weight (T.leftUnit k)
      = G.chi ((Real.pi - T.angleAt (k + 1) : ℝ) : Real.Angle) * G.weight (T.leftUnit (k + 1)):=by
  unfold GridChar.weight
  rw [T.leftUnit_turn_of_neg hT k,G.val_add _ (T.pi_sub_angleAt_mem G h (k + 1))]
theorem Tri.flux_eq_edgeSign (G : GridChar ℝ) (hsq : ∀ l ∈ G.L,G.chi l * G.chi l = 1) (T : Tri)
    (h : ∀ k,((T.angleAt k : ℝ) : Real.Angle) ∈ G.L) (k : Fin 3) :
    T.flux G.weight = G.edgeSign T k * G.tileValue T:=by
  have hc0:=hsq _ (T.pi_sub_angleAt_mem G h 0)
  have hc1:=hsq _ (T.pi_sub_angleAt_mem G h 1)
  have hc2:=hsq _ (T.pi_sub_angleAt_mem G h 2)
  have it:=T.chi_prod G h
  have hK : G.tileValue T
      = G.chi ((Real.pi - T.angleAt 0 : ℝ) : Real.Angle) * T.oppLen 0
        + G.chi ((Real.pi - T.angleAt 1 : ℝ) : Real.Angle) * T.oppLen 1
        + G.chi ((Real.pi - T.angleAt 2 : ℝ) : Real.Angle) * T.oppLen 2:=by
    unfold GridChar.tileValue
    rw [Fin.sum_univ_three]
  unfold GridChar.edgeSign
  set c0:=G.chi ((Real.pi - T.angleAt 0 : ℝ) : Real.Angle) with hc0def
  set c1:=G.chi ((Real.pi - T.angleAt 1 : ℝ) : Real.Angle) with hc1def
  set c2:=G.chi ((Real.pi - T.angleAt 2 : ℝ) : Real.Angle) with hc2def
  have e02 : c0 * c2 = c1:=by linear_combination c1 * it - (c0 * c2) * hc1
  have e01 : c0 * c1 = c2:=by linear_combination c2 * it - (c0 * c1) * hc2
  rcases T.det_pos_or_neg with hT | hT
  · have hF:=T.flux_grid_of_pos G hT h
    have w1:=T.weight_succ_of_pos G hT h 0
    have w2:=T.weight_succ_of_pos G hT h 1
    simp only [show (0:Fin 3) + 1 = 1 from rfl,show (1:Fin 3) + 1 = 2 from rfl] at w1 w2
    rw [← hc1def] at w1
    rw [← hc2def] at w2
    rw [← hc1def,← hc2def] at hF
    set w0:=G.weight (T.leftUnit 0)
    have key : T.flux G.weight = (c2 * w0) * G.tileValue T:=by
      rw [hF,hK]
      linear_combination (-(w0 * T.oppLen 0)) * e02 - (w0 * T.oppLen 2) * hc2
    rw [key]
    fin_cases k
    · show (c2 * w0) * _ = (G.chi ((Real.pi - T.angleAt ((0 : Fin 3) + 2) : ℝ) : Real.Angle)
        * w0) * _
      rfl
    · show (c2 * w0) * _ = (G.chi ((Real.pi - T.angleAt ((1 : Fin 3) + 2) : ℝ) : Real.Angle)
        * G.weight (T.leftUnit 1)) * _
      rw [show (1 : Fin 3) + 2 = 0 from rfl,← hc0def,w1]
      congr 1
      linear_combination (-w0) * e01
    · show (c2 * w0) * _ = (G.chi ((Real.pi - T.angleAt ((2 : Fin 3) + 2) : ℝ) : Real.Angle)
        * G.weight (T.leftUnit 2)) * _
      rw [show (2 : Fin 3) + 2 = 1 from rfl,← hc1def,w2,w1]
      congr 1
      linear_combination (-(c2 * w0)) * hc1
  · have hF:=T.flux_grid_of_neg G hT h
    have w0:=T.weight_succ_of_neg G hT h 0
    have w1:=T.weight_succ_of_neg G hT h 1
    simp only [show (0:Fin 3) + 1 = 1 from rfl,show (1:Fin 3) + 1 = 2 from rfl] at w0 w1
    rw [← hc1def] at w0
    rw [← hc2def] at w1
    rw [← hc1def,← hc2def] at hF
    set w2:=G.weight (T.leftUnit 2)
    have key : T.flux G.weight = (c1 * w2) * G.tileValue T:=by
      rw [hF,hK]
      linear_combination (-(w2 * T.oppLen 0)) * e01 - (w2 * T.oppLen 1) * hc1
    rw [key]
    fin_cases k
    · show (c1 * w2) * _ = (G.chi ((Real.pi - T.angleAt ((0 : Fin 3) + 2) : ℝ) : Real.Angle)
        * G.weight (T.leftUnit 0)) * _
      rw [show (0 : Fin 3) + 2 = 2 from rfl,← hc2def,w0,w1]
      congr 1
      linear_combination (-(c1 * w2)) * hc2
    · show (c1 * w2) * _ = (G.chi ((Real.pi - T.angleAt ((1 : Fin 3) + 2) : ℝ) : Real.Angle)
        * G.weight (T.leftUnit 1)) * _
      rw [show (1 : Fin 3) + 2 = 0 from rfl,← hc0def,w1]
      congr 1
      linear_combination (-w2) * e02
    · show (c1 * w2) * _ = (G.chi ((Real.pi - T.angleAt ((2 : Fin 3) + 2) : ℝ) : Real.Angle)
        * w2) * _
      rfl
theorem Tri.flux_eq_of_anchor (G : GridChar ℝ) (hsq : ∀ l ∈ G.L,G.chi l * G.chi l = 1) (T : Tri)
    (h : ∀ k,((T.angleAt k : ℝ) : Real.Angle) ∈ G.L) (k : Fin 3)
    (hanc : G.anchor = (T.leftUnit k).angle) :
    T.flux G.weight = - G.chi ((T.angleAt (k + 2) : ℝ) : Real.Angle) * G.paperK T:=by
  rw [T.flux_eq_edgeSign G hsq h k,G.edgeSign_eq_paper hsq T h k,G.tileValue_eq_paperK hsq T h]
  have hw : G.weight (T.leftUnit k) = 1:=by
    unfold GridChar.weight; rw [← hanc]; exact G.val_anchor
  rw [hw,mul_one]
theorem CongruentDissection.triangle_boundary_anchor (D : CongruentDissection N)
    (G : GridChar ℝ) (hsq : ∀ l ∈ G.L,G.chi l * G.chi l = 1)
    (hmodel : ∀ k,((D.model.angleAt k : ℝ) : Real.Angle) ∈ G.L)
    (kB : ∀ k,((D.target.angleAt k : ℝ) : Real.Angle) ∈ G.L) (k : Fin 3)
    (hanc : G.anchor = (D.target.leftUnit k).angle) :
    ∃ S : ℤ,(2 : ℤ) ∣ S - N /\ |S| ≤ N /\
      (S : ℝ) * G.paperK D.model
        = - G.chi ((D.target.angleAt (k + 2) : ℝ) : Real.Angle) * G.paperK D.target:=by
  obtain ⟨S,hS2,hSN,hSf⟩:=D.target_flux_signs G hsq hmodel
  refine ⟨S,hS2,hSN,?_⟩
  rw [← G.tileValue_eq_paperK hsq _ hmodel,← hSf]
  exact D.target.flux_eq_of_anchor G hsq kB k hanc
end Erdos634.Geometry
end
section
open scoped Classical
namespace Erdos634.Geometry
open Set
variable {N : ℕ}
def Dissection.Adj (D : Dissection N) (i j : Fin N) : Prop:=
  i ≠ j /\ ∃ (k l : Fin 3) (p q : aa),p ≠ q /\ p ∈ (D.tile i).edge k /\ q ∈ (D.tile i).edge k /\
    p ∈ (D.tile j).edge l /\ q ∈ (D.tile j).edge l
theorem Dissection.Adj.leftUnit_neg {D : Dissection N} {i j : Fin N} (h : D.Adj i j) :
    ∃ k l : Fin 3,(D.tile j).leftUnit l = Dir.neg ((D.tile i).leftUnit k):=by
  obtain ⟨hne,k,l,p,q,hpq,h1,h2,h3,h4⟩:=h
  obtain ⟨-,hn1A,hn1B⟩:=au hpq h1 h2
  obtain ⟨-,hn2A,hn2B⟩:=au hpq h3 h4
  have hm1 : ((1:ℝ)/2) • p + ((1:ℝ)/2) • q ∈ (D.tile i).edge k:=
    (au hpq h1 h2).1
  have hm2 : ((1:ℝ)/2) • p + ((1:ℝ)/2) • q ∈ (D.tile j).edge l:=
    (au hpq h3 h4).1
  obtain ⟨hz₁,hp₁⟩:=(D.tile i).onEdge_param hm1 hn1A hn1B
  obtain ⟨hz₂,hp₂⟩:=(D.tile j).onEdge_param hm2 hn2A hn2B
  have cD : ∀ k : Fin 3,k + 2 + 1 = k:=by decide
  have eR:=D.leftUnit_neg hne hz₁ hp₁ hz₂ hp₂
  simp only [cD] at eR
  exact ⟨k,l,eR⟩
end Erdos634.Geometry
end
section
open scoped Classical
namespace Erdos634.Geometry
open Set
variable {N : ℕ}
end Erdos634.Geometry
end
section
namespace Erdos634.Geometry
open MeasureTheory Set
end Erdos634.Geometry
end
section
namespace Erdos634.Geometry
variable {N : ℕ}
end Erdos634.Geometry
end
section
open scoped Classical
namespace Erdos634.Geometry
open MeasureTheory Set
variable {N : ℕ}
end Erdos634.Geometry
end
section
open scoped Classical
namespace Erdos634.Geometry
def kT (b : Zm 2) : ℤ × ℤ →+ Zm 2 where
  toFun p:=(p.1 : Zm 2) + b * (p.2 : Zm 2)
  map_zero':=by simp
  map_add':=by
    intro p q
    simp only [Prod.fst_add,Prod.snd_add,Int.cast_add]
    ring
end Erdos634.Geometry
end
section
namespace Erdos634.TilePlacement
open Erdos634.Geometry Finset
noncomputable def sideOpp (T : Tri) (j : Fin 3) : ℝ:=dist (T.pts (j + 1)) (T.pts (j + 2))
noncomputable def angleAt (T : Tri) (j : Fin 3) : ℝ:=
  cornerAngle (T.pts (j + 1)) (T.pts j) (T.pts (j + 2))
end Erdos634.TilePlacement
end
section
namespace Erdos634.TriLawSin
open Erdos634.Geometry Erdos634.TilePlacement
theorem sin_angleAt_mul_sideOpp (T : Tri) (j : Fin 3) :
    Real.sin (angleAt T (j + 1)) * sideOpp T j
      = Real.sin (angleAt T j) * sideOpp T (j + 1):=by
  fin_cases j
  · simpa [angleAt,sideOpp,cornerAngle,EuclideanGeometry.angle_comm] using
      EuclideanGeometry.law_sin (T.pts 0) (T.pts 1) (T.pts 2)
  · simpa [angleAt,sideOpp,cornerAngle,EuclideanGeometry.angle_comm] using
      EuclideanGeometry.law_sin (T.pts 1) (T.pts 2) (T.pts 0)
  · simpa [angleAt,sideOpp,cornerAngle,EuclideanGeometry.angle_comm] using
      EuclideanGeometry.law_sin (T.pts 2) (T.pts 0) (T.pts 1)
end Erdos634.TriLawSin
end
section
open scoped Classical
namespace Erdos634.Geometry
variable {N : ℕ}
theorem Tri.lawSin (T : Tri) (i j : Fin 3) :
    Real.sin (T.angleAt i) * T.oppLen j = Real.sin (T.angleAt j) * T.oppLen i:=by
  have h0 : Real.sin (T.angleAt 1) * T.oppLen 0 = Real.sin (T.angleAt 0) * T.oppLen 1:=
    Erdos634.TriLawSin.sin_angleAt_mul_sideOpp T 0
  have h1 : Real.sin (T.angleAt 2) * T.oppLen 1 = Real.sin (T.angleAt 1) * T.oppLen 2:=
    Erdos634.TriLawSin.sin_angleAt_mul_sideOpp T 1
  have h2 : Real.sin (T.angleAt 0) * T.oppLen 2 = Real.sin (T.angleAt 2) * T.oppLen 0:=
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
theorem Tri.oppLen_pos (T : Tri) (k : Fin 3) : 0 < T.oppLen k:=by
  unfold Tri.oppLen
  have hne : k + 1 ≠ k + 2:=by fin_cases k <;> decide
  exact dist_pos.mpr fun h=>hne (T.indep.injective h)
end Erdos634.Geometry
end
section
open scoped Classical
namespace Erdos634.Geometry
open MeasureTheory
variable {N : ℕ}
theorem ef' (x y : aa) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2:=by
  rw [EuclideanSpace.dist_eq,Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two,Real.dist_eq,sq_abs]
theorem Tri.four_detTri_sq (T : Tri) :
    4 * Erdos634.AreaDet.detTri T ^ 2
      = 4 * T.oppLen 2 ^ 2 * T.oppLen 1 ^ 2 - (T.oppLen 2 ^ 2 + T.oppLen 1 ^ 2 - T.oppLen 0 ^ 2) ^ 2:=by
  rw [Erdos634.AreaDet.detTri_eq]
  unfold Tri.oppLen
  simp only [show (0:Fin 3) + 1 = 1 from rfl,show (0:Fin 3) + 2 = 2 from rfl,
    show (1:Fin 3) + 1 = 2 from rfl,show (1:Fin 3) + 2 = 0 from rfl,
    show (2:Fin 3) + 1 = 0 from rfl,show (2:Fin 3) + 2 = 1 from rfl]
  rw [ef' (T.pts 0) (T.pts 1),ef' (T.pts 2) (T.pts 0),
    ef' (T.pts 1) (T.pts 2)]
  simp only [PiLp.sub_apply]
  ring
end Erdos634.Geometry
end
section
open scoped Classical
namespace Erdos634.Geometry
noncomputable def rankMap (n : ℕ) (θ : ℝ) : ℤ × ℤ →+ Real.Angle where
  toFun p:=p.1 • ((Real.pi / n : ℝ) : Real.Angle) + p.2 • ((θ : ℝ) : Real.Angle)
  map_zero':=by simp
  map_add':=by
    intro p q
    simp only [Prod.fst_add,Prod.snd_add,add_zsmul]
    abel
theorem cX (n : ℕ) (θ : ℝ) (j k : ℤ) :
    rankMap n θ (j,k) = (((j : ℝ) * (Real.pi / n) + (k : ℝ) * θ : ℝ) : Real.Angle):=by
  show j • ((Real.pi / n : ℝ) : Real.Angle) + k • ((θ : ℝ) : Real.Angle) = _
  rw [Real.Angle.coe_add,← Real.Angle.coe_zsmul,← Real.Angle.coe_zsmul,zsmul_eq_mul,
    zsmul_eq_mul]
theorem ml (n : ℕ) (hn : 0 < n) (θ : ℝ) (hθ : ¬ ∃ r : ℚ,θ = (r : ℝ) * Real.pi)
    (b : Zm 2) (p : ℤ × ℤ) (hp : rankMap n θ p = 0) : kT b p = 0:=by
  obtain ⟨j,k⟩:=p
  rw [cX,Real.Angle.coe_eq_zero_iff] at hp
  obtain ⟨m,hm⟩:=hp
  rw [zsmul_eq_mul] at hm
  have hn' : (n : ℝ) ≠ 0:=by positivity
  have e : (j : ℝ) * (Real.pi / n) * n = j * Real.pi:=by field_simp
  by_cases hk : k = 0
  · have hk0 : (k : ℝ) = 0:=by exact_mod_cast hk
    have h2 : ((j : ℝ) - 2 * m * n) * Real.pi = 0:=by
      linear_combination (-(n : ℝ)) * hm - e - (θ * n) * hk0
    have h3 : (j : ℝ) - 2 * m * n = 0:=(mul_eq_zero.mp h2).resolve_right Real.pi_ne_zero
    have hj : j = 2 * (m * n):=by
      have h4 : (j : ℝ) = ((2 * (m * n) : ℤ) : ℝ):=by push_cast; linarith
      exact_mod_cast h4
    show (j : Zm 2) + b * (k : Zm 2) = 0
    rw [hj,hk]
    push_cast
    have h20 : (2 : Zm 2) = 0:=by decide
    rw [h20]
    ring
  · exfalso
    apply hθ
    have hk' : (k : ℝ) ≠ 0:=Int.cast_ne_zero.mpr hk
    have h1 : (k : ℝ) * n * θ = (2 * m * n - j) * Real.pi:=by
      linear_combination (-(n : ℝ)) * hm - e
    refine ⟨((2 * m * n - j : ℤ) : ℚ) / ((n * k : ℤ) : ℚ),?_⟩
    push_cast
    rw [div_mul_eq_mul_div,eq_div_iff (mul_ne_zero hn' hk')]
    linear_combination h1
noncomputable def GridChar.rankn (n : ℕ) (hn : 0 < n) (hodd : (n : Zm 2) = 1) (θ : ℝ)
    (hθ : ¬ ∃ r : ℚ,θ = (r : ℝ) * Real.pi) (b : Zm 2) (anchor : Real.Angle) : GridChar ℝ:=
  GridChar.ofHom (rankMap n θ) (kT b) (ml n hn θ hθ b) ((n : ℤ),0)
    (by
      rw [cX]
      congr 1
      have hn' : (n : ℝ) ≠ 0:=by positivity
      push_cast
      field_simp
      ring)
    (by
      show (((n : ℤ)) : Zm 2) + b * ((0 : ℤ) : Zm 2) = 1
      push_cast
      rw [hodd]
      ring)
    anchor
theorem GridChar.rankn_mem (n : ℕ) (hn : 0 < n) (hodd : (n : Zm 2) = 1) (θ : ℝ)
    (hθ : ¬ ∃ r : ℚ,θ = (r : ℝ) * Real.pi) (b : Zm 2) (anchor : Real.Angle) (j k : ℤ) :
    (((j : ℝ) * (Real.pi / n) + (k : ℝ) * θ : ℝ) : Real.Angle)
      ∈ (GridChar.rankn n hn hodd θ hθ b anchor).L:=by
  rw [← cX]
  exact AddMonoidHom.mem_range.mpr ⟨(j,k),rfl⟩
theorem GridChar.rankn_chi (n : ℕ) (hn : 0 < n) (hodd : (n : Zm 2) = 1) (θ : ℝ)
    (hθ : ¬ ∃ r : ℚ,θ = (r : ℝ) * Real.pi) (b : Zm 2) (anchor : Real.Angle) (j k : ℤ) :
    (GridChar.rankn n hn hodd θ hθ b anchor).chi
        (((j : ℝ) * (Real.pi / n) + (k : ℝ) * θ : ℝ) : Real.Angle)
      = if (j : Zm 2) + b * (k : Zm 2) = 0 then 1 else -1:=by
  rw [← cX]
  exact GridChar.ofHom_chi _ _ _ _ _ _ _ (j,k)
theorem GridChar.rankn_sq (n : ℕ) (hn : 0 < n) (hodd : (n : Zm 2) = 1) (θ : ℝ)
    (hθ : ¬ ∃ r : ℚ,θ = (r : ℝ) * Real.pi) (b : Zm 2) (anchor : Real.Angle) :
    ∀ l ∈ (GridChar.rankn n hn hodd θ hθ b anchor).L,
      (GridChar.rankn n hn hodd θ hθ b anchor).chi l
        * (GridChar.rankn n hn hodd θ hθ b anchor).chi l = 1:=
  GridChar.ofHom_sq _ _ _ _ _ _ _
end Erdos634.Geometry
end
section
open scoped Classical
namespace Erdos634.Geometry
variable {N : ℕ}
theorem Tri.sum_perm (T : Tri) (n : ℕ) (σ : Equiv.Perm (Fin 3)) :
    ∑ k,T.oppLen k ^ n = T.oppLen (σ 0) ^ n + T.oppLen (σ 1) ^ n + T.oppLen (σ 2) ^ n:=by
  rw [← Equiv.sum_comp σ (fun k=>T.oppLen k ^ n),Fin.sum_univ_three]
theorem Tri.four_detTri_sq_sym (T : Tri) :
    4 * Erdos634.AreaDet.detTri T ^ 2
      = (∑ k,T.oppLen k ^ 2) ^ 2 - 2 * ∑ k,T.oppLen k ^ 4:=by
  rw [T.four_detTri_sq,Fin.sum_univ_three,Fin.sum_univ_three]
  ring
noncomputable def wAt (α : ℝ) (hα : ¬ ∃ r : ℚ,α = (r : ℝ) * Real.pi) (b : Zm 2)
    (anc : Real.Angle) : GridChar ℝ:=
  GridChar.rankn 3 (by norm_num) (by decide) α hα b anc
theorem mC (α : ℝ) (hα : ¬ ∃ r : ℚ,α = (r : ℝ) * Real.pi) (b : Zm 2) (anc : Real.Angle) :
    ∀ l ∈ (wAt α hα b anc).L,(wAt α hα b anc).chi l * (wAt α hα b anc).chi l = 1:=
  GridChar.rankn_sq _ _ _ _ _ _ _
theorem kO (α : ℝ) (j k : ℤ) :
    ((j : ℝ) * (Real.pi / 3) + (k : ℝ) * α) = ((j : ℝ) * (Real.pi / ((3 : ℕ) : ℝ)) + (k : ℝ) * α):=by
  push_cast; ring
theorem ja (α : ℝ) (hα : ¬ ∃ r : ℚ,α = (r : ℝ) * Real.pi) (b : Zm 2) (anc : Real.Angle)
    (j k : ℤ) : (((j : ℝ) * (Real.pi / 3) + (k : ℝ) * α : ℝ) : Real.Angle) ∈ (wAt α hα b anc).L:=by
  rw [kO]
  exact GridChar.rankn_mem _ _ _ _ _ _ _ _ _
theorem jb (α : ℝ) (hα : ¬ ∃ r : ℚ,α = (r : ℝ) * Real.pi) (b : Zm 2) (anc : Real.Angle)
    (j k : ℤ) :
    (wAt α hα b anc).chi (((j : ℝ) * (Real.pi / 3) + (k : ℝ) * α : ℝ) : Real.Angle)
      = if (j : Zm 2) + b * (k : Zm 2) = 0 then 1 else -1:=by
  rw [kO]
  exact GridChar.rankn_chi _ _ _ _ _ _ _ _ _
theorem jO (α : ℝ) (hα : ¬ ∃ r : ℚ,α = (r : ℝ) * Real.pi) (b : Zm 2)
    (anc : Real.Angle) (T : Tri) : (wAt α hα b anc).tileValue T = (wAt α hα b 0).tileValue T:=rfl
def Tri.SixtyData (T : Tri) (α a b c : ℝ) : Prop:=
  ∃ σ : Equiv.Perm (Fin 3),
    T.angleAt (σ 0) = α /\ T.oppLen (σ 0) = a /\
    T.angleAt (σ 1) = 2 * Real.pi / 3 - α /\ T.oppLen (σ 1) = b /\
    T.angleAt (σ 2) = Real.pi / 3 /\ T.oppLen (σ 2) = c
theorem Tri.sixty_angles_mem {T : Tri} {α a b c : ℝ} (hα : ¬ ∃ r : ℚ,α = (r : ℝ) * Real.pi)
    (h : T.SixtyData α a b c) (b' : Zm 2) (anc : Real.Angle) :
    ∀ j,((T.angleAt j : ℝ) : Real.Angle) ∈ (wAt α hα b' anc).L:=by
  obtain ⟨σ,h0,-,h1,-,h2,-⟩:=h
  intro j
  obtain ⟨k,rfl⟩:=σ.surjective j
  have hk : k = 0 \/ k = 1 \/ k = 2:=by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl
  · rw [h0,show ((α : ℝ) : Real.Angle)
        = ((((0 : ℤ) : ℝ) * (Real.pi / 3) + ((1 : ℤ) : ℝ) * α : ℝ) : Real.Angle) by
          congr 1; push_cast; ring]
    exact ja _ _ _ _ _ _
  · rw [h1,show 2 * Real.pi / 3 - α = ((2 : ℤ) : ℝ) * (Real.pi / 3) + ((-1 : ℤ) : ℝ) * α by
      push_cast; ring]
    exact ja _ _ _ _ _ _
  · rw [h2,show Real.pi / 3 = ((1 : ℤ) : ℝ) * (Real.pi / 3) + ((0 : ℤ) : ℝ) * α by push_cast; ring]
    exact ja _ _ _ _ _ _
theorem eJ (T : Tri) {α a b c : ℝ} (hα : ¬ ∃ r : ℚ,α = (r : ℝ) * Real.pi)
    (h : T.SixtyData α a b c) (b' : Zm 2) :
    (wAt α hα b' 0).tileValue T
      = (if ((3 : ℤ) : Zm 2) + b' * ((-1 : ℤ) : Zm 2) = 0 then 1 else -1) * a
        + (if ((1 : ℤ) : Zm 2) + b' * ((1 : ℤ) : Zm 2) = 0 then 1 else -1) * b
        + (if ((2 : ℤ) : Zm 2) + b' * ((0 : ℤ) : Zm 2) = 0 then 1 else -1) * c:=by
  obtain ⟨σ,h0,o0,h1,o1,h2,o2⟩:=h
  unfold GridChar.tileValue
  rw [← Equiv.sum_comp σ (fun j=>(wAt α hα b' 0).chi
      ((Real.pi - T.angleAt j : ℝ) : Real.Angle) * T.oppLen j),Fin.sum_univ_three]
  rw [h0,o0,h1,o1,h2,o2,
    show Real.pi - α = ((3 : ℤ) : ℝ) * (Real.pi / 3) + ((-1 : ℤ) : ℝ) * α by push_cast; ring,
    show Real.pi - (2 * Real.pi / 3 - α) = ((1 : ℤ) : ℝ) * (Real.pi / 3) + ((1 : ℤ) : ℝ) * α by
      push_cast; ring,
    show Real.pi - Real.pi / 3 = ((2 : ℤ) : ℝ) * (Real.pi / 3) + ((0 : ℤ) : ℝ) * α by
      push_cast; ring,
    jb,jb,jb]
theorem sixty_tileValue_two (T : Tri) {α a b c : ℝ} (hα : ¬ ∃ r : ℚ,α = (r : ℝ) * Real.pi)
    (h : T.SixtyData α a b c) : (wAt α hα 1 0).tileValue T = a + b + c:=by
  rw [eJ T hα h 1,if_pos (by decide),if_pos (by decide),if_pos (by decide)]
  ring
theorem Row5.equilateral_boundary (D : CongruentDissection N) {α : ℝ}
    (hα : ¬ ∃ r : ℚ,α = (r : ℝ) * Real.pi) (b' : Zm 2)
    (hmodel : ∀ k,((D.model.angleAt k : ℝ) : Real.Angle)
      ∈ (wAt α hα b' (D.target.leftUnit 0).angle).L)
    (hP : ∀ k,D.target.angleAt k = Real.pi / 3) :
    D.target.oppLen 1 = D.target.oppLen 0 /\ D.target.oppLen 2 = D.target.oppLen 0 /\
    ∃ S : ℤ,(2 : ℤ) ∣ S - N /\ |S| ≤ N /\
      (S : ℝ) * (wAt α hα b' 0).tileValue D.model = 3 * D.target.oppLen 0:=by
  set anc:=(D.target.leftUnit 0).angle with hancdef
  have e3 : Real.pi / 3 = ((1 : ℤ) : ℝ) * (Real.pi / 3) + ((0 : ℤ) : ℝ) * α:=by push_cast; ring
  have kB : ∀ k,((D.target.angleAt k : ℝ) : Real.Angle) ∈ (wAt α hα b' anc).L:=by
    intro k; rw [hP k,e3]; exact ja _ _ _ _ _ _
  have qk : (wAt α hα b' anc).chi ((Real.pi / 3 : ℝ) : Real.Angle) = -1:=by
    rw [e3,jb,if_neg]
    have h1 : ((1 : ℤ) : Zm 2) = 1:=by decide
    have h0 : ((0 : ℤ) : Zm 2) = 0:=by decide
    rw [h1,h0,mul_zero,add_zero]
    decide
  have iJ : 0 < Real.sin (Real.pi / 3):=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have l01:=D.target.lawSin 0 1
  have l02:=D.target.lawSin 0 2
  rw [hP 0,hP 1] at l01
  rw [hP 0,hP 2] at l02
  have e1 : D.target.oppLen 1 = D.target.oppLen 0:=mul_left_cancel₀ iJ.ne' l01
  have e2 : D.target.oppLen 2 = D.target.oppLen 0:=mul_left_cancel₀ iJ.ne' l02
  refine ⟨e1,e2,?_⟩
  have hPK : (wAt α hα b' anc).paperK D.target = 3 * D.target.oppLen 0:=by
    unfold GridChar.paperK
    rw [Fin.sum_univ_three,hP 0,hP 1,hP 2,qk,e1,e2]
    ring
  obtain ⟨S,hS2,hSN,hSe⟩:=D.triangle_boundary_anchor (wAt α hα b' anc) (mC _ _ _ _)
    hmodel kB 0 rfl
  rw [show (0 : Fin 3) + 2 = 2 from rfl,hP 2,qk,hPK,
    ← GridChar.tileValue_eq_paperK _ (mC _ _ _ _) _ hmodel,jO] at hSe
  exact ⟨S,hS2,hSN,by linear_combination hSe⟩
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
noncomputable def ev (T : Tri) : Fin 2->aa:=![T.pts 1 - T.pts 0,T.pts 2 - T.pts 0]
theorem jF (T : Tri) : LinearIndependent ℝ (ev T):=by
  rw [ev,LinearIndependent.pair_iff]
  intro s t hst
  have pc:=affineIndependent_iff.mp T.indep Finset.univ ![-s - t,s,t]
  have hw : ∑ i,(![-s - t,s,t] : Fin 3->ℝ) i = 0:=by
    simp [Fin.sum_univ_three]; ring
  have hp : ∑ i,(![-s - t,s,t] : Fin 3->ℝ) i • T.pts i = 0:=by
    simp only [Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,
      Matrix.cons_val_two,Matrix.tail_cons]
    have h : s • (T.pts 1 - T.pts 0) + t • (T.pts 2 - T.pts 0) = 0:=hst
    rw [smul_sub,smul_sub] at h
    rw [sub_smul,neg_smul]
    linear_combination (norm:=module) h
  have hz:=pc hw hp
  have h1:=hz 1 (Finset.mem_univ _)
  have h2:=hz 2 (Finset.mem_univ _)
  simp only [Matrix.cons_val_one,Matrix.head_cons,Matrix.cons_val_two,Matrix.tail_cons] at h1 h2
  exact ⟨h1,h2⟩
noncomputable def evBasis (T : Tri) : Module.Basis (Fin 2) ℝ aa:=
  basisOfLinearIndependentOfCardEqFinrank (jF T) (by simp)
@[simp] theorem evBasis_apply (T : Tri) (i : Fin 2) : evBasis T i = ev T i:=by
  simp [evBasis,coe_basisOfLinearIndependentOfCardEqFinrank]
theorem ft {T U : Tri} (hd : ∀ i j,dist (T.pts i) (T.pts j) = dist (U.pts i) (U.pts j))
    (i j : Fin 2) : ⟪ev T i,ev T j⟫ = ⟪ev U i,ev U j⟫:=by
  have dE : ∀ (V : Tri) (a b : Fin 3),‖V.pts a - V.pts b‖ = dist (V.pts a) (V.pts b):=
    fun V a b=>(dist_eq_norm _ _).symm
  have key : ∀ (V : Tri) (a b : Fin 2),
      ⟪ev V a,ev V b⟫
        = (dist (V.pts a.succ) (V.pts 0) ^ 2 + dist (V.pts b.succ) (V.pts 0) ^ 2
            - dist (V.pts a.succ) (V.pts b.succ) ^ 2) / 2:=by
    intro V a b
    have aE : ev V a - ev V b = V.pts a.succ - V.pts b.succ:=by
      fin_cases a <;> fin_cases b <;> simp [ev] <;> abel
    have oD : ⟪ev V a,ev V b⟫ = (‖ev V a‖ ^ 2 + ‖ev V b‖ ^ 2 - ‖ev V a - ev V b‖ ^ 2) / 2:=by
      rw [@norm_sub_sq_real]; ring
    rw [oD,aE]
    have hea : ev V a = V.pts a.succ - V.pts 0:=by fin_cases a <;> simp [ev]
    have heb : ev V b = V.pts b.succ - V.pts 0:=by fin_cases b <;> simp [ev]
    rw [hea,heb,dE,dE,dE]
  rw [key T,key U,hd,hd,hd]
noncomputable def evMap (T U : Tri) : aa →ₗ[ℝ] aa:=(evBasis T).constr ℝ (ev U)
theorem aO (T U : Tri) (i : Fin 2) : evMap T U (ev T i) = ev U i:=by
  rw [evMap,← evBasis_apply T i,Module.Basis.constr_basis]
theorem gq (T : Tri) (x : aa) :
    x = (evBasis T).repr x 0 • ev T 0 + (evBasis T).repr x 1 • ev T 1:=by
  conv_lhs=>rw [← (evBasis T).sum_repr x]
  rw [Fin.sum_univ_two,evBasis_apply,evBasis_apply]
theorem cF (T U : Tri) (x : aa) :
    evMap T U x = (evBasis T).repr x 0 • ev U 0 + (evBasis T).repr x 1 • ev U 1:=by
  conv_lhs=>rw [gq T x]
  rw [map_add,map_smul,map_smul,aO,aO]
theorem fI {T U : Tri} (hd : ∀ i j,dist (T.pts i) (T.pts j) = dist (U.pts i) (U.pts j))
    (x y : aa) : ⟪evMap T U x,evMap T U y⟫ = ⟪x,y⟫:=by
  conv_lhs=>rw [cF,cF]
  conv_rhs=>rw [gq T x,gq T y]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    ← ft hd]
noncomputable def evEquiv (T U : Tri) : aa ≃ₗ[ℝ] aa:=
  (evBasis T).equiv (evBasis U) (Equiv.refl (Fin 2))
theorem cs (T U : Tri) (x : aa) : evEquiv T U x = evMap T U x:=by
  have hb : ∀ i,(evEquiv T U).toLinearMap (evBasis T i) = evMap T U (evBasis T i):=by
    intro i
    show evEquiv T U (evBasis T i) = evMap T U (evBasis T i)
    rw [evEquiv,Module.Basis.equiv_apply]
    simp only [Equiv.refl_apply,evBasis_apply,aO]
  exact congrFun (congrArg DFunLike.coe ((evBasis T).ext hb)) x
noncomputable def evIso {T U : Tri}
    (hd : ∀ i j,dist (T.pts i) (T.pts j) = dist (U.pts i) (U.pts j)) : aa ≃ₗᵢ[ℝ] aa:=
  (evEquiv T U).isometryOfInner (by
    intro x y
    rw [cs,cs]
    exact fI hd x y)
@[simp] theorem evIso_apply {T U : Tri}
    (hd : ∀ i j,dist (T.pts i) (T.pts j) = dist (U.pts i) (U.pts j)) (x : aa) :
    evIso hd x = evMap T U x:=by
  rw [evIso,LinearEquiv.coe_isometryOfInner,cs]
noncomputable def sssIso {T U : Tri}
    (hd : ∀ i j,dist (T.pts i) (T.pts j) = dist (U.pts i) (U.pts j)) : aa ≃ᵢ aa:=
  ((IsometryEquiv.addRight (-T.pts 0)).trans (evIso hd).toIsometryEquiv).trans
    (IsometryEquiv.addRight (U.pts 0))
theorem bG {T U : Tri}
    (hd : ∀ i j,dist (T.pts i) (T.pts j) = dist (U.pts i) (U.pts j)) (x : aa) :
    sssIso hd x = evMap T U (x + -T.pts 0) + U.pts 0:=by
  show evIso hd (x + -T.pts 0) + U.pts 0 = _
  rw [evIso_apply]
theorem congruent_of_dist {T U : Tri}
    (hd : ∀ i j,dist (T.pts i) (T.pts j) = dist (U.pts i) (U.pts j)) : T.Congruent U:=by
  refine ⟨sssIso hd,Equiv.refl _,?_⟩
  have mo : ∀ y : Fin 3,y = 0 \/ y = 1 \/ y = 2:=by decide
  intro k
  show sssIso hd (T.pts k) = U.pts k
  rcases mo k with rfl | rfl | rfl
  · rw [bG]
    have h0 : T.pts 0 + -T.pts 0 = (0 : aa):=by abel
    rw [h0,map_zero,zero_add]
  · rw [bG]
    have h1 : T.pts 1 + -T.pts 0 = ev T 0:=by simp [ev]; abel
    rw [h1,aO]
    show U.pts 1 - U.pts 0 + U.pts 0 = U.pts 1
    abel
  · rw [bG]
    have h2 : T.pts 2 + -T.pts 0 = ev T 1:=by simp [ev]; abel
    rw [h2,aO]
    show U.pts 2 - U.pts 0 + U.pts 0 = U.pts 2
    abel
end Erdos634.SssCongruent
end
namespace OMA.E634S
open Erdos634.Geometry
abbrev Tr:=Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))
def ofS (s : Tr) : Tri:=⟨s.points,s.independent⟩
theorem fK (s : Tr) : (ofS s).carrier = s.closedInterior:=by
  simp [Tri.carrier,ofS]
noncomputable def basisOf (s : Tr) : AffineBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2)):=
  ⟨s.points,s.independent,
    s.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)⟩
theorem dc (s : Tr) : ⇑(basisOf s) = s.points:=rfl
theorem aD (s : Tr) : interior (ofS s).carrier ⊆ s.interior:=by
  intro x hx
  have hx' : x ∈ interior (convexHull ℝ (Set.range (basisOf s))):=by
    rw [dc]; exact hx
  rw [AffineBasis.interior_convexHull] at hx'
  have ag : ∀ i,0 < (basisOf s).coord i x:=hx'
  have hsum : ∑ i,(basisOf s).coord i x = 1:=(basisOf s).sum_coord_apply_eq_one x
  have mR : Finset.univ.affineCombination ℝ s.points (fun i=>(basisOf s).coord i x) = x:=by
    have:=(basisOf s).affineCombination_coord_eq_self x
    rwa [dc] at this
  rw [← mR,Affine.Simplex.affineCombination_mem_interior_iff hsum]
  intro i
  refine ⟨ag i,?_⟩
  have h0:=ag 0
  have h1:=ag 1
  have h2:=ag 2
  rw [Fin.sum_univ_three] at hsum
  fin_cases i <;> simp <;> linarith
theorem cL {s t : Tr} (h : Congruent s.points t.points) : (ofS s).Congruent (ofS t):=by
  apply Erdos634.SssCongruent.congruent_of_dist
  intro i j
  have:=h i j
  simp only [edist_dist] at this
  exact (ENNReal.ofReal_eq_ofReal_iff dist_nonneg dist_nonneg).mp this
noncomputable def mk {p : ℕ} (T : Tr) (Ts : Fin p->Tr)
    (hc : ∀ i j,Congruent (Ts i).points (Ts j).points)
    (hd : Pairwise (fun i j=>Disjoint (Ts i).interior (Ts j).interior))
    (hu : ⋃ i,(Ts i).closedInterior = T.closedInterior) (t : Fin p) : CongruentDissection p:=
  { target:=ofS T
    tile:=fun i=>ofS (Ts i)
    covers:=by simp only [fK]; exact hu
    interiors_disjoint:=fun i j hij=>
      (hd hij).mono (aD _) (aD _)
    model:=ofS (Ts t)
    tiles_congruent:=fun i=>cL (hc i t) }
end OMA.E634S
namespace OMA.E634H
theorem vec_comp {f : Fin 3->ℝ} {σ : Equiv.Perm (Fin 3)} {x y z : ℝ} (h : f ∘ σ = ![x,y,z]) :
    f (σ 0) = x /\ f (σ 1) = y /\ f (σ 2) = z:=
  ⟨by simpa using congrFun h 0,by simpa using congrFun h 1,by simpa using congrFun h 2⟩
end OMA.E634H
namespace OMA.Leaf2Proof
open Erdos634.Geometry
theorem sixty_tileValue_zero (T : Tri) {α a b c : ℝ} (hα : ¬ ∃ r : ℚ,α = (r : ℝ) * Real.pi)
    (h : T.SixtyData α a b c) : (wAt α hα 0 0).tileValue T = -a - b + c:=by
  rw [eJ T hα h 0,if_neg (by decide),if_neg (by decide),if_pos (by decide)]
  ring
theorem tri_ineq_perm (T : Tri) (σ : Equiv.Perm (Fin 3)) :
    T.oppLen (σ 2) < T.oppLen (σ 0) + T.oppLen (σ 1):=by
  have dh : Erdos634.AreaDet.detTri T ≠ 0:=by
    intro h
    have hv:=T.volume_pos
    rw [Erdos634.AreaDet.volume_eq_det_mul,h] at hv
    simp at hv
  have h4:=T.four_detTri_sq_sym
  rw [T.sum_perm 2 σ,T.sum_perm 4 σ] at h4
  set a:=T.oppLen (σ 0)
  set b:=T.oppLen (σ 1)
  set c:=T.oppLen (σ 2)
  have ha : 0 < a:=T.oppLen_pos (σ 0)
  have hb : 0 < b:=T.oppLen_pos (σ 1)
  have hc : 0 < c:=T.oppLen_pos (σ 2)
  have rk : (a + b + c) * (a + b - c) * (a - b + c) * (-a + b + c) =
      4 * Erdos634.AreaDet.detTri T ^ 2:=by
    rw [h4]; ring
  have ag : 0 < (a + b + c) * (a + b - c) * (a - b + c) * (-a + b + c):=by
    rw [rk]; positivity
  by_contra hle
  push_neg at hle
  have h1 : a + b - c ≤ 0:=by linarith
  have h2 : a - b + c ≥ 0:=by linarith
  have h3 : -a + b + c ≥ 0:=by linarith
  have h0 : 0 < a + b + c:=by linarith
  have it : (a + b + c) * (a + b - c) * (a - b + c) * (-a + b + c) ≤ 0:=by
    have p1 : (a + b + c) * (a + b - c) ≤ 0:=mul_nonpos_of_nonneg_of_nonpos h0.le h1
    have p2 : 0 ≤ (a - b + c) * (-a + b + c):=mul_nonneg h2 h3
    nlinarith
  linarith
end OMA.Leaf2Proof
theorem bC : OMA.R_erdos_634_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2:=by
  intro p _ _ T Ts hc hd hu t A B L hA hB hL hEq α a b c hα hBL hab hnac
  obtain rfl : A = _:=funext hA
  obtain rfl : B = _:=funext hB
  obtain rfl : L = _:=funext hL
  let D:=OMA.E634S.mk T Ts hc hd hu t
  obtain ⟨σ,hBσ,hLσ⟩:=hBL
  obtain ⟨h0,h1,h2⟩:=OMA.E634H.vec_comp hBσ
  obtain ⟨l0,l1,l2⟩:=OMA.E634H.vec_comp hLσ
  have hS : D.model.SixtyData α a b c:=⟨σ,h0,l0,h1,l1,h2,l2⟩
  have hP : ∀ k : Fin 3,D.target.angleAt k = Real.pi / 3:=hEq
  obtain ⟨-,-,T1,-,-,hT1⟩:=Erdos634.Geometry.Row5.equilateral_boundary D hα 1
    (fun k=>D.model.sixty_angles_mem hα hS 1 _ k) hP
  obtain ⟨-,-,S0,-,-,hS0⟩:=Erdos634.Geometry.Row5.equilateral_boundary D hα 0
    (fun k=>D.model.sixty_angles_mem hα hS 0 _ k) hP
  rw [Erdos634.Geometry.sixty_tileValue_two D.model hα hS] at hT1
  rw [OMA.Leaf2Proof.sixty_tileValue_zero D.model hα hS] at hS0
  have ha : 0 < a:=l0 ▸ D.model.oppLen_pos (σ 0)
  have hb : 0 < b:=l1 ▸ D.model.oppLen_pos (σ 1)
  have hc0 : 0 < c:=l2 ▸ D.model.oppLen_pos (σ 2)
  have hX : 0 < D.target.oppLen 0:=D.target.oppLen_pos 0
  have mo : c < a + b:=by
    have:=OMA.Leaf2Proof.tri_ineq_perm D.model σ
    change dist ((Ts t).points (σ 2 + 1)) ((Ts t).points (σ 2 + 2)) <
      dist ((Ts t).points (σ 0 + 1)) ((Ts t).points (σ 0 + 2)) +
      dist ((Ts t).points (σ 1 + 1)) ((Ts t).points (σ 1 + 2)) at this
    rwa [l0,l1,l2] at this
  have hT1pos : (0 : ℝ) < (T1 : ℝ):=by
    have hsum : 0 < a + b + c:=by linarith
    have nQ : 0 < (T1 : ℝ) * (a + b + c):=by linarith
    exact pos_of_mul_pos_left nQ hsum.le
  have hS0neg : (S0 : ℝ) < 0:=by
    have kh : -a - b + c < 0:=by linarith
    have nQ : 0 < (S0 : ℝ) * (-a - b + c):=by linarith
    nlinarith
  have hSTgt : (T1 : ℝ) < -(S0 : ℝ):=by
    have e1 : (T1 : ℝ) * (a + b + c) = (-(S0 : ℝ)) * (a + b - c):=by linarith
    have hlt : a + b - c < a + b + c:=by linarith
    nlinarith
  obtain ⟨m,n,hm,hn,hmn⟩:=hab
  have hdiffZ : 0 < T1 - S0:=by
    have : (0 : ℝ) < ((T1 - S0 : ℤ) : ℝ):=by push_cast; linarith
    exact_mod_cast this
  have hsumZ : 0 < -S0 - T1:=by
    have : (0 : ℝ) < ((-S0 - T1 : ℤ) : ℝ):=by push_cast; linarith
    exact_mod_cast this
  set P : ℕ:=(-S0 - T1).toNat * (n + m)
  set Q : ℕ:=(T1 - S0).toNat * n
  have qv : 0 < P:=Nat.mul_pos (by omega) (by omega)
  have qu : 0 < Q:=Nat.mul_pos (by omega) hn
  have ph : (P : ℝ) = ((-S0 - T1 : ℤ) : ℝ) * ((n : ℝ) + (m : ℝ)):=by
    simp only [P,Nat.cast_mul,Nat.cast_add]
    rw [show (((-S0 - T1).toNat : ℕ) : ℝ) = ((-S0 - T1 : ℤ) : ℝ) by
      exact_mod_cast Int.toNat_of_nonneg (by omega)]
  have pf : (Q : ℝ) = ((T1 - S0 : ℤ) : ℝ) * (n : ℝ):=by
    simp only [Q,Nat.cast_mul]
    rw [show (((T1 - S0).toNat : ℕ) : ℝ) = ((T1 - S0 : ℤ) : ℝ) by
      exact_mod_cast Int.toNat_of_nonneg (by omega)]
  apply hnac
  refine ⟨P,Q,qv,qu,?_⟩
  rw [ph,pf]
  push_cast
  linear_combination (-(n : ℝ)) * (hT1 - hS0) + ((-(S0 : ℝ)) - (T1 : ℝ)) * hmn
end
end OMACombCase2
theorem OMA.solution : OMA.R_erdos_634_R1_H2_R1_H1_R1_H2_R1.H1:=
  OMA.R_erdos_634_R1_H2_R1_H1_R1_H2_R1_H1_R1.main OMACombCase1.bD OMACombCase2.bC
